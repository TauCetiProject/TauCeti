/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Neck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The continuation family converges to a broken configuration at its long-neck end

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks
at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the
structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞` the surface breaks into the pair of pants with the inner data `G`, `J₁`, a
continuation cylinder at each neck, and chains of Floer cylinders on either side of the necks.
These broken configurations form the long-neck face of the one-dimensional moduli spaces of the
family.

This file assembles that broken configuration in a closed manifold `M` with an analytic atlas, as
assumed by the chains of levels it rests on
(`exists_pos_forall_exists_strictMono_levels_and_tendsto_pantsContinuation_longNeck`, in the
namespace `TauCeti.SmoothTwoForm.Compatible`). Let `uₖ` be smooth solutions of the family for
neck positions `Lₖ q → ∞` on every end, of topological energy at most `A`, asymptotic along each
end `q` to an orbit `x₁ q` of the outer end Hamiltonian `H'_q`, where `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`. Along one subsequence, with the energy bound `E₀ = A + ∑ q, (B_q + Δ_q)`:

* **The pair of pants.** The solutions converge on `S`, off a finite set `Z` of bubbling points, to
  a `C¹` solution `v` of the Floer equation of the pair-of-pants data of `G` and `J₁`
  (`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_pantsContinuation_pairOfPants`).
* **The continuation cylinders.** At each end `q`, the solutions read at the neck position,
  `z ↦ uₖ(φ'_q(z + (Lₖ q, 0)))`, converge off the translates of a finite set `Z_q` of the strip to
  a `C¹` continuation cylinder `c_q` from the end data `G'_q` of `G` to the end data `H'_q` of `H`
  (`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_neck`).
* **The chains.** Between the pair of pants and each neck, the readings `uₖ ∘ φ'_q` converge to a
  chain of Floer cylinders of the inner data `G'_q`, `J₁ q (±t)`; beyond each neck, the readings at
  the neck position converge to a chain of Floer cylinders of the outer data `H'_q`, `J₂ q (±t)`,
  sphere bubbles being allowed at their bubbling points, with no energy concentrating elsewhere
  (`exists_pos_forall_exists_strictMono_forall_levels_pantsContinuation_neck`).
* **The matching.** The loops of `v` along the end `q` converge to an orbit `y_q` of `G'_q`, and
  those of `c_q` to an orbit `y'_q` of `G'_q` as `s → -∞`. The inner chain runs from `y_q` to
  `y'_q`, and `y_q = y'_q` if it has no level. The outer chain starts at the orbit to which the
  loops of `c_q` converge as `s → ∞`, and ends at `x₁ q`.

The chain theorem says that the end orbits of its chains are those of every limit of the solutions
on the pair of pants and at the neck positions; `v` and `c_q` are such limits, since the solutions
converge to them off finite sets, which the ends of the pair of pants and of the strip leave far
out. The chains survive every further subsequence, so they are extracted first; the continuation
cylinders persist along further subsequences too, so one extraction serves the three ends
(`TauCeti.extraction_forall_mem_finset`), and the limit on the pair of pants is extracted last.

Nondegeneracy enters in two forms: the orbits of `G_q` for the end orbits of the limit on the pair
of pants, and the orbits of `G'_q` and `H'_q` for the continuation cylinders and the levels. They
differ only on the output end, where the orbits of `G'_∞` are those of `G_∞` run backwards. The
bubble trees at the bubbling points of the pieces and of the levels are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps and
  the compactness of its moduli spaces.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on continuation cylinders and compactness up to
  breaking.
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G H : Puncture → ℝ → M → ℝ} {e : M → F}

section Helpers

variable [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- The limit of the solutions `u` of the continuation family at the neck positions `L`, read at
the neck position of the end `q`, with the threshold `δ` and the energy bound `E₀`, as in the
conclusion of
`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_neck`. -/
private def IsNeckLimit (σ : SmoothTwoForm I M) (G H : Puncture → ℝ → M → ℝ)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M) (h₀ : σ.Compatible J₀)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (e : M → F) (q : Puncture)
    (δ E₀ : ℝ) (L : ℕ → Puncture → ℝ) (u : ℕ → ℝ × ℝ → M) : Prop :=
  ∃ (Z : Finset (ℝ × ℝ)) (c : ℝ × ℝ → M),
    (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 c {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
    (∀ s t, c (s, t + 1) = c (s, t)) ∧
    TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ fun z ↦ u n (positiveEndChart q (z + (L n q, 0)))) (e ∘ c) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
    (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.continuationAlmostComplex (J₁ q) (J₂ q) (hJ₁ q) (hJ₂ q)
          (y.1, q.endSign * y.2)).almostComplexStructureAt (c y))
        (σ.perturbedMFDeriv (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) c
          y).toLinearMap) ∧
    IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) c)
      (univ ×ˢ Ico 0 1) ∧
    (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) c y) +
        Z.card * δ ≤ E₀ ∧
    (∃ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
      TendstoUniformly (fun s t ↦ e (c (s, t))) (e ∘ x) atBot ∧
        ∀ t, Tendsto (fun s ↦ c (s, t)) atBot (𝓝 (x t))) ∧
    ∃ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      TendstoUniformly (fun s t ↦ e (c (s, t))) (e ∘ x) atTop ∧
        ∀ t, Tendsto (fun s ↦ c (s, t)) atTop (𝓝 (x t))

omit [NormedSpace ℝ F] in
/-- The limit at the neck position persists along every further subsequence `ψ`. -/
private theorem IsNeckLimit.comp {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {h₀ : σ.Compatible J₀} {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)}
    {q : Puncture} {δ E₀ : ℝ} {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M}
    (h : IsNeckLimit σ G H J₁ J₂ h₀ hJ₁ hJ₂ e q δ E₀ L u) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsNeckLimit σ G H J₁ J₂ h₀ hJ₁ hJ₂ e q δ E₀ (L ∘ ψ) (u ∘ ψ) := by
  obtain ⟨Z, c, hZ, hcard, hc, hcper, hloc, hfl, hint, hE, hminus, hplus⟩ := h
  exact ⟨Z, c, hZ, hcard, hc, hcper, hloc.comp_tendsto hψ.tendsto_atTop, hfl, hint, hE, hminus,
    hplus⟩

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [IsManifold I (⊤ : ℕ∞) M] [NormedSpace ℝ F] in
/-- If the readings `z ↦ uₙ(φ'_q(z + (Lₙ q, 0)))` at the neck position of the end `q` converge to
`c` locally uniformly after applying `e`, off the translates by `(0, 1)` of a finite set `Z` of the
strip, then far along the strip in either direction, at the points `(s, 0)`, they converge to `c`
after applying `e`. -/
private theorem eventually_tendsto_positiveEndChart_add_neck {l : Filter ℝ} (hl : l ≤ cofinite)
    {q : Puncture} {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {c : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)}
    (hloc : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ fun z ↦ u n (positiveEndChart q (z + (L n q, 0)))) (e ∘ c) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}) :
    ∀ᶠ s in l, Tendsto (fun n ↦ e (u n (positiveEndChart q ((s, 0) + (L n q, 0)))))
      atTop (𝓝 (e (c (s, 0)))) := by
  -- Away from the heights of the points of `Z`, the points `(s, 0)` avoid it.
  have hoff : ∀ᶠ s : ℝ in l, ((s, 0) : ℝ × ℝ) ∉ Z := hl
    ((Z.finite_toSet.preimage (Prod.mk_left_injective 0).injOn).eventually_cofinite_notMem)
  filter_upwards [hoff] with s hs
  exact hloc.tendsto_at (by simpa using hs)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- **The end orbit of a limit on `S`, read in the positive end chart.** Let maps `uₙ` converge
pointwise to `v` on `S` off a finite set `Z`, and let the loops of `v` in the end chart `φ_q`
converge to a one-periodic orbit `y` of `G_q`, pointwise in `M` and uniformly after applying a
continuous `e`. Then `x(t) = y(±t)` is a one-periodic orbit of the end Hamiltonian `G'_q` of the
positive end chart `φ'_q`, the loops `t ↦ v(φ'_q(s, t))` converge to `x` as `s → ∞`, pointwise in
`M` and uniformly after applying `e`, and far out along the end the `uₙ` converge to `v` at the
points `φ'_q(s, 0)`, after applying `e`. -/
private theorem exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart
    (he : Continuous e) (q : Puncture) {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)}
    (hpt : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hy : ∃ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t))) :
    ∃ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (positiveEndChart q (s, 0)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, 0)))))) ∧
      TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ x) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (x t)) := by
  obtain ⟨y, hy, hyu, hyp⟩ := hy
  -- In the positive end chart, the loops of `v` converge to the orbit `t ↦ y(±t)` of `G'_q`.
  have hx : (fun t ↦ y (q.endSign * t)) ∈
      periodicSolutions (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1 :=
    mem_periodicSolutions_positiveEndHamiltonian_iff.2 (by simpa only [endSign_mul_endSign_mul])
  -- Far out along the end, the points `φ'_q(s, 0)` lie in `S \ Z`, where the `uₙ` converge to `v`.
  obtain ⟨a, -, U, -, hUZ, -, hU⟩ := exists_isOpen_subset_sdiff_forall_lt q Z 0
  refine ⟨_, hx, ?_, tendstoUniformly_comp_positiveEndChart (u := fun z ↦ e (v z)) hyu,
    fun t ↦ by simpa only [positiveEndChart_mk] using hyp (q.endSign * t)⟩
  filter_upwards [eventually_gt_atTop a] with s hs
  exact (he.tendsto _).comp (hpt _ (hUZ (hU (s, 0) hs)))

variable [I.Boundaryless] [CompactSpace M]

/-- **The continuation cylinders at the three necks, along one subsequence.** Under the hypotheses
of `exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_neck` at
every end, there are thresholds `δc q > 0` such that every sequence of solutions of the continuation
family at neck positions `Lₖ q → ∞`, of topological energy at most `A`, has one subsequence along
which the readings at the neck positions of all three ends converge to continuation cylinders. -/
private theorem exists_pos_forall_exists_strictMono_forall_isNeckLimit [FiniteDimensional ℝ F]
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hndG : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 0 1) (x 0))
    (hndH : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δc : Puncture → ℝ, (∀ q, 0 < δc q) ∧
      ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ q, Tendsto (fun k ↦ L k q) atTop atTop) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
                (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ q,
        IsNeckLimit σ G H J₁ J₂ h₀ hJ₁ hJ₂ e q (δc q) (A + ∑ q, (B q + Δ q)) (L ∘ ψ) (u ∘ ψ) := by
  choose δc hδc hN using fun q ↦
    exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_neck
      h₀ J₁ J₂ hJ₁ hJ₂ q (hJ₁p q) (hJ₂p q) (hJ₁s q) (hJ₂s q) hG hH
      (fun r ↦ (hGs r).of_le (by norm_num)) (fun r ↦ (hHs r).of_le (by norm_num)) (hGs q) (hHs q)
      hGB hHB hΔ he he_inj hde (hndG q) (hndH q)
  refine ⟨δc, hδc, fun L u x A hL hu hfl hx harea htop ↦ ?_⟩
  -- Each end has a further extraction carrying its continuation cylinder, which persists along
  -- further extractions, so one extraction serves the three ends.
  have hneck (q : Puncture) (_ : q ∈ Finset.univ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ IsNeckLimit σ G H J₁ J₂ h₀ hJ₁ hJ₂ e q (δc q)
        (A + ∑ q, (B q + Δ q)) (L ∘ ψ ∘ ψ') (u ∘ ψ ∘ ψ') := by
    obtain ⟨ψ', Z, c, hψ', hZ, hcard, hc, hcper, hloc, hfl', hint, hE, hminus, hplus⟩ :=
      hN q (L := L ∘ ψ) (u := u ∘ ψ) (x := x ∘ ψ) ((hL q).comp hψ.tendsto_atTop)
        (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hx _) (fun _ ↦ harea _) (fun _ ↦ htop _)
    exact ⟨ψ', hψ', Z, c, hZ, hcard, hc, hcper, hloc, hfl', hint, hE, hminus, hplus⟩
  obtain ⟨ψ, hψ, hnl⟩ := extraction_forall_mem_finset (s := Finset.univ)
    (P := fun q ψ ↦ IsNeckLimit σ G H J₁ J₂ h₀ hJ₁ hJ₂ e q (δc q) (A + ∑ q, (B q + Δ q))
      (L ∘ ψ) (u ∘ ψ)) hneck fun q _ ψ ψ' hψ' h ↦ IsNeckLimit.comp h hψ'
  exact ⟨ψ, hψ, fun q ↦ hnl q (Finset.mem_univ q)⟩

end Helpers

section LongNeck

-- The chains of levels along the necks are stated for an analytic atlas, `⊤ : ℕ∞ω`.
variable [IsManifold I ⊤ M] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  [I.Boundaryless] [CompactSpace M]
  [FiniteDimensional ℝ F] (h₀ : σ.Compatible J₀)
  (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
  (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
  (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
  (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
    (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 ((J₁ q p.1).toEndomorphism p.2)))
  (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
    (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 ((J₂ q p.1).toEndomorphism p.2)))
  (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
  (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (G q)))
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (G q t)) 0 1) (y 0))
  (hndG : ∀ q, ∀ x ∈ periodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
    IsNondegenerateFixedPt I (timeDependentFlowOf
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 0 1) (x 0))
  (hndH : ∀ q, ∀ x ∈ periodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
    IsNondegenerateFixedPt I (timeDependentFlowOf
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
  {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
  (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
  (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
  (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
    ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
      ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
        ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
  (hK : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B', ∀ z ∈ C, ∀ x,
    ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ B' ∧
    ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B')

include h₀ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hnd hndG hndH hGB hHB hΔ he he_inj hde hJc hK

/-- **The continuation family converges to a broken configuration at its long-neck end.** Let `σ`
be a two-form on a closed manifold `M` with an analytic atlas (`IsManifold I ⊤ M` for `⊤ : ℕ∞ω`, as
in the chains of levels `exists_pos_forall_exists_strictMono_forall_levels_pantsContinuation_neck`)
compatible with a smooth almost complex structure `J₀`, let
the inner and outer end structures `J₁ q t`, `J₂ q t` be tamed by `σ`, of period one and jointly
`C³` on `ℝ × M`, and let `G_q`, `H_q` be period-one `C⁴` Hamiltonians with `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`, such that all one-periodic orbits of every `G_q` and of the end Hamiltonians
`G'_q = positiveEndHamiltonian G q` and `H'_q = positiveEndHamiltonian H q` are nondegenerate. Let
`e : M → F` be a `C¹` injective map with injective differential into a finite-dimensional normed
space, and let the pair-of-pants data of `G` and `J₁` be tamed and bounded through `e` over compact
parts of `S`, as in
`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_pantsContinuation_pairOfPants`.
Then there are thresholds `δ > 0` and `δc q > 0`, and constants `δ' q`, `ℓ q`, `κ q > 0` of the
inner chains and `δ'' q`, `ℓ' q`, `κ' q > 0` of the outer chains, with the following property.

Let `uₖ` be smooth maps on `S` solving the Floer equation of the continuation family at neck
positions `Lₖ` with `Lₖ q → ∞` for every end `q`, for the structures of the family, with converging
end loops, integrable symplectic area density and topological energy at most `A`, and let every
`e(uₖ(φ'_q(s, 0)))` converge to `e(x₁ q 0)` as `s → ∞`, for one-periodic orbits `x₁ q` of `H'_q`.
Let `E₀ = A + ∑ q, (B_q + Δ_q)`. Then along a subsequence `φ`:

* the solutions converge on `S`, off a finite set `Z ⊆ S` with `#Z * δ ≤ E₀` at whose points energy
  at least `δ` concentrates, to a `C¹` solution `v` of the pair-of-pants data of `G` and `J₁` of
  energy at most `E₀`, locally uniformly after applying `e` and pointwise in `M`;
* at each end `q`, the readings `z ↦ u_(φ n)(φ'_q(z + (L_(φ n) q, 0)))` at the neck position
  converge, off the translates by `(0, 1)` of a finite set `Z_q` of the strip with
  `#Z_q * δc q ≤ E₀`, locally uniformly after applying `e`, to a `C¹` continuation cylinder `c_q`
  from `G'_q` to `H'_q` for the structures `J^c_q(s, ±t)`, of period one, whose energy plus
  `#Z_q * δc q` is at most `E₀`;
* the loops `t ↦ v(φ'_q(s, t))` converge to a one-periodic orbit `y_q` of `G'_q` as `s → ∞`, and the
  loops `t ↦ c_q(s, t)` to a one-periodic orbit `y'_q` of `G'_q` as `s → -∞`, pointwise in `M` and
  uniformly after applying `e`;
* between the pair of pants and the neck of each end `q`, the readings `u_(φ n) ∘ φ'_q` converge to
  a chain of levels with the properties of
  `exists_pos_forall_exists_strictMono_levels_pantsContinuation_inner`, which runs from `y_q` to
  `y'_q`: its orbits `γ 0, …, γ m` satisfy `γ 0 = y_q` and `γ m = y'_q` when `m > 0`, and
  `y_q = y'_q` when there is no level;
* beyond the neck of each end `q`, the readings at the neck position converge to a chain of levels
  with the properties of `exists_pos_forall_exists_strictMono_levels_pantsContinuation_outer`, whose
  orbits `γ 0, …, γ m` are orbits of `H'_q` with `γ m = x₁ q`, and the loops `t ↦ c_q(s, t)`
  converge to its first orbit `γ 0` as `s → ∞`, pointwise in `M` and uniformly after applying `e`.
-/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_pantsContinuation_longNeck :
    ∃ δ > 0, ∃ δc δ' ℓ κ δ'' ℓ' κ' : Puncture → ℝ,
      (∀ q, 0 < δc q ∧ 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q ∧ 0 < δ'' q ∧ 0 < ℓ' q ∧ 0 < κ' q) ∧
      ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ q, Tendsto (fun k ↦ L k q) atTop atTop) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
                (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∀ ⦃x₁ : Puncture → ℝ → M⦄,
      (∀ q, x₁ q ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) →
      (∀ k q, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x₁ q 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M),
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
            ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
          (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y ≤
            A + ∑ q, (B q + Δ q) ∧
        ∀ q, ∃ (Zc : Finset (ℝ × ℝ)) (c : ℝ × ℝ → M),
          (Zc : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Zc.card * δc q ≤ A + ∑ q, (B q + Δ q) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 c {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zc} ∧
          (∀ s t, c (s, t + 1) = c (s, t)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (L (φ n) q, 0)))) (e ∘ c)
            atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zc} ∧
          (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zc},
            IsComplexLinearMap (AlmostComplexStructure.product ℝ)
              ((h₀.continuationAlmostComplex (J₁ q) (J₂ q) (hJ₁ q) (hJ₂ q)
                (y.1, q.endSign * y.2)).almostComplexStructureAt (c y))
              (σ.perturbedMFDeriv (fun _ _ ↦ 0)
                (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
                c y).toLinearMap) ∧
          IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
            (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) c)
            (univ ×ˢ Ico 0 1) ∧
          (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
            (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) c
              y) + Zc.card * δc q ≤ A + ∑ q, (B q + Δ q) ∧
          ∃ y ∈ periodicSolutions
              (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
          ∃ y' ∈ periodicSolutions
              (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ y) atTop ∧
          (∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (y t))) ∧
          TendstoUniformly (fun s t ↦ e (c (s, t))) (e ∘ y') atBot ∧
          (∀ t, Tendsto (fun s ↦ c (s, t)) atBot (𝓝 (y' t))) ∧
          (∃ m : ℕ, ∃ τ : Fin m → ℕ → ℝ,
            (∀ i j, i < j → Tendsto (fun n ↦ τ j n - τ i n) atTop atTop) ∧
            (∀ i, Tendsto (τ i) atTop atTop) ∧
            (∀ i, Tendsto (fun n ↦ L (φ n) q - τ i n) atTop atTop) ∧
            (∀ i n, 2 < τ i n ∧ τ i n + ℓ q < L (φ n) q) ∧
            (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (τ i n) (τ i n + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian G q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
            (∃ D : ℝ, ∀ n s, 2 + D ≤ s → s + D ≤ L (φ n) q → (∀ i, D < |s - τ i n|) →
              ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
                ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian G q w.2) (u (φ n) ∘ positiveEndChart q) z) <
                ENNReal.ofReal (δ' q)) ∧
            ∃ (γ : Fin (m + 1) → ℝ → M) (Zl : Fin m → Finset (ℝ × ℝ))
              (wl : Fin m → ℝ × ℝ → M),
              (0 < m → ∀ j, γ j ∈ periodicSolutions
                (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1) ∧
              (∀ i, (Zl i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
                (Zl i).card * κ q ≤ A + ∑ q, (B q + Δ q) ∧
                ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (wl i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
                (∀ s t, wl i (s, t + 1) = wl i (s, t)) ∧
                TendstoLocallyUniformlyOn
                  (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (τ i n, 0))))
                  (e ∘ wl i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
                (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i},
                  IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                    ((J₁ q (q.endSign * y.2)).almostComplexStructureAt (wl i y))
                    (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
                      (wl i) y).toLinearMap) ∧
                IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian G q w.2) (wl i)) (univ ×ˢ Ico 0 1) ∧
                ∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian G q w.2) (wl i) y ≤ A + ∑ q, (B q + Δ q) ∧
                TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.castSucc) atBot ∧
                (∀ t, Tendsto (fun s ↦ wl i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
                TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.succ) atTop ∧
                ∀ t, Tendsto (fun s ↦ wl i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
              (0 < m → γ 0 = y ∧ γ (Fin.last m) = y') ∧ (m = 0 → y = y')) ∧
          ∃ m : ℕ, ∃ τ : Fin m → ℕ → ℝ,
            (∀ i j, i < j → Tendsto (fun n ↦ τ j n - τ i n) atTop atTop) ∧
            (∀ i, Tendsto (τ i) atTop atTop) ∧ (∀ i n, 1 < τ i n) ∧
            (∀ i n, ENNReal.ofReal (δ'' q) ≤ ∫⁻ z in Ioo (τ i n) (τ i n + ℓ' q) ×ˢ Icc 0 1,
              ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2)
                (fun z ↦ u (φ n) (positiveEndChart q (z + (L (φ n) q, 0)))) z)) ∧
            (∃ D : ℝ, ∀ n s, 1 + D ≤ s → (∀ i, D < |s - τ i n|) →
              ∫⁻ z in Ioo s (s + ℓ' q) ×ˢ Icc 0 1,
                ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian H q w.2)
                  (fun z ↦ u (φ n) (positiveEndChart q (z + (L (φ n) q, 0)))) z) <
                ENNReal.ofReal (δ'' q)) ∧
            ∃ (γ : Fin (m + 1) → ℝ → M) (Zl : Fin m → Finset (ℝ × ℝ))
              (wl : Fin m → ℝ × ℝ → M),
              TendstoUniformly (fun s t ↦ e (c (s, t))) (e ∘ γ 0) atTop ∧
              (∀ t, Tendsto (fun s ↦ c (s, t)) atTop (𝓝 (γ 0 t))) ∧ γ (Fin.last m) = x₁ q ∧
              (∀ j, γ j ∈ periodicSolutions
                (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
              ∀ i, (Zl i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
                (Zl i).card * κ' q ≤ A + ∑ q, (B q + Δ q) ∧
                ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (wl i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
                (∀ s t, wl i (s, t + 1) = wl i (s, t)) ∧
                TendstoLocallyUniformlyOn
                  (fun n ↦ e ∘ fun z ↦
                    u (φ n) (positiveEndChart q (z + (τ i n, 0) + (L (φ n) q, 0))))
                  (e ∘ wl i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
                (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i},
                  IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                    ((J₂ q (q.endSign * y.2)).almostComplexStructureAt (wl i y))
                    (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                      (wl i) y).toLinearMap) ∧
                IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian H q w.2) (wl i)) (univ ×ˢ Ico 0 1) ∧
                ∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian H q w.2) (wl i) y ≤ A + ∑ q, (B q + Δ q) ∧
                TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.castSucc) atBot ∧
                (∀ t, Tendsto (fun s ↦ wl i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
                TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.succ) atTop ∧
                ∀ t, Tendsto (fun s ↦ wl i (s, t)) atTop (𝓝 (γ i.succ t)) := by
  -- The thresholds of the pair of pants, the chains and the continuation cylinders.
  obtain ⟨δ, hδ, hS⟩ :=
    exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_pantsContinuation_pairOfPants
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₁s hG hH hGs (fun q ↦ (hHs q).of_le (by norm_num)) hnd hGB hHB hΔ
      he he_inj hde hJc hK
  obtain ⟨δ', ℓ, κ, δ'', ℓ', κ', hpos, hlev⟩ :=
    exists_pos_forall_exists_strictMono_forall_levels_pantsContinuation_neck h₀ J₁ J₂ hJ₁ hJ₂
      hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ he he_inj hde hndG hndH
  obtain ⟨δc, hδc, hN⟩ := exists_pos_forall_exists_strictMono_forall_isNeckLimit h₀ J₁ J₂ hJ₁ hJ₂
    hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ he he_inj hde hndG hndH
  refine ⟨δ, hδ, δc, δ', ℓ, κ, δ'', ℓ', κ', fun q ↦ ⟨hδc q, hpos q⟩,
    fun L u x A hL hu hfl hx harea htop x₁ hx₁ hux₁ ↦ ?_⟩
  -- First the chains on both sides of the necks, which survive every further subsequence.
  obtain ⟨φ₀, hφ₀, hch⟩ := hlev hL hu hfl hx harea htop hx₁ hux₁
  -- Then the continuation cylinders at the three necks, along one further subsequence `ψ₁`.
  obtain ⟨ψ₁, hψ₁, hnl⟩ := hN (L := L ∘ φ₀) (u := u ∘ φ₀) (x := x ∘ φ₀)
    (fun q ↦ (hL q).comp hφ₀.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hx _)
    (fun _ ↦ harea _) (fun _ ↦ htop _)
  -- Last the limit on the pair of pants, along a further subsequence `ψ₂`.
  obtain ⟨ψ₂, Z, v, hψ₂, hZ, hcard, hconc, -, hv, hloc, hpt, -, hvfl, hvint, hvE, hend⟩ :=
    hS (L := fun n ↦ L (φ₀ (ψ₁ n))) (u := fun n ↦ u (φ₀ (ψ₁ n))) (x := fun n ↦ x (φ₀ (ψ₁ n)))
      (fun q ↦ (hL q).comp (hφ₀.comp hψ₁).tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _)
      (fun _ ↦ hx _) (fun _ ↦ harea _) (fun _ ↦ htop _)
  refine ⟨φ₀ ∘ ψ₁ ∘ ψ₂, hφ₀.comp (hψ₁.comp hψ₂), Z, v, hZ, hcard, hconc, hv, hloc, hpt, hvfl,
    hvint, hvE, fun q ↦ ?_⟩
  obtain ⟨Zc, c, hZc, hcardc, hc, hcper, hlocc, hflc, hintc, hEc, ⟨y', hy', hcu', hcp'⟩, y'', hy'',
    hcu'', hcp''⟩ := (hnl q).comp hψ₂
  obtain ⟨⟨m, τ, hτ, htop', hLτ, hb, hheavy, hlight, γ, Zl, wl, hγ, hlevels, hmatch⟩,
    m', τ', hτ', htop'', hb', hheavy', hlight', γ', Zl', wl', hγ'last, hγ', hlevels', hmatch'⟩ :=
    hch (hψ₁.comp hψ₂) q
  -- The end orbit `y` of the pair of pants, read in the positive end chart.
  obtain ⟨y, hy, hg, hvu, hvp⟩ :=
    exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart he.continuous q hpt
      (hend q)
  -- The limits `v` and `c` are limits of the solutions along the end and at the neck position, so
  -- the inner chain runs from `y` to `y'` and the outer chain starts at `y''`.
  have hcbot := eventually_tendsto_positiveEndChart_add_neck atBot_le_cofinite hlocc
  have hctop := eventually_tendsto_positiveEndChart_add_neck atTop_le_cofinite hlocc
  obtain rfl := hmatch' strictMono_id hctop hy'' ((he.continuous.tendsto _).comp (hcp'' 0))
  exact ⟨Zc, c, hZc, hcardc, hc, hcper, hlocc, hflc, hintc, hEc, y, hy, y', hy', hvu, hvp, hcu',
    hcp',
    ⟨m, τ, hτ, htop', hLτ, hb, hheavy, hlight, γ, Zl, wl, hγ, hlevels,
      hmatch strictMono_id hg hcbot hy hy' ((he.continuous.tendsto _).comp (hvp 0))
        ((he.continuous.tendsto _).comp (hcp' 0))⟩,
    m', τ', hτ', htop'', hb', hheavy', hlight', γ', Zl', wl', hcu'', hcp'', hγ'last, hγ',
    hlevels'⟩

end LongNeck

end TauCeti.SmoothTwoForm.Compatible
