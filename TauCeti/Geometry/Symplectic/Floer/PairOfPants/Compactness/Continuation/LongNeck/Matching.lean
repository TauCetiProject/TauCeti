/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Reading
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Matching the levels along the ends at the long-neck end of the continuation family

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, through
the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their ends: the perturbations
`K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks at the positions `L_q`
from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
At the long-neck end of the family, `Lₖ q → ∞`, Gromov–Floer compactness reads solutions `uₖ` along
the end `q` in its positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`) and finds, at
heights `ρₖ`, the levels of the limit: the limit on the pair of pants, Floer cylinders of the inner
end Hamiltonian `G'_q` between the collar and the neck
(`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_inner`),
the continuation cylinder on the neck, read at the heights `Lₖ q`
(`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_neck`), and
Floer cylinders of the outer end Hamiltonian `H'_q` beyond it
(`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_outer`).
For the limit to be a broken configuration, consecutive levels must meet at orbits. This file
proves these matching conditions, in the namespace `TauCeti.SmoothTwoForm.Compatible`.

* **Two levels between the collar and the neck.** Let the levels `g` and `g'` be read at heights
  `aₖ ≤ bₖ` with `2 ≤ aₖ`, `bₖ ≤ Lₖ q` and `bₖ - aₖ → ∞`, and suppose that no energy is lost
  between them. Then the loops of `g` converge to a loop `x` as `s → ∞` exactly when those of `g'`
  converge to `x` as `s → -∞`
  (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_pantsContinuation_inner`). The heights
  `aₖ = 2` give the limit on the pair of pants, and `bₖ = Lₖ q` the continuation cylinder on the
  neck: so the neck cylinder starts where the last inner level, or the pair of pants, ends.
* **Two levels beyond the neck.** The same holds for heights `aₖ ≤ bₖ` with
  `max 2 (Lₖ q + 1) ≤ aₖ`
  (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_pantsContinuation_outer`), and for the
  continuation cylinder on the neck, read at `Lₖ q`, followed by a level at heights `bₖ` with
  `bₖ - Lₖ q → ∞`
  (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationNeck`): the neck
  cylinder ends where the first outer level starts.
* **The last level ends at the end orbit of the solutions.** If every `uₖ` converges along the end
  to the same orbit `x`, and no energy is lost beyond a level read at heights
  `bₖ ≥ max 2 (Lₖ q + 1)`, then the loops of that level converge to `x` as `s → ∞`
  (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_pantsContinuation`);
  without outer levels, the neck cylinder itself ends at `x`
  (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_continuationNeck`).

Convergence is uniform in `t ∈ [0, 1]` after applying an injective immersion `e : M → F` into a
finite-dimensional normed space, such as a Whitney embedding, and the convergence of the solutions
to the levels is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. Between the collar and the neck
the datum of the family is the pair-of-pants datum of `G` and the structure is `J₁ q (±t)`; beyond
the neck they are the pair-of-pants datum of `H` and `J₂ q (±t)`. There the readings `uₖ ∘ φ'_q`
solve the Floer equation of cylindrical data
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart`), so the
matching conditions for Floer cylinders of
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking` apply to them. On the neck
itself, `Lₖ q ≤ s ≤ Lₖ q + 1`, the datum is the continuation homotopy, which is why a level beyond
the neck is compared with the neck cylinder read one unit further out.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Bundle Complex Filter Function MeasureTheory Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {G H : Puncture → ℝ → M → ℝ} {σ : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M} {e : M → F} {q : Puncture}

/-! ### Floer bands of the ends -/

omit [FiniteDimensional ℝ F] in
/-- The cylindrical data `H'_b(t) dt` and `Jb(±t)` of a band of the end `q`, for a `C³` period-one
Hamiltonian `Hb q` and `C³` period-one structures `Jb t` tamed by `σ`, satisfy the hypotheses of
the matching conditions for Floer cylinders: the end Hamiltonian is `C²` and of period one, the
data read on the cylinder are `C²` in the charts of `M`, the structures are uniformly tame through
`e`, and the one-periodic orbits of the end Hamiltonian are isolated. -/
private theorem bandData (h₀ : σ.Compatible J₀) {Hb : Puncture → ℝ → M → ℝ}
    (hHb : Periodic (Hb q) 1) (hHbs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb q)))
    {Jb : ℝ → SmoothAlmostComplexStructure I M} (hJb : ∀ t, σ.Tames (Jb t))
    (hJbp : Periodic Jb 1)
    (hJbs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jb p.1).toEndomorphism p.2)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry (positiveEndHamiltonian Hb q)) ∧
      Periodic (positiveEndHamiltonian Hb q) 1 ∧
      (∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α
          fun z : ℝ × ℝ ↦ (Jb (q.endSign * z.2)).almostComplexStructureAt)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 2
        (σ.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ positiveEndHamiltonian Hb q z.2)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
        h₀.isNondegenerate.symplecticFormAt x v
          ((Jb (q.endSign * t)).almostComplexStructureAt x v)) ∧
      ∀ x ∈ periodicSolutions
          (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
        ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions
          (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
          x' 0 = y → x' = x := by
  have hω := h₀.isNondegenerate
  have hH' := contMDiff_uncurry_positiveEndHamiltonian hHbs
  obtain ⟨hJt, c, hc, hJc⟩ :=
    hω.contDiffOn_almostComplexInChartAt_and_exists_pos_forall_mul_norm_le q hJb hJbp hJbs he
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hH' (fun α ↦ (hJt α).of_le (by norm_num)) α
  -- Nondegenerate orbits are isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  exact ⟨hH'.of_le (by norm_num), periodic_positiveEndHamiltonian hHb, fun α ↦ (hcyl α).1,
    fun α ↦ (hcyl α).2, ⟨c, hc, hJc⟩, fun x hx ↦
      hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq (hH'.of_le (by norm_num))
        hx (hnd x hx)⟩

omit [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- On a set `B` of heights `s ≥ 2` of the end `q` on which the datum of the continuation family is
the pair-of-pants datum of a period-one `C¹` Hamiltonian `Hb` and the structure is `Jb(±t)`, the
reading `u ∘ φ'_q` of a `C³` solution of the family is `C³` at positive heights, of period one in
`t`, and solves at the heights in `B` the Floer equation of `H'_b(t) dt` and `Jb(±t)`. -/
private theorem bandFloer (h₀ : σ.Compatible J₀)
    {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)}
    {Hb : Puncture → ℝ → M → ℝ} (hHb : Periodic (Hb q) 1)
    (hHbs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb q)))
    {Jb : ℝ → SmoothAlmostComplexStructure I M} {L : Puncture → ℝ} {B : Set ℝ}
    (hB : ∀ s ∈ B, 2 ≤ s)
    (hK : ∀ ζ : ℝ × ℝ, ζ.1 ∈ B → ∀ y,
      pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm (positiveEndChart q ζ)) y =
        pairOfPantsPerturbation Hb (equivRealProdCLM.symm (positiveEndChart q ζ)) y)
    (hJ : ∀ (ζ : ℝ × ℝ) (hζS : positiveEndChart q ζ ∈ thricePuncturedSphereReal), ζ.1 ∈ B →
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
        ⟨equivRealProdCLM.symm (positiveEndChart q ζ), hζS⟩ = Jb (q.endSign * ζ.2))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfl : ∀ z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u ∘ positiveEndChart q) (Ioi 0 ×ˢ univ) ∧
      (∀ s, Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1) ∧
      ∀ z : ℝ × ℝ, z.1 ∈ B →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((Jb (q.endSign * z.2)).almostComplexStructureAt ((u ∘ positiveEndChart q) z))
          (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
            (u ∘ positiveEndChart q) z).toLinearMap := by
  refine ⟨hu.comp (contDiff_positiveEndChart q _).contMDiff.contMDiffOn fun _ hz ↦
      positiveEndChart_mem_thricePuncturedSphereReal hz.1,
    fun s t ↦ by simp only [comp_apply, positiveEndChart_add_one], fun z hz ↦ ?_⟩
  have hS : positiveEndChart q z ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith [hB _ hz])
  -- At `φ'_q(z)` the equation of the family is that of the pair of pants of `Hb`, for the
  -- structure `Jb(±t)`; beyond the height `2` that datum is `Hb q (t) dt`.
  have h := hfl _ hS
  rw [hJ z hS hz, σ.perturbedMFDeriv_congr_perturbation u
    (Ks' := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
    (funext fun y ↦ by simp only [hK z hz y]) (funext fun y ↦ by simp only [hK z hz y])] at h
  exact SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart (T₀ := 2)
    (fun w y hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw y) hHb
    (fun t ↦ (hHbs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero)
    (hB _ hz) ((hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).mdifferentiableAt
      (by norm_num)) h

/-- **Two levels across a band of an end of the continuation family.** The common form of the
matching conditions between the collar and the neck and beyond the neck: on sets `Bₖ` of heights
`s ≥ 2` of the end `q` on which the datum of the family is the pair-of-pants datum of `Hb` and the
structure is `Jb(±t)`, two levels read at heights `aₖ` and `bₖ` with `(aₖ, bₖ) ⊆ Bₖ`,
`bₖ - aₖ → ∞` and no energy lost between them meet: the loops of the lower level converge to `x`
as `s → ∞` exactly when those of the upper level converge to `x` as `s → -∞`. -/
private theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_of_band
    (h₀ : σ.Compatible J₀) {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)} {Hb : Puncture → ℝ → M → ℝ}
    (hHb : Periodic (Hb q) 1) (hHbs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb q)))
    {Jb : ℝ → SmoothAlmostComplexStructure I M} (hJb : ∀ t, σ.Tames (Jb t))
    (hJbp : Periodic Jb 1)
    (hJbs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jb p.1).toEndomorphism p.2)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0))
    {L : ℕ → Puncture → ℝ} {B : ℕ → Set ℝ} (hB : ∀ k, ∀ s ∈ B k, 2 ≤ s)
    (hK : ∀ k (ζ : ℝ × ℝ), ζ.1 ∈ B k → ∀ y,
      pairOfPantsContinuationPerturbation G H (L k)
          (equivRealProdCLM.symm (positiveEndChart q ζ)) y =
        pairOfPantsPerturbation Hb (equivRealProdCLM.symm (positiveEndChart q ζ)) y)
    (hJ : ∀ k (ζ : ℝ × ℝ) (hζS : positiveEndChart q ζ ∈ thricePuncturedSphereReal), ζ.1 ∈ B k →
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
        ⟨equivRealProdCLM.symm (positiveEndChart q ζ), hζS⟩ = Jb (q.endSign * ζ.2))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
              (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {a b : ℕ → ℝ} (hab : ∀ k, Ioo (a k) (b k) ⊆ B k)
    (hba : Tendsto (fun k ↦ b k - a k) atTop atTop)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioo (a k + R) (b k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian Hb q w.2) (u k ∘ positiveEndChart q) z) <
          ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + a k, t)))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + b k, t)))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJt, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    bandData h₀ hHb hHbs hJb hJbp hJbs he he_inj hnd
  have hr (k : ℕ) := bandFloer h₀ hHb (hHbs.of_le (by norm_num)) (hB k) (hK k) (hJ k) (hu k)
    (hfl k)
  -- On the neck `(aₖ, bₖ)` the readings are Floer cylinders of the band data.
  have hu' (k : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k ∘ positiveEndChart q)
      (Ioo (a k) (b k) ×ˢ univ) :=
    (hr k).1.mono (prod_mono (fun s hs ↦ two_pos.trans_le (hB k s (hab k hs))) subset_rfl)
  constructor
  · exact IsNondegenerate.tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop h₀.isNondegenerate
      hH₂ hHper hJt hX he he_inj hde hc hJc hiso
      (J := fun t ↦ (Jb (q.endSign * t)).almostComplexStructureAt)
      (u := fun k ↦ u k ∘ positiveEndChart q) (σ := a) (σ' := b) hu'
      (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z (hab k hz.1)) hba hE hg hg'
  · exact IsNondegenerate.tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop h₀.isNondegenerate
      hH₂ hHper hJt hX he he_inj hde hc hJc hiso
      (J := fun t ↦ (Jb (q.endSign * t)).almostComplexStructureAt)
      (u := fun k ↦ u k ∘ positiveEndChart q) (σ := a) (σ' := b) hu'
      (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z (hab k hz.1)) hba hE hg hg'

/-! ### Between the collar and the neck -/

/-- **Two levels between the collar and the neck of the continuation family meet.** Let `σ` be a
two-form on a closed manifold `M` compatible with a smooth almost complex structure `J₀`, let the
inner and outer end structures `J₁ q t`, `J₂ q t` be tamed by `σ`, and fix an end `q` whose inner
structures `J₁ q t` have period one and are jointly `C³` on `ℝ × M`, with `G_q` of period one and
of class `C³`, such that every one-periodic orbit of the inner end Hamiltonian
`G'_q = positiveEndHamiltonian G q` is nondegenerate. Let `e : M → F` be a `C¹` injective map with
injective differential into a finite-dimensional normed space.

Let `uₖ` be `C³` solutions on `S` of the Floer equation of the continuation family at the neck
positions `Lₖ`, for the structures of the family. Read them along the end `q` at heights `aₖ` and
`bₖ` of its positive end chart `φ'_q`, between the collar and the neck: `2 ≤ aₖ`, `bₖ ≤ Lₖ q`, with
`bₖ - aₖ → ∞`. Suppose that no energy is lost between them: for every `δ > 0` there is `R` such that
the energy of `uₖ ∘ φ'_q` for the datum `G'_q(t) dt` over `(aₖ + R, bₖ - R) × [0, 1]` is eventually
less than `δ`. Let `e(uₖ(φ'_q(s + aₖ, t))) → e(g(s, t))` for all large `s`, and
`e(uₖ(φ'_q(s + bₖ, t))) → e(g'(s, t))` for all `s` close enough to `-∞`, for `t ∈ [0, 1]`. Then
the loops of `g` converge uniformly to `e ∘ x` as `s → ∞` exactly when the loops of `g'` converge
uniformly to `e ∘ x` as `s → -∞`.

With `aₖ = 2` the level `g` is the limit on the pair of pants, read along the end; with
`bₖ = Lₖ q` the level `g'` is the continuation cylinder on the neck. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_pantsContinuation_inner
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (hJ₁p : Periodic (J₁ q) 1)
    (hJ₁s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : Periodic (G q) 1) (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 0 1) (x 0))
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
              (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {a b : ℕ → ℝ} (ha : ∀ k, 2 ≤ a k) (hb : ∀ k, b k ≤ L k q)
    (hba : Tendsto (fun k ↦ b k - a k) atTop atTop)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioo (a k + R) (b k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian G q w.2) (u k ∘ positiveEndChart q) z) <
          ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + a k, t)))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + b k, t)))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) :=
  -- Between the collar and the neck the datum is that of `G` and the structure is `J₁ q (±t)`.
  tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_of_band h₀ hG hGs (hJ₁ q) hJ₁p hJ₁s he
    he_inj hde hnd (B := fun k ↦ Icc 2 (L k q)) (fun _ _ hs ↦ hs.1)
    (fun k ζ hζ y ↦ pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_mem_Icc
      (r := q) (by rw [endSign_mul_re_endCoord_positiveEndChart]; exact hζ) y)
    (fun k ζ hζS hζ ↦ h₀.pairOfPantsContinuationAlmostComplex_positiveEndChart_eq_innerEndStructure
      J₁ J₂ hJ₁ hJ₂ hJ₁p hζ.1 hζ.2 hζS) hu hfl
    (fun k _ hs ↦ ⟨(ha k).trans hs.1.le, hs.2.le.trans (hb k)⟩) hba hE hg hg'

/-! ### Beyond the neck -/

omit [I.Boundaryless] [CompactSpace M] in
/-- Beyond the neck and the collar, at heights `s ≥ max 2 (L_q + 1)` of the end `q`, the datum of
the continuation family is the pair-of-pants datum of `H` and its structure is `J₂ q (±t)`. -/
private theorem outerBand (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ₁ : ∀ q t, σ.Tames (J₁ q t))
    (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (hJ₁p : Periodic (J₁ q) 1) (hJ₂p : Periodic (J₂ q) 1)
    (L : Puncture → ℝ) :
    (∀ ζ : ℝ × ℝ, ζ.1 ∈ Ici (max 2 (L q + 1)) → ∀ y,
      pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm (positiveEndChart q ζ)) y =
        pairOfPantsPerturbation H (equivRealProdCLM.symm (positiveEndChart q ζ)) y) ∧
    ∀ (ζ : ℝ × ℝ) (hζS : positiveEndChart q ζ ∈ thricePuncturedSphereReal),
      ζ.1 ∈ Ici (max 2 (L q + 1)) → h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
        ⟨equivRealProdCLM.symm (positiveEndChart q ζ), hζS⟩ = J₂ q (q.endSign * ζ.2) := by
  refine ⟨fun ζ hζ y ↦ ?_, fun ζ hζS hζ ↦ ?_⟩
  · have h1 := (le_max_left _ _).trans hζ
    have h2 := (le_max_right _ _).trans hζ
    refine pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_le (r := q) ?_ ?_ y <;>
      rw [endSign_mul_re_endCoord_positiveEndChart] <;> linarith
  · have h2 := (le_max_right _ _).trans hζ
    rw [h₀.pairOfPantsContinuationAlmostComplex_positiveEndChart J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p L
      ((le_max_left _ _).trans hζ) hζS,
      continuationAlmostComplex_of_one_le h₀ _ _ _ _ (by dsimp only; linarith)]

/-- **Two levels beyond the neck of the continuation family meet.** Under the hypotheses on the
solutions of `tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_pantsContinuation_inner`, fix
an end `q` whose end structures `J₁ q t`, `J₂ q t` have period one, with `J₂ q t` jointly `C³` on
`ℝ × M` and `H_q` of period one and of class `C³`, such that every one-periodic orbit of the outer
end Hamiltonian `H'_q = positiveEndHamiltonian H q` is nondegenerate. Read the solutions along the
end `q` at heights `aₖ` and `bₖ` beyond the neck and the collar, `max 2 (Lₖ q + 1) ≤ aₖ`, with
`bₖ - aₖ → ∞`, and suppose that no energy is lost between them, for the datum `H'_q(t) dt`. Let
`e(uₖ(φ'_q(s + aₖ, t))) → e(g(s, t))` for all large `s`, and `e(uₖ(φ'_q(s + bₖ, t))) → e(g'(s, t))`
for all `s` close enough to `-∞`, for `t ∈ [0, 1]`. Then the loops of `g` converge uniformly to
`e ∘ x` as `s → ∞` exactly when the loops of `g'` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_pantsContinuation_outer
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (hJ₁p : Periodic (J₁ q) 1)
    (hJ₂p : Periodic (J₂ q) 1)
    (hJ₂s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
              (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {a b : ℕ → ℝ} (ha : ∀ k, max 2 (L k q + 1) ≤ a k)
    (hba : Tendsto (fun k ↦ b k - a k) atTop atTop)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioo (a k + R) (b k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u k ∘ positiveEndChart q) z) <
          ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + a k, t)))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + b k, t)))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) :=
  tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_of_band h₀ hH hHs (hJ₂ q) hJ₂p hJ₂s he
    he_inj hde hnd (B := fun k ↦ Ici (max 2 (L k q + 1))) (fun _ _ hs ↦ (le_max_left _ _).trans hs)
    (fun k ↦ (outerBand h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p (L k)).1)
    (fun k ↦ (outerBand (G := G) (H := H) h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p (L k)).2) hu hfl
    (fun k _ hs ↦ (ha k).trans hs.1.le) hba hE hg hg'

/-- **The last level beyond the neck of the continuation family ends at the end orbit of the
solutions.** Under the hypotheses on the data of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_pantsContinuation_outer`, let `uₖ` be `C³`
solutions on `S` of the continuation family at the neck positions `Lₖ`, whose loops
`t ↦ uₖ(φ'_q(s, t))` along the end `q` all converge uniformly to `e ∘ x` as `s → ∞`. Let the level
`g'` be read at heights `bₖ` with `max 2 (Lₖ q + 1) ≤ bₖ`, and suppose that no energy is lost beyond
them: for every `δ > 0` there is `R` such that the energy of `uₖ ∘ φ'_q` for the datum
`H'_q(t) dt` over `(bₖ + R, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(φ'_q(s + bₖ, t))) → e(g'(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of `g'`
converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_pantsContinuation
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (hJ₁p : Periodic (J₁ q) 1)
    (hJ₂p : Periodic (J₂ q) 1)
    (hJ₂s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
              (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (positiveEndChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {b : ℕ → ℝ} (hb : ∀ k, max 2 (L k q + 1) ≤ b k)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioi (b k + R) ×ˢ Icc 0 1,
      ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u k ∘ positiveEndChart q) z) <
          ENNReal.ofReal δ)
    {g' : ℝ × ℝ → M}
    (hg' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + b k, t)))) atTop (𝓝 (e (g' (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJt, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    bandData h₀ hH hHs (hJ₂ q) hJ₂p hJ₂s he he_inj hnd
  have hB (k : ℕ) : ∀ s ∈ Ici (max 2 (L k q + 1)), 2 ≤ s := fun _ hs ↦ (le_max_left _ _).trans hs
  have hr (k : ℕ) := bandFloer h₀ hH (hHs.of_le (by norm_num)) (hB k)
    (outerBand h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p (L k)).1
    (outerBand (G := G) (H := H) h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p (L k)).2 (hu k) (hfl k)
  -- Beyond the heights `bₖ` the readings are Floer half-cylinders of the outer end data.
  have hsub (k : ℕ) : Ioi (b k) ⊆ Ici (max 2 (L k q + 1)) := fun _ hs ↦ (hb k).trans hs.le
  exact IsNondegenerate.tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop
    h₀.isNondegenerate hH₂ hHper hJt hX he he_inj hde hc hJc hiso
    (J := fun t ↦ (J₂ q (q.endSign * t)).almostComplexStructureAt)
    (u := fun k ↦ u k ∘ positiveEndChart q) (σ' := b)
    (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ two_pos.trans_le (hB k s (hsub k hs)))
      subset_rfl))
    (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z (hsub k hz.1)) hE hux hg'

/-! ### The continuation cylinder on the neck -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- Once the neck positions `Lₖ q` reach `1`, the height `max 2 (Lₖ q + 1)` is `Lₖ q + 1`. -/
private theorem eventually_max_two_add_one_eq {L : ℕ → Puncture → ℝ}
    (hL : Tendsto (fun k ↦ L k q) atTop atTop) :
    ∀ᶠ k in atTop, max 2 (L k q + 1) = L k q + 1 :=
  (hL.eventually_ge_atTop 1).mono fun _ hk ↦ max_eq_right (by linarith)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] [IsManifold I ⊤ M]
  [CompactSpace M] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- If the readings at the neck positions `Lₖ q → ∞` converge to `w` at all large heights, then the
readings at the heights `max 2 (Lₖ q + 1)` converge to `w` shifted by one. -/
private theorem eventually_tendsto_max_two_add_one {L : ℕ → Puncture → ℝ}
    (hL : Tendsto (fun k ↦ L k q) atTop atTop) {u : ℕ → ℝ × ℝ → M} {w : ℝ × ℝ → M}
    (hw : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + L k q, t)))) atTop (𝓝 (e (w (s, t))))) :
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + max 2 (L k q + 1), t)))) atTop
        (𝓝 (e (w (s + 1, t)))) := by
  filter_upwards [(tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually hw] with s hs t ht
  simp only [id_eq] at hs
  refine (hs t ht).congr' ((eventually_max_two_add_one_eq hL).mono fun k hk ↦ ?_)
  simp only [hk, add_assoc, add_comm 1 (L k q)]

/-- **The continuation cylinder on the neck ends where the first level beyond it starts.** Under
the hypotheses of `tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_pantsContinuation_outer`,
let the neck positions satisfy `Lₖ q → ∞`, let the level `w` be read at the neck positions,
`e(uₖ(φ'_q(s + Lₖ q, t))) → e(w(s, t))` for all large `s`, and the level `g'` at heights `bₖ` with
`bₖ - Lₖ q → ∞`, `e(uₖ(φ'_q(s + bₖ, t))) → e(g'(s, t))` for all `s` close enough to `-∞`, for
`t ∈ [0, 1]`. Suppose that no energy is lost between them: for every `δ > 0` there is `R` such that
the energy of `uₖ ∘ φ'_q` for the datum `H'_q(t) dt` over `(Lₖ q + R, bₖ - R) × [0, 1]` is
eventually less than `δ`. Then the loops of `w` converge uniformly to `e ∘ x` as `s → ∞` exactly
when the loops of `g'` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationNeck
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (hJ₁p : Periodic (J₁ q) 1)
    (hJ₂p : Periodic (J₂ q) 1)
    (hJ₂s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {L : ℕ → Puncture → ℝ} (hL : Tendsto (fun k ↦ L k q) atTop atTop) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
              (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {b : ℕ → ℝ} (hbL : Tendsto (fun k ↦ b k - L k q) atTop atTop)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioo (L k q + R) (b k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u k ∘ positiveEndChart q) z) <
          ENNReal.ofReal δ)
    {w g' : ℝ × ℝ → M}
    (hw : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + L k q, t)))) atTop (𝓝 (e (w (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + b k, t)))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (w (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- Past the continuation homotopy, compare the level `w` shifted by one with `g'`.
  have hba : Tendsto (fun k ↦ b k - max 2 (L k q + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1) hbL).congr'
      ((eventually_max_two_add_one_eq hL).mono fun k hk ↦ by simp only [hk]; ring)
  have hE' (δ : ℝ) (hδ : 0 < δ) : ∃ R, ∀ᶠ k in atTop,
      ∫⁻ z in Ioo (max 2 (L k q + 1) + R) (b k - R) ×ˢ Icc 0 1,
        ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (u k ∘ positiveEndChart q) z) <
            ENNReal.ofReal δ := by
    obtain ⟨R, hR⟩ := hE δ hδ
    exact ⟨R, hR.mono fun k hk ↦ (lintegral_mono_set (prod_mono (Ioo_subset_Ioo
      (by linarith [le_max_right 2 (L k q + 1)]) le_rfl) subset_rfl)).trans_lt hk⟩
  rw [← tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_pantsContinuation_outer h₀ J₁ J₂ hJ₁
    hJ₂ hJ₁p hJ₂p hJ₂s hH hHs he he_inj hde hnd hu hfl (a := fun k ↦ max 2 (L k q + 1))
    (fun _ ↦ le_rfl) hba hE' (g := fun z ↦ w (z.1 + 1, z.2))
    (eventually_tendsto_max_two_add_one hL hw) hg']
  refine ⟨fun h ↦ h.comp_tendsto (tendsto_atTop_add_const_right atTop 1 tendsto_id), fun h ↦ ?_⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    h.comp_tendsto (tendsto_atTop_add_const_right atTop (-1) tendsto_id)

/-- **Without levels beyond it, the continuation cylinder on the neck ends at the end orbit of the
solutions.** Under the hypotheses of
`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_pantsContinuation`, let the
neck positions satisfy `Lₖ q → ∞` and let the level `w` be read at the neck positions,
`e(uₖ(φ'_q(s + Lₖ q, t))) → e(w(s, t))` for all large `s` and `t ∈ [0, 1]`. Suppose that no energy
is lost beyond the necks: for every `δ > 0` there is `R` such that the energy of `uₖ ∘ φ'_q` for
the datum `H'_q(t) dt` over `(Lₖ q + R, ∞) × [0, 1]` is eventually less than `δ`. Then the loops of
`w` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_continuationNeck
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (hJ₁p : Periodic (J₁ q) 1)
    (hJ₂p : Periodic (J₂ q) 1)
    (hJ₂s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {L : ℕ → Puncture → ℝ} (hL : Tendsto (fun k ↦ L k q) atTop atTop) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
              (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (positiveEndChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioi (L k q + R) ×ˢ Icc 0 1,
      ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u k ∘ positiveEndChart q) z) <
          ENNReal.ofReal δ)
    {w : ℝ × ℝ → M}
    (hw : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + L k q, t)))) atTop (𝓝 (e (w (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (w (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- The level `w` shifted by one is a level beyond the continuation homotopy.
  have hE' (δ : ℝ) (hδ : 0 < δ) : ∃ R, ∀ᶠ k in atTop,
      ∫⁻ z in Ioi (max 2 (L k q + 1) + R) ×ˢ Icc 0 1,
        ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (u k ∘ positiveEndChart q) z) <
            ENNReal.ofReal δ := by
    obtain ⟨R, hR⟩ := hE δ hδ
    exact ⟨R, hR.mono fun k hk ↦ (lintegral_mono_set (prod_mono (Ioi_subset_Ioi
      (by linarith [le_max_right 2 (L k q + 1)])) subset_rfl)).trans_lt hk⟩
  have h := tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_pantsContinuation
    h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₂s hH hHs he he_inj hde hnd hu hfl hux
    (b := fun k ↦ max 2 (L k q + 1)) (fun _ ↦ le_rfl) hE'
    (g' := fun z ↦ w (z.1 + 1, z.2)) (eventually_tendsto_max_two_add_one hL hw)
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    h.comp_tendsto (tendsto_atTop_add_const_right atTop (-1) tendsto_id)

end TauCeti.SmoothTwoForm.Compatible
