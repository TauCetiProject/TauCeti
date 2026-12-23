/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Neck
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Bubble.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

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

This file assembles that broken configuration in a closed manifold `M` with a smooth atlas. The
main result is
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_longNeck`, in the
namespace `TauCeti.SmoothTwoForm.Compatible`. Let `uₖ` be smooth solutions of the family for
neck positions `Lₖ q → ∞` on every end, of topological energy at most `A`, asymptotic along each
end `q` to an orbit `x₁ q` of the outer end Hamiltonian `H'_q`, where `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`. Along one subsequence, with the energy bound `E₀ = A + ∑ q, (B_q + Δ_q)`:

* **The pair of pants.** The solutions converge on `S`, off a finite set `Z` of bubbling points, to
  a `C¹` solution `v` of the Floer equation of the pair-of-pants data of `G` and `J₁`
  (`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_pantsContinuation_pairOfPants`).
* **Masses and bubble trees on the pair of pants.** Every `z ∈ Z` carries a mass `m z ≥ δ`: for
  small `ε > 0` the energies of the family over `B_ε(z)` converge to `m z` plus the energy of `v`
  over the punctured disc. The energy of `v` and all the masses together are at most `E₀`, and
  every `z ∈ Z` carries a bubble tree of mass `m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`) for the
  pair-of-pants structure of `J₁` frozen at `z`.
* **The continuation cylinders.** At each end `q`, the solutions read at the neck position,
  `z ↦ uₖ(φ'_q(z + (Lₖ q, 0)))`, converge off the translates of a finite set `Z_q` of the strip to
  a `C¹` continuation cylinder `c_q` from the end data `G'_q` of `G` to the end data `H'_q` of `H`
  (`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_neck`).
* **The chains.** Between the pair of pants and each neck, the readings `uₖ ∘ φ'_q` converge to a
  chain of Floer cylinders of the inner data `G'_q`, `J₁ q (±t)`; beyond each neck, the readings at
  the neck position converge to a chain of Floer cylinders of the outer data `H'_q`, `J₂ q (±t)`,
  sphere bubbles being allowed at their bubbling points, with no energy concentrating elsewhere.
  Every bubbling point `(s, t)` of every level carries a mass and a bubble tree of that mass for
  the end structure `J₁ q (±t)` or `J₂ q (±t)` frozen there
  (`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_pantsContinuation_neck`).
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

The masses are those of the energy densities of the family on all of `S`
(`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration`):
these densities converge locally uniformly on `S \ Z` to the density of `v`, since on every
truncation `S_T` they are eventually those of the pair-of-pants data, once every neck has passed
`T`. Near the points of `Z` the masses are therefore masses of the pair-of-pants data, which gives
the bubble trees on a truncation containing `Z`
(`exists_strictMono_forall_isBubbleTree_pantsContinuation_pants`).

Nondegeneracy enters in two forms: the orbits of `G_q` for the end orbits of the limit on the pair
of pants, and the orbits of `G'_q` and `H'_q` for the continuation cylinders and the levels. They
differ only on the output end, where the orbits of `G'_∞` are those of `G_∞` run backwards. The
bubble trees at the bubbling points of the continuation cylinders, and the energy carried by the
necks, are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps and
  the compactness of its moduli spaces.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on continuation cylinders and compactness up to
  breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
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

/-- The pieces of the long-neck limit of the continuation family along its three ends, for the
solutions `u` at the neck positions `L` along the extraction `φ`, the limit `v` on the pair of pants
and the end orbits `x₁`: at every end `q`, the continuation cylinder at the neck, the chains of
levels with their masses and bubble trees on both sides of it, and the matching of their end orbits
with those of `v` and of the cylinder and with `x₁ q`, with the constants of the necks and chains
and the energy bound `E₀`. Its body is the part about the ends of the conclusion of
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_longNeck`. -/
private def IsEndsLimit (σ : SmoothTwoForm I M) (G H : Puncture → ℝ → M → ℝ)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M) (h₀ : σ.Compatible J₀)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (e : M → F)
    (δc δ' ℓ κ δ'' ℓ' κ' : Puncture → ℝ) (E₀ : ℝ) (L : ℕ → Puncture → ℝ) (u : ℕ → ℝ × ℝ → M)
    (x₁ : Puncture → ℝ → M) (φ : ℕ → ℕ) (v : ℝ × ℝ → M) : Prop :=
  ∀ q, ∃ (Zc : Finset (ℝ × ℝ)) (c : ℝ × ℝ → M),
    (Zc : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Zc.card * δc q ≤ E₀ ∧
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
        y) + Zc.card * δc q ≤ E₀ ∧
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
        (wl : Fin m → ℝ × ℝ → M) (μl : Fin m → ℝ × ℝ → ℝ),
        (0 < m → ∀ j, γ j ∈ periodicSolutions
          (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1) ∧
        (∀ i, (Zl i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
          (Zl i).card * κ q ≤ E₀ ∧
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
          (∀ z ∈ Zl i, κ q ≤ μl i z) ∧
          (∀ z ∈ Zl i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
              σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
                (fun w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0)))) y) atTop
            (𝓝 (μl i z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian G q w.2) (wl i) y))) ∧
          (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian G q w.2) (wl i) y) + ∑ z ∈ Zl i, μl i z ≤
              E₀ ∧
          (∀ z ∈ Zl i, ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0)
            (fun _ w ↦ positiveEndHamiltonian G q w.2) (J₁ q (q.endSign * z.2)) e η
            (fun n w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0)))) (fun _ ↦ 0)
            (fun _ ↦ 1) z (μl i z)) ∧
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
        (wl : Fin m → ℝ × ℝ → M) (μl : Fin m → ℝ × ℝ → ℝ),
        TendstoUniformly (fun s t ↦ e (c (s, t))) (e ∘ γ 0) atTop ∧
        (∀ t, Tendsto (fun s ↦ c (s, t)) atTop (𝓝 (γ 0 t))) ∧ γ (Fin.last m) = x₁ q ∧
        (∀ j, γ j ∈ periodicSolutions
          (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
        ∀ i, (Zl i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
          (Zl i).card * κ' q ≤ E₀ ∧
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
          (∀ z ∈ Zl i, κ' q ≤ μl i z) ∧
          (∀ z ∈ Zl i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
              σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                (fun w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0) + (L (φ n) q, 0))))
                y) atTop
            (𝓝 (μl i z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (wl i) y))) ∧
          (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2) (wl i) y) + ∑ z ∈ Zl i, μl i z ≤
              E₀ ∧
          (∀ z ∈ Zl i, ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0)
            (fun _ w ↦ positiveEndHamiltonian H q w.2) (J₂ q (q.endSign * z.2)) e η
            (fun n w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0) + (L (φ n) q, 0))))
            (fun _ ↦ 0) (fun _ ↦ 1) z (μl i z)) ∧
          TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.castSucc) atBot ∧
          (∀ t, Tendsto (fun s ↦ wl i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
          TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.succ) atTop ∧
          ∀ t, Tendsto (fun s ↦ wl i (s, t)) atTop (𝓝 (γ i.succ t))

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

omit [NormedSpace ℝ F] in
/-- **The energy densities of the family converge at the long-neck end.** Let `uₖ` be maps on `S`,
differentiable on `S`, for neck positions `Lₖ q → ∞`, converging in `C¹` off a finite set `Z` to a
`C¹` map `v`. Then their energy densities for the continuation family converge locally uniformly
on `S \ Z` to the energy density of `v` for the pair-of-pants perturbation of `G`: on every
truncation `S_T` the two data agree once every neck has passed `T`. -/
private theorem tendstoLocallyUniformlyOn_floerEnergyDensity_pantsContinuation_longNeck
    (hω : σ.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q))) (he : Continuous e)
    (he_inj : Injective e) {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M}
    (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop)
    (hu : ∀ k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) thricePuncturedSphereReal)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hloc : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      (thricePuncturedSphereReal \ ↑Z))
    (hdconv : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop
      ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) :
    TendstoLocallyUniformlyOn (fun n ↦ σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L n)
        (equivRealProdCLM.symm z) x Complex.I) (u n))
      (σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v)
      atTop (thricePuncturedSphereReal \ ↑Z) := by
  -- The densities of the pair-of-pants datum converge, by the `C¹` convergence.
  refine (hω.tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt
    (fun z hz x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hG hGs hz x 1)
    (fun z hz x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hG hGs hz x Complex.I) he he_inj
    (isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed) sdiff_subset
    (fun n ↦ (hu n).mono sdiff_subset) hv hloc hdconv).congr_eventually_eqOn fun y hy ↦ ?_
  -- Near `y` they are eventually the densities of the family.
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation (isCompact_singleton (x :=
    equivRealProdCLM.symm y)) (singleton_subset_iff.2 hy.1)
  refine ⟨equivRealProdCLM.symm ⁻¹' interior (truncation T), mem_nhdsWithin_of_mem_nhds
    ((isOpen_interior.preimage equivRealProdCLM.symm.continuous).mem_nhds
      (hT (mem_singleton _))), ?_⟩
  filter_upwards [eventually_all.2 fun q ↦ (hL q).eventually_ge_atTop T] with n hn w hw
  exact (σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation hn (u n)
    (interior_subset hw)).symm

/-- **Bubble trees at masses of the family on the pair of pants.** Let `uₖ` be smooth solutions of
the continuation family at neck positions `Lₖ q → ∞`, with converging end loops and integrable
symplectic area densities, and let the points of a finite set `Z ⊆ S` carry masses `m z > 0` for
the energy densities of the family, relative to a map `v` whose pair-of-pants energy density is
integrable on `S \ Z`. Then a subsequence carries at every `z ∈ Z` a bubble tree of mass `m z` for
the pair-of-pants structure of `J₁` frozen at `z`. -/
private theorem exists_strictMono_forall_isBubbleTree_pants_of_tendsto_setIntegral_ball
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hHB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hK : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B', ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ B' ∧
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B')
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M}
    (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
              (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hx : ∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ} (hZ : ↑Z ⊆ thricePuncturedSphereReal)
    (hvint : IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z))
    (hmass : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L n) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L n)
          (equivRealProdCLM.symm z) x Complex.I) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z (hz : z ∈ thricePuncturedSphereReal), z ∈ Z → ∃ η > 0,
      IsBubbleTree σ (fun _ z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun _ z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
        (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩) e η (u ∘ χ)
        (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  -- A truncation `S_T` whose interior contains `Z`, and an index from which every neck is beyond
  -- `T`.
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation (Z.finite_toSet.image _).isCompact
    (image_subset_iff.2 hZ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun q ↦ (hL q).eventually_ge_atTop T)
  -- The window `Ω` of the trees, open in the compact preimage `D₀` of `S_T`.
  have hD₀ : IsCompact (equivRealProdCLM.symm ⁻¹' truncation T) :=
    equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_truncation T)
  have hΩ : IsOpen (equivRealProdCLM.symm ⁻¹' interior (truncation T)) :=
    isOpen_interior.preimage equivRealProdCLM.symm.continuous
  have hΩD : equivRealProdCLM.symm ⁻¹' interior (truncation T) ⊆
      equivRealProdCLM.symm ⁻¹' truncation T :=
    preimage_mono interior_subset
  have hZΩ : ↑Z ⊆ equivRealProdCLM.symm ⁻¹' interior (truncation T) := fun z hz ↦
    hT (mem_image_of_mem _ hz)
  obtain ⟨κ, hκ, hJcT⟩ := hJc _ hD₀ (preimage_truncation_subset_thricePuncturedSphereReal T)
  obtain ⟨L', hL'⟩ := hK _ hD₀ (preimage_truncation_subset_thricePuncturedSphereReal T)
  -- Near the points of `Z` the masses of the family are masses of the pair-of-pants datum, for
  -- the solutions from the index `N` on.
  have hmP (z : ℝ × ℝ) (hz : z ∈ Z) : ∀ᶠ ε in 𝓝[>] 0, Tendsto
      (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u (n + N)) y)
      atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y)) := by
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ z (hZΩ hz)
    filter_upwards [hmass z hz, Ioo_mem_nhdsGT hr] with ε hε hεr
    refine (hε.comp (tendsto_add_atTop_nat N)).congr fun n ↦
      setIntegral_congr_fun measurableSet_ball fun y hy ↦
        σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation
          (hN _ (Nat.le_add_left N n)) _ (hΩD (hrΩ (ball_subset_ball hεr.2.le hy)))
  obtain ⟨χ, hχ, htree⟩ :=
    exists_strictMono_forall_isBubbleTree_pantsContinuation_pants h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p
      hJ₁s hJ₂s hG hGs T subset_rfl (fun x ↦ (he x).mdifferentiableAt one_ne_zero) he_inj hκ
      (fun z hz x v ↦ by
        simpa only [IsNondegenerate.symplecticFormAt_apply,
          SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hJcT z hz x v)
      (fun z hz x ↦ (hL' z hz x).1) (fun z hz x ↦ (hL' z hz x).2)
      hΩ hΩD (L := fun n ↦ L (n + N)) (fun k ↦ hN _ (Nat.le_add_left N k)) (fun k ↦ hu _)
      (fun k ↦ hfl _)
      (fun k ↦ h₀.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation J₁ J₂ hJ₁
        hJ₂ hG hH (fun r ↦ (hGs r).of_le (by norm_num)) hHs hHB ((hu _).of_le (by norm_cast))
        (hx _) (harea _) (hfl _))
      hZΩ (hvint.mono_set (sdiff_subset_sdiff_left
        (hΩD.trans (preimage_truncation_subset_thricePuncturedSphereReal T))))
      hmP hm₀
  exact ⟨fun n ↦ χ n + N, fun a b hab ↦ Nat.add_lt_add_right (hχ hab) N, htree⟩

/-- **Masses and bubble trees on the pair of pants at the long-neck end.** Let `uₖ` be smooth
solutions of the continuation family at neck positions `Lₖ q → ∞`, of topological energy at most
`A`, and let them converge in `C¹` off a finite set `Z ⊆ S`, at whose points energy at least
`δ > 0` of the family concentrates, to a map `v` with integrable pair-of-pants energy density on
`S \ Z`. Then along a subsequence `ρ` every `z ∈ Z` carries a mass `m z ≥ δ`, the energy of the
family lost there, these masses and the energy of `v` are together at most
`A + ∑ q, (B_q + Δ_q)`, and every `z ∈ Z` carries a bubble tree of mass `m z` for the
pair-of-pants structure of `J₁` frozen at `z`. -/
private theorem exists_strictMono_mass_and_isBubbleTree_pants
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hK : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B', ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ B' ∧
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B')
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {A : ℝ}
    (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
              (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hx : ∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A)
    {δ : ℝ} (hδ : 0 < δ) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hZ : ↑Z ⊆ thricePuncturedSphereReal)
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
      σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L n) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L n)
          (equivRealProdCLM.symm z) x Complex.I) (u n) y)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hloc : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      (thricePuncturedSphereReal \ ↑Z))
    (hdconv : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop
      ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) :
    ∃ (ρ : ℕ → ℕ) (m : ℝ × ℝ → ℝ), StrictMono ρ ∧ (∀ z ∈ Z, δ ≤ m z) ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (ρ n))
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (ρ n))
            (equivRealProdCLM.symm z) x Complex.I) (u (ρ n)) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
      (∫ y in thricePuncturedSphereReal \ ↑Z, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y) +
        ∑ z ∈ Z, m z ≤ A + ∑ q, (B q + Δ q) ∧
      ∀ z (hz : z ∈ thricePuncturedSphereReal), z ∈ Z → ∃ η > 0,
        IsBubbleTree σ (fun _ z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun _ z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
          (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩) e η (u ∘ ρ)
          (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  have hω := h₀.isNondegenerate
  have hGs1 (r : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G r)) :=
    (hGs r).of_le (by norm_num)
  -- The masses of the family at the points of `Z`, along a subsequence `ψ`.
  obtain ⟨ψ, m, hψ, hvint, -, hδm, hmass, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration
      (μ := volume) (E := A + ∑ q, (B q + Δ q)) isOpen_thricePuncturedSphereReal hZ
      (fun n y hy ↦ floerEnergyDensity_nonneg hω
        (hω.tames_iff.1 (h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _) _)
        (hfl n y hy))
      (fun n ↦ h₀.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation J₁ J₂ hJ₁
        hJ₂ hG hH hGs1 hHs hHB ((hu n).of_le (by norm_cast)) (hx n) (harea n) (hfl n))
      (fun n ↦ h₀.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le J₁ J₂ hJ₁
        hJ₂ hG hH hGs1 hHs hGB hHB hΔ ((hu n).of_le (by norm_cast)) (hx n) (harea n) (hfl n)
        (htop n) subset_rfl)
      (tendstoLocallyUniformlyOn_floerEnergyDensity_pantsContinuation_longNeck hω hG hGs1
        he.continuous he_inj hL (fun n ↦ (hu n).mdifferentiableOn (by simp)) hv hloc hdconv)
      hconc
  -- The bubble trees at those masses, along a further subsequence `χ`.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_isBubbleTree_pants_of_tendsto_setIntegral_ball
    h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hHB he he_inj hJc hK
    (L := fun n ↦ L (ψ n)) (u := fun n ↦ u (ψ n)) (x := fun n ↦ x (ψ n))
    (fun q ↦ (hL q).comp hψ.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hx _)
    (fun _ ↦ harea _) hZ hvint hmass fun z hz ↦ hδ.trans_le (hδm z hz)
  exact ⟨ψ ∘ χ, m, hψ.comp hχ, hδm,
    fun z hz ↦ (hmass z hz).mono fun ε hε ↦ hε.comp hχ.tendsto_atTop, hmE, htree⟩

/-- **The pair of pants at the long-neck end, with masses and bubble trees.** Under the hypotheses
of `exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_pantsContinuation_pairOfPants`
there is a threshold `δ > 0` such that every sequence of solutions as there has a subsequence
along which the solutions converge to a limit `v` on the pair of pants, with all the conclusions of
that theorem, and the conclusions of `exists_strictMono_mass_and_isBubbleTree_pants` hold at the
bubbling points of `v`. -/
private theorem exists_pos_forall_exists_strictMono_pairOfPants_and_isBubbleTree
    [FiniteDimensional ℝ F]
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (G q t)) 0 1) (y 0))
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
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B') :
    ∃ δ > 0,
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
        ∃ m : ℝ × ℝ → ℝ, (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z (hz : z ∈ thricePuncturedSphereReal), z ∈ Z → ∃ η > 0,
          IsBubbleTree σ (fun _ z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩) e η (u ∘ φ)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        ∀ q, ∃ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, hS⟩ :=
    exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_pantsContinuation_pairOfPants
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₁s hG hH hGs hHs hnd hGB hHB hΔ he he_inj hde hJc hK
  refine ⟨δ, hδ, fun L u x A hL hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨ψ, Z, v, hψ, hZ, hcard, hconc, -, hv, hloc, hpt, hdconv, hvfl, hvint, -, hend⟩ :=
    hS hL hu hfl hx harea htop
  obtain ⟨ρ, m, hρ, hδm, hmass, hmE, htree⟩ := exists_strictMono_mass_and_isBubbleTree_pants h₀ J₁
    J₂ hJ₁ hJ₂ hJ₁p hJ₂p (fun q ↦ (hJ₁s q).of_le (by norm_num)) hJ₂s hG hH
    (fun q ↦ (hGs q).of_le (by norm_num)) hHs hGB hHB hΔ he he_inj hJc hK
    (L := fun n ↦ L (ψ n)) (u := fun n ↦ u (ψ n)) (x := fun n ↦ x (ψ n))
    (fun q ↦ (hL q).comp hψ.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hx _)
    (fun _ ↦ harea _) (fun _ ↦ htop _) hδ hZ hconc hv hloc hdconv
  have hρt := hρ.tendsto_atTop
  exact ⟨ψ ∘ ρ, hψ.comp hρ, Z, v, hZ, hcard, fun z hz ε hε ↦ hρt.eventually (hconc z hz ε hε), hv,
    (hloc.comp_tendsto hρt :), fun y hy ↦ (hpt y hy).comp hρt, hvfl, hvint, m, hδm, hmass, hmE,
    htree, hend⟩

/-- **The continuation cylinders and the chains along the ends, matched to the pair of pants.**
Under the hypotheses of
`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_pantsContinuation_neck` and of
`exists_pos_forall_exists_strictMono_forall_isNeckLimit`, there are constants with the following
property. Every sequence of solutions as there has a subsequence `φ₀` such that along
every further subsequence `φ`, for every map `v` to which the solutions along `φ` converge
pointwise on `S` off a finite set and whose loops converge to an orbit of `G_q` along every end
`q`, the readings at the necks converge to continuation cylinders and the readings along the ends
to chains of levels, matched to `v` and to the orbits `x₁ q`, as in the conclusion of
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_longNeck`. -/
private theorem exists_pos_forall_exists_strictMono_forall_pantsContinuation_ends
    [FiniteDimensional ℝ F]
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
    (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ δc δ' ℓ κ δ'' ℓ' κ' : Puncture → ℝ,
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
      ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ ⦃φ : ℕ → ℕ⦄, (∃ ψ, StrictMono ψ ∧ φ = φ₀ ∘ ψ) →
      ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄,
      (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) →
      (∀ q, ∃ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
        TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t))) →
        IsEndsLimit σ G H J₁ J₂ h₀ hJ₁ hJ₂ e δc δ' ℓ κ δ'' ℓ' κ' (A + ∑ q, (B q + Δ q)) L u x₁ φ
          v := by
  obtain ⟨δ', ℓ, κ, δ'', ℓ', κ', hpos, hlev⟩ :=
    exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_pantsContinuation_neck h₀ J₁
      J₂ hJ₁ hJ₂
      hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ he he_inj hde hndG hndH
  obtain ⟨δc, hδc, hN⟩ := exists_pos_forall_exists_strictMono_forall_isNeckLimit h₀ J₁ J₂ hJ₁ hJ₂
    hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ he he_inj hde hndG hndH
  refine ⟨δc, δ', ℓ, κ, δ'', ℓ', κ', fun q ↦ ⟨hδc q, hpos q⟩,
    fun L u x A hL hu hfl hx harea htop x₁ hx₁ hux₁ ↦ ?_⟩
  -- First the chains on both sides of the necks, which survive every further subsequence.
  obtain ⟨φ₀, hφ₀, hch⟩ := hlev hL hu hfl hx harea htop hx₁ hux₁
  -- Then the continuation cylinders at the three necks, along one further subsequence `ψ₁`.
  obtain ⟨ψ₁, hψ₁, hnl⟩ := hN (L := L ∘ φ₀) (u := u ∘ φ₀) (x := x ∘ φ₀)
    (fun q ↦ (hL q).comp hφ₀.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hx _)
    (fun _ ↦ harea _) (fun _ ↦ htop _)
  refine ⟨φ₀ ∘ ψ₁, hφ₀.comp hψ₁, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩ Z v hpt hend q
  obtain ⟨Zc, c, hZc, hcardc, hc, hcper, hlocc, hflc, hintc, hEc, ⟨y', hy', hcu', hcp'⟩, y'', hy'',
    hcu'', hcp''⟩ := (hnl q).comp hψ
  obtain ⟨⟨m, τ, hτ, htop', hLτ, hb, hheavy, hlight, γ, Zl, wl, μl, hγ, hlevels, hmatch⟩,
    m', τ', hτ', htop'', hb', hheavy', hlight', γ', Zl', wl', μl', hγ'last, hγ', hlevels',
    hmatch'⟩ :=
    hch (hψ₁.comp hψ) q
  -- The end orbit `y` of `v`, read in the positive end chart.
  obtain ⟨y₀, hy₀, hyu₀, hyp₀⟩ := hend q
  obtain ⟨y, hy, hg, hvu, hvp⟩ :=
    IsNondegenerate.exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart
      he.continuous q hpt hy₀ hyu₀ hyp₀
  -- The limits `v` and `c` are limits of the solutions along the end and at the neck position, so
  -- the inner chain runs from `y` to `y'` and the outer chain starts at `y''`.
  have hcs (l : Filter ℝ) (hl : ∀ a, ∀ᶠ s in l, s ≠ a) :=
    eventually_tendsto_of_forall_fract_snd_notMem (fun _ hz ↦ hlocc.tendsto_at hz) hl
  obtain rfl := hmatch' strictMono_id (hcs atTop fun _ ↦ eventually_ne_atTop _) hy''
    ((he.continuous.tendsto _).comp (hcp'' 0))
  exact ⟨Zc, c, hZc, hcardc, hc, hcper, hlocc, hflc, hintc, hEc, y, hy, y', hy', hvu, hvp, hcu',
    hcp', ⟨m, τ, hτ, htop', hLτ, hb, hheavy, hlight, γ, Zl, wl, μl, hγ, hlevels,
      hmatch strictMono_id hg (hcs atBot fun _ ↦ eventually_ne_atBot _) hy hy'
        ((he.continuous.tendsto _).comp (hvp 0)) ((he.continuous.tendsto _).comp (hcp' 0))⟩,
    m', τ', hτ', htop'', hb', hheavy', hlight', γ', Zl', wl', μl', hcu'', hcp'', hγ'last, hγ',
    hlevels'⟩

end Helpers

section LongNeck

variable [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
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

/-- The conclusion of
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_longNeck`, with its
part about the ends folded into `IsEndsLimit`; that theorem is this one with `IsEndsLimit`
unfolded. -/
private theorem exists_pos_forall_exists_strictMono_pairOfPants_and_isEndsLimit :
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
        ∃ m : ℝ × ℝ → ℝ, (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z (hz : z ∈ thricePuncturedSphereReal), z ∈ Z → ∃ η > 0,
          IsBubbleTree σ (fun _ z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩) e η (u ∘ φ)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        IsEndsLimit σ G H J₁ J₂ h₀ hJ₁ hJ₂ e δc δ' ℓ κ δ'' ℓ' κ' (A + ∑ q, (B q + Δ q)) L u x₁ φ
          v := by
  obtain ⟨δ, hδ, hP⟩ := exists_pos_forall_exists_strictMono_pairOfPants_and_isBubbleTree h₀ J₁ J₂
    hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s (fun q ↦ (hJ₂s q).of_le (by norm_num)) hG hH hGs
    (fun q ↦ (hHs q).of_le (by norm_num)) hnd hGB hHB hΔ he he_inj hde hJc hK
  obtain ⟨δc, δ', ℓ, κ, δ'', ℓ', κ', hpos, hNC⟩ :=
    exists_pos_forall_exists_strictMono_forall_pantsContinuation_ends h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p
      hJ₁s hJ₂s hG hH hGs hHs hndG hndH hGB hHB hΔ he he_inj hde
  refine ⟨δ, hδ, δc, δ', ℓ, κ, δ'', ℓ', κ', hpos,
    fun L u x A hL hu hfl hx harea htop x₁ hx₁ hux₁ ↦ ?_⟩
  -- First the pieces along the ends, which survive every further subsequence, then the pair of
  -- pants with its masses and bubble trees, along a further subsequence `ψ`.
  obtain ⟨φ₀, hφ₀, hends⟩ := hNC hL hu hfl hx harea htop hx₁ hux₁
  obtain ⟨ψ, hψ, Z, v, hZ, hcard, hconc, hv, hloc, hpt, hvfl, hvint, m, hδm, hmass, hmE, htree,
    hend⟩ := hP (L := fun n ↦ L (φ₀ n)) (u := fun n ↦ u (φ₀ n)) (x := fun n ↦ x (φ₀ n))
      (fun q ↦ (hL q).comp hφ₀.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hx _)
      (fun _ ↦ harea _) (fun _ ↦ htop _)
  exact ⟨φ₀ ∘ ψ, hφ₀.comp hψ, Z, v, hZ, hcard, hconc, hv, hloc, hpt, hvfl, hvint, m, hδm, hmass,
    hmE, htree, hends ⟨ψ, hψ, rfl⟩ hpt hend⟩

/-- **The continuation family converges to a broken configuration with bubble trees at its long-neck
end.** Let `σ`
be a two-form on a closed manifold `M` compatible with a smooth almost complex structure `J₀`, let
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
  at least `δ` concentrates, to a `C¹` solution `v` of the pair-of-pants data of `G` and `J₁`,
  locally uniformly after applying `e` and pointwise in `M`;
* every `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_(φ n)` for the
  family over `B_ε(z)` converge to `m z` plus the energy of `v` over `B_ε(z) \ {z}`; the energy of
  `v` on `S \ Z` plus all the masses is at most `E₀`; and every `z ∈ Z` carries a bubble tree of
  mass `m z` along `u ∘ φ`, for the pair-of-pants structure of `J₁` frozen at `z`;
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
  `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_inner`, which runs
  from `y_q` to `y'_q`: its orbits `γ 0, …, γ m` satisfy `γ 0 = y_q` and `γ m = y'_q` when `m > 0`,
  and `y_q = y'_q` when there is no level;
* beyond the neck of each end `q`, the readings at the neck position converge to a chain of levels
  with the properties of
  `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_outer`, whose
  orbits `γ 0, …, γ m` are orbits of `H'_q` with `γ m = x₁ q`, and the loops `t ↦ c_q(s, t)`
  converge to its first orbit `γ 0` as `s → ∞`, pointwise in `M` and uniformly after applying `e`;
* every bubbling point `z = (s, t)` of every level of these chains carries a mass `μ z` at least
  `κ q` (inner) or `κ' q` (outer): for small `ε > 0` the energies of the readings at its height
  over `B_ε(z)` converge to `μ z` plus the energy of the level over the punctured disc, the energy
  of the level plus all its masses is at most `E₀`, and `z` carries a bubble tree of mass `μ z`
  along these readings (`TauCeti.SmoothTwoForm.IsBubbleTree`), for the structure `J₁ q (±t)`
  (inner) or `J₂ q (±t)` (outer) frozen at `z`.
-/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_longNeck :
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
        ∃ m : ℝ × ℝ → ℝ, (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z (hz : z ∈ thricePuncturedSphereReal), z ∈ Z → ∃ η > 0,
          IsBubbleTree σ (fun _ z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩) e η (u ∘ φ)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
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
              (wl : Fin m → ℝ × ℝ → M) (μl : Fin m → ℝ × ℝ → ℝ),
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
                (∀ z ∈ Zl i, κ q ≤ μl i z) ∧
                (∀ z ∈ Zl i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                    σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
                      (fun w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0)))) y) atTop
                  (𝓝 (μl i z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity (fun _ _ ↦ 0)
                    (fun w ↦ positiveEndHamiltonian G q w.2) (wl i) y))) ∧
                (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian G q w.2) (wl i) y) + ∑ z ∈ Zl i, μl i z ≤
                    A + ∑ q, (B q + Δ q) ∧
                (∀ z ∈ Zl i, ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0)
                  (fun _ w ↦ positiveEndHamiltonian G q w.2) (J₁ q (q.endSign * z.2)) e η
                  (fun n w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0)))) (fun _ ↦ 0)
                  (fun _ ↦ 1) z (μl i z)) ∧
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
              (wl : Fin m → ℝ × ℝ → M) (μl : Fin m → ℝ × ℝ → ℝ),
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
                (∀ z ∈ Zl i, κ' q ≤ μl i z) ∧
                (∀ z ∈ Zl i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                    σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                      (fun w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0) + (L (φ n) q, 0))))
                      y) atTop
                  (𝓝 (μl i z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity (fun _ _ ↦ 0)
                    (fun w ↦ positiveEndHamiltonian H q w.2) (wl i) y))) ∧
                (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian H q w.2) (wl i) y) + ∑ z ∈ Zl i, μl i z ≤
                    A + ∑ q, (B q + Δ q) ∧
                (∀ z ∈ Zl i, ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0)
                  (fun _ w ↦ positiveEndHamiltonian H q w.2) (J₂ q (q.endSign * z.2)) e η
                  (fun n w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0) + (L (φ n) q, 0))))
                  (fun _ ↦ 0) (fun _ ↦ 1) z (μl i z)) ∧
                TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.castSucc) atBot ∧
                (∀ t, Tendsto (fun s ↦ wl i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
                TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.succ) atTop ∧
                ∀ t, Tendsto (fun s ↦ wl i (s, t)) atTop (𝓝 (γ i.succ t)) :=
  -- The statement is that of the lemma with the definition `IsEndsLimit` unfolded.
  exists_pos_forall_exists_strictMono_pairOfPants_and_isEndsLimit h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s
    hJ₂s hG hH hGs hHs hnd hndG hndH hGB hHB hΔ he he_inj hde hJc hK

end LongNeck

end TauCeti.SmoothTwoForm.Compatible
