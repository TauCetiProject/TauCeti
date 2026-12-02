/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Neumann.Kernel
public import TauCeti.Analysis.PDE.Neumann.SecondEigenvalue
public import TauCeti.Analysis.PDE.Spectrum.Interval
public import TauCeti.Analysis.PDE.Spectrum.Mixed.ZeroEnergy
public import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
import TauCeti.Algebra.Group.Indicator
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.LocallyConstant.ConnectedComponents

/-!
# The Neumann kernel on two disjoint intervals

On `Ω = (0, 1) ∪ (2, 3)`, viewed in `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, the Neumann problem
`−u'' = f` with `Γ = ∅` has a kernel of dimension `2`: `Ω` has two connected components, and the
functions `u ∈ H¹(Ω)` with `∫_Ω u' v' = 0` for every `v ∈ H¹(Ω)` are exactly the combinations of
the indicators of the two intervals. So uniqueness up to one additive constant needs `Ω`
connected, and the Neumann eigenvalue `0` of this `Ω` has multiplicity `2`.

The second Neumann eigenvalue is therefore `0` as well. The function `1_{(0,1)} - 1_{(2,3)}` has
mean zero and vanishing gradient, so the least Rayleigh quotient `‖∇u‖² / ‖u‖²` over the nonzero
`u ∈ H¹(Ω)` of mean zero is `0`, not a positive eigenvalue as on a connected domain.

The multiplicity of `0` is exactly `2`. The Neumann Laplacian `-Δ_∅` has a kernel of dimension
`2`, and `Ω` has the Rellich property, being the union of two intervals that each have it
(`TauCeti.W1p.isCompactOperator_valueL_sup`), so in the min–max sequence
`λ₀ = λ₁ = 0 < λ₂`.

## Main declarations

* `TauCeti.Examples.NeumannTwoIntervals.twoIntervals`: the open set `(0, 1) ∪ (2, 3)` of `ℝ¹`.
* `TauCeti.Examples.NeumannTwoIntervals.card_connectedComponents_twoIntervals`: it has two
  connected components, the component of `5/2` being `(2, 3)`
  (`TauCeti.Examples.NeumannTwoIntervals.connectedComponentIn_twoIntervals_fiveHalves`).
* `TauCeti.Examples.NeumannTwoIntervals.finrank_ker_gradientL_twoIntervals`: the Sobolev
  functions on it with vanishing weak gradient form a space of dimension `2`, for every `p`.
* `TauCeti.Examples.NeumannTwoIntervals.forall_energyFormH1_eq_zero_iff_twoIntervals`: the
  Neumann kernel on it consists of the combinations `a 1_{(0,1)} + b 1_{(2,3)}`.
* `TauCeti.Examples.NeumannTwoIntervals.not_isPreconnected_twoIntervals`: it is not preconnected.
* `exists_ae_eq_indicator_add_indicator_and_gradient_eq_zero_and_setIntegral_eq_zero_twoIntervals`
  and `isLeast_rayleigh_meanZero_twoIntervals`, in the namespace
  `TauCeti.Examples.NeumannTwoIntervals`: `1_{(0,1)} - 1_{(2,3)}` has mean zero and vanishing
  gradient, and the least Rayleigh quotient of mean zero is `0`.
* `TauCeti.Examples.NeumannTwoIntervals.mixedEigenvalue_laplacian_empty_twoIntervals_eq_zero`:
  the min–max values `λ₀` and `λ₁` of `-Δ` with `Γ = ∅` both vanish, since the functions of
  vanishing gradient lie in `H¹_∅(Ω)`
  (`ker_gradientL_le_w1pVanishingOnSubmodule_empty_twoIntervals`, in the same namespace).
* `TauCeti.Examples.NeumannTwoIntervals.finrank_ker_mixedOperator_laplacian_empty_twoIntervals`:
  the kernel of the Neumann Laplacian `-Δ_∅` on `Ω` has dimension `2`.
* `TauCeti.Examples.NeumannTwoIntervals.isCompactOperator_valueL_twoIntervals`: the value map
  `W^{1,p}(Ω) → Lᵖ(Ω)` is compact.
* `TauCeti.Examples.NeumannTwoIntervals.mixedEigenvalue_laplacian_empty_twoIntervals_eq_zero_iff`:
  `λₖ(∅) = 0` exactly when `k < 2`.
* `TauCeti.Examples.NeumannTwoIntervals.mixedEigenvalue_laplacian_empty_twoIntervals_pos`:
  `λₖ(∅) > 0` for `k ≥ 2`.
-/

public section

noncomputable section

namespace TauCeti.Examples.NeumannTwoIntervals

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

/-- The open set `Ω = (0, 1) ∪ (2, 3)` of `ℝ¹`. -/
def twoIntervals : Opens (EuclideanSpace ℝ (Fin 1)) :=
  PDE.intervalDomain 0 1 ⊔ PDE.intervalDomain 2 3

/-- `Ω` is the union of the two intervals. -/
@[simp]
theorem coe_twoIntervals :
    (twoIntervals : Set (EuclideanSpace ℝ (Fin 1))) =
      (PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) ∪ PDE.intervalDomain 2 3 :=
  Opens.coe_sup _ _

/-- A point lies in `Ω` exactly when it lies in one of the two intervals. -/
@[simp]
theorem mem_twoIntervals {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ twoIntervals ↔ x ∈ PDE.intervalDomain 0 1 ∨ x ∈ PDE.intervalDomain 2 3 :=
  Opens.mem_sup

/-- The two intervals are disjoint. -/
theorem disjoint_intervalDomain :
    Disjoint (PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) (PDE.intervalDomain 2 3) :=
  disjoint_left.2 fun _ h1 h2 => by
    simp only [SetLike.mem_coe, PDE.mem_intervalDomain, mem_Ioo] at h1 h2
    linarith [h1.2, h2.1]

/-- The left interval lies in `Ω`. -/
private theorem intervalDomain_zero_one_subset :
    (PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) ⊆ twoIntervals :=
  subset_union_left

/-- The right interval lies in `Ω`. -/
theorem intervalDomain_two_three_subset :
    (PDE.intervalDomain 2 3 : Set (EuclideanSpace ℝ (Fin 1))) ⊆ twoIntervals :=
  subset_union_right

/-- The point `1/2` of the left interval. -/
private theorem half_mem_intervalDomain :
    WithLp.toLp 2 (fun _ : Fin 1 => (1 / 2 : ℝ)) ∈ PDE.intervalDomain 0 1 := by
  rw [PDE.mem_intervalDomain, mem_Ioo]
  norm_num

/-- The point `5/2` of the right interval. -/
theorem fiveHalves_mem_intervalDomain :
    WithLp.toLp 2 (fun _ : Fin 1 => (5 / 2 : ℝ)) ∈ PDE.intervalDomain 2 3 := by
  rw [PDE.mem_intervalDomain, mem_Ioo]
  norm_num

/-- The connected component of `5/2` in `Ω` is the right interval `(2, 3)`. -/
theorem connectedComponentIn_twoIntervals_fiveHalves :
    connectedComponentIn (twoIntervals : Set (EuclideanSpace ℝ (Fin 1)))
      (WithLp.toLp 2 fun _ => 5 / 2) = PDE.intervalDomain 2 3 := by
  rw [coe_twoIntervals, union_comm]
  exact (PDE.isPreconnected_intervalDomain 2 3).connectedComponentIn_union_eq_left
    (PDE.intervalDomain 2 3).isOpen (PDE.intervalDomain 0 1).isOpen
    disjoint_intervalDomain.symm fiveHalves_mem_intervalDomain

/-- **`(0, 1) ∪ (2, 3)` has two connected components.** -/
theorem card_connectedComponents_twoIntervals :
    Nat.card (ConnectedComponents (twoIntervals : Set (EuclideanSpace ℝ (Fin 1)))) = 2 := by
  have hL := intervalDomain_zero_one_subset
  have hR := intervalDomain_two_three_subset
  have ha := half_mem_intervalDomain
  have hb := fiveHalves_mem_intervalDomain
  refine Nat.card_eq_two_iff.2 ⟨ConnectedComponents.mk ⟨_, hL ha⟩,
    ConnectedComponents.mk ⟨_, hR hb⟩, fun h => ?_, ?_⟩
  · rw [ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn,
      connectedComponentIn_twoIntervals_fiveHalves] at h
    exact disjoint_intervalDomain.notMem_of_mem_left ha h
  · refine eq_univ_of_forall fun c => ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases mem_twoIntervals.1 hz with hz | hz
    · exact Or.inl ((PDE.isPreconnected_intervalDomain 0 1).connectedComponents_mk_eq hL hz ha)
    · exact Or.inr ((PDE.isPreconnected_intervalDomain 2 3).connectedComponents_mk_eq hR hz hb)

/-- `(0, 1) ∪ (2, 3)` is bounded. -/
theorem isBounded_twoIntervals :
    Bornology.IsBounded (twoIntervals : Set (EuclideanSpace ℝ (Fin 1))) :=
  PDE.isBounded_intervalDomain.union PDE.isBounded_intervalDomain

/-- `(0, 1) ∪ (2, 3)` has finite measure. -/
instance instIsFiniteMeasureRestrictTwoIntervals :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict
      (twoIntervals : Set (EuclideanSpace ℝ (Fin 1)))) :=
  isFiniteMeasure_restrict.2 (isBounded_twoIntervals.measure_lt_top).ne

/-- `(0, 1) ∪ (2, 3)` has finitely many connected components. -/
instance instFiniteConnectedComponentsTwoIntervals :
    Finite (ConnectedComponents (twoIntervals : Set (EuclideanSpace ℝ (Fin 1)))) :=
  Nat.finite_of_card_ne_zero (by rw [card_connectedComponents_twoIntervals]; norm_num)

/-- **The kernel of the weak gradient on `(0, 1) ∪ (2, 3)` has dimension `2`.** -/
theorem finrank_ker_gradientL_twoIntervals {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    finrank ℝ (LinearMap.ker (W1p.gradientL : W1p volume twoIntervals p →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 1)) p
          (volume.restrict (twoIntervals : Set (EuclideanSpace ℝ (Fin 1))))).toLinearMap) = 2 := by
  rw [W1p.finrank_ker_gradientL, card_connectedComponents_twoIntervals]

/-- **The Neumann kernel on `(0, 1) ∪ (2, 3)`.** A function `u ∈ H¹(Ω)` satisfies
`∫_Ω u' v' = 0` for every `v ∈ H¹(Ω)` exactly when it is almost everywhere a combination
`a 1_{(0,1)} + b 1_{(2,3)}` of the indicators of the two intervals. -/
theorem forall_energyFormH1_eq_zero_iff_twoIntervals (u : W1p volume twoIntervals 2) :
    (∀ v : W1p volume twoIntervals 2, PDE.energyFormH1 (fun _ => 1) 0 0 u v = 0) ↔
      ∃ a b : ℝ, W1p.value u =ᵐ[volume.restrict twoIntervals]
        (PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))).indicator (fun _ => a) +
          (PDE.intervalDomain 2 3 : Set (EuclideanSpace ℝ (Fin 1))).indicator (fun _ => b) := by
  rw [PDE.forall_energyFormH1_one_zero_zero_eq_zero_iff_exists_isLocallyConstant]
  constructor
  · rintro ⟨g, hg, hug⟩
    refine ⟨g (WithLp.toLp 2 fun _ => 1 / 2), g (WithLp.toLp 2 fun _ => 5 / 2), ?_⟩
    refine hug.trans ((ae_restrict_mem twoIntervals.isOpen.measurableSet).mono fun x hx => ?_)
    rcases mem_twoIntervals.1 hx with hx | hx
    · rw [disjoint_intervalDomain.indicator_add_indicator_apply_of_mem_left _ _ hx]
      exact hg.apply_eq_of_isPreconnected_of_subset (PDE.isPreconnected_intervalDomain 0 1)
        intervalDomain_zero_one_subset hx half_mem_intervalDomain
    · rw [disjoint_intervalDomain.indicator_add_indicator_apply_of_mem_right _ _ hx]
      exact hg.apply_eq_of_isPreconnected_of_subset (PDE.isPreconnected_intervalDomain 2 3)
        intervalDomain_two_three_subset hx fiveHalves_mem_intervalDomain
  · rintro ⟨a, b, hu⟩
    exact ⟨_, isLocallyConstant_domRestrict_indicator_add_indicator (PDE.intervalDomain 0 1).isOpen
      (PDE.intervalDomain 2 3).isOpen disjoint_intervalDomain coe_twoIntervals a b, hu⟩

/-- **`(0, 1) ∪ (2, 3)` is not preconnected**, since it has two connected components. -/
theorem not_isPreconnected_twoIntervals :
    ¬IsPreconnected (twoIntervals : Set (EuclideanSpace ℝ (Fin 1))) := fun h => by
  have := isPreconnected_iff_preconnectedSpace.1 h
  have h1 : Nat.card (ConnectedComponents (twoIntervals : Set (EuclideanSpace ℝ (Fin 1)))) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.2 inferInstance
  rw [card_connectedComponents_twoIntervals] at h1
  omega

/-- **The function `1_{(0,1)} - 1_{(2,3)}` has mean zero and vanishing gradient.** Some
`u ∈ H¹(Ω)` agrees almost everywhere with `1_{(0,1)} + (-1) 1_{(2,3)}`, has `∫_Ω u = 0` and
vanishing weak gradient, so its Rayleigh quotient `‖∇u‖² / ‖u‖²` is `0`. -/
theorem
    exists_ae_eq_indicator_add_indicator_and_gradient_eq_zero_and_setIntegral_eq_zero_twoIntervals :
    ∃ u : W1p volume twoIntervals 2,
      W1p.value u =ᵐ[volume.restrict twoIntervals]
        (PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))).indicator (fun _ => 1) +
          (PDE.intervalDomain 2 3 : Set (EuclideanSpace ℝ (Fin 1))).indicator (fun _ => -1) ∧
      W1p.gradient u = 0 ∧ ∫ x in twoIntervals, W1p.value u x = 0 := by
  obtain ⟨u, hval, hgrad, hint⟩ :=
    W1p.exists_value_ae_eq_indicator_add_indicator_and_gradient_eq_zero_and_setIntegral_eq
      (mu := volume) (p := 2) (PDE.intervalDomain 0 1).isOpen (PDE.intervalDomain 2 3).isOpen
      disjoint_intervalDomain coe_twoIntervals 1 (-1)
  refine ⟨u, hval, hgrad, ?_⟩
  -- The two intervals have length `1`, so they contribute `1` and `-1`.
  rw [hint, PDE.volume_real_intervalDomain_of_le zero_le_one,
    PDE.volume_real_intervalDomain_of_le (by norm_num : (2 : ℝ) ≤ 3)]
  norm_num

/-- **On `(0, 1) ∪ (2, 3)` the least Rayleigh quotient of mean zero is `0`.** The Neumann
eigenvalue `0` has multiplicity `2` here, so the minimum of `‖∇u‖² / ‖u‖²` over the nonzero
`u ∈ H¹(Ω)` with `∫_Ω u = 0` is `0` rather than a positive eigenvalue: the second eigenvalue
statement `TauCeti.PDE.exists_isLeast_neumannEigenvalue_pos_rayleigh_meanZero` needs `Ω`
connected. -/
theorem isLeast_rayleigh_meanZero_twoIntervals :
    IsLeast {r | ∃ u : W1p volume twoIntervals 2, W1p.value u ≠ 0 ∧
      ∫ x in twoIntervals, W1p.value u x = 0 ∧
        r = ‖W1p.gradient u‖ ^ 2 / ‖W1p.value u‖ ^ 2} 0 :=
  PDE.isLeast_rayleigh_meanZero_zero_of_not_isPreconnected not_isPreconnected_twoIntervals

/-! ### The first two mixed eigenvalues vanish -/

/-- A smooth bump around the point `c` of the line, equal to `1` on `[c - 1/2, c + 1/2]` and
vanishing outside `(c - 1, c + 1)`. -/
private def unitBump (c : ℝ) : ContDiffBump (WithLp.toLp 2 fun _ : Fin 1 => c) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private theorem unitBump_eq_one {c : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ∈ Ioo (c - 1 / 2) (c + 1 / 2)) :
    unitBump c x = 1 :=
  (unitBump c).one_of_mem_closedBall <| by
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_fin_one, PiLp.sub_apply,
      PiLp.toLp_apply, abs_le]
    exact ⟨by simp only [unitBump]; linarith [hx.1], by simp only [unitBump]; linarith [hx.2]⟩

private theorem unitBump_eq_zero {c : ℝ} {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 ≤ |x 0 - c|) :
    unitBump c x = 0 :=
  (unitBump c).zero_of_le_dist <| by
    rwa [dist_eq_norm, EuclideanSpace.norm_fin_one, PiLp.sub_apply, PiLp.toLp_apply]

/-- **On `(0, 1) ∪ (2, 3)` the functions of vanishing gradient lie in `H¹_∅(Ω)`.** Such a function
is `a 1_{(0,1)} + b 1_{(2,3)}`, which agrees on `Ω` with a combination of two smooth bumps. -/
theorem ker_gradientL_le_w1pVanishingOnSubmodule_empty_twoIntervals :
    LinearMap.ker (W1p.gradientL : W1p volume twoIntervals 2 →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 1)) 2
          (volume.restrict (twoIntervals : Set (EuclideanSpace ℝ (Fin 1))))).toLinearMap ≤
      (w1pVanishingOnSubmodule volume twoIntervals 2 ∅).toSubmodule := by
  intro u hu
  have hgrad : W1p.gradient u = 0 := by simpa [W1p.gradientL_apply] using hu
  obtain ⟨a, b, hab⟩ := (forall_energyFormH1_eq_zero_iff_twoIntervals u).1 fun v => by
    rw [PDE.energyFormH1_one_zero_zero_eq_inner, hgrad, inner_zero_left]
  refine W1p.mem_w1pVanishingOnSubmodule_of_locallyLipschitz (G := fun x =>
      a * unitBump (1 / 2) x + b * unitBump (5 / 2) x) (by norm_num)
    ((contDiff_const.mul ((unitBump _).contDiff (n := 1))).add
      (contDiff_const.mul ((unitBump _).contDiff (n := 1)))).locallyLipschitz
    ((unitBump _).hasCompactSupport.mul_left.add (unitBump _).hasCompactSupport.mul_left)
    (by simp) ?_
  filter_upwards [hab, ae_restrict_mem twoIntervals.isOpen.measurableSet] with x hx hxΩ
  rw [hx]
  rcases mem_twoIntervals.1 hxΩ with h | h
  · rw [disjoint_intervalDomain.indicator_add_indicator_apply_of_mem_left _ _ h]
    rw [PDE.mem_intervalDomain, mem_Ioo] at h
    rw [unitBump_eq_one (by constructor <;> linarith [h.1, h.2]),
      unitBump_eq_zero (by rw [abs_of_neg (by linarith [h.2])]; linarith [h.2])]
    ring
  · rw [disjoint_intervalDomain.indicator_add_indicator_apply_of_mem_right _ _ h]
    rw [PDE.mem_intervalDomain, mem_Ioo] at h
    rw [unitBump_eq_zero (by rw [abs_of_pos (by linarith [h.1])]; linarith [h.1]),
      unitBump_eq_one (by constructor <;> linarith [h.1, h.2])]
    ring

/-- **On `(0, 1) ∪ (2, 3)` with `Γ = ∅` the Neumann Laplacian has a kernel of dimension `2`.**
The kernel of the mixed operator `-Δ_∅` consists of the values of the functions in `H¹_∅(Ω)` with
vanishing gradient (`TauCeti.PDE.ker_mixedOperator_laplacian_eq_map`), which are all the functions
of vanishing gradient, the combinations `a 1_{(0,1)} + b 1_{(2,3)}`. So `0` is an eigenvalue of
`-Δ_∅` of multiplicity `2`, the number of connected components of `Ω`. -/
theorem finrank_ker_mixedOperator_laplacian_empty_twoIntervals :
    finrank ℝ (PDE.mixedOperator (PDE.memLp_energyIntegrand_const_zero_zero (mu := volume)
      (Omega := twoIntervals) (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∅).ker = 2 := by
  rw [PDE.ker_mixedOperator_laplacian_eq_map (empty_disjoint _),
    ← (Submodule.equivMapOfInjective _ W1pVanishingOn.valueL_injective _).finrank_eq,
    (Submodule.comapSubtypeEquivOfLe
      ker_gradientL_le_w1pVanishingOnSubmodule_empty_twoIntervals).finrank_eq,
    finrank_ker_gradientL_twoIntervals]

/-- **On `(0, 1) ∪ (2, 3)` with `Γ = ∅` the first two mixed eigenvalues of `-Δ` vanish:**
`λ₀ = λ₁ = 0`, so `0` occurs at least twice in the min–max sequence, and exactly twice by
`TauCeti.Examples.NeumannTwoIntervals.mixedEigenvalue_laplacian_empty_twoIntervals_pos`. On a
nonempty connected domain of finite measure with the Rellich property, `λ₁(∅) > 0`
(`TauCeti.PDE.mixedEigenvalue_laplacian_one_pos`). -/
theorem mixedEigenvalue_laplacian_empty_twoIntervals_eq_zero {k : ℕ} (hk : k ≤ 1) :
    PDE.mixedEigenvalue volume twoIntervals ∅ (fun _ => 1) 0 0 k = 0 := by
  let G := (W1p.gradientL : W1p volume twoIntervals 2 →L[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2
    (volume.restrict (twoIntervals : Set (EuclideanSpace ℝ (Fin 1))))).toLinearMap
  let W : Submodule ℝ (W1pVanishingOn volume twoIntervals 2 ∅) :=
    (LinearMap.ker G).comap (W1pVanishingOn volume twoIntervals 2 ∅).subtype
  refine PDE.mixedEigenvalue_laplacian_eq_zero_of_le_finrank W (fun v hv => ?_) ?_
  · simpa [W, G, W1p.gradientL_apply] using hv
  · rw [← (Submodule.equivMapOfInjective _ W1pVanishingOn.valueL_injective W).finrank_eq,
      (Submodule.comapSubtypeEquivOfLe
        ker_gradientL_le_w1pVanishingOnSubmodule_empty_twoIntervals).finrank_eq,
      finrank_ker_gradientL_twoIntervals]
    omega

/-! ### The Rellich property and the multiplicity of `0` -/

/-- **Rellich compactness on `(0, 1) ∪ (2, 3)`.** For `1 ≤ p ≤ ∞` the value map
`W^{1,p}(Ω) → Lᵖ(Ω)` is compact, since it is compact on each of the two intervals. -/
theorem isCompactOperator_valueL_twoIntervals {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := twoIntervals) (p := p)) :=
  W1p.isCompactOperator_valueL_sup PDE.isCompactOperator_valueL_intervalDomain
    PDE.isCompactOperator_valueL_intervalDomain

/-- **On `(0, 1) ∪ (2, 3)` with `Γ = ∅` the mixed eigenvalues of `-Δ` from `λ₂` on are
positive:** `Ω` has two connected components, so the functions of vanishing gradient span only
two dimensions of `H¹(Ω)`. -/
theorem mixedEigenvalue_laplacian_empty_twoIntervals_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < PDE.mixedEigenvalue volume twoIntervals ∅ (fun _ => 1) 0 0 k :=
  PDE.mixedEigenvalue_laplacian_pos_of_card_le (empty_disjoint _)
    isCompactOperator_valueL_twoIntervals
    ⟨_, intervalDomain_zero_one_subset half_mem_intervalDomain⟩
    (card_connectedComponents_twoIntervals.trans_le hk)

/-- **On `(0, 1) ∪ (2, 3)` the Neumann eigenvalue `0` has multiplicity two in the min–max
sequence:** `λₖ(∅) = 0` exactly for `k < 2`, the number of connected components of `Ω`. -/
theorem mixedEigenvalue_laplacian_empty_twoIntervals_eq_zero_iff (k : ℕ) :
    PDE.mixedEigenvalue volume twoIntervals ∅ (fun _ => 1) 0 0 k = 0 ↔ k < 2 :=
  ⟨fun h => not_le.1 fun hk => (mixedEigenvalue_laplacian_empty_twoIntervals_pos hk).ne' h,
    fun hk => mixedEigenvalue_laplacian_empty_twoIntervals_eq_zero (Nat.lt_succ_iff.1 hk)⟩

end TauCeti.Examples.NeumannTwoIntervals
