/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Mihlin bounds for profiles on the Whitney cubes of one shape

Fix a noncentral Whitney shape `s`, a coordinate `i` and a scalar profile `g : ℝ → ℂ`. The symbol
`TauCeti.dyadicWhitneyProfile s i g` is `g (ξ i / 2 ^ k)` on the Whitney cube of shape `s` at
scale `2 ^ k`, for every `k ∈ ℤ`, and vanishes off these cubes. On each such cube the rescaled
coordinate `ξ i / 2 ^ k` runs through the same unit interval `[s i - 2, s i - 1)`, so the
symbol is the dyadic dilates of one fixed function of a single coordinate.

If `g` is continuously differentiable on the open unit interval, bounded by `M` on the half-open
interval and with derivative bounded by `K`, the symbol (times the identity of any complex normed
space) has isotropic Mihlin bound `M + 2 K` (`TauCeti.MihlinBound`). The only nonzero mixed
derivative of positive order is the derivative in the coordinate `i`. On the cube of scale `2 ^ k`
it is `2 ^ (-k) g' (ξ i / 2 ^ k)`, and the weight `‖ξ‖∞ ≤ 2 ^ (k + 1)` turns its bound into `2 K`.
The symbol may jump across the faces of the cubes, which the Mihlin class allows.

Such symbols arise when a smooth factor depending on one separated coordinate is attached to the
dilates of one Whitney cube, as for the reciprocal of a Haar cutoff in the proof of the isotropic
Mihlin multiplier theorem.

## Main declarations

* `TauCeti.dyadicWhitneyProfile`: the profile `g` of the rescaled coordinate on the Whitney cubes
  of one shape.
* `TauCeti.dyadicWhitneyProfile_of_mem`, `TauCeti.dyadicWhitneyProfile_of_forall_notMem`: its
  values on and off these cubes.
* `TauCeti.measurable_dyadicWhitneyProfile`, `TauCeti.norm_dyadicWhitneyProfile_le`:
  measurability and the uniform bound.
* `TauCeti.mihlinBound_dyadicWhitneyProfile_smul_id`: the Mihlin bound `M + 2 K`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology Pointwise

namespace TauCeti

variable {ι : Type*}

/-- The scalar symbol which on the Whitney cube `TauCeti.dyadicCube k (dyadicWhitneyPosition s)`
of shape `s` and scale `2 ^ k` is the profile `g` of the rescaled `i`-th coordinate
`ξ i / 2 ^ k`, for every `k ∈ ℤ`, and which vanishes off these cubes. For a noncentral shape the
cubes of different scales are disjoint (`TauCeti.dyadicWhitneyProfile_of_mem`). -/
def dyadicWhitneyProfile (s : ι → Fin 4) (i : ι) (g : ℝ → ℂ) (ξ : EuclideanSpace ℝ ι) : ℂ :=
  ∑' k : ℤ, (dyadicCube k (dyadicWhitneyPosition s)).indicator (fun x ↦ g (x i / 2 ^ k))
    (WithLp.ofLp ξ)

/-- Off the Whitney cubes of the shape `s` the profile symbol vanishes. -/
theorem dyadicWhitneyProfile_of_forall_notMem {s : ι → Fin 4} {i : ι} {g : ℝ → ℂ}
    {ξ : EuclideanSpace ℝ ι}
    (hξ : ∀ k, WithLp.ofLp ξ ∉ dyadicCube k (dyadicWhitneyPosition s)) :
    dyadicWhitneyProfile s i g ξ = 0 :=
  (tsum_congr fun k ↦ indicator_of_notMem (hξ k) _).trans tsum_zero

variable [Fintype ι] [DecidableEq ι] {s : ι → Fin 4} {i : ι} {g : ℝ → ℂ}

/-- On the Whitney cube of the noncentral shape `s` at scale `2 ^ k`, the profile symbol is `g`
of the rescaled coordinate `ξ i / 2 ^ k`. -/
theorem dyadicWhitneyProfile_of_mem (hs : s ∈ dyadicWhitneyShapes) {k : ℤ}
    {ξ : EuclideanSpace ℝ ι} (hξ : WithLp.ofLp ξ ∈ dyadicCube k (dyadicWhitneyPosition s)) :
    dyadicWhitneyProfile s i g ξ = g (ξ i / 2 ^ k) := by
  rw [dyadicWhitneyProfile, tsum_eq_single k fun j hj ↦ indicator_of_notMem
    (fun hmem ↦ hj (eq_and_eq_of_mem_dyadicCube_whitneyPosition hs hs hmem hξ).1) _,
    indicator_of_mem hξ]

/-- On a Whitney cube of a noncentral shape `s'`, the profile symbol of the shape `s` is `g` of
the rescaled coordinate when `s' = s` and vanishes otherwise. -/
private theorem dyadicWhitneyProfile_eq_ite (hs : s ∈ dyadicWhitneyShapes) {s' : ι → Fin 4}
    (hs' : s' ∈ dyadicWhitneyShapes) {k : ℤ} {ξ : EuclideanSpace ℝ ι}
    (hξ : WithLp.ofLp ξ ∈ dyadicCube k (dyadicWhitneyPosition s')) :
    dyadicWhitneyProfile s i g ξ = if s' = s then g (ξ i / 2 ^ k) else 0 := by
  split_ifs with h
  · subst h
    exact dyadicWhitneyProfile_of_mem hs hξ
  · exact dyadicWhitneyProfile_of_forall_notMem fun j hj ↦
      h (eq_and_eq_of_mem_dyadicCube_whitneyPosition hs hs' hj hξ).2.symm

/-- The profile symbol is bounded by any bound of `g` on the unit interval `[s i - 2, s i - 1)`. -/
theorem norm_dyadicWhitneyProfile_le (hs : s ∈ dyadicWhitneyShapes) {M : ℝ≥0}
    (hM : ∀ t ∈ Ico ((s i : ℝ) - 2) ((s i : ℝ) - 1), ‖g t‖ ≤ M) (ξ : EuclideanSpace ℝ ι) :
    ‖dyadicWhitneyProfile s i g ξ‖ ≤ M := by
  by_cases h : ∃ k, WithLp.ofLp ξ ∈ dyadicCube k (dyadicWhitneyPosition s)
  · obtain ⟨k, hk⟩ := h
    rw [dyadicWhitneyProfile_of_mem hs hk]
    exact hM _ (div_mem_Ico_of_mem_dyadicCube_whitneyPosition hk)
  · rw [dyadicWhitneyProfile_of_forall_notMem (not_exists.mp h), norm_zero]
    exact M.coe_nonneg

/-- The profile symbol of a measurable profile is measurable. -/
theorem measurable_dyadicWhitneyProfile (hs : s ∈ dyadicWhitneyShapes) (hg : Measurable g) :
    Measurable (dyadicWhitneyProfile s i g) := by
  -- The profile is the pointwise sum of its pieces on the single cubes; at each point at most one
  -- piece is nonzero, so the finite partial sums converge to it.
  set f : ℤ → EuclideanSpace ℝ ι → ℂ := fun k ξ ↦
    (dyadicCube k (dyadicWhitneyPosition s)).indicator (fun x ↦ g (x i / 2 ^ k)) (WithLp.ofLp ξ)
  have hf (k : ℤ) : Measurable (f k) :=
    ((hg.comp ((measurable_pi_apply i).div_const _)).indicator
      (measurableSet_dyadicCube k _)).comp (PiLp.continuous_ofLp 2 _).measurable
  have hsum (ξ : EuclideanSpace ℝ ι) : HasSum (fun k ↦ f k ξ) (dyadicWhitneyProfile s i g ξ) := by
    by_cases h : ∃ k, WithLp.ofLp ξ ∈ dyadicCube k (dyadicWhitneyPosition s)
    · obtain ⟨k, hk⟩ := h
      have hval : f k ξ = dyadicWhitneyProfile s i g ξ := by
        rw [dyadicWhitneyProfile_of_mem hs hk]
        exact indicator_of_mem hk _
      rw [← hval]
      exact hasSum_single k fun j hj ↦ indicator_of_notMem
        (fun hmem ↦ hj (eq_and_eq_of_mem_dyadicCube_whitneyPosition hs hs hmem hk).1) _
    · have h0 (k : ℤ) : f k ξ = 0 := indicator_of_notMem (not_exists.mp h k) _
      rw [dyadicWhitneyProfile_of_forall_notMem (not_exists.mp h)]
      simpa only [h0] using hasSum_zero
  exact measurable_of_tendsto_metrizable' atTop (fun t ↦ Finset.measurable_sum t fun k _ ↦ hf k)
    (tendsto_pi_nhds.mpr fun ξ ↦ by
      simpa only [Finset.sum_apply, HasSum, SummationFilter.unconditional_filter] using hsum ξ)

/-! ### The Mihlin bound -/

section Mihlin

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Near a point of an open Whitney cube of a noncentral shape `s'`, the profile symbol of the
shape `s` is `ζ ↦ g (ζ i / 2 ^ k)` when `s' = s` and vanishes otherwise. -/
private theorem dyadicWhitneyProfile_eventuallyEq (hs : s ∈ dyadicWhitneyShapes)
    {s' : ι → Fin 4} (hs' : s' ∈ dyadicWhitneyShapes) {k : ℤ} {η : EuclideanSpace ℝ ι}
    (hη : WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s'))) :
    dyadicWhitneyProfile s i g =ᶠ[𝓝 η] fun ζ ↦ if s' = s then g (ζ i / 2 ^ k) else 0 :=
  eventually_of_mem ((isOpen_interior.preimage (PiLp.continuous_ofLp 2 _)).mem_nhds hη)
    fun _ hζ ↦ dyadicWhitneyProfile_eq_ite hs hs' (interior_subset hζ)

/-- Along the coordinate line in the direction `j` through a point of an open Whitney cube of a
noncentral shape `s'`, the profile symbol of the shape `s` has derivative
`2 ^ (-k) g' (η i / 2 ^ k)` when `s' = s` and `j = i`, and derivative zero otherwise. -/
private theorem hasDerivAt_dyadicWhitneyProfile_line (hs : s ∈ dyadicWhitneyShapes)
    (hg : ContDiffOn ℝ 1 g (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1))) {s' : ι → Fin 4}
    (hs' : s' ∈ dyadicWhitneyShapes) {k : ℤ} {η : EuclideanSpace ℝ ι}
    (hη : WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s'))) (j : ι) :
    HasDerivAt (fun t : ℝ ↦ dyadicWhitneyProfile s i g (η + t • EuclideanSpace.single j 1))
      (if s' = s ∧ j = i then ((2 : ℝ) ^ k)⁻¹ • deriv g (η i / 2 ^ k) else 0) 0 := by
  have hline : Tendsto (fun t : ℝ ↦ η + t • EuclideanSpace.single j (1 : ℝ)) (𝓝 0) (𝓝 η) :=
    (by fun_prop : Continuous fun t : ℝ ↦ η + t • EuclideanSpace.single j (1 : ℝ)).tendsto' 0 η
      (by simp)
  refine HasDerivAt.congr_of_eventuallyEq ?_
    (hline.eventually (dyadicWhitneyProfile_eventuallyEq hs hs' hη))
  by_cases hss : s' = s
  · subst hss
    rcases eq_or_ne j i with rfl | hji
    · have hd : HasDerivAt g (deriv g (η j / 2 ^ k)) (η j / 2 ^ k) :=
        ((hg.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds
          (div_mem_Ioo_of_mem_interior_dyadicCube_whitneyPosition hη))).hasDerivAt
      have hin : HasDerivAt (fun t : ℝ ↦ (η j + t) / 2 ^ k) ((2 : ℝ) ^ k)⁻¹ 0 := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id (0 : ℝ)).const_add (η j)).div_const ((2 : ℝ) ^ k)
      convert hd.scomp_of_eq (0 : ℝ) hin (by simp) using 1
      · funext t
        simp
      · simp
    · convert hasDerivAt_const (0 : ℝ) (g (η i / 2 ^ k)) using 1
      · funext t
        simp [hji.symm]
      · simp [hji]
  · simpa [hss] using hasDerivAt_const (0 : ℝ) (0 : ℂ)

/-- The partial derivative of the profile symbol in the coordinate `i`. -/
private def dyadicWhitneyProfileDeriv (s : ι → Fin 4) (i : ι) (g : ℝ → ℂ)
    (ξ : EuclideanSpace ℝ ι) : ℂ :=
  deriv (fun t : ℝ ↦ dyadicWhitneyProfile s i g (ξ + t • EuclideanSpace.single i 1)) 0

/-- On an open Whitney cube of a noncentral shape `s'`, the partial derivative of the profile
symbol is `2 ^ (-k) g' (η i / 2 ^ k)` when `s' = s` and vanishes otherwise. -/
private theorem dyadicWhitneyProfileDeriv_eq (hs : s ∈ dyadicWhitneyShapes)
    (hg : ContDiffOn ℝ 1 g (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1))) {s' : ι → Fin 4}
    (hs' : s' ∈ dyadicWhitneyShapes) {k : ℤ} {η : EuclideanSpace ℝ ι}
    (hη : WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s'))) :
    dyadicWhitneyProfileDeriv s i g η =
      if s' = s then ((2 : ℝ) ^ k)⁻¹ • deriv g (η i / 2 ^ k) else 0 := by
  simpa [dyadicWhitneyProfileDeriv] using
    (hasDerivAt_dyadicWhitneyProfile_line hs hg hs' hη i).deriv

/-- At every point of an open Whitney cube, the partial derivative of the profile symbol in the
coordinate `i`, weighted by the supremum norm of the frequency, is bounded by `2 K`. -/
private theorem norm_dyadicWhitneyProfileDeriv_le (hs : s ∈ dyadicWhitneyShapes)
    (hg : ContDiffOn ℝ 1 g (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1))) {K : ℝ≥0}
    (hK : ∀ t ∈ Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1), ‖deriv g t‖ ≤ K) {s' : ι → Fin 4}
    (hs' : s' ∈ dyadicWhitneyShapes) {k : ℤ} {η : EuclideanSpace ℝ ι}
    (hη : WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s'))) :
    ‖WithLp.ofLp η‖ * ‖dyadicWhitneyProfileDeriv s i g η‖ ≤ 2 * K := by
  rw [dyadicWhitneyProfileDeriv_eq hs hg hs' hη]
  split_ifs with hss
  · subst hss
    have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h2).le]
    calc ‖WithLp.ofLp η‖ * ((2 ^ k)⁻¹ * ‖deriv g (η i / 2 ^ k)‖)
        ≤ 2 ^ (k + 1) * ((2 ^ k)⁻¹ * K) := mul_le_mul
          (norm_le_of_mem_dyadicCube_whitneyPosition (interior_subset hη))
          (mul_le_mul_of_nonneg_left
            (hK _ (div_mem_Ioo_of_mem_interior_dyadicCube_whitneyPosition hη))
            (inv_pos.mpr h2).le) (by positivity) (by positivity)
      _ = 2 * K := by
        rw [zpow_add_one₀ two_ne_zero]
        field_simp
  · simp

/-- The Mihlin family of the profile symbol: the symbol, its partial derivative in the coordinate
`i`, and zero for every other set of coordinates. -/
private def dyadicWhitneyProfileFamily (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (s : ι → Fin 4) (i : ι) (g : ℝ → ℂ) (A : Finset ι) (ξ : EuclideanSpace ℝ ι) : X →L[ℂ] X :=
  if A = ∅ then dyadicWhitneyProfile s i g ξ • ContinuousLinearMap.id ℂ X
  else if A = {i} then dyadicWhitneyProfileDeriv s i g ξ • ContinuousLinearMap.id ℂ X else 0

/-- The profile symbol is continuous at the points of the open Whitney cubes. -/
private theorem continuousAt_dyadicWhitneyProfile (hs : s ∈ dyadicWhitneyShapes)
    (hg : ContDiffOn ℝ 1 g (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1))) {s' : ι → Fin 4}
    (hs' : s' ∈ dyadicWhitneyShapes) {k : ℤ} {η : EuclideanSpace ℝ ι}
    (hη : WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s'))) :
    ContinuousAt (dyadicWhitneyProfile s i g) η := by
  refine ContinuousAt.congr ?_ (dyadicWhitneyProfile_eventuallyEq hs hs' hη).symm
  by_cases hss : s' = s
  · subst hss
    simp only [↓reduceIte]
    exact ContinuousAt.comp (f := fun ζ : EuclideanSpace ℝ ι ↦ ζ i / 2 ^ k)
      ((hg.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds
        (div_mem_Ioo_of_mem_interior_dyadicCube_whitneyPosition hη))).continuousAt (by fun_prop)
  · simpa [hss] using continuousAt_const

/-- Near a point of an open Whitney cube of a noncentral shape `s'`, the partial derivative of
the profile symbol is `ζ ↦ 2 ^ (-k) g' (ζ i / 2 ^ k)` when `s' = s` and vanishes otherwise. -/
private theorem dyadicWhitneyProfileDeriv_eventuallyEq (hs : s ∈ dyadicWhitneyShapes)
    (hg : ContDiffOn ℝ 1 g (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1))) {s' : ι → Fin 4}
    (hs' : s' ∈ dyadicWhitneyShapes) {k : ℤ} {η : EuclideanSpace ℝ ι}
    (hη : WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s'))) :
    dyadicWhitneyProfileDeriv s i g =ᶠ[𝓝 η]
      fun ζ ↦ if s' = s then ((2 : ℝ) ^ k)⁻¹ • deriv g (ζ i / 2 ^ k) else 0 :=
  eventually_of_mem ((isOpen_interior.preimage (PiLp.continuous_ofLp 2 _)).mem_nhds hη)
    fun _ hζ ↦ dyadicWhitneyProfileDeriv_eq hs hg hs' hζ

/-- The partial derivative of the profile symbol is continuous at the points of the open Whitney
cubes. -/
private theorem continuousAt_dyadicWhitneyProfileDeriv (hs : s ∈ dyadicWhitneyShapes)
    (hg : ContDiffOn ℝ 1 g (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1))) {s' : ι → Fin 4}
    (hs' : s' ∈ dyadicWhitneyShapes) {k : ℤ} {η : EuclideanSpace ℝ ι}
    (hη : WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s'))) :
    ContinuousAt (dyadicWhitneyProfileDeriv s i g) η := by
  refine ContinuousAt.congr ?_ (dyadicWhitneyProfileDeriv_eventuallyEq hs hg hs' hη).symm
  by_cases hss : s' = s
  · subst hss
    simp only [↓reduceIte]
    exact (ContinuousAt.comp (f := fun ζ : EuclideanSpace ℝ ι ↦ ζ i / 2 ^ k)
      ((hg.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
        (isOpen_Ioo.mem_nhds (div_mem_Ioo_of_mem_interior_dyadicCube_whitneyPosition hη)))
          (by fun_prop)).const_smul ((2 : ℝ) ^ k)⁻¹
  · simpa [hss] using continuousAt_const

omit [Fintype ι] in
private theorem dyadicWhitneyProfileFamily_empty :
    dyadicWhitneyProfileFamily X s i g ∅ =
      fun ξ ↦ dyadicWhitneyProfile s i g ξ • ContinuousLinearMap.id ℂ X := by
  funext ξ
  simp [dyadicWhitneyProfileFamily]

omit [Fintype ι] in
private theorem dyadicWhitneyProfileFamily_singleton :
    dyadicWhitneyProfileFamily X s i g {i} =
      fun ξ ↦ dyadicWhitneyProfileDeriv s i g ξ • ContinuousLinearMap.id ℂ X := by
  funext ξ
  simp [dyadicWhitneyProfileFamily]

omit [Fintype ι] in
private theorem dyadicWhitneyProfileFamily_of_ne {A : Finset ι} (hA : A ≠ ∅) (hAi : A ≠ {i}) :
    dyadicWhitneyProfileFamily X s i g A = 0 := by
  funext ξ
  simp [dyadicWhitneyProfileFamily, hA, hAi]

/-- The members of the profile family are continuous at the regular points. -/
private theorem continuousOn_dyadicWhitneyProfileFamily (hs : s ∈ dyadicWhitneyShapes)
    (hg : ContDiffOn ℝ 1 g (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1))) (A : Finset ι) :
    ContinuousOn (dyadicWhitneyProfileFamily X s i g A)
      (mihlinRegularSet fun _ _ _ ↦ (∅ : Finset ℝ)) := by
  intro η hη
  obtain ⟨k, s', hs', hη', -⟩ := mem_mihlinRegularSet.mp hη
  rcases eq_or_ne A ∅ with rfl | hA
  · rw [dyadicWhitneyProfileFamily_empty]
    exact ((continuousAt_dyadicWhitneyProfile hs hg hs' hη').smul
      continuousAt_const).continuousWithinAt
  rcases eq_or_ne A {i} with rfl | hAi
  · rw [dyadicWhitneyProfileFamily_singleton]
    exact ((continuousAt_dyadicWhitneyProfileDeriv hs hg hs' hη').smul
      continuousAt_const).continuousWithinAt
  · rw [dyadicWhitneyProfileFamily_of_ne hA hAi]
    exact continuousWithinAt_const

/-- At the regular points, the partial derivative of the member of the profile family for `A` in
a coordinate `j ∉ A` is the member for `insert j A`. -/
private theorem hasDerivAt_dyadicWhitneyProfileFamily (hs : s ∈ dyadicWhitneyShapes)
    (hg : ContDiffOn ℝ 1 g (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1))) {A : Finset ι} {j : ι}
    (hj : j ∉ A)
    {η : EuclideanSpace ℝ ι} (hη : η ∈ mihlinRegularSet fun _ _ _ ↦ (∅ : Finset ℝ)) :
    HasDerivAt (fun t : ℝ ↦ dyadicWhitneyProfileFamily X s i g A
      (η + t • EuclideanSpace.single j 1))
      (dyadicWhitneyProfileFamily X s i g (insert j A) η) 0 := by
  obtain ⟨k, s', hs', hη', -⟩ := mem_mihlinRegularSet.mp hη
  have hl := hasDerivAt_dyadicWhitneyProfile_line hs hg hs' hη' j
  rcases eq_or_ne A ∅ with rfl | hA
  · rw [dyadicWhitneyProfileFamily_empty, Finset.insert_empty]
    rcases eq_or_ne j i with rfl | hji
    · rw [dyadicWhitneyProfileFamily_singleton]
      simpa [dyadicWhitneyProfileDeriv] using
        hl.differentiableAt.hasDerivAt.smul_const (ContinuousLinearMap.id ℂ X)
    · rw [dyadicWhitneyProfileFamily_of_ne (Finset.singleton_nonempty j).ne_empty
        (by simpa using hji)]
      simpa [hji] using hl.smul_const (ContinuousLinearMap.id ℂ X)
  rcases eq_or_ne A {i} with rfl | hAi
  · have hji : j ≠ i := by simpa using hj
    rw [dyadicWhitneyProfileFamily_singleton, dyadicWhitneyProfileFamily_of_ne
      (Finset.insert_nonempty j {i}).ne_empty fun h ↦ hj (h ▸ Finset.mem_insert_self j {i})]
    have hline : Tendsto (fun t : ℝ ↦ η + t • EuclideanSpace.single j (1 : ℝ)) (𝓝 0) (𝓝 η) :=
      (by fun_prop : Continuous fun t : ℝ ↦ η + t • EuclideanSpace.single j (1 : ℝ)).tendsto'
        0 η (by simp)
    have hev : (fun t : ℝ ↦ dyadicWhitneyProfileDeriv s i g (η + t • EuclideanSpace.single j 1))
        =ᶠ[𝓝 0] fun _ ↦ dyadicWhitneyProfileDeriv s i g η := by
      filter_upwards [hline.eventually (dyadicWhitneyProfileDeriv_eventuallyEq hs hg hs' hη')]
        with t ht
      rw [ht, dyadicWhitneyProfileDeriv_eq hs hg hs' hη']
      simp [hji.symm]
    simpa using (hasDerivAt_const (0 : ℝ) (dyadicWhitneyProfileDeriv s i g η •
      ContinuousLinearMap.id ℂ X)).congr_of_eventuallyEq
        (hev.mono fun t ht ↦ congrArg (· • ContinuousLinearMap.id ℂ X) ht)
  · rw [dyadicWhitneyProfileFamily_of_ne hA hAi, dyadicWhitneyProfileFamily_of_ne
      (Finset.insert_nonempty j A).ne_empty fun h ↦ (Finset.subset_singleton_iff.mp
        (h ▸ Finset.subset_insert j A)).elim hA hAi]
    simpa using hasDerivAt_const (0 : ℝ) (0 : X →L[ℂ] X)

/-- The weighted members of the profile family along a dyadic orbit have Rademacher bounds `M`,
`2 K` and `0`. -/
private theorem radBound_dyadicWhitneyProfileFamily {p : ℝ} (hp : 1 ≤ p)
    (hs : s ∈ dyadicWhitneyShapes) (hg : ContDiffOn ℝ 1 g (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1)))
    {M K : ℝ≥0}
    (hM : ∀ t ∈ Ico ((s i : ℝ) - 2) ((s i : ℝ) - 1), ‖g t‖ ≤ M)
    (hK : ∀ t ∈ Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1), ‖deriv g t‖ ≤ K) (A : Finset ι)
    (ξ : EuclideanSpace ℝ ι) :
    RadBound p {T | ∃ k : ℤ, (2 : ℝ) ^ k • ξ ∈ mihlinRegularSet (fun _ _ _ ↦ (∅ : Finset ℝ)) ∧
      T = ‖WithLp.ofLp ((2 : ℝ) ^ k • ξ)‖ ^ A.card •
        dyadicWhitneyProfileFamily X s i g A ((2 : ℝ) ^ k • ξ)}
      (if A = ∅ then M else if A = {i} then 2 * K else 0) := by
  rcases eq_or_ne A ∅ with rfl | hA
  · refine (radBound_closedBall_smul_singleton hp M (ContinuousLinearMap.id ℂ X)).mono ?_
      (by simpa using mul_le_of_le_one_right bot_le ContinuousLinearMap.nnNorm_id_le)
    rintro _ ⟨k, -, rfl⟩
    exact ⟨dyadicWhitneyProfile s i g ((2 : ℝ) ^ k • ξ),
      mem_closedBall_zero_iff.mpr (norm_dyadicWhitneyProfile_le hs hM _), _, rfl,
      by simp [dyadicWhitneyProfileFamily_empty]⟩
  rcases eq_or_ne A {i} with rfl | hAi
  · refine (radBound_closedBall_smul_singleton hp (2 * K) (ContinuousLinearMap.id ℂ X)).mono ?_
      (by simpa using mul_le_of_le_one_right bot_le ContinuousLinearMap.nnNorm_id_le)
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨k', s', hs', hη', -⟩ := mem_mihlinRegularSet.mp hk
    refine ⟨(‖WithLp.ofLp ((2 : ℝ) ^ k • ξ)‖ : ℂ) *
      dyadicWhitneyProfileDeriv s i g ((2 : ℝ) ^ k • ξ), mem_closedBall_zero_iff.mpr ?_, _, rfl,
      by simp [dyadicWhitneyProfileFamily_singleton, mul_smul, Complex.coe_smul]⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact_mod_cast norm_dyadicWhitneyProfileDeriv_le hs hg hK hs' hη'
  · refine (radBound_singleton p (0 : X →L[ℂ] X)).mono ?_ (by simp)
    rintro _ ⟨k, -, rfl⟩
    simp [dyadicWhitneyProfileFamily_of_ne hA hAi]

/-- The profile symbol, its partial derivative in the coordinate `i` and zero form a Mihlin family
without cuts, with Rademacher bounds `M`, `2 K` and `0`. -/
private theorem isMihlinFamily_dyadicWhitneyProfileFamily {p : ℝ} (hp : 1 ≤ p)
    (hs : s ∈ dyadicWhitneyShapes) (hg : ContDiffOn ℝ 1 g (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1)))
    {M K : ℝ≥0} (hM : ∀ t ∈ Ico ((s i : ℝ) - 2) ((s i : ℝ) - 1), ‖g t‖ ≤ M)
    (hK : ∀ t ∈ Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1), ‖deriv g t‖ ≤ K) :
    IsMihlinFamily p (fun _ _ _ ↦ ∅) (dyadicWhitneyProfileFamily X s i g)
      (fun A ↦ if A = ∅ then M else if A = {i} then 2 * K else 0) :=
  ⟨continuousOn_dyadicWhitneyProfileFamily hs hg,
    fun _ _ hj _ hη ↦ hasDerivAt_dyadicWhitneyProfileFamily hs hg hj hη,
    radBound_dyadicWhitneyProfileFamily hp hs hg hM hK⟩

/-- **Mihlin bound of a profile on the Whitney cubes of one shape.** Let `s` be a noncentral
Whitney shape and `g` a profile which is continuously differentiable on the open unit interval
`(s i - 2, s i - 1)`, bounded by `M` on `[s i - 2, s i - 1)`, with derivative bounded by `K`.
Then the symbol equal to `g (ξ i / 2 ^ k)` on the Whitney cube of shape `s` at scale `2 ^ k`,
for every `k`, and to zero elsewhere, times the identity of a complex normed space, has
isotropic Mihlin bound `M + 2 K` at every exponent `1 ≤ p`. -/
theorem mihlinBound_dyadicWhitneyProfile_smul_id {p : ℝ} (hp : 1 ≤ p)
    (hs : s ∈ dyadicWhitneyShapes) (hgm : Measurable g)
    (hg : ContDiffOn ℝ 1 g (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1))) {M K : ℝ≥0}
    (hM : ∀ t ∈ Ico ((s i : ℝ) - 2) ((s i : ℝ) - 1), ‖g t‖ ≤ M)
    (hK : ∀ t ∈ Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1), ‖deriv g t‖ ≤ K) :
    MihlinBound p (fun ξ ↦ dyadicWhitneyProfile s i g ξ • ContinuousLinearMap.id ℂ X)
      (M + 2 * K) := by
  refine ⟨isFourierSymbol_iff.mpr ⟨⟨M, ae_of_all _ fun ξ ↦ by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (norm_dyadicWhitneyProfile_le hs hM ξ)⟩, fun x ↦ by
      simpa using (measurable_dyadicWhitneyProfile hs hgm).aestronglyMeasurable.smul_const x⟩,
    fun k s' hs' η hη ↦ ((continuousAt_dyadicWhitneyProfile hs hg hs' hη).smul
      continuousAt_const).continuousWithinAt,
    fun _ _ _ ↦ ∅, dyadicWhitneyProfileFamily X s i g, _, dyadicWhitneyProfileFamily_empty, ?_,
    isMihlinFamily_dyadicWhitneyProfileFamily hp hs hg hM hK⟩
  rw [Finset.sum_eq_add (∅ : Finset ι) {i} (Finset.singleton_nonempty i).ne_empty.symm
    (fun A _ hA ↦ by simp [hA.1, hA.2]) (by simp) (by simp)]
  simp [(Finset.singleton_nonempty i).ne_empty]

end Mihlin

end TauCeti
