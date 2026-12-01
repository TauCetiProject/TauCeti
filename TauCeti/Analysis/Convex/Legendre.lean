/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Superlinear
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Real Legendre transforms

The real Legendre transform of a continuous superlinear function is the attained maximum
of `p ↦ ⟪p, q⟫ - H p`. It is convex, continuous and superlinear.
For convex `H`, taking the transform twice recovers `H`. This gives the real Lagrangian used
in the Hopf–Lax formula, including the growth at infinity needed for minimizing with
Lipschitz initial data.

The real transform uses `TauCeti.fenchelConjugate` and its Fenchel–Young and Fenchel–Moreau
theorems. See L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.1–§3.3.2.
-/

public section

noncomputable section

open Filter Metric Set
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E → ℝ}

/-- The real representative of the Fenchel conjugate for the inner product pairing.
It takes the value zero where the extended-real conjugate is infinite. -/
def legendreTransform (H : E → ℝ) (q : E) : ℝ :=
  (fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal

/-- The real Legendre transform is the real representative of the extended-real conjugate. -/
theorem legendreTransform_apply (H : E → ℝ) (q : E) :
    legendreTransform H q = (fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal :=
  (rfl)

/-- Coercing the real transform recovers the Fenchel conjugate wherever it is finite. -/
theorem coe_legendreTransform {q : E}
    (hq : fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    (legendreTransform H q : EReal) = fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q := by
  rw [legendreTransform_apply, EReal.coe_toReal hq
    (fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top (H 0)) q)]

/-- Fenchel–Young for the real Legendre transform at a point of finite conjugate value. -/
theorem inner_le_add_legendreTransform {q : E}
    (hq : fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) (p : E) :
    ⟪p, q⟫_ℝ ≤ H p + legendreTransform H q := by
  simpa only [innerₗ_apply_apply, EReal.toReal_coe, legendreTransform_apply] using
    le_toReal_add_toReal_fenchelConjugate (innerₗ E) (EReal.coe_ne_top (H p)) hq

/-- At any point of finite conjugate value, equality in real Fenchel–Young is equivalent to
membership in the convex subdifferential of the original function. -/
theorem add_legendreTransform_eq_inner_iff_mem_subdifferential {p q : E}
    (hq : fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    H p + legendreTransform H q = ⟪p, q⟫_ℝ ↔
      q ∈ subdifferential (innerₗ E) (fun x ↦ (H x : EReal)) p := by
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq, ← coe_legendreTransform hq,
    ← EReal.coe_add, innerₗ_apply_apply, EReal.coe_eq_coe_iff]

/-- A maximizer of the tilted objective computes the real Legendre transform. -/
theorem legendreTransform_eq_of_isMaxOn {p q : E}
    (hp : IsMaxOn (fun x ↦ ⟪x, q⟫_ℝ - H x) univ p) :
    legendreTransform H q = ⟪p, q⟫_ℝ - H p := by
  have hsub : q ∈ subdifferential (innerₗ E) (fun x ↦ (H x : EReal)) p := by
    rw [mem_subdifferential_coe_iff_isMinOn_sub, isMinOn_univ_iff]
    intro x
    simpa only [innerₗ_apply_apply, neg_sub] using
      neg_le_neg (isMaxOn_univ_iff.1 hp x)
  rw [legendreTransform_apply, fenchelConjugate_eq_of_mem_subdifferential _ hsub,
    innerₗ_apply_apply, ← EReal.coe_sub, EReal.toReal_coe]

/-- For a continuous superlinear function, the real Legendre transform is the greatest value of
the tilted objective. -/
theorem isGreatest_legendreTransform [ProperSpace E] (hH : Continuous H)
    (hs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) (q : E) :
    IsGreatest (range fun p ↦ ⟪p, q⟫_ℝ - H p) (legendreTransform H q) := by
  obtain ⟨p, hp⟩ := exists_fenchelConjugate_eq_of_superlinear hH hs q
  have hfin : fenchelConjugate (innerₗ E) (fun x ↦ (H x : EReal)) q ≠ ⊤ :=
    hp ▸ EReal.coe_ne_top _
  refine ⟨⟨p, by rw [legendreTransform_apply, hp, EReal.toReal_coe]⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact sub_le_iff_le_add'.2 (inner_le_add_legendreTransform hfin x)

/-- The real Legendre transform is bounded below by the negative value at zero. -/
theorem neg_apply_zero_le_legendreTransform {q : E}
    (hq : fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    -H 0 ≤ legendreTransform H q := by
  simpa using sub_le_iff_le_add'.2 (inner_le_add_legendreTransform hq 0)

/-- If the conjugate is finite everywhere, the real Legendre transform is convex. -/
theorem convexOn_legendreTransform
    (hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    ConvexOn ℝ univ (legendreTransform H) := by
  have hdom : {q | fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤} = univ :=
    eq_univ_of_forall hfin
  have hconv := convexOn_toReal (convex_epigraph_fenchelConjugate (innerₗ E)
    (fun p ↦ (H p : EReal))) (fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top (H 0)))
  rw [hdom, ← funext (legendreTransform_apply H)] at hconv
  exact hconv

/-- A finite real Legendre transform on a finite-dimensional space is continuous. -/
theorem continuous_legendreTransform [FiniteDimensional ℝ E]
    (hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    Continuous (legendreTransform H) :=
  continuousOn_univ.1 <| (convexOn_legendreTransform hfin).continuousOn isOpen_univ

/-- On a proper space the finite conjugate of an upper semicontinuous function is superlinear. -/
theorem tendsto_legendreTransform_div_norm_cocompact_atTop [ProperSpace E]
    (hH : UpperSemicontinuous H)
    (hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    Tendsto (fun q ↦ legendreTransform H q / ‖q‖) (cocompact E) atTop := by
  refine tendsto_atTop.2 fun A ↦ ?_
  -- Evaluate the tilted objective at radius `R` on the ray through `q`
  -- to obtain a lower bound with slope greater than `A`.
  let R : ℝ := max A 0 + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hAR : A + 1 ≤ R := add_le_add_left (le_max_left A 0) 1
  obtain ⟨C, hC⟩ := (hH.upperSemicontinuousOn _).bddAbove_of_isCompact
    (isCompact_closedBall (0 : E) R)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (max 1 C)] with q hq
  have hn : 0 < ‖q‖ := zero_lt_one.trans_le ((le_max_left 1 C).trans hq)
  let p : E := (R / ‖q‖) • q
  have hp : ‖p‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR (norm_nonneg q)),
      div_mul_cancel₀ _ hn.ne']
  have hHp : H p ≤ C := hC ⟨p, mem_closedBall_zero_iff.2 hp.le, rfl⟩
  have hinner : ⟪p, q⟫_ℝ = R * ‖q‖ := by
    simp only [p, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two]
    rw [← mul_assoc, div_mul_cancel₀ _ hn.ne']
  have hFenchel := inner_le_add_legendreTransform (hfin q) p
  rw [hinner] at hFenchel
  apply (le_div_iff₀ hn).2
  have hCq : C ≤ ‖q‖ := (le_max_right 1 C).trans hq
  linarith [mul_le_mul_of_nonneg_right hAR (norm_nonneg q)]

/-- The extended-real conjugate of the real Legendre transform of a lower semicontinuous convex
function with finite conjugate recovers the original function, coerced to `EReal`. -/
theorem fenchelConjugate_coe_legendreTransform [CompleteSpace E] (hH : ConvexOn ℝ univ H)
    (hlsc : LowerSemicontinuous H)
    (hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    fenchelConjugate (innerₗ E) (fun q ↦ (legendreTransform H q : EReal)) =
      fun p ↦ (H p : EReal) := by
  have hep : Convex ℝ {p : E × ℝ | (H p.1 : EReal) ≤ p.2} := by
    simpa only [EReal.coe_le_coe_iff, mem_univ, true_and] using
      (convexOn_iff_convex_epigraph.1 hH)
  have hcoe : (fun q ↦ (legendreTransform H q : EReal)) =
      fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) :=
    funext fun q ↦ coe_legendreTransform (hfin q)
  have hls : LowerSemicontinuous (fun p ↦ (H p : EReal)) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hlsc
      fun _ _ hab ↦ EReal.coe_le_coe_iff.2 hab
  rw [hcoe, fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hep hls
    (fun x ↦ EReal.coe_ne_bot (H x))]

/-- The real Legendre transform is involutive on lower semicontinuous convex functions with
finite conjugate, on a complete real inner product space. -/
theorem legendreTransform_legendreTransform [CompleteSpace E] (hH : ConvexOn ℝ univ H)
    (hlsc : LowerSemicontinuous H)
    (hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    legendreTransform (legendreTransform H) = H := by
  funext p
  rw [legendreTransform_apply, fenchelConjugate_coe_legendreTransform hH hlsc hfin,
    EReal.toReal_coe]

/-- For a lower semicontinuous convex function with finite conjugate, real Fenchel–Young
equality also characterizes the subgradients of the real Legendre transform. -/
theorem add_legendreTransform_eq_inner_iff_mem_subdifferential_legendreTransform [CompleteSpace E]
    (hH : ConvexOn ℝ univ H) (hlsc : LowerSemicontinuous H)
    (hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) (p q : E) :
    H p + legendreTransform H q = ⟪p, q⟫_ℝ ↔
      p ∈ subdifferential (innerₗ E) (fun y ↦ (legendreTransform H y : EReal)) q := by
  have hfin' : fenchelConjugate (innerₗ E) (fun y ↦ (legendreTransform H y : EReal)) p ≠ ⊤ := by
    rw [fenchelConjugate_coe_legendreTransform hH hlsc hfin]
    exact EReal.coe_ne_top _
  rw [← add_legendreTransform_eq_inner_iff_mem_subdifferential hfin',
    legendreTransform_legendreTransform hH hlsc hfin, add_comm, real_inner_comm q p]

/-- The half squared norm is its own Legendre transform. -/
@[simp]
theorem legendreTransform_norm_sq_div_two (q : E) :
    legendreTransform (fun p : E ↦ ‖p‖ ^ 2 / 2) q = ‖q‖ ^ 2 / 2 := by
  have hmax : IsMaxOn (fun p : E ↦ ⟪p, q⟫_ℝ - ‖p‖ ^ 2 / 2) univ q :=
    isMaxOn_univ_iff.2 fun p ↦ by
      have h := sq_nonneg ‖p - q‖
      rw [norm_sub_sq_real] at h
      rw [real_inner_self_eq_norm_sq]
      linarith
  rw [legendreTransform_eq_of_isMaxOn hmax, real_inner_self_eq_norm_sq]
  ring

end TauCeti
