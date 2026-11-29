/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare

/-!
# Uniform convergence of normalized Poincaré primitives

For a closed continuous-linear-map-valued one-form, the Poincaré homotopy gives a normalized
function with that form as its derivative. On a convex set with unique derivatives, all
derivatives here are within the set. The value comparison follows from the radial segment
integral, and convergence of the form derivatives through order `k` gives convergence of the
primitive derivatives through order `k+1`. The domain can include a flat boundary.
-/

public noncomputable section

open ContinuousAlternatingMap Filter Function Set
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace TauCeti

/-- The degree-one Poincaré homotopy read as a function, with value zero at its centre. -/
def poincarePrimitive (x₀ : E) (α : E → E →L[ℝ] F) (x : E) : F :=
  (constOfIsEmptyLIE ℝ E F (Fin 0)).symm
    (poincareHomotopy x₀ (fun y => ofSubsingletonLIE (0 : Fin 1) (α y)) x)

/-- The normalized primitive vanishes at the centre. -/
@[simp]
theorem poincarePrimitive_self (x₀ : E) (α : E → E →L[ℝ] F) :
    poincarePrimitive x₀ α x₀ = 0 := by simp [poincarePrimitive]

/-- The difference of normalized primitives is bounded by the length of the radial segment
times a bound for the difference of the forms along that segment. -/
theorem norm_poincarePrimitive_sub_le {x₀ x : E} {α β : E → E →L[ℝ] F} {B : ℝ}
    (hα : ContinuousOn α (segment ℝ x₀ x)) (hβ : ContinuousOn β (segment ℝ x₀ x))
    (h : ∀ y ∈ segment ℝ x₀ x, ‖α y - β y‖ ≤ B) :
    ‖poincarePrimitive x₀ α x - poincarePrimitive x₀ β x‖ ≤ B * ‖x - x₀‖ := by
  let e : (E →L[ℝ] F) ≃ₗᵢ[ℝ] (E [⋀^Fin 1]→L[ℝ] F) := ofSubsingletonLIE (0 : Fin 1)
  let a := fun y => e (α y)
  let b := fun y => e (β y)
  have ha : ContinuousOn a (segment ℝ x₀ x) := e.continuous.comp_continuousOn hα
  have hb : ContinuousOn b (segment ℝ x₀ x) := e.continuous.comp_continuousOn hβ
  have hab : (fun y => e (α y - β y)) = a + (-1 : ℝ) • b := by
    funext y
    simp [a, b, sub_eq_add_neg]
  have hbnd : ∀ y ∈ segment ℝ x₀ x, ‖(a + (-1 : ℝ) • b) y‖ ≤ B := by
    rw [← hab]
    simpa only [LinearIsometryEquiv.norm_map] using h
  have hnorm := norm_poincareHomotopy_le hbnd
  rw [poincareHomotopy_add_apply ha (hb.const_smul _), poincareHomotopy_smul] at hnorm
  rw [poincarePrimitive, poincarePrimitive, ← map_sub, LinearIsometryEquiv.norm_map]
  simpa only [neg_one_smul, Pi.neg_apply, sub_eq_add_neg, Nat.cast_zero, zero_add, div_one,
    a, b, e] using hnorm

end TauCeti

namespace Convex

open TauCeti

variable {s : Set E} {x₀ : E} {α : E → E →L[ℝ] F}

/-- The function-valued Poincaré primitive inherits the regularity of its one-form. -/
theorem contDiffOn_poincarePrimitive {n : ℕ∞} (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    (hx₀ : x₀ ∈ s) (hα : ContDiffOn ℝ n α s) :
    ContDiffOn ℝ n (poincarePrimitive x₀ α) s :=
  (constOfIsEmptyLIE ℝ E F (Fin 0)).symm.contDiff.comp_contDiffOn
    (hs.contDiffOn_poincareHomotopy hsu hx₀
      ((ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).contDiff.comp_contDiffOn hα))

variable [CompleteSpace F]

/-- For a closed one-form the derivative of the normalized primitive within the convex domain
is the original form, including at points on its boundary. -/
theorem fderivWithin_poincarePrimitive (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) (hx₀ : x₀ ∈ s)
    (hα : ContDiffOn ℝ 1 α s)
    (hclosed : ∀ x ∈ s, extDerivWithin (fun y => ofSubsingletonLIE (0 : Fin 1) (α y)) s x = 0)
    {x : E} (hx : x ∈ s) :
    fderivWithin ℝ (poincarePrimitive x₀ α) s x = α x := by
  let e : (E →L[ℝ] F) ≃ₗᵢ[ℝ] (E [⋀^Fin 1]→L[ℝ] F) := ofSubsingletonLIE (0 : Fin 1)
  let a := fun y => e (α y)
  have hP : poincareHomotopy x₀ a =
      fun y => constOfIsEmpty ℝ E (Fin 0) (poincarePrimitive x₀ α y) :=
    funext fun y => ((constOfIsEmptyLIE ℝ E F (Fin 0)).apply_symm_apply _).symm
  have hd := hs.extDerivWithin_poincareHomotopy hsu hx₀
    (e.contDiff.comp_contDiffOn hα : ContDiffOn ℝ 1 a s) hclosed hx
  change extDerivWithin (poincareHomotopy x₀ a) s x = a x at hd
  rw [hP, extDerivWithin_constOfIsEmpty _ (hsu x hx)] at hd
  exact e.injective hd

/-- Closedness gives one more derivative of the normalized primitive on the convex domain. -/
theorem contDiffOn_succ_poincarePrimitive {n : ℕ∞} (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    (hx₀ : x₀ ∈ s) (hn : 1 ≤ n) (hα : ContDiffOn ℝ n α s)
    (hclosed : ∀ x ∈ s, extDerivWithin (fun y => ofSubsingletonLIE (0 : Fin 1) (α y)) s x = 0) :
    ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (poincarePrimitive x₀ α) s := by
  have hα₁ : ContDiffOn ℝ 1 α s := hα.of_le (by exact_mod_cast hn)
  refine (contDiffOn_succ_iff_fderivWithin hsu).2 ⟨
    (hs.contDiffOn_poincarePrimitive hsu hx₀ hα₁).differentiableOn one_ne_zero, ?_, ?_⟩
  · simp
  · exact hα.congr fun _ hy => hs.fderivWithin_poincarePrimitive hsu hx₀ hα₁ hclosed hy

end Convex

namespace Convex

open TauCeti

variable {s : Set E} {x₀ : E} {ι : Type*} {l : Filter ι}
  {α : ι → E → E →L[ℝ] F} {α₀ : E → E →L[ℝ] F}

/-- Uniform convergence of one-forms on a bounded convex set implies uniform convergence of the
normalized primitive values on that set. -/
theorem tendstoUniformlyOn_poincarePrimitive (hs : Convex ℝ s) (hx₀ : x₀ ∈ s)
    {R : ℝ} (hR : ∀ x ∈ s, ‖x - x₀‖ ≤ R)
    (hα : ∀ᶠ i in l, ContinuousOn (α i) s) (hα₀ : ContinuousOn α₀ s)
    (hconv : TendstoUniformlyOn α α₀ l s) :
    TendstoUniformlyOn (fun i => poincarePrimitive x₀ (α i)) (poincarePrimitive x₀ α₀) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  let M := max R 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let δ := ε / 2 / M
  have hδ : 0 < δ := div_pos (half_pos hε) hM
  filter_upwards [hα, hconv δ hδ] with i hi hiδ x hx
  have hseg := hs.segment_subset hx₀ hx
  rw [dist_eq_norm]
  calc ‖poincarePrimitive x₀ α₀ x - poincarePrimitive x₀ (α i) x‖
      ≤ δ * ‖x - x₀‖ :=
        norm_poincarePrimitive_sub_le (hα₀.mono hseg) (hi.mono hseg) fun y hy => by
          simpa only [dist_eq_norm] using (hiδ y (hseg hy)).le
    _ ≤ δ * M :=
      mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left _ _)) hδ.le
    _ = ε / 2 := div_mul_cancel₀ _ hM.ne'
    _ < ε := half_lt_self hε

variable [CompleteSpace F]

/-- The positive-order derivative of the primitive is the derivative of the form one order
lower, under the canonical currying isometry. -/
theorem iteratedFDerivWithin_succ_poincarePrimitive (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    (hx₀ : x₀ ∈ s) (hα₀ : ContDiffOn ℝ 1 α₀ s)
    (hclosed : ∀ x ∈ s, extDerivWithin (fun y => ofSubsingletonLIE (0 : Fin 1) (α₀ y)) s x = 0)
    {k : ℕ} {x : E} (hx : x ∈ s) :
    iteratedFDerivWithin ℝ (k + 1) (poincarePrimitive x₀ α₀) s x =
      (continuousMultilinearCurryRightEquiv' ℝ k E F).symm
        (iteratedFDerivWithin ℝ k α₀ s x) := by
  rw [iteratedFDerivWithin_succ_eq_comp_right hsu hx, comp_apply,
    iteratedFDerivWithin_congr
      (fun _ hy => hs.fderivWithin_poincarePrimitive hsu hx₀ hα₀ hclosed hy) hx]

/-- Uniform convergence of the order-`k` derivatives of closed one-forms implies uniform
convergence of the order-`k+1` derivatives of their normalized primitives. All derivatives
are within the common convex set and include its boundary points. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_succ_poincarePrimitive
    (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) (hx₀ : x₀ ∈ s)
    (hα : ∀ᶠ i in l, ContDiffOn ℝ 1 (α i) s ∧
      ∀ x ∈ s, extDerivWithin (fun y => ofSubsingletonLIE (0 : Fin 1) (α i y)) s x = 0)
    (hα₀ : ContDiffOn ℝ 1 α₀ s)
    (hclosed₀ : ∀ x ∈ s, extDerivWithin (fun y => ofSubsingletonLIE (0 : Fin 1) (α₀ y)) s x = 0)
    {k : ℕ}
    (hconv : TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (α i) s)
      (iteratedFDerivWithin ℝ k α₀ s) l s) :
    TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ (k + 1) (poincarePrimitive x₀ (α i)) s)
      (iteratedFDerivWithin ℝ (k + 1) (poincarePrimitive x₀ α₀) s) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  filter_upwards [hα, hconv ε hε] with i ⟨hi, hclosed⟩ hnear x hx
  rw [hs.iteratedFDerivWithin_succ_poincarePrimitive hsu hx₀ hα₀ hclosed₀ hx,
    hs.iteratedFDerivWithin_succ_poincarePrimitive hsu hx₀ hi hclosed hx,
    LinearIsometryEquiv.dist_map]
  exact hnear x hx

end Convex
