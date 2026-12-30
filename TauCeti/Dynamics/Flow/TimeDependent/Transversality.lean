/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Dynamics.Flow.TimeDependent
import TauCeti.Dynamics.Flow.Variational

/-!
# Immersions and transversality under a time-dependent flow

Let `φ` be the flow of a jointly `C¹` time-dependent field on a Banach space `E`, with globally
Lipschitz suspension. The derivatives of the time maps `φ(s, t)` are invertible. So a map `a` into
`E` has an injective derivative at a point if and only if `φ(s, t) ∘ a` does, and transversality of
two maps at a point of incidence can be tested at any time: `φ(s, t) ∘ a` is transverse to `b` if
and only if `a` is transverse to `φ(t, s) ∘ b`.

## Main results

* `TauCeti.injective_fderiv_timeDependentFlow`: the derivatives of the time maps are injective.
* `TauCeti.injective_fderiv_timeDependentFlow_comp_iff`: the flow preserves immersions.
* `TauCeti.range_fderiv_timeDependentFlow_comp_sup_range_fderiv_eq_top_iff`: transversality at one
  time is equivalent to transversality at another.
-/

public section

open Function
open scoped NNReal

namespace TauCeti

variable {A B E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Composing with a surjective map preserves the property that two ranges span. -/
private theorem range_comp_sup_range_comp_eq_top {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E →L[ℝ] F} (hf : Surjective f) {S : A →L[ℝ] E} {T : B →L[ℝ] E}
    (h : S.range ⊔ T.range = ⊤) : (f ∘L S).range ⊔ (f ∘L T).range = ⊤ := by
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, ← Submodule.map_sup, h,
    Submodule.map_top]
  exact LinearMap.range_eq_top.2 hf

variable [CompleteSpace E] {v : ℝ → E → E} {K : ℝ≥0} {a : A → E} {b : B → E}
  (hv : LipschitzWith K (timeDependentSuspension v))
  (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2)

include hvs

/-- The derivative of each time map of the time-dependent flow of a jointly `C¹` field is
injective. -/
theorem injective_fderiv_timeDependentFlow (s t : ℝ) (x : E) :
    Injective (fderiv ℝ (timeDependentFlow v hv s t) x) :=
  LeftInverse.injective (g := fderiv ℝ (timeDependentFlow v hv t s) (timeDependentFlow v hv s t x))
    (DFunLike.congr_fun (fderiv_timeDependentFlow_comp_fderiv_timeDependentFlow hv hvs t s x))

/-- **The flow preserves immersions.** The derivative of `φ(s, t) ∘ a` at a point is injective if
and only if that of `a` is, for the flow `φ` of a jointly `C¹` field. -/
theorem injective_fderiv_timeDependentFlow_comp_iff (s t : ℝ) {x : A}
    (ha : DifferentiableAt ℝ a x) :
    Injective (fderiv ℝ (timeDependentFlow v hv s t ∘ a) x) ↔ Injective (fderiv ℝ a x) := by
  rw [fderiv_comp x (differentiable_timeDependentFlow hv hvs s t _) ha,
    ContinuousLinearMap.coe_comp]
  exact (injective_fderiv_timeDependentFlow hv hvs s t (a x)).of_comp_iff _

/-- If `a` is transverse to `φ(t, s) ∘ b` at a point of incidence, then `φ(s, t) ∘ a` is transverse
to `b` there. -/
private theorem range_fderiv_timeDependentFlow_comp_sup_range_fderiv_eq_top (s t : ℝ) {x : A}
    {y : B} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b y)
    (hab : a x = timeDependentFlow v hv t s (b y))
    (h : (fderiv ℝ a x).range ⊔ (fderiv ℝ (timeDependentFlow v hv t s ∘ b) y).range = ⊤) :
    (fderiv ℝ (timeDependentFlow v hv s t ∘ a) x).range ⊔ (fderiv ℝ b y).range = ⊤ := by
  have hd (s t : ℝ) := differentiable_timeDependentFlow hv hvs s t
  have hb' : fderiv ℝ b y = (fderiv ℝ (timeDependentFlow v hv s t) (a x)).comp
      (fderiv ℝ (timeDependentFlow v hv t s ∘ b) y) := by
    rw [hab, ← comp_apply (f := timeDependentFlow v hv t s) (g := b),
      ← fderiv_comp y (hd s t _) ((hd t s _).comp y hb)]
    exact congrArg (fderiv ℝ · y) (funext fun y ↦ by simp)
  rw [fderiv_comp x (hd s t _) ha, hb']
  exact range_comp_sup_range_comp_eq_top (surjective_fderiv_timeDependentFlow hv hvs s t (a x)) h

/-- **Transversality at a time is transversality at another time.** Let `φ` be the flow of a jointly
`C¹` field and let `a x = φ(t, s) (b y)`. Then `φ(s, t) ∘ a` is transverse to `b` at `(x, y)` if and
only if `a` is transverse to `φ(t, s) ∘ b` there. -/
theorem range_fderiv_timeDependentFlow_comp_sup_range_fderiv_eq_top_iff (s t : ℝ) {x : A} {y : B}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b y)
    (hab : a x = timeDependentFlow v hv t s (b y)) :
    (fderiv ℝ (timeDependentFlow v hv s t ∘ a) x).range ⊔ (fderiv ℝ b y).range = ⊤ ↔
      (fderiv ℝ a x).range ⊔ (fderiv ℝ (timeDependentFlow v hv t s ∘ b) y).range = ⊤ := by
  refine ⟨fun h ↦ ?_, range_fderiv_timeDependentFlow_comp_sup_range_fderiv_eq_top hv hvs s t ha hb
    hab⟩
  rw [sup_comm] at h ⊢
  exact range_fderiv_timeDependentFlow_comp_sup_range_fderiv_eq_top hv hvs t s hb ha
    (by simp [hab]) h

end TauCeti
