/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Even reflection of `Lᵖ` classes across a hyperplane

Let `H = {x | a < x.fst}` be the open half-space `TauCeti.normalHalfSpace a` of the Euclidean
product `ℝ × E`, and `ρ (t, y) = (2a - t, y)` the reflection `TauCeti.normalReflection` in its
boundary hyperplane. The even reflection of a function `u` on `H` is `u` on `H` and `u ∘ ρ` on the
other side. As an operator on classes it is the bounded linear map

`TauCeti.extendByReflectionLp 𝕜 a : Lᵖ(H; X) →L[𝕜] Lᵖ(ℝ × E; X)`,

a right inverse of restriction to `H` with norm at most `2`, defined for every `1 ≤ p ≤ ∞` and
every normed additive commutative group `X` of values with a bounded `𝕜`-module action.

## Main declarations

* `TauCeti.extendByReflectionLp`: the even reflection `Lᵖ(H) → Lᵖ(ℝ × E)`, with its value
  `TauCeti.coeFn_extendByReflectionLp`, the right-inverse property
  `TauCeti.coeFn_extendByReflectionLp_restrict` and the bound
  `TauCeti.norm_extendByReflectionLp_le`.

## Implementation notes

The construction, extension by zero followed by adding the composite with `ρ`, follows two
existing formalizations in Tau Ceti: the odd extension `oddExtensionL` (with its value
`oddExtensionL_ae`) in `TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Resolvent`, which
subtracts the composite instead and maps real `Lᵖ` classes into `Lᵖ` of the top open set, and the
even reflection of functions underlying `TauCeti.W1p.extendByReflectionL` in
`TauCeti.Analysis.Sobolev.Trace.Extension`, which acts on `W^{1,p}` rather than on `Lᵖ`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Pointwise

variable [AddZeroClass X]

/-- The even reflection of `f` takes the value `f x` at a point `x` of the half-space. -/
theorem indicator_add_indicator_normalReflection_of_mem {a : ℝ}
    {f : WithLp 2 (ℝ × E) → X} {x : WithLp 2 (ℝ × E)} (hx : x ∈ normalHalfSpace (E := E) a) :
    (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x +
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
          (normalReflection E a x) = f x := by
  rw [indicator_of_mem hx, indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx),
    add_zero]

/-- The even reflection of `f` takes the value `f (ρ x)` at a point `x` with `x.fst < a`. -/
theorem indicator_add_indicator_normalReflection_of_fst_lt {a : ℝ}
    {f : WithLp 2 (ℝ × E) → X} {x : WithLp 2 (ℝ × E)} (hx : x.fst < a) :
    (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x +
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
          (normalReflection E a x) = f (normalReflection E a x) := by
  rw [indicator_of_notMem (fun h ↦ ((mem_normalHalfSpace a x).1 h).not_gt hx),
    indicator_of_mem ((normalReflection_mem_normalHalfSpace_iff a x).2 hx), zero_add]

end Pointwise

section Operator

variable [NormedAddCommGroup X] [MeasurableSpace E] [BorelSpace E] (𝕜 : Type*) [NormedRing 𝕜]
  [Module 𝕜 X]
  [IsBoundedSMul 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Even reflection across a hyperplane**, from `Lᵖ` of the half-space
`H = TauCeti.normalHalfSpace a` to `Lᵖ` of the whole space: a class `u` on `H` is sent to the
class equal to `u` on `H` and to `u ∘ ρ` on the other side, `ρ` being the reflection
`TauCeti.normalReflection` in `{a} × E`. It is the extension by zero of `u` plus its composite
with `ρ` (`TauCeti.extendByReflectionLp_apply`). -/
def extendByReflectionLp (a : ℝ) :
    Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))) →L[𝕜]
      Lp X p (volume : Measure (WithLp 2 (ℝ × E))) :=
  (ContinuousLinearMap.id 𝕜 (Lp X p (volume : Measure (WithLp 2 (ℝ × E)))) +
      (Lp.compMeasurePreservingₗᵢ 𝕜 (normalReflection E a)
        (measurePreserving_normalReflection a)).toContinuousLinearMap).comp
    (extendByZeroRestrict 𝕜 volume
      (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet).toContinuousLinearMap

/-- The even reflection is the extension by zero plus its composite with the reflection. -/
theorem extendByReflectionLp_apply (a : ℝ)
    (u : Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))) :
    extendByReflectionLp 𝕜 a u =
      extendByZeroRestrict 𝕜 volume
          (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet u +
        Lp.compMeasurePreservingₗᵢ 𝕜 (normalReflection E a) (measurePreserving_normalReflection a)
          (extendByZeroRestrict 𝕜 volume
            (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet u) :=
  (rfl)

/-- The even reflection of `u` is `u` on the half-space and `u ∘ ρ` on the other side, almost
everywhere. -/
theorem coeFn_extendByReflectionLp (a : ℝ)
    (u : Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))) :
    extendByReflectionLp 𝕜 a u =ᵐ[volume] fun x ↦
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator u x +
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator u
          (normalReflection E a x) := by
  have hρ := measurePreserving_normalReflection (E := E) a
  have hZ := coeFn_extendByZeroRestrict 𝕜
    (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet u
  rw [extendByReflectionLp_apply]
  exact Lp.coeFn_add_ae_eq_of_ae_eq hZ
    ((Lp.coeFn_compMeasurePreserving _ hρ).trans (hρ.quasiMeasurePreserving.ae_eq_comp hZ))

/-- **The even reflection extends.** On the half-space, the even reflection of `u` is `u`
almost everywhere: it is a right inverse of restriction. -/
theorem coeFn_extendByReflectionLp_restrict (a : ℝ)
    (u : Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))) :
    extendByReflectionLp 𝕜 a u =ᵐ[volume.restrict (normalHalfSpace (E := E) a : Set _)] u := by
  have hH := (normalHalfSpace (E := E) a).isOpen.measurableSet
  filter_upwards [ae_restrict_of_ae (coeFn_extendByReflectionLp 𝕜 a u), ae_restrict_mem hH]
    with x h hx
  rw [h, indicator_add_indicator_normalReflection_of_mem hx]

/-- The even reflection at most doubles the `Lᵖ` norm. -/
theorem norm_extendByReflectionLp_le (a : ℝ)
    (u : Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))) :
    ‖extendByReflectionLp 𝕜 a u‖ ≤ 2 * ‖u‖ := by
  rw [extendByReflectionLp_apply]
  refine (norm_add_le _ _).trans_eq ?_
  simp only [LinearIsometry.norm_map, two_mul]

end Operator

end TauCeti
