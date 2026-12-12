/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Topology.Algebra.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Interior products of rough differential forms

Insertion of a vector field into the first slot lowers the degree of a bundle-valued form by
one and squares to zero without further continuity assumptions on the coefficient fibres.
Additivity in the field and the form requires `ContinuousAdd` on each fibre, scalar laws require
`ContinuousConstSMul ℝ`, and anticommutation requires `IsTopologicalAddGroup`.
Pullback commutes with insertion of related fields, also within arbitrary sets.
These operations provide the algebraic input for Cartan's calculus and contraction of volume forms.
We use Mathlib's `AlternatingMap.curryLeft` and retain continuity of the remaining variables.
This works for arbitrary topological coefficient fibres without choosing fibre norms. For fixed
normed coefficients on the model space it agrees with `ContinuousAlternatingMap.curryLeft`, and
in the chart at a point it is `curryLeft` of the coordinate expressions of the form and the field.
Consequently the interior product of a differentiable field and a differentiable form is a
differentiable form, and that of a `C^n` field and a `C^n` form is a `C^n` form.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 14.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] {k : ℕ}

/-- Insert a vector field into the first slot of a rough bundle-valued form. The value bundle
is unchanged, and no regularity of the field or the form in the base point is required. -/
def bundleInterior (X : (x : M) → TangentSpace I x)
    (ω : RoughBundleForm I M V (k + 1)) : RoughBundleForm I M V k :=
  fun x ↦ { (ω x).toAlternatingMap.curryLeft (X x) with
    cont := (ω x).cont.comp (by
      apply continuous_pi
      intro i
      cases i using Fin.cases <;> fun_prop) }

/-- Interior product is insertion into the first slot. -/
@[simp]
theorem bundleInterior_apply (X : (x : M) → TangentSpace I x)
    (ω : RoughBundleForm I M V (k + 1)) (x : M) (v : Fin k → TangentSpace I x) :
    bundleInterior X ω x v = ω x (Matrix.vecCons (X x) v) := (rfl)

/-- At a point, insertion is the topological continuous currying operation. -/
theorem bundleInterior_apply_eq_curryLeftTopological
    [∀ x, ContinuousAdd (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
    (X : (x : M) → TangentSpace I x) (ω : RoughBundleForm I M V (k + 1)) (x : M) :
    bundleInterior X ω x = (ω x).curryLeftTopological (X x) := by
  ext v
  simp only [bundleInterior_apply, ContinuousAlternatingMap.curryLeftTopological_apply_apply]

/-- Insertion of the zero field vanishes. -/
@[simp]
theorem bundleInterior_zero_field (ω : RoughBundleForm I M V (k + 1)) :
    bundleInterior (0 : (x : M) → TangentSpace I x) ω = 0 := by
  ext x v
  simp only [bundleInterior_apply, Pi.zero_apply]
  exact (ω x).map_coord_zero 0 (by simp)

/-- Insertion into the zero form vanishes. -/
@[simp]
theorem bundleInterior_zero (X : (x : M) → TangentSpace I x) :
    bundleInterior X (0 : RoughBundleForm I M V (k + 1)) = 0 := by
  ext x v
  simp

/-- Interior product is additive in the vector field. -/
@[simp]
theorem bundleInterior_add_field [∀ x, ContinuousAdd (V x)]
    (X Y : (x : M) → TangentSpace I x) (ω : RoughBundleForm I M V (k + 1)) :
    bundleInterior (X + Y) ω = bundleInterior X ω + bundleInterior Y ω := by
  ext x v
  simp only [bundleInterior_apply, Pi.add_apply, add_apply]
  exact (ω x).toAlternatingMap.map_vecCons_add v (X x) (Y x)

/-- Interior product respects pointwise scalar multiplication of the vector field. -/
@[simp]
theorem bundleInterior_smul_field [∀ x, ContinuousConstSMul ℝ (V x)]
    (a : M → ℝ) (X : (x : M) → TangentSpace I x) (ω : RoughBundleForm I M V (k + 1)) :
    bundleInterior (fun x ↦ a x • X x) ω = fun x ↦ a x • bundleInterior X ω x := by
  ext x v
  simp only [bundleInterior_apply, smul_apply]
  exact (ω x).toAlternatingMap.map_vecCons_smul v (a x) (X x)

/-- Interior product is additive in the form. -/
@[simp]
theorem bundleInterior_add [∀ x, ContinuousAdd (V x)]
    (X : (x : M) → TangentSpace I x) (ω η : RoughBundleForm I M V (k + 1)) :
    bundleInterior X (ω + η) = bundleInterior X ω + bundleInterior X η := by
  ext x v
  simp

/-- Interior product respects pointwise scalar multiplication of the form. -/
@[simp]
theorem bundleInterior_smul [∀ x, ContinuousConstSMul ℝ (V x)]
    (a : M → ℝ) (X : (x : M) → TangentSpace I x) (ω : RoughBundleForm I M V (k + 1)) :
    bundleInterior X (fun x ↦ a x • ω x) = fun x ↦ a x • bundleInterior X ω x := by
  ext x v
  simp

/-- Inserting the same field twice gives zero. -/
@[simp]
theorem bundleInterior_self (X : (x : M) → TangentSpace I x)
    (ω : RoughBundleForm I M V (k + 2)) :
    bundleInterior X (bundleInterior X ω) = 0 := by
  ext x v
  simp only [bundleInterior_apply, Pi.zero_apply]
  exact (ω x).map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one

/-- Interior products by two vector fields anticommute. -/
theorem bundleInterior_swap [∀ x, IsTopologicalAddGroup (V x)]
    (X Y : (x : M) → TangentSpace I x) (ω : RoughBundleForm I M V (k + 2)) :
    bundleInterior X (bundleInterior Y ω) = -bundleInterior Y (bundleInterior X ω) := by
  ext x v
  simpa only [bundleInterior_apply, Pi.neg_apply, neg_apply,
    Matrix.cons_cons_comp_swap_zero_one, ContinuousAlternatingMap.coe_toAlternatingMap] using
    (ω x).map_swap (Matrix.vecCons (X x) (Matrix.vecCons (Y x) v)) Fin.zero_ne_one

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  {W : M' → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)]
  [∀ y, TopologicalSpace (W y)]

/-- Within-set pullback commutes with insertion of fields related by the within-set derivative
at the specified point. No differentiability hypothesis is needed beyond this equality. -/
theorem bundleMpullbackWithin_interior_at (f : M → M') (s : Set M)
    (X : (x : M) → TangentSpace I x) (Y : (y : M') → TangentSpace I' y)
    (ω : RoughBundleForm I' M' W (k + 1)) {x : M}
    (hXY : mfderivWithin I I' f s x (X x) = Y (f x)) :
    bundleMpullbackWithin I I' f s (bundleInterior Y ω) x =
      bundleInterior X (bundleMpullbackWithin I I' f s ω) x := by
  ext v
  simp only [bundleMpullbackWithin_apply, bundleInterior_apply]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [hXY]

/-- Pullback commutes with insertion of fields related by the derivative at a point. -/
theorem bundleMpullback_interior_at (f : M → M')
    (X : (x : M) → TangentSpace I x) (Y : (y : M') → TangentSpace I' y)
    (ω : RoughBundleForm I' M' W (k + 1)) {x : M}
    (hXY : mfderiv I I' f x (X x) = Y (f x)) :
    bundleMpullback I I' f (bundleInterior Y ω) x =
      bundleInterior X (bundleMpullback I I' f ω) x := by
  simpa only [mfderivWithin_univ, bundleMpullbackWithin_univ] using
    bundleMpullbackWithin_interior_at f Set.univ X Y ω (x := x)
      (by simpa only [mfderivWithin_univ] using hXY)

/-- Within-set pullback commutes with interior products of related fields. -/
theorem bundleMpullbackWithin_interior (f : M → M') (s : Set M)
    (X : (x : M) → TangentSpace I x) (Y : (y : M') → TangentSpace I' y)
    (ω : RoughBundleForm I' M' W (k + 1))
    (hXY : ∀ x, mfderivWithin I I' f s x (X x) = Y (f x)) :
    bundleMpullbackWithin I I' f s (bundleInterior Y ω) =
      bundleInterior X (bundleMpullbackWithin I I' f s ω) :=
  funext fun x ↦ bundleMpullbackWithin_interior_at f s X Y ω (hXY x)

/-- Pullback commutes with interior products of related fields. -/
theorem bundleMpullback_interior (f : M → M')
    (X : (x : M) → TangentSpace I x) (Y : (y : M') → TangentSpace I' y)
    (ω : RoughBundleForm I' M' W (k + 1))
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) :
    bundleMpullback I I' f (bundleInterior Y ω) =
      bundleInterior X (bundleMpullback I I' f ω) :=
  funext fun x ↦ bundleMpullback_interior_at f X Y ω (hXY x)

end Pullback

section FixedCoefficients

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The interior product of a vector field with a fixed-coefficient form. -/
def RoughForm.interior (X : (x : M) → TangentSpace I x)
    (ω : RoughForm I M F (k + 1)) : RoughForm I M F k :=
  bundleInterior X ω

/-- The fixed-coefficient interior product is the corresponding bundle-valued insertion. -/
theorem RoughForm.interior_def (X : (x : M) → TangentSpace I x)
    (ω : RoughForm I M F (k + 1)) : ω.interior X = bundleInterior X ω := (rfl)

/-- Evaluation of the interior product is insertion into the first slot. -/
@[simp]
theorem RoughForm.interior_apply (X : (x : M) → TangentSpace I x)
    (ω : RoughForm I M F (k + 1)) (x : M) (v : Fin k → TangentSpace I x) :
    ω.interior X x v = ω x (Matrix.vecCons (X x) v) := (rfl)

/-- The interior product of a form with a vector field is supported in the topological support
of the vector field. -/
theorem RoughForm.tsupport_interior_subset (ω : RoughForm I M F (k + 1))
    (X : (x : M) → TangentSpace I x) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (ω.interior X) ⊆
      tsupport (α := E) X := by
  refine closure_mono fun x hx ↦ Function.mem_support.2 fun h ↦ hx ?_
  ext v
  simp only [RoughForm.interior_apply, h]
  exact (ω x).map_coord_zero 0 rfl

/-- The interior product of a form is supported in the topological support of the form. -/
theorem RoughForm.tsupport_interior_subset_form (X : (x : M) → TangentSpace I x)
    (ω : RoughForm I M F (k + 1)) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (ω.interior X) ⊆
      _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] F) ω :=
  closure_mono fun x hx hω ↦ hx (by ext v; rw [RoughForm.interior_apply, hω]; rfl)

/-- Compact support is preserved by the interior product with any vector field. -/
theorem RoughForm.isCompact_tsupport_interior (X : (x : M) → TangentSpace I x)
    {ω : RoughForm I M F (k + 1)}
    (hω : IsCompact (_root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] F) ω)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (ω.interior X)) :=
  hω.of_isClosed_subset (_root_.isClosed_tsupport (α := E [⋀^Fin _]→L[ℝ] F) _)
    (ω.tsupport_interior_subset_form X)

/-- Insertion of the zero field vanishes. -/
@[simp]
theorem RoughForm.interior_zero_field (ω : RoughForm I M F (k + 1)) :
    ω.interior (0 : (x : M) → TangentSpace I x) = 0 :=
  bundleInterior_zero_field ω

/-- The interior product of the zero form vanishes. -/
@[simp]
theorem RoughForm.interior_zero (X : (x : M) → TangentSpace I x) :
    (0 : RoughForm I M F (k + 1)).interior X = 0 :=
  bundleInterior_zero X

/-- Interior product is additive in the vector field. -/
@[simp]
theorem RoughForm.interior_add_field [ContinuousAdd F]
    (X Y : (x : M) → TangentSpace I x) (ω : RoughForm I M F (k + 1)) :
    ω.interior (X + Y) = ω.interior X + ω.interior Y :=
  bundleInterior_add_field X Y ω

/-- Interior product is subtractive in the vector field. -/
@[simp]
theorem RoughForm.interior_sub_field [IsTopologicalAddGroup F]
    (X Y : (x : M) → TangentSpace I x) (ω : RoughForm I M F (k + 1)) :
    ω.interior (X - Y) = ω.interior X - ω.interior Y := by
  ext x v
  exact (ω x).map_vecCons_sub (X x) (Y x) v

/-- Interior product respects pointwise scalar multiplication of the vector field. -/
@[simp]
theorem RoughForm.interior_smul_field [ContinuousConstSMul ℝ F]
    (a : M → ℝ) (X : (x : M) → TangentSpace I x) (ω : RoughForm I M F (k + 1)) :
    ω.interior (fun x ↦ a x • X x) = fun x ↦ a x • ω.interior X x :=
  bundleInterior_smul_field a X ω

/-- Interior product distributes over addition of forms. -/
@[simp]
theorem RoughForm.interior_add [ContinuousAdd F]
    (X : (x : M) → TangentSpace I x) (ω η : RoughForm I M F (k + 1)) :
    (ω + η).interior X = ω.interior X + η.interior X :=
  bundleInterior_add X ω η

/-- Interior product respects pointwise scalar multiplication of the form. -/
@[simp]
theorem RoughForm.interior_smul_pointwise [ContinuousConstSMul ℝ F]
    (a : M → ℝ) (X : (x : M) → TangentSpace I x) (ω : RoughForm I M F (k + 1)) :
    RoughForm.interior X (fun x ↦ a x • ω x) = fun x ↦ a x • ω.interior X x :=
  bundleInterior_smul a X ω

/-- Interior product commutes with constant scalar multiplication of forms. -/
@[simp]
theorem RoughForm.interior_smul [ContinuousConstSMul ℝ F]
    (c : ℝ) (X : (x : M) → TangentSpace I x) (ω : RoughForm I M F (k + 1)) :
    (c • ω).interior X = c • ω.interior X :=
  bundleInterior_smul (fun _ ↦ c) X ω

/-- Inserting the same field twice gives zero. -/
@[simp]
theorem RoughForm.interior_self (X : (x : M) → TangentSpace I x)
    (ω : RoughForm I M F (k + 2)) : (ω.interior X).interior X = 0 :=
  bundleInterior_self X ω

/-- A form vanishes on a field into which it was obtained by insertion: if `ι_X ω = α`, then
`ι_X α = ω(X, X, ...) = 0`. For a one-form `α` and `ω = dα` this says that a primitive vanishes
on its Liouville field. -/
theorem RoughForm.interior_eq_zero_of_interior_eq {ω : RoughForm I M F (k + 2)}
    {α : RoughForm I M F (k + 1)} {X : (x : M) → TangentSpace I x} (h : ω.interior X = α) :
    α.interior X = 0 := by
  rw [← h]
  exact RoughForm.interior_self X ω

/-- Pointwise form of `RoughForm.interior_eq_zero_of_interior_eq` for one-forms: if `ι_X ω = α`
for a two-form `ω`, then `α_y(X_y) = 0` at every point `y`. -/
theorem RoughForm.apply_eq_zero_of_interior_eq {ω : RoughForm I M F 2} {α : RoughForm I M F 1}
    {X : (x : M) → TangentSpace I x} (h : ω.interior X = α) (y : M) : α y ![X y] = 0 := by
  have h0 := congrArg (fun β : RoughForm I M F 0 ↦ β y ![])
    (RoughForm.interior_eq_zero_of_interior_eq h)
  simpa only [RoughForm.interior_apply, Pi.zero_apply, FunLike.coe_zero] using h0

/-- The interior product of a vector field `X` with a two-form `ω` vanishes exactly when
`ω_x(X_x, w) = 0` for every point `x` and every tangent vector `w`. -/
theorem RoughForm.interior_eq_zero_iff {ω : RoughForm I M F 2} {X : (x : M) → TangentSpace I x} :
    ω.interior X = 0 ↔ ∀ x w, ω x ![X x, w] = 0 := by
  refine ⟨fun h x w ↦ by simpa using congrArg (fun β : RoughForm I M F 1 ↦ β x ![w]) h,
    fun h ↦ funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, funext fun i ↦ by fin_cases i; rfl⟩
  simpa using h x w

/-- Interior products by two vector fields anticommute. -/
theorem RoughForm.interior_swap [IsTopologicalAddGroup F]
    (X Y : (x : M) → TangentSpace I x) (ω : RoughForm I M F (k + 2)) :
    (ω.interior Y).interior X = -(ω.interior X).interior Y :=
  bundleInterior_swap X Y ω

/-- Within-set pullback of a fixed-coefficient interior product, for fields related at a point. -/
theorem mpullbackWithin_interior_at [ContinuousAdd F] [ContinuousConstSMul ℝ F] {E' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
    (f : M → M') (s : Set M) (X : (x : M) → TangentSpace I x)
    (Y : (y : M') → TangentSpace I' y) (ω : RoughForm I' M' F (k + 1)) {x : M}
    (hXY : mfderivWithin I I' f s x (X x) = Y (f x)) :
    mpullbackWithin I I' f s (ω.interior Y) x =
      (mpullbackWithin I I' f s ω).interior X x := by
  ext v
  simpa only [mpullbackWithin_apply, RoughForm.interior_apply,
    bundleMpullbackWithin_apply, bundleInterior_apply] using
    congrArg (fun η ↦ η v) (bundleMpullbackWithin_interior_at f s X Y ω hXY)

/-- Pullback of a fixed-coefficient interior product, for fields related at a point. -/
theorem mpullback_interior_at [ContinuousAdd F] [ContinuousConstSMul ℝ F] {E' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
    (f : M → M') (X : (x : M) → TangentSpace I x)
    (Y : (y : M') → TangentSpace I' y) (ω : RoughForm I' M' F (k + 1)) {x : M}
    (hXY : mfderiv I I' f x (X x) = Y (f x)) :
    mpullback I I' f (ω.interior Y) x = (mpullback I I' f ω).interior X x := by
  ext v
  simpa only [mpullback_apply, RoughForm.interior_apply,
    bundleMpullback_apply, bundleInterior_apply] using
    congrArg (fun η ↦ η v) (bundleMpullback_interior_at f X Y ω hXY)

/-- Within-set pullback of a fixed-coefficient interior product, for related fields. -/
theorem mpullbackWithin_interior [ContinuousAdd F] [ContinuousConstSMul ℝ F] {E' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
    (f : M → M') (s : Set M) (X : (x : M) → TangentSpace I x)
    (Y : (y : M') → TangentSpace I' y) (ω : RoughForm I' M' F (k + 1))
    (hXY : ∀ x, mfderivWithin I I' f s x (X x) = Y (f x)) :
    mpullbackWithin I I' f s (ω.interior Y) = (mpullbackWithin I I' f s ω).interior X :=
  funext fun x ↦ mpullbackWithin_interior_at f s X Y ω (hXY x)

/-- Pullback of a fixed-coefficient interior product, for related fields. -/
theorem mpullback_interior [ContinuousAdd F] [ContinuousConstSMul ℝ F] {E' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
    (f : M → M') (X : (x : M) → TangentSpace I x)
    (Y : (y : M') → TangentSpace I' y) (ω : RoughForm I' M' F (k + 1))
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) :
    mpullback I I' f (ω.interior Y) = (mpullback I I' f ω).interior X :=
  funext fun x ↦ mpullback_interior_at f X Y ω (hXY x)

/-- For normed coefficients, the interior product at a point is Mathlib's continuous currying
operation applied to the value of the form. -/
theorem RoughForm.interior_apply_eq_curryLeft {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (X : (x : M) → TangentSpace I x) (ω : RoughForm I M F (k + 1)) (x : M) :
    ω.interior X x = ContinuousAlternatingMap.curryLeft (E := E) (ω x) (X x) := by
  ext v
  -- Tangent spaces identify definitionally with `E`; both currying operations insert into the
  -- same first slot, and their continuity proofs are propositionally irrelevant.
  rfl

/-- On the model space, the interior product is Mathlib's continuous currying operation. -/
theorem RoughForm.interior_modelSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : E → E) (ω : RoughForm 𝓘(ℝ, E) E F (k + 1)) :
    ω.interior X = fun x ↦ ContinuousAlternatingMap.curryLeft (E := E) (ω x) (X x) :=
  funext (RoughForm.interior_apply_eq_curryLeft X ω)

/-- In the chart at `x`, the interior product of a form with a vector field is the interior
product of the coordinate expressions of the form and of the field. -/
theorem RoughForm.inChartAt_interior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [IsManifold I 1 M] (X : (x : M) → TangentSpace I x) (ω : RoughForm I M F (k + 1)) {x : M}
    {z : E} (hz : z ∈ (extChartAt I x).target) :
    (ω.interior X).inChartAt x z =
      (ω.inChartAt x z).curryLeft
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm X (Set.range I) z) := by
  ext v
  refine Eq.trans ?_ (ContinuousAlternatingMap.curryLeft_apply_apply _ _ _).symm
  rw [inChartAt_apply, inChartAt_apply, interior_apply]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
    -- the chart derivative undoes the inverse-chart pullback on the chart target
    simp only [Matrix.cons_val_zero, VectorField.mpullbackWithin_apply]
    exact ((isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse _).symm
  | succ i => rfl

/-- The interior product of a vector field and a fixed-coefficient form, both differentiable at a
point, is a section of the alternating bundle differentiable at that point. -/
theorem RoughForm.mdifferentiableAt_interior {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [IsManifold I 1 M] {X : (x : M) → TangentSpace I x}
    {ω : RoughForm I M F (k + 1)} {x : M}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hω : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (ω y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (ω.interior X y)) x := by
  refine mdifferentiableAt_form_of_differentiableWithinAt_inChartAt_self ?_
  -- In the chart at `x`, the interior product is `curryLeft` of the two coordinate expressions.
  have hω' := ω.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hω
  have hX' := (hX.mdifferentiableWithinAt (s := Set.univ)
    ).differentiableWithinAt_mpullbackWithin_extChartAt_symm
  simp only [Set.preimage_univ, Set.univ_inter] at hX'
  refine (((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := k)
    ).toContinuousLinearMap.differentiableAt.comp_differentiableWithinAt _ hω').clm_apply
      hX').congr_of_eventuallyEq ?_ (RoughForm.inChartAt_interior X ω (mem_extChartAt_target x))
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
  exact RoughForm.inChartAt_interior X ω hz

/-- The interior product of a vector field and a fixed-coefficient form, both `C^n` at a point, is
a section of the alternating bundle which is `C^n` at that point. -/
theorem RoughForm.contMDiffAt_interior {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [IsManifold I 1 M] {n : WithTop ℕ∞} {X : (x : M) → TangentSpace I x}
    {ω : RoughForm I M F (k + 1)} {x : M}
    (hX : ContMDiffAt I I.tangent n (fun y ↦ (X y : TangentBundle I M)) x)
    (hω : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) n
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (ω y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (ω.interior X y)) x := by
  refine contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  -- In the chart at `x`, the interior product is `curryLeft` of the two coordinate expressions.
  have hω' := ω.contDiffWithinAt_range_inChartAt_of_contMDiffAt hω
  have hX' := (hX.contMDiffWithinAt (s := Set.univ)
    ).contDiffWithinAt_mpullbackWithin_extChartAt_symm
  simp only [Set.preimage_univ, Set.univ_inter] at hX'
  refine (((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := k)
    ).toContinuousLinearMap.contDiff.comp_contDiffWithinAt hω').clm_apply
      hX').congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
    exact RoughForm.inChartAt_interior X ω hz
  · exact RoughForm.inChartAt_interior X ω (mem_extChartAt_target x)

/-- The interior product of a `C^n` vector field and a `C^n` fixed-coefficient form is a `C^n`
form. -/
theorem IsSmoothForm.interior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [IsManifold I 1 M] {n : WithTop ℕ∞} {X : (x : M) → TangentSpace I x}
    {ω : RoughForm I M F (k + 1)} (hω : IsSmoothForm I n ω)
    (hX : ContMDiff I I.tangent n (fun y ↦ (X y : TangentBundle I M))) :
    IsSmoothForm I n (ω.interior X) :=
  (isSmoothForm_def n _).mpr fun x ↦
    RoughForm.contMDiffAt_interior (hX x) ((isSmoothForm_def n ω).mp hω x)

end FixedCoefficients

end TauCeti
