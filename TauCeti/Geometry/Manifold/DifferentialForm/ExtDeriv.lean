/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Const
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# The exterior derivative of differential forms on manifolds

A rough form `φ : RoughForm I M F k` with values in a fixed normed space is read in the
preferred extended chart at `x₀` as the flat form `φ.inChartAt x₀ : E → E [⋀^Fin k]→L[ℝ] F`:
its pullback along `(extChartAt I x₀).symm`, with derivatives taken within `range I`. The
exterior derivative `mextDerivWithin φ s x` is Mathlib's flat exterior derivative
`extDerivWithin` of the coordinate expression in the chart at `x` itself, taken within
`(extChartAt I x).symm ⁻¹' s ∩ range I` at the chart point of `x`; tangent vectors at `x` are
read in that same chart. `mextDeriv φ` is the version on the whole manifold. This is the
construction of Mathlib's manifold Lie bracket `VectorField.mlieBracketWithin`, transposed to
forms. Like `mfderiv`, both are total, with junk values where the form is not differentiable;
the real hypotheses are carried by the theorems. Working within `range I` makes the
definition meaningful at boundary and corner points.

The file proves the basic calculus of this operator: locality in the set and in the form,
additivity and homogeneity, agreement with Mathlib's `extDerivWithin` over the model space
`𝓘(ℝ, E)`, and the identification of the exterior derivative of the `0`-form of a function with
the manifold derivative `mvfderivWithin` of the function. Consequently the `0`-form of a
differentiable function is closed exactly when the function is locally constant.

## Main declarations

* `TauCeti.RoughForm.inChartAt`: the coordinate expression of a rough form in a chart.
* `TauCeti.mextDerivWithin`, `TauCeti.mextDeriv`: the exterior derivative of a rough form.
* `TauCeti.mextDerivWithin_congr_of_eventuallyEq`, `TauCeti.mextDerivWithin_congr_set`: locality.
* `TauCeti.mextDerivWithin_add`, `TauCeti.mextDeriv_sum_apply`, `TauCeti.mextDerivWithin_smul`:
  linearity.
* `TauCeti.mextDerivWithin_eq_extDerivWithin`, `TauCeti.mextDeriv_eq_extDeriv`: over the model
  space, the manifold exterior derivative is the flat one.
* `TauCeti.mextDerivWithin_ofFunction`, `TauCeti.mextDeriv_ofFunction`,
  `TauCeti.mextDeriv_ofFunction_apply`: the exterior derivative of a function is its manifold
  derivative.
* `TauCeti.mextDeriv_ofFunction_continuousLinearMap`: on the model space, the exterior
  derivative of a continuous linear map is the associated constant `1`-form.
* `TauCeti.mextDeriv_ofFunction_eq_zero_iff`: the `0`-form of a differentiable function is closed
  exactly when the function is locally constant.
* `TauCeti.mextDeriv_ofFunction_snd_apply`: the differential of the second coordinate of `M × F`
  reads the second coordinate of a tangent vector.
* `TauCeti.mextDeriv_eq_zero_of_finrank_le`: on a manifold of dimension at most `k`, the exterior
  derivative of every `k`-form vanishes.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14.
-/

public section

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-! ### The coordinate expression of a form in a chart -/

namespace RoughForm

/-- The coordinate expression of a rough form in the preferred extended chart at `x₀`: its
pullback along `(extChartAt I x₀).symm`, with the derivative taken within `range I`. At a
chart coordinate `z`, tangent vectors at `(extChartAt I x₀).symm z` are thus fed to the form in
the coordinates of the chart at `x₀`. Outside the chart target the value is junk. -/
def inChartAt (φ : RoughForm I M F k) (x₀ : M) : E → E [⋀^Fin k]→L[ℝ] F :=
  bundleMpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) φ

theorem inChartAt_apply (φ : RoughForm I M F k) (x₀ : M) (z : E) (v : Fin k → E) :
    φ.inChartAt x₀ z v =
      φ ((extChartAt I x₀).symm z)
        (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z (v i)) :=
  bundleMpullbackWithin_apply _ _ φ z v

@[simp]
theorem inChartAt_zero (x₀ : M) : (0 : RoughForm I M F k).inChartAt x₀ = 0 :=
  bundleMpullbackWithin_zero _ _

@[simp]
theorem inChartAt_add (φ η : RoughForm I M F k) (x₀ : M) :
    (φ + η).inChartAt x₀ = φ.inChartAt x₀ + η.inChartAt x₀ :=
  bundleMpullbackWithin_add _ _ φ η

/-- The coordinate expression commutes with scalar multiplication of the coefficients, by any
scalars acting continuously on the coefficient space and commuting with the real action. -/
@[simp]
theorem inChartAt_smul {S : Type*} [Monoid S] [DistribMulAction S F] [ContinuousConstSMul S F]
    [SMulCommClass ℝ S F] (c : S) (φ : RoughForm I M F k) (x₀ : M) :
    (c • φ).inChartAt x₀ = c • φ.inChartAt x₀ :=
  bundleMpullbackWithin_smul _ _ c φ

@[simp]
theorem inChartAt_neg (φ : RoughForm I M F k) (x₀ : M) :
    (-φ).inChartAt x₀ = -φ.inChartAt x₀ := by
  rw [← neg_one_smul ℝ φ, inChartAt_smul, neg_one_smul]

@[simp]
theorem inChartAt_sub (φ η : RoughForm I M F k) (x₀ : M) :
    (φ - η).inChartAt x₀ = φ.inChartAt x₀ - η.inChartAt x₀ := by
  rw [sub_eq_add_neg, inChartAt_add, inChartAt_neg, sub_eq_add_neg]

/-- The coordinate expression of a finite sum of forms is the sum of the coordinate expressions. -/
@[simp]
theorem inChartAt_sum {ι : Type*} (φ : ι → RoughForm I M F k) (s : Finset ι) (x₀ : M) :
    (∑ i ∈ s, φ i).inChartAt x₀ = ∑ i ∈ s, (φ i).inChartAt x₀ :=
  map_sum (AddMonoidHom.mk' (fun φ : RoughForm I M F k ↦ φ.inChartAt x₀) (inChartAt_add · · x₀)) φ s

/-- Scalar localization of a form multiplies its coordinate expression by the pulled-back scalar. -/
theorem inChartAt_fun_smul (f : M → ℝ) (φ : RoughForm I M F k) (α : M) (y : E) :
    inChartAt (I := I) (fun x ↦ f x • φ x) α y =
      f ((extChartAt I α).symm y) • φ.inChartAt α y := by
  ext v
  simp only [inChartAt_apply, smul_apply]

/-- At the centre of its own chart, the coordinate expression of a form is its value there. -/
theorem inChartAt_extChartAt_self [IsManifold I 1 M] (φ : RoughForm I M F k) (x : M) :
    φ.inChartAt x (extChartAt I x x) = φ x := by
  ext v
  rw [inChartAt_apply, mfderivWithin_range_extChartAt_symm, extChartAt_to_inv]
  rfl

end RoughForm

/-! ### The exterior derivative -/

/-- The exterior derivative of a rough form within a set `s`, at a point `x`: the flat exterior
derivative of the coordinate expression of the form in the chart at `x`, within
`(extChartAt I x).symm ⁻¹' s ∩ range I` at the chart point of `x`. Tangent vectors at `x` are
read in the chart at `x`. Total, with junk values where the form is not differentiable. -/
def mextDerivWithin (φ : RoughForm I M F k) (s : Set M) (x : M) :
    TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] F :=
  extDerivWithin (E := E) (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x)

/-- The exterior derivative of a rough form. -/
def mextDeriv (φ : RoughForm I M F k) : RoughForm I M F (k + 1) :=
  fun x ↦ mextDerivWithin φ univ x

variable {φ η : RoughForm I M F k} {s t : Set M} {x : M}

theorem mextDerivWithin_def (φ : RoughForm I M F k) (s : Set M) (x : M) :
    mextDerivWithin φ s x =
      extDerivWithin (E := E) (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
        (extChartAt I x x) := (rfl)

@[simp]
theorem mextDerivWithin_univ (φ : RoughForm I M F k) :
    mextDerivWithin φ univ = mextDeriv φ := (rfl)

theorem mextDeriv_def (φ : RoughForm I M F k) (x : M) :
    mextDeriv φ x = extDerivWithin (E := E) (φ.inChartAt x) (range I) (extChartAt I x x) := by
  rw [← mextDerivWithin_univ, mextDerivWithin_def, preimage_univ, univ_inter]

/-- For a boundaryless model, the exterior derivative of a rough form at `x` is the flat exterior
derivative of its coordinate expression in the chart at `x`. -/
theorem mextDeriv_eq_extDeriv_inChartAt [I.Boundaryless] (φ : RoughForm I M F k) (x : M) :
    mextDeriv φ x = extDeriv (E := E) (φ.inChartAt x) (extChartAt I x x) := by
  rw [mextDeriv_def, I.range_eq_univ, extDerivWithin_univ]

/-! ### Locality -/

/-- The exterior derivative within a set does not change when the set is modified away from a
point `y`, as long as it is unchanged near `x` (punctured at `y`). -/
theorem mextDerivWithin_congr_set' (y : M) (h : s =ᶠ[𝓝[{y}ᶜ] x] t) :
    mextDerivWithin φ s x = mextDerivWithin φ t x :=
  extDerivWithin_congr_set' _ (preimage_extChartAt_eventuallyEqSet_compl_singleton y h)

/-- The exterior derivative within a set only depends on the germ of the set. -/
theorem mextDerivWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    mextDerivWithin φ s x = mextDerivWithin φ t x :=
  mextDerivWithin_congr_set' x <| h.filter_mono inf_le_left

theorem mextDerivWithin_inter (ht : t ∈ 𝓝 x) :
    mextDerivWithin φ (s ∩ t) x = mextDerivWithin φ s x := by
  apply mextDerivWithin_congr_set
  filter_upwards [ht] with y hy
  simp [hy]

theorem mextDerivWithin_of_mem_nhds (h : s ∈ 𝓝 x) : mextDerivWithin φ s x = mextDeriv φ x := by
  rw [← mextDerivWithin_univ, ← univ_inter s, mextDerivWithin_inter h]

theorem mextDerivWithin_of_isOpen (hs : IsOpen s) (hx : x ∈ s) :
    mextDerivWithin φ s x = mextDeriv φ x :=
  mextDerivWithin_of_mem_nhds (hs.mem_nhds hx)

/-- The exterior derivative within a set only depends on the form near the point within the
set, and at the point. -/
theorem mextDerivWithin_congr_of_eventuallyEq (h : ∀ᶠ y in 𝓝[s] x, φ y = η y)
    (hx : φ x = η x) :
    mextDerivWithin φ s x = mextDerivWithin η s x := by
  rw [mextDerivWithin_def, mextDerivWithin_def]
  apply Filter.EventuallyEq.extDerivWithin_eq
  · apply nhdsWithin_mono _ inter_subset_left
    filter_upwards [(continuousAt_extChartAt_symm x).continuousWithinAt.preimage_mem_nhdsWithin''
      h (by simp)] with z hz
    ext v
    simp only [RoughForm.inChartAt_apply]
    rw [hz]
  -- at the chart point, `(extChartAt I x).symm (extChartAt I x x) = x`
  · ext v
    simp only [RoughForm.inChartAt_apply]
    rw [show φ ((extChartAt I x).symm (extChartAt I x x)) =
        η ((extChartAt I x).symm (extChartAt I x x)) by rw [extChartAt_to_inv]; exact hx]

theorem mextDerivWithin_congr_of_eventuallyEq_of_mem (h : ∀ᶠ y in 𝓝[s] x, φ y = η y)
    (hx : x ∈ s) : mextDerivWithin φ s x = mextDerivWithin η s x :=
  mextDerivWithin_congr_of_eventuallyEq h (h.self_of_nhdsWithin hx)

theorem mextDerivWithin_congr (h : ∀ y ∈ s, φ y = η y) (hx : φ x = η x) :
    mextDerivWithin φ s x = mextDerivWithin η s x :=
  mextDerivWithin_congr_of_eventuallyEq (eventually_nhdsWithin_of_forall h) hx

/-- The exterior derivative only depends on the germ of the form. -/
theorem mextDeriv_congr_of_eventuallyEq (h : ∀ᶠ y in 𝓝 x, φ y = η y) :
    mextDeriv φ x = mextDeriv η x := by
  rw [← mextDerivWithin_univ, ← mextDerivWithin_univ]
  exact mextDerivWithin_congr_of_eventuallyEq (h.filter_mono nhdsWithin_le_nhds) h.self_of_nhds

/-! ### Linearity -/

@[simp]
theorem mextDerivWithin_zero (s : Set M) (x : M) :
    mextDerivWithin (0 : RoughForm I M F k) s x = 0 := by
  rw [mextDerivWithin_def, RoughForm.inChartAt_zero]
  exact congrFun (ContinuousAlternatingMap.extDerivWithin_const 0 _) _

@[simp]
theorem mextDeriv_zero : mextDeriv (0 : RoughForm I M F k) = 0 :=
  funext fun x ↦ mextDerivWithin_zero univ x

/-- The exterior derivative is additive on forms whose coordinate expressions in the chart at the
point are differentiable there. -/
theorem mextDerivWithin_add (hs : UniqueMDiffWithinAt I s x)
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x))
    (hη : DifferentiableWithinAt ℝ (η.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x)) :
    mextDerivWithin (φ + η) s x = mextDerivWithin φ s x + mextDerivWithin η s x := by
  rw [mextDerivWithin_def, RoughForm.inChartAt_add]
  exact extDerivWithin_add hs hφ hη

/-- The exterior derivative is additive on forms whose coordinate expressions in the chart at the
point are differentiable within `range I` there. -/
theorem mextDeriv_add
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) (range I) (extChartAt I x x))
    (hη : DifferentiableWithinAt ℝ (η.inChartAt x) (range I) (extChartAt I x x)) :
    mextDeriv (φ + η) x = mextDeriv φ x + mextDeriv η x := by
  simp only [← mextDerivWithin_univ]
  exact mextDerivWithin_add (uniqueMDiffWithinAt_univ I) (by simpa using hφ) (by simpa using hη)

/-- At a point where the coordinate expressions of finitely many forms are differentiable, the
exterior derivative of the sum is the sum of the exterior derivatives. -/
theorem mextDeriv_sum_apply {ι : Type*} {φ : ι → RoughForm I M F k} {s : Finset ι} {x : M}
    (hφ : ∀ i ∈ s,
      DifferentiableWithinAt ℝ ((φ i).inChartAt x) (range I) (extChartAt I x x)) :
    mextDeriv (∑ i ∈ s, φ i) x = ∑ i ∈ s, mextDeriv (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs := fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mextDeriv_add (hφ i (by simp)) ?_, ih hs]
    rw [RoughForm.inChartAt_sum]
    exact DifferentiableWithinAt.sum hs

/-- The exterior derivative commutes with scalar multiplication of the coefficients wherever
derivatives within the set are unique; no differentiability of the form is needed. The scalars
are those of a division semiring acting continuously on the coefficient space and commuting with
the real action, such as `ℝ` itself or `ℂ` on complex coefficients. -/
@[simp]
theorem mextDerivWithin_smul {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass ℝ R F] [ContinuousConstSMul R F] (c : R) (hs : UniqueMDiffWithinAt I s x) :
    mextDerivWithin (c • φ) s x = c • mextDerivWithin φ s x := by
  rw [mextDerivWithin_def, RoughForm.inChartAt_smul]
  exact extDerivWithin_smul_field c _ hs

/-- The exterior derivative commutes with scalar multiplication of the coefficients by a
division semiring acting continuously and commuting with the real action. -/
@[simp]
theorem mextDeriv_smul {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass ℝ R F] [ContinuousConstSMul R F] (c : R) (φ : RoughForm I M F k) :
    mextDeriv (c • φ) = c • mextDeriv φ :=
  funext fun _ ↦ mextDerivWithin_smul c (uniqueMDiffWithinAt_univ I)

@[simp]
theorem mextDerivWithin_neg (hs : UniqueMDiffWithinAt I s x) :
    mextDerivWithin (-φ) s x = -mextDerivWithin φ s x := by
  rw [← neg_one_smul ℝ φ, mextDerivWithin_smul _ hs, neg_one_smul]

@[simp]
theorem mextDeriv_neg (φ : RoughForm I M F k) : mextDeriv (-φ) = -mextDeriv φ := by
  rw [← neg_one_smul ℝ φ, mextDeriv_smul, neg_one_smul]

/-- The exterior derivative within a set is subtractive on forms whose coordinate expressions in
the chart at the point are differentiable there, wherever derivatives within the set are
unique. -/
theorem mextDerivWithin_sub (hs : UniqueMDiffWithinAt I s x)
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x))
    (hη : DifferentiableWithinAt ℝ (η.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x)) :
    mextDerivWithin (φ - η) s x = mextDerivWithin φ s x - mextDerivWithin η s x := by
  rw [sub_eq_add_neg, mextDerivWithin_add hs hφ (by simpa using hη.neg),
    mextDerivWithin_neg hs, sub_eq_add_neg]

/-- The exterior derivative is subtractive on forms whose coordinate expressions in the chart at
the point are differentiable within `range I` there. -/
theorem mextDeriv_sub
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) (range I) (extChartAt I x x))
    (hη : DifferentiableWithinAt ℝ (η.inChartAt x) (range I) (extChartAt I x x)) :
    mextDeriv (φ - η) x = mextDeriv φ x - mextDeriv η x := by
  simp only [← mextDerivWithin_univ]
  exact mextDerivWithin_sub (uniqueMDiffWithinAt_univ I) (by simpa using hφ) (by simpa using hη)

/-- Swapping two tangent vectors negates the exterior derivative of a one-form. -/
theorem mextDeriv_apply_swap (φ : RoughForm I M F 1) (x : M) (v w : TangentSpace I x) :
    mextDeriv φ x ![v, w] = -mextDeriv φ x ![w, v] :=
  (mextDeriv φ x).apply_vecCons_swap w v

/-- The exterior derivative of a one-form, evaluated on two tangent vectors, is linear in the
first vector. -/
theorem mextDeriv_apply_smul_left (φ : RoughForm I M F 1) (x : M) (c : ℝ)
    (v w : TangentSpace I x) :
    mextDeriv φ x ![c • v, w] = c • mextDeriv φ x ![v, w] := by
  have h₁ : Function.update ![v, w] 0 (c • v) = ![c • v, w] := Fin.update_cons_zero ..
  have h₂ : Function.update ![v, w] 0 v = ![v, w] := Fin.update_cons_zero ..
  simpa only [h₁, h₂] using (mextDeriv φ x).map_update_smul ![v, w] 0 c v

/-! ### The model space -/

/-- Over the model space `𝓘(ℝ, E)`, the coordinate expression of a form is the form itself. -/
@[simp]
theorem RoughForm.inChartAt_modelSpace (φ : RoughForm 𝓘(ℝ, E) E F k) (x : E) :
    φ.inChartAt x = φ := by
  funext z
  ext v
  rw [RoughForm.inChartAt_apply, extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id,
    mfderivWithin_univ]
  rw [mfderiv_id]
  rfl

/-- Over the model space `𝓘(ℝ, E)`, the manifold exterior derivative within a set is the flat
exterior derivative `extDerivWithin`. -/
theorem mextDerivWithin_eq_extDerivWithin (φ : RoughForm 𝓘(ℝ, E) E F k) (s : Set E) (x : E) :
    mextDerivWithin φ s x = extDerivWithin (E := E) (F := F) φ s x := by
  simp only [mextDerivWithin_def, RoughForm.inChartAt_modelSpace, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, preimage_id, modelWithCornersSelf_coe,
    range_id, inter_univ, id_eq]
  rfl

/-- Over the model space `𝓘(ℝ, E)`, the manifold exterior derivative is the flat exterior
derivative `extDeriv`. -/
theorem mextDeriv_eq_extDeriv (φ : RoughForm 𝓘(ℝ, E) E F k) (x : E) :
    mextDeriv φ x = extDeriv (E := E) (F := F) φ x := by
  rw [← mextDerivWithin_univ, mextDerivWithin_eq_extDerivWithin]
  exact congrFun (extDerivWithin_univ (𝕜 := ℝ) (E := E) (F := F) φ) x

/-- The manifold exterior derivative of a constant form on its self-model space vanishes. -/
@[simp]
theorem mextDeriv_const (ω : E [⋀^Fin k]→L[ℝ] F) :
    mextDeriv (I := 𝓘(ℝ, E)) (M := E) (F := F) (k := k)
        ((fun _ ↦ ω) : RoughForm (𝓘(ℝ, E)) E F k) = 0 := by
  funext x
  exact (mextDeriv_eq_extDeriv ((fun _ : E ↦ ω) : RoughForm (𝓘(ℝ, E)) E F k) x).trans
    (congrFun (ContinuousAlternatingMap.extDeriv_const ω) x)

/-! ### Functions -/

/-- The coordinate expression of the `0`-form of a function is the `0`-form of the function
written in the chart. -/
@[simp]
theorem RoughForm.inChartAt_ofFunction (f : M → F) (x₀ : M) :
    (RoughForm.ofFunction I f).inChartAt x₀ = fun z ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f ((extChartAt I x₀).symm z)) := by
  funext z
  ext v
  rw [inChartAt_apply, ofFunction_apply, ContinuousAlternatingMap.constOfIsEmpty_apply]

/-- The exterior derivative of the `0`-form of a function is its manifold derivative, read as a
`1`-form. -/
theorem mextDerivWithin_ofFunction (f : M → F) (hs : UniqueMDiffWithinAt I s x) :
    mextDerivWithin (RoughForm.ofFunction I f) s x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1)
        (mvfderivWithin I f s x) := by
  rw [mextDerivWithin_def, RoughForm.inChartAt_ofFunction]
  refine (extDerivWithin_constOfIsEmpty (f ∘ (extChartAt I x).symm) hs).trans ?_
  congr 1
  ext v
  by_cases hf : MDifferentiableWithinAt I 𝓘(ℝ, F) f s x
  · -- the identifications of tangent spaces with model spaces inside `mfderivWithin` are the
    -- identity maps
    simp [mvfderivWithin, mfderivWithin, hf, writtenInExtChartAt]
    rfl
  · have hd : ¬DifferentiableWithinAt ℝ (f ∘ (extChartAt I x).symm)
        ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) := fun hd ↦
      hf (mdifferentiableWithinAt_iff.2 ⟨continuousWithinAt_iff_source.2 hd.continuousWithinAt,
        by simpa [extChartAt_model_space_eq_id] using hd⟩)
    rw [fderivWithin_zero_of_not_differentiableWithinAt hd]
    simp only [mvfderivWithin, mfderivWithin_zero_of_not_mdifferentiableWithinAt hf,
      ContinuousLinearMap.comp_zero]
    rfl

/-- The exterior derivative of the `0`-form of a function is its manifold derivative, read as a
`1`-form. -/
theorem mextDeriv_ofFunction (f : M → F) (x : M) :
    mextDeriv (RoughForm.ofFunction I f) x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1)
        (mvfderiv I f x) := by
  rw [← mextDerivWithin_univ, mextDerivWithin_ofFunction f (uniqueMDiffWithinAt_univ I),
    mvfderivWithin_univ]

/-- **The differential of a function in a chart.** In the extended chart `φ` at `x₀`, the
coordinate expression of the differential `d f` of a function differentiable at `φ⁻¹ z` is, at
`z`, the derivative of the coordinate expression `f ∘ φ⁻¹` within the chart target, read as a
one-form. -/
theorem RoughForm.inChartAt_mextDeriv_ofFunction [IsManifold I 1 M] {f : M → F} {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I x₀).symm z)) :
    (mextDeriv (RoughForm.ofFunction I f)).inChartAt x₀ z =
      ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1)
        (fderivWithin ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target z) := by
  -- The chain rule computes the derivative of `f ∘ φ⁻¹` within `range I`, hence within the
  -- smaller chart target, at which the derivative is unique.
  have hderiv : HasFDerivWithinAt (f ∘ (extChartAt I x₀).symm)
      ((mfderiv I 𝓘(ℝ, F) f ((extChartAt I x₀).symm z)).comp
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z)) (range I) z :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp
      (hf.hasMFDerivAt.comp_hasMFDerivWithinAt z
        (mdifferentiableWithinAt_extChartAt_symm hz).hasMFDerivWithinAt)
  have hfd : fderivWithin ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target z =
      (mfderiv I 𝓘(ℝ, F) f ((extChartAt I x₀).symm z)).comp
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z) :=
    -- The derivative is typed between tangent spaces, so the model spaces are given explicitly.
    HasFDerivWithinAt.fderivWithin (𝕜 := ℝ) (E := E) (F := F)
      (hderiv.mono (extChartAt_target_subset_range x₀)) (uniqueDiffOn_extChartAt_target x₀ z hz)
  rw [hfd]
  ext v
  simp only [inChartAt_apply, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  -- `simp` cannot rewrite the right side: its derivative is typed between tangent spaces, whose
  -- instances agree with those of `E →L[ℝ] F` only after unfolding `TangentSpace`. Up to that
  -- unfolding, both sides are `mfderiv f (mfderivWithin φ⁻¹ (v 0))` by the definitions of
  -- `ContinuousAlternatingMap.ofSubsingleton` and `ContinuousLinearMap.comp`.
  rfl

/-- The exterior derivative of the `0`-form of a function, evaluated on a tangent vector, is the
manifold derivative of the function applied to that vector. -/
theorem mextDeriv_ofFunction_apply (f : M → F) (x : M) (v : TangentSpace I x) :
    mextDeriv (RoughForm.ofFunction I f) x ![v] = mfderiv I 𝓘(ℝ, F) f x v := by
  rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, Matrix.cons_val_zero]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- The differential `dt` of the coordinate of `ℝ` sends a tangent vector to itself. -/
theorem mextDeriv_ofFunction_id_apply (z : ℝ) (v : Fin 1 → TangentSpace 𝓘(ℝ) z) :
    mextDeriv (RoughForm.ofFunction 𝓘(ℝ) id) z v = v 0 := by
  rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    mvfderiv_eq_fderiv, fderiv_id]
  -- Tangent vectors of `ℝ` are real numbers, on which the identity of `ℝ` acts.
  rfl

/-- **The chain rule for the exterior derivative of a `0`-form.** If `f` is differentiable at `x`
and `g` has derivative `g'` at `f x`, then `d (g ∘ f) = g' • df` at `x`. -/
theorem mextDeriv_ofFunction_comp_of_hasDerivAt {f : M → ℝ} {g : ℝ → ℝ} {g' : ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hg : HasDerivAt g g' (f x)) :
    mextDeriv (RoughForm.ofFunction I fun y ↦ g (f y)) x =
      g' • mextDeriv (RoughForm.ofFunction I f) x := by
  ext v
  have hcomp := mvfderiv_comp_apply_of_differentiableAt hg.differentiableAt hf (v 0)
  simp only [Function.comp_def] at hcomp
  simp only [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    smul_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, hcomp,
    hg.hasFDerivAt.fderiv]
  -- The derivative of a real function acts on a real number by multiplication.
  exact (ContinuousLinearMap.toSpanSingleton_apply _ _ _).trans (mul_comm _ _)

/-- A function which near `x` differs by a constant from a function `g` has the same exterior
derivative at `x` as `g`. -/
theorem mextDeriv_ofFunction_eq_of_eventuallyEq_add_const {f g : M → F} {x : M} {c : F}
    (hfg : ∀ᶠ y in 𝓝 x, f y = g y + c) :
    mextDeriv (RoughForm.ofFunction I f) x = mextDeriv (RoughForm.ofFunction I g) x := by
  rw [mextDeriv_ofFunction, mextDeriv_ofFunction,
    Filter.EventuallyEq.mvfderiv_eq (f₁ := f) (f := fun y ↦ g y + c) hfg, mvfderiv_add_const]

/-- The exterior derivative of the `0`-form of a function vanishes at a point exactly when the
manifold derivative of the function does. -/
@[simp]
theorem mextDeriv_ofFunction_apply_eq_zero_iff {f : M → F} {x : M} :
    mextDeriv (RoughForm.ofFunction I f) x = 0 ↔ mfderiv I 𝓘(ℝ, F) f x = 0 := by
  rw [mextDeriv_ofFunction]
  constructor
  · intro h
    ext v
    simpa [mvfderiv] using DFunLike.congr_fun h fun _ ↦ v
  · intro h
    ext v
    simp [mvfderiv, h]

/-- If two functions are differentiable at `x` and their `0`-forms have the same exterior
derivative at `x`, then the manifold derivative of their difference vanishes at `x`. -/
theorem mfderiv_sub_eq_zero_of_mextDeriv_ofFunction_eq {f g : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (hg : MDifferentiableAt I 𝓘(ℝ, F) g x)
    (hfg : mextDeriv (RoughForm.ofFunction I f) x = mextDeriv (RoughForm.ofFunction I g) x) :
    mfderiv I 𝓘(ℝ, F) (f - g) x = 0 := by
  rw [mfderiv_sub hf hg]
  ext v
  have h := congrArg (fun φ ↦ φ ![v]) hfg
  simp only [mextDeriv_ofFunction_apply] at h
  exact sub_eq_zero.mpr h

/-- The exterior derivative of the `0`-form of the zero function vanishes. -/
theorem mextDeriv_ofFunction_zero : mextDeriv (RoughForm.ofFunction I (0 : M → F)) = 0 := by
  simp

/-- The exterior derivative of a function which is constant near a point vanishes there. -/
theorem mextDeriv_ofFunction_eq_zero_of_eventuallyEq_const {g : M → F} {x : M}
    {r : F} (h : g =ᶠ[𝓝 x] fun _ ↦ r) :
    mextDeriv (RoughForm.ofFunction I g) x = 0 := by
  have heq : g =ᶠ[𝓝 x] fun y ↦ (0 : M → F) y + r := by simpa using h
  rw [mextDeriv_ofFunction_eq_of_eventuallyEq_add_const heq, mextDeriv_ofFunction_zero,
    Pi.zero_apply]

/-- The `0`-form of a differentiable function is closed exactly when the function is locally
constant. The manifold may have boundary or corners. -/
theorem mextDeriv_ofFunction_eq_zero_iff [IsManifold I 1 M] {f : M → F}
    (hf : MDifferentiable I 𝓘(ℝ, F) f) :
    mextDeriv (RoughForm.ofFunction I f) = 0 ↔ IsLocallyConstant f := by
  refine ⟨fun h ↦ hf.isLocallyConstant_of_mfderiv_eq_zero fun x ↦
      mextDeriv_ofFunction_apply_eq_zero_iff.mp (congrFun h x),
    fun h ↦ funext fun x ↦ mextDeriv_ofFunction_apply_eq_zero_iff.mpr ?_⟩
  have hfx : f =ᶠ[𝓝 x] fun _ ↦ f x := (IsLocallyConstant.iff_eventually_eq f).mp h x
  exact hfx.mfderiv_eq.trans (mfderiv_const ..)

/-- The exterior derivative of the `0`-form of a sum of differentiable functions is the sum of
their exterior derivatives. -/
theorem mextDeriv_ofFunction_add {f g : M → F} (hf : MDifferentiable I 𝓘(ℝ, F) f)
    (hg : MDifferentiable I 𝓘(ℝ, F) g) :
    mextDeriv (RoughForm.ofFunction I (f + g)) =
      mextDeriv (RoughForm.ofFunction I f) + mextDeriv (RoughForm.ofFunction I g) := by
  funext x
  ext v
  simp [mextDeriv_ofFunction, mvfderiv_add (hf x) (hg x)]

/-- Over the model space `𝓘(ℝ, E)`, the exterior derivative of a continuous linear map `L` is the
constant `1`-form associated with `L`, transported to each tangent fibre. -/
theorem mextDeriv_ofFunction_continuousLinearMap (L : E →L[ℝ] F) :
    mextDeriv (RoughForm.ofFunction 𝓘(ℝ, E) L) =
      fun x ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) L).compContinuousLinearMap
        (NormedSpace.fromTangentSpace x).toContinuousLinearMap := by
  funext x
  ext v
  simp [mextDeriv_ofFunction, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]

/-- On a product `M × F` with a normed space `F`, the exterior derivative of the second coordinate
reads the second coordinate of a tangent vector. -/
@[simp]
theorem mextDeriv_ofFunction_snd_apply (z : M × F) (v : TangentSpace (I.prod 𝓘(ℝ, F)) z) :
    mextDeriv (RoughForm.ofFunction (I.prod 𝓘(ℝ, F)) fun z : M × F ↦ z.2) z ![v] = v.2 := by
  rw [mextDeriv_ofFunction_apply, mfderiv_snd]
  -- Tangent vectors of `M × F` are pairs.
  rfl

/-! ### Forms of top degree -/

/-- On a manifold of finite dimension at most `k`, the exterior derivative of every rough `k`-form
vanishes, since there are no nonzero `(k + 1)`-forms. In particular, top-degree forms are closed. -/
theorem mextDeriv_eq_zero_of_finrank_le [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E ≤ k) (φ : RoughForm I M F k) : mextDeriv φ = 0 := by
  funext x
  -- `TangentSpace I x` is the model space `E` by definition
  have hx : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  exact (mextDeriv φ x).eq_zero_of_finrank_lt (by simpa [hx] using Nat.lt_succ_of_le h)

end TauCeti
