/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Linear.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# Linear Liouville fields and their primitives

Let `ω` be a linear symplectic form on a finite-dimensional real vector space `V`. Contracting the
constant form `TauCeti.SymplecticForm.constSmooth ω` with a linear vector field `x ↦ A x` gives the
one-form `αₓ(v) = ω (A x) v` (`TauCeti.SymplecticForm.linearPrimitive`). Its exterior derivative is
the constant two-form `(v, w) ↦ ω (A v) w + ω v (A w)`. So it is a primitive of `ω` exactly when `A`
is a linear Liouville field, `ω (A v) w + ω v (A w) = ω v w`
(`TauCeti.SymplecticForm.IsLinearLiouvilleField`). For
`A = 1 / 2` it is the radial primitive `TauCeti.SymplecticForm.radialPrimitive`.

## Main definitions

* `TauCeti.SymplecticForm.linearPrimitive`: the one-form `αₓ(v) = ω (A x) v`.
* `TauCeti.SymplecticForm.IsLinearLiouvilleField`: the operator `A` is an infinitesimal conformal
  symplectic map of rate `1`.

## Main results

* `TauCeti.SymplecticForm.constSmooth_interior_continuousLinearMap`: it is the contraction of the
  constant form `ω` with the field `x ↦ A x`.
* `TauCeti.SymplecticForm.IsIsotropic.linearPrimitive_apply_eq_zero`: it vanishes on every
  isotropic subspace invariant under `A`.
* `TauCeti.SymplecticForm.mextDeriv_linearPrimitive_apply`: its exterior derivative.
* `TauCeti.SymplecticForm.mextDeriv_linearPrimitive_eq_iff`: it is a primitive of `ω` exactly when
  `A` is a linear Liouville field.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- The one-form `αₓ(v) = ω (A x) v` obtained by contracting the constant form `ω` with the linear
vector field `x ↦ A x`, as a smooth one-form on `V`. When `A` is a linear Liouville field, it is a
primitive of `ω` (`TauCeti.SymplecticForm.IsLinearLiouvilleField.mextDeriv_linearPrimitive`). -/
def linearPrimitive (A : V →L[ℝ] V) : SmoothForm 𝓘(ℝ, V) V ℝ 1 :=
  ⟨fun x ↦ ContinuousLinearMap.liouvilleFormCLM
      ((2 : ℝ) • ω.toBilinForm.toContinuousBilinearMap ∘L A) x,
    (isSmoothForm_modelSpace_iff.mpr
      (ContinuousLinearMap.liouvilleFormCLM _).contDiff).mem_smoothBundleForms⟩

private theorem linearPrimitive_toRoughForm (A : V →L[ℝ] V) :
    (ω.linearPrimitive A).val = fun x ↦ ContinuousLinearMap.liouvilleFormCLM
      ((2 : ℝ) • ω.toBilinForm.toContinuousBilinearMap ∘L A) x :=
  (rfl)

/-- The one-form of a linear field evaluates as `αₓ(v) = ω (A x) v`. -/
@[simp]
theorem linearPrimitive_apply (A : V →L[ℝ] V) (x : V) (v : TangentSpace 𝓘(ℝ, V) x) :
    (ω.linearPrimitive A).val x ![v] = ω (A x) v := by
  rw [linearPrimitive_toRoughForm]
  refine (ContinuousLinearMap.liouvilleFormCLM_apply _ x ![v]).trans ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.toContinuousBilinearMap_apply, smul_eq_mul, inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
  -- `![v] 0` is `v` by `Matrix.cons_val_zero`, which cannot rewrite here because `![v]` is typed
  -- in `V` while `v` lives in `TangentSpace 𝓘(ℝ, V) x`.
  rfl

variable {ω} in
/-- The one-form `αₓ(v) = ω (A x) v` vanishes on every isotropic subspace invariant under `A`. -/
theorem IsIsotropic.linearPrimitive_apply_eq_zero {A : V →L[ℝ] V} {L : Submodule ℝ V}
    (hL : ω.IsIsotropic L) (hAL : ∀ x ∈ L, A x ∈ L) {x v : V} (hx : x ∈ L) (hv : v ∈ L) :
    (ω.linearPrimitive A).val x ![v] = 0 :=
  (ω.linearPrimitive_apply A x v).trans (isIsotropic_iff.1 hL _ (hAL x hx) v hv)

/-- The one-form of the linear field `x ↦ A x` is its contraction with the constant form `ω`. -/
theorem constSmooth_interior_continuousLinearMap (A : V →L[ℝ] V) :
    RoughForm.interior (I := 𝓘(ℝ, V)) (fun x : V ↦ A x) ω.constSmooth.val =
      (ω.linearPrimitive A).val := by
  funext x
  ext v
  have hv : v = ![v 0] := (FinVec.etaExpand_eq v).symm
  rw [hv, linearPrimitive_apply]
  exact (RoughForm.interior_apply _ _ x _).trans (ω.constSmooth_val_apply_pair _ _ _)

/-- The exterior derivative of the one-form `αₓ(v) = ω (A x) v` is the constant two-form
`(v, w) ↦ ω (A v) w + ω v (A w)`. -/
@[simp]
theorem mextDeriv_linearPrimitive_apply (A : V →L[ℝ] V) (x : V)
    (v w : TangentSpace 𝓘(ℝ, V) x) :
    mextDeriv (ω.linearPrimitive A).val x ![v, w] = ω (A v) w + ω v (A w) := by
  rw [mextDeriv_eq_extDeriv, linearPrimitive_toRoughForm]
  refine (ContinuousLinearMap.extDeriv_liouvilleFormCLM_apply _ x ![v, w]).trans ?_
  have h := ω.neg_eq (A w) v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.toContinuousBilinearMap_apply, smul_eq_mul]
  -- As above, `![v, w] 0` and `![v, w] 1` are `v` and `w`, read in `V`.
  change 2⁻¹ * (2 * ω (A v) w - 2 * ω (A w) v) = _
  linear_combination h

/-! ### Linear Liouville fields -/

/-- The linear vector field `x ↦ A x` is a **linear Liouville field** of the linear symplectic form
`ω` when `ω (A v) w + ω v (A w) = ω v w` for all `v` and `w`. Equivalently, it is a Liouville vector
field of the constant form `ω`
(`TauCeti.SymplecticForm.isLiouvilleVectorField_iff_isLinearLiouvilleField`). -/
def IsLinearLiouvilleField (ω : SymplecticForm V) (A : V →L[ℝ] V) : Prop :=
  ∀ v w, ω (A v) w + ω v (A w) = ω v w

variable {ω} {A : V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
/-- Unfolding `TauCeti.SymplecticForm.IsLinearLiouvilleField`. -/
theorem isLinearLiouvilleField_iff :
    ω.IsLinearLiouvilleField A ↔ ∀ v w, ω (A v) w + ω v (A w) = ω v w :=
  Iff.rfl

omit [FiniteDimensional ℝ V] in
/-- Half the position field is a linear Liouville field of every linear symplectic form. -/
theorem isLinearLiouvilleField_two_inv_smul_id :
    ω.IsLinearLiouvilleField ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ V) := fun v w ↦ by
  simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The one-form `αₓ(v) = ω (A x) v` is a primitive of the constant form `ω` exactly when `A` is a
linear Liouville field. -/
theorem mextDeriv_linearPrimitive_eq_iff :
    mextDeriv (ω.linearPrimitive A).val = ω.constSmooth.val ↔ ω.IsLinearLiouvilleField A := by
  refine ⟨fun h v w ↦ ?_, fun h ↦ funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_⟩
  · exact (ω.mextDeriv_linearPrimitive_apply A 0 v w).symm.trans
      ((congrArg (fun β ↦ β 0 ![v, w]) h).trans (ω.constSmooth_val_apply_pair 0 v w))
  · have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, mextDeriv_linearPrimitive_apply]
    exact (h _ _).trans (ω.constSmooth_val_apply_pair x _ _).symm

namespace IsLinearLiouvilleField

/-- **The one-form of a linear Liouville field is a primitive** of the constant form `ω`. -/
theorem mextDeriv_linearPrimitive (h : ω.IsLinearLiouvilleField A) :
    mextDeriv (ω.linearPrimitive A).val = ω.constSmooth.val :=
  mextDeriv_linearPrimitive_eq_iff.2 h

end IsLinearLiouvilleField

end SymplecticForm

end TauCeti
