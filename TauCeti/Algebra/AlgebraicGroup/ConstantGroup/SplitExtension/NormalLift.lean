/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Equiv
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Representation
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Projection
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
public import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct

/-!
# Maps of representations of a split extension that respect only the normal subgroup

Let `L` be a split extension of a finite group `Γ` by an affine group `N`, in the sense of
`TauCeti.ConstantGroup.IsSplitExtension`. An example is the semidirect product `Ĝ ⋊ Γ` of a dual
group. This file describes the `N`-equivariant maps between representations of `L` through the left
regular representation `R[Γ]` of `Γ`: each `N`-equivariant map `a : V → U` is the restriction of
exactly one `L`-equivariant map `V ⊗ R[Γ] → U` to the vectors `v ⊗ 1`. It sends `v ⊗ x` to
`x • a (x⁻¹ • v)`.

The group `L` acts on `R[Γ]` through the projection `n * γ ↦ γ`. In the statements `p` is the
coordinate map of this projection, the map `TauCeti.ConstantGroup.IsSplitExtension.projection`. They
use only its values: for a function `x` on `Γ`, the function `p x` on `L` has the value `x γ` at `γ`
(hypothesis `hs`) and the constant value `x 1` on `N` (hypothesis `hf`). The uniqueness of the lift
does not use `N`.

## Main definitions

* `TauCeti.ConstantGroup.normalLift`: the map `V ⊗ R[Γ] → U` of a map `V → U`.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.normalLift_map_coact`: the map `normalLift` of an
  `N`-equivariant map is `L`-equivariant.
* `TauCeti.ConstantGroup.eq_normalLift`: each `L`-equivariant map `V ⊗ R[Γ] → U` is the map
  `normalLift` of its restriction to the vectors `v ⊗ 1`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459), for the application; the lemmas are not there
-/

public section

open scoped TensorProduct MonoidAlgebra
open WithConv

namespace TauCeti

namespace ConstantGroup

section NormalLift

open Comodule

variable {R Γ C : Type*} [CommRing R] [Group Γ] [CommSemiring C] [HopfAlgebra R C]
  {s : Γ →* WithConv (C →ₐ[R] R)} {V U : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]
  [AddCommMonoid U] [Module R U] [Comodule R C U]

variable (s V U) in
/-- The action of `Γ` on the linear maps by conjugation: `x` sends `a` to
`v ↦ s x • a (s x⁻¹ • v)`. -/
private noncomputable abbrev conjRep : Representation R Γ (V →ₗ[R] U) :=
  Representation.linHom ((basePointsRepresentation (H := C) V).comp s)
    ((basePointsRepresentation (H := C) U).comp s)

private theorem basePointsRepresentation_apply_apply (x y : Γ) (v : V) :
    basePointsRepresentation (H := C) V (s x) (basePointsRepresentation (H := C) V (s y) v) =
      basePointsRepresentation (H := C) V (s (x * y)) v := by
  rw [map_mul, map_mul, mul_apply_eq_comp]

variable (s) in
/-- The linear map `V ⊗ R[Γ] → U`, `v ⊗ x ↦ s x • a (s x⁻¹ • v)`, of a linear map `a`. -/
noncomputable def normalLift (a : V →ₗ[R] U) : V ⊗[R] R[Γ] →ₗ[R] U :=
  TensorProduct.lift ((Representation.leftRegularMapEquiv (conjRep s V U)).symm a).toLinearMap.flip

/-- The value of `normalLift` at the tensor product with an element of the group. -/
@[simp]
theorem normalLift_tmul_single (a : V →ₗ[R] U) (v : V) (x : Γ) :
    normalLift s a (v ⊗ₜ[R] MonoidAlgebra.single x (1 : R)) =
      basePointsRepresentation (H := C) U (s x)
        (a (basePointsRepresentation (H := C) V (s x⁻¹) v)) :=
  LinearMap.congr_fun (Representation.leftRegularMapEquiv_symm_single (conjRep s V U) x a) v

variable [Finite Γ] {p : coordinateRing R Γ →ₐc[R] C}
  (hs : ∀ γ x, (s γ).ofConv (p x) = eval R Γ γ x) [Comodule R C R[Γ]] (hC : IsRegularCoaction p)

include hs hC in
/-- A point `s y` acts on both factors of `V ⊗ R[Γ]`. -/
private theorem basePointsRepresentation_tmul_single (v : V) (x y : Γ) :
    letI := Comodule.tensor R C V R[Γ]
    basePointsRepresentation (H := C) (V ⊗[R] R[Γ]) (s y) (v ⊗ₜ[R] MonoidAlgebra.single x (1 : R)) =
      basePointsRepresentation (H := C) V (s y) v ⊗ₜ[R] MonoidAlgebra.single (y * x) (1 : R) := by
  let := Comodule.tensor R C V R[Γ]
  rw [basePointsRepresentation_tensor_tmul]
  refine congrArg (_ ⊗ₜ[R] ·) ?_
  rw [basePointsRepresentation_apply_eq_tensorComponent, LinearMap.tensorComponent_def,
    LinearMap.comp_apply, hC.lTensor_coact_single (hs y)]
  simp

include hs hC in
/-- A comodule morphism on `V ⊗ R[Γ]` is the lift of its restriction to `V ⊗ 1`. -/
theorem eq_normalLift (g : letI := Comodule.tensor R C V R[Γ]
      Hom R C (V ⊗[R] R[Γ]) U) :
    letI := Comodule.tensor R C V R[Γ]
    g.toLinearMap = normalLift s (g.toLinearMap ∘ₗ
      (TensorProduct.mk R V R[Γ]).flip (MonoidAlgebra.single 1 (1 : R))) := by
  let := Comodule.tensor R C V R[Γ]
  refine TensorProduct.ext (LinearMap.ext fun v ↦ MonoidAlgebra.lhom_ext' fun x ↦
    LinearMap.ext_ring ?_)
  have h1 := basePointsRepresentation_tmul_single hs hC
    (basePointsRepresentation (H := C) V (s x⁻¹) v) 1 x
  rw [mul_one, basePointsRepresentation_apply_apply, mul_inv_cancel, map_one, map_one,
    one_apply_eq_self] at h1
  refine Eq.trans ?_ (normalLift_tmul_single (g.toLinearMap ∘ₗ
    (TensorProduct.mk R V R[Γ]).flip (MonoidAlgebra.single 1 (1 : R))) v x).symm
  exact (congrArg g.toLinearMap h1.symm).trans (g.map_basePointsRepresentation (s x) _)

variable {D : Type*} [CommSemiring D] [Bialgebra R D] {f : C →ₐc[R] D}
  (hf : ∀ x, f (p x) = algebraMap R D (eval R Γ 1 x))

include hC hf in
/-- The subgroup `N` acts on `V ⊗ R[Γ]` only on the first factor. -/
private theorem corestrictCoact_tmul_single (v : V) (x : Γ) :
    letI := Comodule.tensor R C V R[Γ]
    corestrictCoact f.toCoalgHom (v ⊗ₜ[R] MonoidAlgebra.single x (1 : R)) =
      ((TensorProduct.mk R V R[Γ]).flip (MonoidAlgebra.single x (1 : R))).rTensor D
        (corestrictCoact f.toCoalgHom v) := by
  let := Comodule.tensor R C V R[Γ]
  have h1 := LinearMap.congr_fun (lTensor_comp_tensorCombine (M := V) (N := R[Γ])
    (f : C →ₐ[R] D)) (coact v ⊗ₜ[R] coact (R := R) (C := C) (MonoidAlgebra.single x (1 : R)))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    hC.lTensor_coact_single (g := (f : C →ₐ[R] D)) hf, one_mul] at h1
  simp only [corestrictCoact_eq_lTensor, LinearMap.comp_apply, tensor_coact, tensorCoact_tmul,
    BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap]
  rw [h1]
  induction (f : C →ₐ[R] D).toLinearMap.lTensor V (coact v) using TensorProduct.inductionOn with
  | tmul v b => simp
  | add w w' hw hw' => rw [TensorProduct.add_tmul, map_add, map_add, hw, hw']

include hs hC hf in
/-- If the map `a` is `N`-equivariant, the map `normalLift s a` is a morphism of comodules. -/
theorem IsSplitExtension.normalLift_map_coact {ρ : Representation R Γ D}
    (h : IsSplitExtension f s ρ) {a : V →ₗ[R] U}
    (ha : a.rTensor D ∘ₗ corestrictCoact f.toCoalgHom = corestrictCoact f.toCoalgHom ∘ₗ a) :
    letI := Comodule.tensor R C V R[Γ]
    TensorProduct.map (normalLift s a) LinearMap.id ∘ₗ coact (R := R) (C := C) =
      coact (R := R) (C := C) ∘ₗ normalLift s a := by
  let := Comodule.tensor R C V R[Γ]
  have hD : (normalLift s a).rTensor D ∘ₗ corestrictCoact f.toCoalgHom =
      corestrictCoact f.toCoalgHom ∘ₗ normalLift s a := by
    refine TensorProduct.ext (LinearMap.ext fun v ↦ MonoidAlgebra.lhom_ext' fun x ↦
      LinearMap.ext_ring ?_)
    refine (congrArg ((normalLift s a).rTensor D) (corestrictCoact_tmul_single hC hf v x)).trans ?_
    refine Eq.trans ?_ (congrArg (corestrictCoact f.toCoalgHom) (normalLift_tmul_single a v x)).symm
    have h1 := LinearMap.congr_fun ha (basePointsRepresentation (H := C) V (s x⁻¹) v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      h.corestrictCoact_basePointsRepresentation] at h1
    have h2 : normalLift s a ∘ₗ (TensorProduct.mk R V R[Γ]).flip (MonoidAlgebra.single x (1 : R)) =
        basePointsRepresentation (H := C) U (s x) ∘ₗ a ∘ₗ
          basePointsRepresentation (H := C) V (s x⁻¹) :=
      LinearMap.ext fun v ↦ normalLift_tmul_single a v x
    rw [h.corestrictCoact_basePointsRepresentation, ← h1, ← LinearMap.rTensor_comp_apply, h2]
    induction corestrictCoact f.toCoalgHom v using TensorProduct.inductionOn with
    | tmul v d => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
  have hΓ (y : Γ) : normalLift s a ∘ₗ basePointsRepresentation (H := C) (V ⊗[R] R[Γ]) (s y) =
      basePointsRepresentation (H := C) U (s y) ∘ₗ normalLift s a := by
    refine TensorProduct.ext (LinearMap.ext fun v ↦ MonoidAlgebra.lhom_ext' fun x ↦
      LinearMap.ext_ring ?_)
    refine (congrArg (normalLift s a) (basePointsRepresentation_tmul_single hs hC v x y)).trans ?_
    refine (normalLift_tmul_single a _ (y * x)).trans ?_
    refine Eq.trans ?_
      (congrArg (basePointsRepresentation (H := C) U (s y)) (normalLift_tmul_single a v x)).symm
    rw [basePointsRepresentation_apply_apply, basePointsRepresentation_apply_apply, mul_inv_rev,
      inv_mul_cancel_right]
  have hφ : (h.homOfCommute (normalLift s a) hD hΓ).toLinearMap = normalLift s a :=
    LinearMap.ext (h.homOfCommute_apply _ hD hΓ)
  simpa only [hφ] using (h.homOfCommute (normalLift s a) hD hΓ).map_coact

end NormalLift

end ConstantGroup

end TauCeti
