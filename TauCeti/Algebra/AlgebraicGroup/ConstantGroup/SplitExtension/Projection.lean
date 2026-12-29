/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Comodule

/-!
# The projection of a split extension to the finite group

Let `L` be a split extension of a finite group `Γ` by an affine group `N`, in the sense of
`TauCeti.ConstantGroup.IsSplitExtension`. The map `n * γ ↦ γ` is a homomorphism from `L` to the
constant group of `Γ`. This file constructs its coordinate map from the coordinate ring of the
constant group to that of `L`.

## Main definitions

* `TauCeti.ConstantGroup.IsSplitExtension.projection`: the coordinate map of `n * γ ↦ γ`.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.restrictMulRight_projection`: the function on `L` given by
  a function `x` on `Γ` has the value `x γ` at `n * γ`.
* `TauCeti.ConstantGroup.IsSplitExtension.eq_projection`: this property determines the projection.
* `TauCeti.ConstantGroup.coordinateRightHom_hom_eq_projection`: for a semidirect product it is
  `TauCeti.GrpObj.Action.coordinateRightHom`, the projection to the acting factor.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.6 (semidirect products).
-/

public section

open Coalgebra TensorProduct WithConv

namespace TauCeti.ConstantGroup

variable {R C D Γ : Type*} [CommRing R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
  [Bialgebra R D] [Finite Γ] {f : C →ₐc[R] D}

section Values

variable [Monoid Γ] {s : Γ →* WithConv (C →ₐ[R] R)} {p : coordinateRing R Γ →ₐc[R] C}
  (hp : ∀ γ x, f.restrictMulRight (s γ) (p x) = algebraMap R D (eval R Γ γ x))
include hp

/-- If the function `p x` has the value `x γ` at `n * γ`, it has the value `x γ` at `γ`. -/
theorem ofConv_apply_eq_eval (γ : Γ) (x : coordinateRing R Γ) :
    (s γ).ofConv (p x) = eval R Γ γ x := by
  rw [← BialgHom.counit_restrictMulRight f, hp, Bialgebra.counit_algebraMap]

/-- If the function `p x` has the value `x γ` at `n * γ`, it has the constant value `x 1` on `N`. -/
theorem apply_eq_eval_one (x : coordinateRing R Γ) : f (p x) = algebraMap R D (eval R Γ 1 x) := by
  have h1 := hp 1 x
  rwa [map_one, BialgHom.restrictMulRight_one] at h1

end Values

namespace IsSplitExtension

variable [Group Γ] {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D}
  (h : IsSplitExtension f s ρ)

private noncomputable def projectionAlgHom : coordinateRing R Γ →ₐ[R] C :=
  h.isRightTransversal.algEquiv.symm.toAlgHom.comp
    (AlgHom.pi fun γ ↦ (Algebra.ofId R D).comp (eval R Γ γ))

private theorem restrictMulRight_projectionAlgHom (γ : Γ) (x : coordinateRing R Γ) :
    f.restrictMulRight (s γ) (h.projectionAlgHom x) = algebraMap R D (eval R Γ γ x) :=
  h.isRightTransversal.restrictMulRight_algEquiv_symm _ γ

private theorem comul_projectionAlgHom (x : coordinateRing R Γ) :
    Algebra.TensorProduct.map h.projectionAlgHom h.projectionAlgHom (comul (R := R) x) =
      comul (R := R) (h.projectionAlgHom x) := by
  refine (TensorProduct.lid R (C ⊗[R] C)).symm.injective <| h.tensor_tensor_ext fun γ δ ↦ ?_
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul]
  refine congrArg ((1 : R) ⊗ₜ[R] ·) ?_
  have h1 (r : R) : ρ γ (algebraMap R D r) = algebraMap R D r := by
    have h2 := h.restrictMulRight_eq γ (algebraMap R C r)
    rw [AlgHom.commutes, AlgHom.commutes] at h2
    exact h2.symm
  have h2 (t : coordinateRing R Γ ⊗[R] coordinateRing R Γ) :
      map (f.restrictMulRight (s γ)).toLinearMap (ρ γ ∘ₗ (f.restrictMulRight (s δ)).toLinearMap)
          (Algebra.TensorProduct.map h.projectionAlgHom h.projectionAlgHom t) =
        algebraMap R (D ⊗[R] D) (Algebra.TensorProduct.lift (eval R Γ γ) (eval R Γ δ)
          (fun _ _ ↦ .all _ _) t) := by
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, h.restrictMulRight_projectionAlgHom,
        h.restrictMulRight_projectionAlgHom, h1, Algebra.TensorProduct.lift_tmul, map_mul,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
      simp
  have h3 := DFunLike.congr_fun (congrArg ofConv (eval_mul R Γ γ δ)) x
  rw [ofConv_toConv, AlgHom.convMul_apply] at h3
  rw [h2, h.map_restrictMulRight_comul, h.restrictMulRight_projectionAlgHom, h3]
  exact (Bialgebra.comul_algebraMap _).symm

/-- **The projection of a split extension.** The coordinate map of the homomorphism `n * γ ↦ γ` from
`L` to the constant group of `Γ`. -/
noncomputable def projection : coordinateRing R Γ →ₐc[R] C :=
  .ofAlgHom h.projectionAlgHom
    (AlgHom.ext fun x ↦ by
      have h1 := BialgHom.counit_restrictMulRight f (s 1) (h.projectionAlgHom x)
      rw [h.restrictMulRight_projectionAlgHom, Bialgebra.counit_algebraMap,
        eval_one_eq_counitAlgHom, map_one, AlgHom.convOne_apply,
        Algebra.algebraMap_self_apply] at h1
      exact h1.symm)
    (AlgHom.ext h.comul_projectionAlgHom)

/-- The function on `L` given by a function `x` on `Γ` has the value `x γ` at `n * γ`. -/
@[simp]
theorem restrictMulRight_projection (γ : Γ) (x : coordinateRing R Γ) :
    f.restrictMulRight (s γ) (h.projection x) = algebraMap R D (eval R Γ γ x) :=
  h.restrictMulRight_projectionAlgHom γ x

/-- **Uniqueness of the projection.** It is the only map `p` for which `p x` has the value `x γ` at
`n * γ`. -/
theorem eq_projection {p : coordinateRing R Γ →ₐc[R] C}
    (hp : ∀ γ x, f.restrictMulRight (s γ) (p x) = algebraMap R D (eval R Γ γ x)) :
    p = h.projection :=
  BialgHom.ext fun x ↦ h.bijective.injective <| funext fun γ ↦
    (hp γ x).trans (h.restrictMulRight_projection γ x).symm

/-- The function on `L` given by a function `x` on `Γ` has the value `x γ` at `γ`. -/
@[simp]
theorem ofConv_projection (γ : Γ) (x : coordinateRing R Γ) :
    (s γ).ofConv (h.projection x) = eval R Γ γ x :=
  ofConv_apply_eq_eval h.restrictMulRight_projection γ x

/-- The function on `L` given by a function `x` on `Γ` has the constant value `x 1` on `N`. -/
@[simp]
theorem apply_projection (x : coordinateRing R Γ) :
    f (h.projection x) = algebraMap R D (eval R Γ 1 x) :=
  apply_eq_eval_one h.restrictMulRight_projection x

end IsSplitExtension

section SemidirectProduct

open CategoryTheory

universe u

variable {R : Type u} [CommRing R] {Γ : Type u} [Group Γ] [Finite Γ]
  {H : _root_.CommHopfAlgCat.{u} R} (φ : Γ →* Aut H)

/-- For a semidirect product, the function on `L` that the projection to the acting factor gives for
a function `x` on `Γ` has the value `x γ` at `n * γ`. -/
theorem restrictMulRight_coordinateRightHom (γ : Γ) (x : coordinateRing R Γ) :
    (action φ).coordinateInl.hom.restrictMulRight
        (((semidirectPoint φ R).comp SemidirectProduct.inr) γ)
          ((action φ).coordinateRightHom.hom x) = algebraMap R H (eval R Γ γ x) := by
  rw [MonoidHom.comp_apply, restrictMulRight_semidirectPoint_inr,
    (action φ).coordinateRightHom_apply]
  refine (semidirectProductAlgEquiv_coordinateAlgEquiv_symm_tmul φ 1 x γ).trans ?_
  rw [← eval_apply, ← Algebra.algebraMap_eq_smul_one]

/-- For a semidirect product, `projection` is the projection to the acting factor. -/
theorem coordinateRightHom_hom_eq_projection (ρ : Representation R Γ H)
    (hρ : ∀ γ x, ρ γ x = (φ γ).asIso.hom.hom x) :
    (action φ).coordinateRightHom.hom = (isSplitExtension_semidirectProduct φ ρ hρ).projection :=
  IsSplitExtension.eq_projection _ (restrictMulRight_coordinateRightHom φ)

end SemidirectProduct

end TauCeti.ConstantGroup
