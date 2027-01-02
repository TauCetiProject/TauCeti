/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.RestrictTranslation
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# Representations of a split extension of a finite group

Let `L` be a split extension of a finite group `Γ` by an affine group `N`, in the sense of
`TauCeti.ConstantGroup.IsSplitExtension`. A representation of `L` on a module `M` is the same as a
representation of `N` on `M` together with an action of `Γ` on `M`, such that
`n • (γ • m) = γ • ((γ⁻¹ * n * γ) • m)`. This file proves the parts of this dictionary which are
needed to construct representations of `L` and morphisms between them. The order of `Γ` is not
assumed to be invertible.

On the side of coordinate rings, the restriction of a `C`-comodule to `N` is given by
`TauCeti.Comodule.corestrictCoact`, and the action of an element of `Γ` is
`TauCeti.Comodule.basePointsRepresentation`.

## Main definitions

* `TauCeti.ConstantGroup.IsSplitExtension.homOfCommute`: a linear map which commutes with the
  coactions of `D` and with the actions of `Γ` is a morphism of `C`-comodules.
* `TauCeti.ConstantGroup.IsSplitExtension.traceHom`: the sum of the conjugates under `Γ` of a
  morphism of representations of `N` is a morphism of representations of `L`.
* `TauCeti.ConstantGroup.IsSplitExtension.comoduleOfRepresentation`: the `C`-comodule given by a
  `D`-comodule with a compatible action of `Γ`.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.corestrictCoact_basePointsRepresentation`: the relation
  between the two actions on a `C`-comodule.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.6 and I.2.7.
-/

public section

open Coalgebra TensorProduct WithConv TauCeti.Comodule

namespace TauCeti.ConstantGroup

namespace IsSplitExtension

section Monoid

variable {R C D Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C]
  [CommSemiring D] [Bialgebra R D] [Monoid Γ] {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)}
  {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)
  {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

include h in
/-- **The relation `n • (γ • m) = γ • ((γ⁻¹ * n * γ) • m)`** in a representation of `L`. -/
theorem corestrictCoact_basePointsRepresentation [Comodule R C M] (γ : Γ) (m : M) :
    corestrictCoact f.toCoalgHom (basePointsRepresentation (H := C) M (s γ) m) =
      map (basePointsRepresentation (H := C) M (s γ)) (ρ γ) (corestrictCoact f.toCoalgHom m) := by
  have h' : (f.restrictMulRight (s γ)).toLinearMap =
      ρ γ ∘ₗ (f.restrictMulLeft (s γ)).toLinearMap :=
    LinearMap.ext (h.restrictMulRight_eq γ)
  rw [← BialgHom.lTensor_restrictMulRight_coact, h', LinearMap.lTensor_comp_apply,
    BialgHom.lTensor_restrictMulLeft_coact, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]

/-- A linear map between representations of `L` which commutes with the actions of `N` and of `Γ` is
a morphism of representations of `L`. -/
noncomputable def homOfCommute [Finite Γ] [Comodule R C M] [Comodule R C N] (φ : M →ₗ[R] N)
    (hD : φ.rTensor D ∘ₗ corestrictCoact f.toCoalgHom = corestrictCoact f.toCoalgHom ∘ₗ φ)
    (hΓ : ∀ γ, φ ∘ₗ basePointsRepresentation (H := C) M (s γ) =
      basePointsRepresentation (H := C) N (s γ) ∘ₗ φ) : Comodule.Hom R C M N where
  toLinearMap := φ
  map_coact := LinearMap.ext fun m ↦ h.isRightTransversal.tensor_ext fun γ ↦ by
    have hΓ' := LinearMap.congr_fun (hΓ γ) m
    have hD' := LinearMap.congr_fun hD (basePointsRepresentation (H := C) M (s γ) m)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hD' hΓ'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, BialgHom.lTensor_restrictMulRight_coact,
      ← hΓ', ← hD', ← BialgHom.lTensor_restrictMulRight_coact]
    exact LinearMap.lTensor_rTensor_comm _ _ _

/-- The underlying function of `homOfCommute`. -/
@[simp]
theorem homOfCommute_apply [Finite Γ] [Comodule R C M] [Comodule R C N] (φ : M →ₗ[R] N)
    (hD : φ.rTensor D ∘ₗ corestrictCoact f.toCoalgHom = corestrictCoact f.toCoalgHom ∘ₗ φ)
    (hΓ : ∀ γ, φ ∘ₗ basePointsRepresentation (H := C) M (s γ) =
      basePointsRepresentation (H := C) N (s γ) ∘ₗ φ) (m : M) :
    h.homOfCommute φ hD hΓ m = φ m :=
  (rfl)

include h in
/-- The multiplication of `L` in terms of `N` and `Γ`: the identity
`(n * γ) * ((γ⁻¹ * m * γ) * δ) = (n * m) * (γ * δ)`, applied to a function on `L`. -/
theorem map_restrictMulRight_comul (γ δ : Γ) (x : C) :
    map (f.restrictMulRight (s γ)).toLinearMap (ρ γ ∘ₗ (f.restrictMulRight (s δ)).toLinearMap)
      (comul (R := R) x) = comul (f.restrictMulRight (s (γ * δ)) x) := by
  have hcomul (y : C) : comul (R := R) (f y) =
      (f : C →ₐ[R] D).toLinearMap.rTensor D (corestrictCoact f.toCoalgHom y) := by
    rw [corestrictCoact_eq_lTensor, ← LinearMap.comp_apply, ← LinearMap.comp_assoc,
      LinearMap.rTensor_comp_lTensor, BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap,
      LinearMap.comp_apply, instSelf_coact, ← CoalgHomClass.map_comp_comul_apply f y,
      AlgHom.toLinearMap_eq_coe]
    -- The two sides differ only in how `f` is coerced to a linear map.
    congr 2
  have hL : (f.restrictMulRight (s γ)).toLinearMap =
      (f : C →ₐ[R] D).toLinearMap ∘ₗ basePointsRepresentation (H := C) C (s γ) := by
    ext y
    rw [LinearMap.comp_apply, basePointsRepresentation_regular, AlgHom.toLinearMap_apply,
      BialgHom.restrictMulRight_apply, AlgHom.toLinearMap_apply, BialgHom.coe_toAlgHom]
  calc
    _ = (f : C →ₐ[R] D).toLinearMap.rTensor D
          (map (basePointsRepresentation (H := C) C (s γ)) (ρ γ)
            ((f.restrictMulRight (s δ)).toLinearMap.lTensor C (coact (R := R) (C := C) x))) := by
      rw [hL, instSelf_coact, LinearMap.rTensor_map, LinearMap.map_lTensor]
    _ = (f : C →ₐ[R] D).toLinearMap.rTensor D (corestrictCoact f.toCoalgHom
          (basePointsRepresentation (H := C) C (s γ)
            (basePointsRepresentation (H := C) C (s δ) x))) := by
      rw [BialgHom.lTensor_restrictMulRight_coact,
        ← h.corestrictCoact_basePointsRepresentation]
    _ = comul (f (basePointsRepresentation (H := C) C (s (γ * δ)) x)) := by
      rw [← hcomul, map_mul, map_mul, mul_apply_eq_comp]
    _ = comul (f.restrictMulRight (s (γ * δ)) x) := by
      rw [basePointsRepresentation_regular, f.restrictMulRight_apply]

end Monoid

section Trace

variable {R C D Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C]
  [CommSemiring D] [Bialgebra R D] [Group Γ] [Fintype Γ] {f : C →ₐc[R] D}
  {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)
  {M M' : Type*} [AddCommMonoid M] [Module R M] [Comodule R C M] [AddCommMonoid M'] [Module R M']
  [Comodule R C M']

/-- **The trace of a morphism of representations of `N`.** For representations `M` and `M'` of `L`
and a morphism `φ : M → M'` of representations of `N`, the sum of the conjugates `γ ∘ φ ∘ γ⁻¹` over
`γ` in `Γ` is a morphism of representations of `L`. -/
noncomputable def traceHom (φ : letI := Corestrict (M := M) f.toCoalgHom
    letI := Corestrict (M := M') f.toCoalgHom
    Comodule.Hom R D M M') : Comodule.Hom R C M M' :=
  letI := Corestrict (M := M) f.toCoalgHom
  letI := Corestrict (M := M') f.toCoalgHom
  h.homOfCommute ((Representation.linHom ((basePointsRepresentation (H := C) M).comp s)
    ((basePointsRepresentation (H := C) M').comp s)).norm φ.toLinearMap)
    (LinearMap.ext fun m ↦ by
      have hφ (m : M) : φ.toLinearMap.rTensor D (corestrictCoact f.toCoalgHom m) =
          corestrictCoact f.toCoalgHom (φ m) := by
        rw [LinearMap.rTensor_def, ← corestrict_coact, ← corestrict_coact, φ.map_coact_apply]
      have hρ (γ : Γ) : ρ γ ∘ₗ ρ γ⁻¹ = LinearMap.id := by
        rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one, Module.End.one_eq_id]
      simp only [Representation.norm, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
        LinearMap.rTensor_sum, Representation.linHom_apply, MonoidHom.comp_apply,
        Hom.coe_toLinearMap]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [h.corestrictCoact_basePointsRepresentation, ← hφ,
        h.corestrictCoact_basePointsRepresentation, LinearMap.rTensor_map, TensorProduct.map_map,
        hρ, LinearMap.rTensor_def])
    (fun δ ↦ LinearMap.ext fun m ↦ by
      -- The norm is fixed by conjugation with `δ`.
      have hδ := LinearMap.congr_fun (Representation.self_norm_apply
        (Representation.linHom ((basePointsRepresentation (H := C) M).comp s)
          ((basePointsRepresentation (H := C) M').comp s)) δ φ.toLinearMap)
        (basePointsRepresentation (H := C) M (s δ) m)
      rw [Representation.linHom_apply] at hδ
      simpa using hδ.symm)

/-- The formula for the trace. -/
theorem traceHom_apply (φ : letI := Corestrict (M := M) f.toCoalgHom
    letI := Corestrict (M := M') f.toCoalgHom
    Comodule.Hom R D M M') (m : M) :
    h.traceHom φ m = ∑ γ : Γ, basePointsRepresentation (H := C) M' (s γ)
      (φ (basePointsRepresentation (H := C) M (s γ⁻¹) m)) := by
  rw [traceHom, homOfCommute_apply]
  simp [Representation.norm]

end Trace

section Group

variable {R C D Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C]
  [CommSemiring D] [Bialgebra R D] [Group Γ] [Finite Γ] {f : C →ₐc[R] D}
  {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)
  {M : Type*} [AddCommMonoid M] [Module R M]

include h in
/-- Two functions on `L × L` with values in `M` are equal if they agree at all
`(n * γ, (γ⁻¹ * m * γ) * δ)`. -/
theorem tensor_tensor_ext {t t' : M ⊗[R] (C ⊗[R] C)}
    (ht : ∀ γ δ, (map (f.restrictMulRight (s γ)).toLinearMap
        (ρ γ ∘ₗ (f.restrictMulRight (s δ)).toLinearMap)).lTensor M t =
      (map (f.restrictMulRight (s γ)).toLinearMap
        (ρ γ ∘ₗ (f.restrictMulRight (s δ)).toLinearMap)).lTensor M t') : t = t' := by
  refine (TensorProduct.assoc R M C C).symm.injective <| h.isRightTransversal.tensor_ext fun δ ↦
      (rightComm R M C D).injective <| h.isRightTransversal.tensor_ext fun γ ↦ ?_
  have hΦ (t : M ⊗[R] (C ⊗[R] C)) :
      (f.restrictMulRight (s γ)).toLinearMap.lTensor (M ⊗[R] D) (rightComm R M C D
        ((f.restrictMulRight (s δ)).toLinearMap.lTensor (M ⊗[R] C)
          ((TensorProduct.assoc R M C C).symm t))) =
      rightComm R M D D ((TensorProduct.assoc R M D D).symm
        (((ρ γ⁻¹).lTensor D).lTensor M ((map (f.restrictMulRight (s γ)).toLinearMap
        (ρ γ ∘ₗ (f.restrictMulRight (s δ)).toLinearMap)).lTensor M t))) := by
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m t =>
      induction t with
      | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
      | tmul x y => simp
  rw [hΦ, hΦ, ht]

section OfRepresentation

variable [Comodule R D M] (τ : Representation R Γ M)
  (hτ : ∀ γ m, coact (τ γ m) = map (τ γ) (ρ γ) (coact (R := R) (C := D) m))

/-- The function `n * γ ↦ n • (τ γ m)` on `L`. -/
private noncomputable def coactOfRepresentation : M →ₗ[R] M ⊗[R] C :=
  (h.isRightTransversal.tensorEquiv M).symm.toLinearMap ∘ₗ LinearMap.pi fun γ ↦ coact ∘ₗ τ γ

private theorem lTensor_coactOfRepresentation (γ : Γ) (m : M) :
    (f.restrictMulRight (s γ)).toLinearMap.lTensor M (h.coactOfRepresentation τ m) =
      coact (τ γ m) := by
  rw [← h.isRightTransversal.tensorEquiv_apply, coactOfRepresentation, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.pi_apply,
    LinearMap.comp_apply]

include hτ in
private theorem coassoc_coactOfRepresentation :
    TensorProduct.assoc R M C C ∘ₗ (h.coactOfRepresentation τ).rTensor C ∘ₗ
        h.coactOfRepresentation τ =
      comul.lTensor M ∘ₗ h.coactOfRepresentation τ :=
  LinearMap.ext fun m ↦ h.tensor_tensor_ext fun γ δ ↦ by
    have hc : (map (f.restrictMulRight (s γ)).toLinearMap
        (ρ γ ∘ₗ (f.restrictMulRight (s δ)).toLinearMap)) ∘ₗ comul =
        comul ∘ₗ (f.restrictMulRight (s (γ * δ))).toLinearMap :=
      LinearMap.ext (h.map_restrictMulRight_comul γ δ)
    have hassoc (t : M ⊗[R] C) : (map (f.restrictMulRight (s γ)).toLinearMap
        (ρ γ ∘ₗ (f.restrictMulRight (s δ)).toLinearMap)).lTensor M (TensorProduct.assoc R M C C
          ((h.coactOfRepresentation τ).rTensor C t)) =
        TensorProduct.assoc R M D D ((coact (R := R) (C := D)).rTensor D
          (map (τ γ) (ρ γ) ((f.restrictMulRight (s δ)).toLinearMap.lTensor M t))) := by
      induction t with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul m x =>
        rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
          LinearMap.rTensor_tmul, ← h.lTensor_coactOfRepresentation τ]
        induction h.coactOfRepresentation τ m with
        | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
        | tmul m y => simp
    -- Both sides are the function `(n, m) ↦ (n * m) • (τ (γ * δ) m₀)` on `N × N`.
    have hl : TensorProduct.assoc R M D D ((coact (R := R) (C := D)).rTensor D
        (map (τ γ) (ρ γ) (coact (τ δ m)))) = comul.lTensor M (coact (τ (γ * δ) m)) := by
      rw [← hτ, Comodule.coassoc_apply, map_mul, mul_apply_eq_comp]
    have hr : (map (f.restrictMulRight (s γ)).toLinearMap
        (ρ γ ∘ₗ (f.restrictMulRight (s δ)).toLinearMap)).lTensor M
          (comul.lTensor M (h.coactOfRepresentation τ m)) =
        comul.lTensor M (coact (τ (γ * δ) m)) := by
      rw [← LinearMap.lTensor_comp_apply, hc, LinearMap.lTensor_comp_apply,
        h.lTensor_coactOfRepresentation τ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hassoc, h.lTensor_coactOfRepresentation τ, hl, hr]

private theorem lTensor_counit_coactOfRepresentation :
    counit.lTensor M ∘ₗ h.coactOfRepresentation τ = (TensorProduct.mk R M R).flip 1 := by
  have hc : counit (R := R) (A := C) = counit ∘ₗ (f.restrictMulRight (s 1)).toLinearMap := by
    ext x
    simp
  ext m
  rw [LinearMap.comp_apply, hc, LinearMap.lTensor_comp_apply, h.lTensor_coactOfRepresentation τ]
  simp

/-- **Construction of representations of `L`.** A representation of `N` on `M`, with an action `τ`
of `Γ` on `M` such that `n • τ γ m = τ γ ((γ⁻¹ * n * γ) • m)`, gives a representation of `L` on `M`.
-/
@[implicit_reducible]
noncomputable def comoduleOfRepresentation : Comodule R C M where
  coact := h.coactOfRepresentation τ
  coassoc := h.coassoc_coactOfRepresentation τ hτ
  lTensor_counit_comp_coact := h.lTensor_counit_coactOfRepresentation τ

/-- The restriction of `comoduleOfRepresentation` to `N` is the given representation of `N`. -/
theorem corestrictCoact_comoduleOfRepresentation (m : M) :
    letI := h.comoduleOfRepresentation τ hτ
    corestrictCoact f.toCoalgHom m = coact (R := R) (C := D) m := by
  let := h.comoduleOfRepresentation τ hτ
  have := h.lTensor_coactOfRepresentation τ 1 m
  rw [map_one, map_one, BialgHom.restrictMulRight_one, one_apply_eq_self,
    ← BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap, LinearMap.lTensor_def] at this
  exact (corestrictCoact_apply _ _).trans this

/-- The elements of `Γ` act on `comoduleOfRepresentation` through the given action. -/
@[simp]
theorem basePointsRepresentation_comoduleOfRepresentation (γ : Γ) (m : M) :
    letI := h.comoduleOfRepresentation τ hτ
    basePointsRepresentation (H := C) M (s γ) m = τ γ m := by
  let := h.comoduleOfRepresentation τ hτ
  have hs : (s γ).ofConv.toLinearMap = counit ∘ₗ (f.restrictMulRight (s γ)).toLinearMap := by
    ext x
    simp
  rw [basePointsRepresentation_apply_eq_tensorComponent, hs, LinearMap.tensorComponent_def,
    LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  refine congr(TensorProduct.rid R M
    (counit.lTensor M $(h.lTensor_coactOfRepresentation τ γ m))).trans ?_
  simp

end OfRepresentation

end Group

end IsSplitExtension

end TauCeti.ConstantGroup
