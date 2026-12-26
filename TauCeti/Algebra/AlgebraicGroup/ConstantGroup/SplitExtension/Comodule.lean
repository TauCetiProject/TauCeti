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

section TensorEquiv

variable {R C D Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C]
  [CommSemiring D] [Bialgebra R D] [Monoid Γ] [Finite Γ] {f : C →ₐc[R] D}
  {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)
  {M : Type*} [AddCommMonoid M] [Module R M]

variable (M) in
/-- An element of `M ⊗ C`, that is, a function on `L` with values in `M`, is a family of functions
on `N` indexed by `Γ`. -/
noncomputable def tensorEquiv : M ⊗[R] C ≃ₗ[R] (Γ → M ⊗[R] D) := by
  classical
  let := Fintype.ofFinite Γ
  exact (h.algEquiv.toLinearEquiv.lTensor M).trans (piRight R R M fun _ : Γ ↦ D)

/-- The component at `γ` of a function `l ↦ t l` on `L` is `n ↦ t (n * γ)`. -/
@[simp]
theorem tensorEquiv_apply (t : M ⊗[R] C) (γ : Γ) :
    h.tensorEquiv M t γ = (f.restrictMulRight (s γ)).toLinearMap.lTensor M t := by
  induction t with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul m x => simp [tensorEquiv]

include h in
/-- Two functions on `L` with values in `M` are equal if they agree on each translate `N * γ`. -/
theorem tensor_ext {t t' : M ⊗[R] C}
    (ht : ∀ γ, (f.restrictMulRight (s γ)).toLinearMap.lTensor M t =
      (f.restrictMulRight (s γ)).toLinearMap.lTensor M t') : t = t' :=
  (h.tensorEquiv M).injective <| funext fun γ ↦ by simpa using ht γ

end TensorEquiv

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
  map_coact := LinearMap.ext fun m ↦ h.tensor_ext fun γ ↦ by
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

section Group

variable {R C D Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C]
  [CommSemiring D] [Bialgebra R D] [Group Γ] [Finite Γ] {f : C →ₐc[R] D}
  {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)
  {M : Type*} [AddCommMonoid M] [Module R M]

include h in
/-- Two functions on `L × L` with values in `M` are equal if they agree at all
`(n * γ, (γ⁻¹ * m * γ) * δ)`. -/
private theorem tensor_tensor_ext {t t' : M ⊗[R] (C ⊗[R] C)}
    (ht : ∀ γ δ, (map (f.restrictMulRight (s γ)).toLinearMap
        (ρ γ ∘ₗ (f.restrictMulRight (s δ)).toLinearMap)).lTensor M t =
      (map (f.restrictMulRight (s γ)).toLinearMap
        (ρ γ ∘ₗ (f.restrictMulRight (s δ)).toLinearMap)).lTensor M t') : t = t' := by
  refine (TensorProduct.assoc R M C C).symm.injective <| h.tensor_ext fun δ ↦
      (rightComm R M C D).injective <| h.tensor_ext fun γ ↦ ?_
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
  (h.tensorEquiv M).symm.toLinearMap ∘ₗ LinearMap.pi fun γ ↦ coact ∘ₗ τ γ

private theorem lTensor_coactOfRepresentation (γ : Γ) (m : M) :
    (f.restrictMulRight (s γ)).toLinearMap.lTensor M (h.coactOfRepresentation τ m) =
      coact (τ γ m) := by
  rw [← h.tensorEquiv_apply, coactOfRepresentation, LinearMap.comp_apply,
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
