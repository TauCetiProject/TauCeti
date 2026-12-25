/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Monoidal

/-!
# The equivariant Picard group of a comodule algebra

Let `H` be a commutative bialgebra over `R`, and let `A` be a commutative `H`-comodule algebra. The
*equivariant Picard group* `TauCeti.EquivariantPic R H A` is the group of isomorphism classes of
invertible objects in the monoidal category of relative Hopf modules. For the affine monoid scheme
`G = Spec H` that acts on `X = Spec A`, these are the invertible `G`-equivariant quasi-coherent
modules on `X`.

If `H` is a Hopf algebra, a character of `G` is a group-like element `χ` of `H`. It gives the module
`A` with the coaction `a ↦ ∑ a₀ ⊗ a₁ χ`. The class of this module is trivial in `Pic A`, but in the
equivariant Picard group it is trivial if and only if a unit `a` of `A` satisfies
`coact a = a ⊗ χ`.

## Main definitions

* `TauCeti.EquivariantPic R H A`: the equivariant Picard group.
* `TauCeti.EquivariantPic.mk`: the class of an object with a tensor inverse.
* `TauCeti.EquivariantPic.toPic`: the homomorphism to `Pic A` that forgets the coaction.
* `TauCeti.RelativeHopfModuleCat.twist`: the module `A` twisted by a group-like element.
* `TauCeti.EquivariantPic.ofGroupLike`: the homomorphism from the group-like elements.

## Main results

* `TauCeti.EquivariantPic.toPic_ofGroupLike`: the class of a character is trivial in `Pic A`.
* `TauCeti.EquivariantPic.ofGroupLike_eq_one_iff`: the class of a character `χ` is trivial if and
  only if `χ` is the weight of a unit of `A`.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer, 1994,
  Chapter 1, §3.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w u v

namespace TauCeti

open Comodule (coact)

variable {R : Type u} {H : Type v} {A : Type w} [CommSemiring R] [CommSemiring H]
  [CommRing A] [Algebra R A]

namespace RelativeHopfModuleCat

/-- `isoMk` for two objects. The twists below have the underlying type `A`, so their coactions must
come from the objects and not from instance search on that type. -/
private noncomputable def isoOfCoact [Bialgebra R H] [ComoduleAlgebra R H A]
    {X Y : RelativeHopfModuleCat.{w} R H A} (e : X ≃ₗ[A] Y)
    (he : ∀ x : X, coact (R := R) (C := H) (e x) =
      (e.toLinearMap.restrictScalars R).rTensor H (coact x)) : X ≅ Y :=
  isoMk e he

/-- The map of `isoOfCoact e he` is `e`. -/
private theorem isoOfCoact_hom_apply [Bialgebra R H] [ComoduleAlgebra R H A]
    {X Y : RelativeHopfModuleCat.{w} R H A} (e : X ≃ₗ[A] Y) (he) (x : X) :
    (isoOfCoact (R := R) (H := H) e he).hom.hom x = e x :=
  LinearMap.congr_fun (isoMk_hom_hom ..) x

/-! ### The twist of `A` by a group-like element -/

section Twist

variable [Bialgebra R H] [ComoduleAlgebra R H A]

/-- The comodule `A` with the coaction `a ↦ ∑ a₀ ⊗ a₁ χ`. -/
@[instance_reducible]
private noncomputable def twistComodule (χ : GroupLike R H) : Comodule R H A where
  coact := LinearMap.mulRight R ((1 : A) ⊗ₜ[R] χ.val) ∘ₗ coact
  coassoc := by
    have h₁ (y : A ⊗[R] H) (h : H) :
        TensorProduct.assoc R A H H ((y * ((1 : A) ⊗ₜ[R] χ.val)) ⊗ₜ[R] (h * χ.val)) =
          TensorProduct.assoc R A H H (y ⊗ₜ[R] h) * ((1 : A) ⊗ₜ[R] (χ.val ⊗ₜ[R] χ.val)) := by
      induction y with
      | add y z hy hz => simp only [add_mul, TensorProduct.add_tmul, map_add, hy, hz]
      | tmul b k => simp
    have h₂ (x : A ⊗[R] H) :
        TensorProduct.assoc R A H H ((LinearMap.mulRight R ((1 : A) ⊗ₜ[R] χ.val) ∘ₗ coact).rTensor H
            (x * ((1 : A) ⊗ₜ[R] χ.val))) =
          TensorProduct.assoc R A H H ((coact (R := R) (C := H) (M := A)).rTensor H x) *
            ((1 : A) ⊗ₜ[R] (χ.val ⊗ₜ[R] χ.val)) := by
      induction x with
      | add x y hx hy => simp only [add_mul, map_add, hx, hy]
      | tmul a h => simpa using h₁ (coact a) h
    have h₃ (x : A ⊗[R] H) :
        Coalgebra.comul.lTensor A (x * ((1 : A) ⊗ₜ[R] χ.val)) =
          Coalgebra.comul.lTensor A x * ((1 : A) ⊗ₜ[R] (χ.val ⊗ₜ[R] χ.val)) := by
      have h := map_mul (Algebra.TensorProduct.map (AlgHom.id R A) (Bialgebra.comulAlgHom R H))
        x ((1 : A) ⊗ₜ[R] χ.val)
      rwa [Algebra.TensorProduct.map_tmul, map_one, Bialgebra.comulAlgHom_apply,
        χ.isGroupLikeElem_val.comul_eq_tmul_self] at h
    refine LinearMap.ext fun a ↦ ?_
    have hc := LinearMap.congr_fun (Comodule.coassoc (R := R) (C := H) (M := A)) a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.mulRight_apply]
    rw [h₂, h₃, hc]
  lTensor_counit_comp_coact := by
    have h (x : A ⊗[R] H) : Coalgebra.counit.lTensor A (x * ((1 : A) ⊗ₜ[R] χ.val)) =
        Coalgebra.counit.lTensor A x := by
      induction x with
      | add x y hx hy => simp only [add_mul, map_add, hx, hy]
      | tmul a h => simp [χ.isGroupLikeElem_val.counit_eq_one]
    refine LinearMap.ext fun a ↦ ?_
    refine (h (coact a)).trans ?_
    exact LinearMap.congr_fun (Comodule.lTensor_counit_comp_coact (R := R) (C := H) (M := A)) a

/-- The twisted coaction makes `A` a relative Hopf module. -/
private theorem isRelativeHopfModule_twistComodule (χ : GroupLike R H) :
    letI := twistComodule (A := A) χ
    IsRelativeHopfModule R H A A := by
  -- No local instance here: the coaction of `A` on `a` must stay the one of the comodule algebra.
  refine @IsRelativeHopfModule.mk R H A A _ _ _ _ _ _ _ _ _ _ (twistComodule χ) fun a b ↦ ?_
  have h (x y : A ⊗[R] H) : (TensorProduct.lift (Algebra.lsmul R R A).toLinearMap).rTensor H
      (Comodule.tensorCombine (x ⊗ₜ[R] y)) = x * y := by
    induction x with
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hx']
    | tmul c h =>
      induction y with
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, mul_add, hy, hy']
      | tmul d h' => simp
  -- The two factors of `A ⊗[R] A` carry different coactions, so the instances are given by hand.
  have ht := @Comodule.tensorCoact_tmul R H A A _ _ _ _ _ (ComoduleAlgebra.toComodule) _ _
    (twistComodule χ) a b
  refine Eq.trans ?_ (congrArg _ ht).symm
  rw [h, smul_eq_mul]
  -- The coaction on the twist is the coaction of `A` times `1 ⊗ χ`, by definition.
  change coact (R := R) (C := H) (a * b) * ((1 : A) ⊗ₜ[R] χ.val) =
    coact a * (coact b * ((1 : A) ⊗ₜ[R] χ.val))
  rw [ComoduleAlgebra.coact_mul, mul_assoc]

/-- The relative Hopf module `A` with the coaction `a ↦ ∑ a₀ ⊗ a₁ χ`, for a group-like element `χ`
of `H`. For the action of `G = Spec H` on `X = Spec A`, this is the trivial line bundle on which `G`
acts through `χ`. -/
noncomputable def twist (χ : GroupLike R H) : RelativeHopfModuleCat.{w} R H A where
  carrier := A
  comodule := twistComodule χ
  isRelativeHopfModule := isRelativeHopfModule_twistComodule χ

/-- The underlying module of the twist is `A`. -/
noncomputable def twistEquiv (χ : GroupLike R H) : A ≃ₗ[A] twist (A := A) χ :=
  .refl A A

/-- The coaction on the twist is `a ↦ ∑ a₀ ⊗ a₁ χ`. -/
@[simp]
theorem coact_twistEquiv (χ : GroupLike R H) (a : A) :
    coact (R := R) (C := H) (twistEquiv χ a) =
      ((twistEquiv χ).toLinearMap.restrictScalars R).rTensor H
        (coact a * ((1 : A) ⊗ₜ[R] χ.val)) :=
  -- `twistEquiv χ` is the identity of `A`.
  (LinearMap.rTensor_id_apply H A _).symm

/-- The twist by the trivial element is the unit. -/
noncomputable def twistOne : 𝟙_ (RelativeHopfModuleCat.{w} R H A) ≅ twist 1 :=
  isoOfCoact (twistEquiv 1) fun a ↦ by
    refine (coact_twistEquiv 1 a).trans ?_
    rw [GroupLike.val_one, ← Algebra.TensorProduct.one_def, mul_one]

/-- The multiplication `a ⊗ b ↦ a b` as an equivalence from the tensor product of two twists. -/
private noncomputable def twistMulEquiv (χ ψ : GroupLike R H) :
    twist (A := A) χ ⊗[A] twist (A := A) ψ ≃ₗ[A] twist (A := A) (χ * ψ) :=
  (TensorProduct.congr (twistEquiv χ).symm (twistEquiv ψ).symm).trans
    ((TensorProduct.lid A A).trans (twistEquiv (χ * ψ)))

/-- `twistMulEquiv` multiplies the two factors. -/
private theorem twistMulEquiv_tmul (χ ψ : GroupLike R H) (a b : A) :
    twistMulEquiv χ ψ (twistEquiv χ a ⊗ₜ twistEquiv ψ b) = twistEquiv (χ * ψ) (a * b) := by
  simp [twistMulEquiv]

/-- `twistMulEquiv` takes the combined coaction terms to their product. -/
private theorem rTensor_twistMulEquiv (χ ψ : GroupLike R H) (x y : A ⊗[R] H) :
    ((twistMulEquiv (A := A) χ ψ).toLinearMap.restrictScalars R).rTensor H
        ((TensorProduct.mapOfCompatibleSMul A R R (twist (A := A) χ) (twist (A := A) ψ)).rTensor H
          (Comodule.tensorCombine (((twistEquiv χ).toLinearMap.restrictScalars R).rTensor H x ⊗ₜ[R]
            ((twistEquiv ψ).toLinearMap.restrictScalars R).rTensor H y))) =
      ((twistEquiv (χ * ψ)).toLinearMap.restrictScalars R).rTensor H (x * y) := by
  induction x with
  | add x x' hx hx' => simp only [map_add, add_mul, TensorProduct.add_tmul, hx, hx']
  | tmul a h =>
    induction y with
    | add y y' hy hy' => simp only [map_add, mul_add, TensorProduct.tmul_add, hy, hy']
    | tmul b h' => simp [twistMulEquiv_tmul]

/-- `twistMulEquiv` commutes with the coactions. -/
private theorem coact_twistMulEquiv (χ ψ : GroupLike R H)
    (z : twist (A := A) χ ⊗[A] twist (A := A) ψ) :
    coact (R := R) (C := H) (twistMulEquiv χ ψ z) =
      ((twistMulEquiv χ ψ).toLinearMap.restrictScalars R).rTensor H
        (IsRelativeHopfModule.baseTensorCoact R H A _ _ z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m n =>
    obtain ⟨a, rfl⟩ := (twistEquiv χ).surjective m
    obtain ⟨b, rfl⟩ := (twistEquiv ψ).surjective n
    rw [IsRelativeHopfModule.baseTensorCoact_tmul, coact_twistEquiv, coact_twistEquiv,
      rTensor_twistMulEquiv, twistMulEquiv_tmul, coact_twistEquiv, mul_mul_mul_comm,
      ComoduleAlgebra.coact_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, GroupLike.val_mul]

attribute [local instance] IsRelativeHopfModule.baseTensor
  IsRelativeHopfModule.isRelativeHopfModule_baseTensor in
/-- The tensor product of the twists by two group-like elements is the twist by their product. -/
noncomputable def twistMul (χ ψ : GroupLike R H) :
    twist (A := A) χ ⊗ twist ψ ≅ twist (χ * ψ) :=
  isoOfCoact (twistMulEquiv χ ψ) (by exact coact_twistMulEquiv χ ψ)

attribute [local instance] IsRelativeHopfModule.baseTensor
  IsRelativeHopfModule.isRelativeHopfModule_baseTensor in
/-- `twistMul` multiplies the two factors. -/
@[simp]
theorem twistMul_hom_hom_tmul (χ ψ : GroupLike R H) (a b : A) :
    (twistMul χ ψ).hom.hom (twistEquiv χ a ⊗ₜ[A] twistEquiv ψ b) = twistEquiv (χ * ψ) (a * b) :=
  (isoOfCoact_hom_apply ..).trans (twistMulEquiv_tmul χ ψ a b)

end Twist

/-- The twist by `χ⁻¹` is a tensor inverse of the twist by `χ`. -/
noncomputable def twistInv [HopfAlgebra R H] [ComoduleAlgebra R H A] (χ : GroupLike R H) :
    twist (A := A) χ ⊗ twist χ⁻¹ ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A) :=
  twistMul χ χ⁻¹ ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ twistOne.symm

end RelativeHopfModuleCat

open RelativeHopfModuleCat

/-! ### The group -/

section Group

variable [Bialgebra R H] [ComoduleAlgebra R H A]

variable (R H A) in
/-- The **equivariant Picard group** of a commutative comodule algebra `A` over a commutative
bialgebra `H`: the invertible objects of the monoidal category of relative Hopf modules, up to
isomorphism. -/
-- An `abbrev`, so that the group structure and the lemmas on units apply.
abbrev EquivariantPic := (Skeleton (RelativeHopfModuleCat.{w} R H A))ˣ

namespace EquivariantPic

variable {X Y X' Y' : RelativeHopfModuleCat.{w} R H A}

/-- The class of a relative Hopf module `X` with a tensor inverse `Y`. -/
noncomputable def mk (e : X ⊗ Y ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) : EquivariantPic R H A :=
  Units.mkOfMulEqOne (toSkeleton X) (toSkeleton Y) <| by
    rw [← Skeleton.toSkeleton_tensorObj]
    exact Quotient.sound ⟨e⟩

/-- The underlying isomorphism class of `mk e` is the class of `X`. -/
@[simp]
theorem val_mk (e : X ⊗ Y ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) :
    (mk e : Skeleton (RelativeHopfModuleCat.{w} R H A)) = toSkeleton X :=
  (rfl)

/-- Each element of the equivariant Picard group is the class of an object with a tensor inverse. -/
theorem exists_mk_eq (L : EquivariantPic R H A) :
    ∃ (X Y : RelativeHopfModuleCat.{w} R H A) (e : X ⊗ Y ≅ 𝟙_ _), mk e = L :=
  ⟨_, _, (Quotient.eq.mp L.val_inv).some, Units.ext <| (val_mk _).trans (Quotient.out_eq _)⟩

/-- Two classes are equal if and only if the objects are isomorphic. -/
theorem mk_eq_mk_iff (e : X ⊗ Y ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A))
    (e' : X' ⊗ Y' ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) :
    mk e = mk e' ↔ Nonempty (X ≅ X') := by
  rw [Units.ext_iff, val_mk, val_mk, toSkeleton_eq_toSkeleton_iff]

/-- The class of `X` is trivial if and only if `X` is isomorphic to the unit. -/
theorem mk_eq_one_iff (e : X ⊗ Y ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) :
    mk e = 1 ↔ Nonempty (X ≅ 𝟙_ _) := by
  rw [Units.ext_iff, val_mk, Units.val_one, Skeleton.one_eq, toSkeleton_eq_toSkeleton_iff]

/-- The module under a representative of a class is an invertible `A`-module. -/
instance invertible_out (L : EquivariantPic R H A) : Module.Invertible A L.val.out :=
  .left (N := L.inv.out) (by exact isoToLinearEquiv (Quotient.eq.mp L.val_inv).some)

/-- The class in `Pic A` does not depend on the representative. -/
private theorem mk_out_eq (L : EquivariantPic R H A) {X : RelativeHopfModuleCat.{w} R H A}
    [Module.Invertible A X] (h : L.val = toSkeleton X) :
    CommRing.Pic.mk A L.val.out = CommRing.Pic.mk A X :=
  CommRing.Pic.mk_eq_mk_iff.mpr
    ⟨isoToLinearEquiv (toSkeleton_eq_toSkeleton_iff.mp ((Quotient.out_eq _).trans h)).some⟩

/-- The homomorphism to the Picard group of `A` that forgets the coaction. -/
noncomputable def toPic : EquivariantPic R H A →* CommRing.Pic A :=
  .mk' (fun L ↦ CommRing.Pic.mk A L.val.out) fun L M ↦ by
    have h : (L * M).val = toSkeleton (L.val.out ⊗ M.val.out) := by
      rw [Skeleton.toSkeleton_tensorObj, Units.val_mul]
      exact congrArg₂ (· * ·) (Quotient.out_eq _).symm (Quotient.out_eq _).symm
    have : Module.Invertible A ↑(L.val.out ⊗ M.val.out) :=
      inferInstanceAs (Module.Invertible A (L.val.out ⊗[A] M.val.out))
    exact (mk_out_eq (L * M) h).trans CommRing.Pic.mk_tensor

/-- `toPic` sends a class to the class of each invertible `A`-module that represents it. -/
theorem toPic_eq (L : EquivariantPic R H A) {X : RelativeHopfModuleCat.{w} R H A}
    [Module.Invertible A X] (h : L.val = toSkeleton X) : toPic L = CommRing.Pic.mk A X :=
  mk_out_eq L h

end EquivariantPic

end Group

namespace EquivariantPic

variable [HopfAlgebra R H] [ComoduleAlgebra R H A]

/-- The class of `A` with the coaction `a ↦ ∑ a₀ ⊗ a₁ χ`, as a homomorphism from the group-like
elements `χ` of `H`. These are the characters of the affine group scheme `Spec H`. -/
noncomputable def ofGroupLike : GroupLike R H →* EquivariantPic R H A :=
  .mk' (fun χ ↦ mk (twistInv χ)) fun χ ψ ↦ Units.ext <| by
    rw [Units.val_mul, val_mk, val_mk, val_mk, ← Skeleton.toSkeleton_tensorObj]
    exact (toSkeleton_eq_toSkeleton_iff.mpr ⟨twistMul χ ψ⟩).symm

/-- The class of a group-like element is the class of the twist of `A` by it. -/
theorem ofGroupLike_apply (χ : GroupLike R H) : ofGroupLike (A := A) χ = mk (twistInv χ) :=
  (rfl)

/-- The class of a group-like element goes to the trivial class of the Picard group of `A`. -/
@[simp]
theorem toPic_ofGroupLike (χ : GroupLike R H) : toPic (ofGroupLike (A := A) χ) = 1 := by
  have : Module.Invertible A (twist (A := A) χ) := .congr (twistEquiv χ)
  exact (toPic_eq _ (val_mk (twistInv χ))).trans
    (CommRing.Pic.mk_eq_one_iff.mpr ⟨(twistEquiv χ).symm⟩)

/-- The class of `χ` is trivial if and only if `χ` is the weight of a unit of `A`. -/
theorem ofGroupLike_eq_one_iff (χ : GroupLike R H) :
    ofGroupLike (A := A) χ = 1 ↔
      ∃ a : Aˣ, coact (R := R) (C := H) (a : A) = (a : A) ⊗ₜ[R] χ.val := by
  refine (mk_eq_one_iff (twistInv χ)).trans ⟨fun ⟨f⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · let g : A ≃ₗ[A] A := (twistEquiv χ).trans (isoToLinearEquiv f)
    have hg : g.symm 1 * g 1 = 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, g.apply_symm_apply]
    refine ⟨.mkOfMulEqOne (g 1) (g.symm 1) ((mul_comm _ _).trans hg), ?_⟩
    have hf : g 1 = f.hom.hom (twistEquiv χ 1) := isoToLinearEquiv_apply f _
    rw [Units.val_mkOfMulEqOne]
    rw [hf]
    refine (f.hom.map_coact (twistEquiv χ 1)).trans ?_
    rw [coact_twistEquiv, ComoduleAlgebra.coact_one, one_mul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul]
    -- The module under the unit object is `A`, so both sides are `f (twistEquiv χ 1) ⊗ χ`.
    rfl
  · let e : twist (A := A) χ ≃ₗ[A] A := (twistEquiv χ).symm.trans (LinearEquiv.smulOfUnit a)
    have he (b : A) : e (twistEquiv χ b) = a * b := by
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      exact Units.smul_def a b
    have h (x : A ⊗[R] H) : ((a : A) ⊗ₜ[R] χ.val) * x = (e.toLinearMap.restrictScalars R).rTensor H
        (((twistEquiv χ).toLinearMap.restrictScalars R).rTensor H (x * ((1 : A) ⊗ₜ[R] χ.val))) := by
      induction x with
      | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
      | tmul b h => simp [he, mul_comm χ.val]
    refine ⟨isoOfCoact (Y := 𝟙_ _) e fun m ↦ ?_⟩
    obtain ⟨b, rfl⟩ := (twistEquiv χ).surjective m
    rw [he, ComoduleAlgebra.coact_mul, ha, coact_twistEquiv, h]

end EquivariantPic

end TauCeti
