/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
public import TauCeti.AlgebraicGeometry.AbelianScheme.SerreTensor.Basic
public import TauCeti.CategoryTheory.Preadditive.BalancedHom.Biproduct
public import TauCeti.LinearAlgebra.RegularRightModule

/-!
# Functoriality of the Serre tensor construction

Let a ring `R` act on commutative abelian schemes `A` and `A'` over an arbitrary scheme `S`. A
linear map `f : M → M'` of finite projective right `R`-modules and an `R`-equivariant homomorphism
`u : A ⟶ A'` induce a homomorphism `f ⊗ u : M ⊗_R A ⟶ M' ⊗_R A'`, given on points by
`m ⊗ x ↦ f m ⊗ u x`. This is functorial and additive in both variables, and the Serre tensor
commutes with finite products in both variables. The base-change isomorphism is natural in both
variables.

Equivariance of `u` is stated as `ρ r ≫ u = u ≫ ρ' r` for all `r`, in the category of commutative
group schemes. The diagonal action on `A ×_S A'` is any action for which both projections are
equivariant.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorMap`: the homomorphism `f ⊗ u`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorMapIso`: the isomorphism `f ⊗ u` for
  isomorphisms `f` and `u`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorEndAction`: the action of the endomorphisms of
  `M` on `M ⊗_R A`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorRegularIso`: `R ⊗_R A ≅ A`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorPiIso`: `Rⁿ ⊗_R A ≅ Aⁿ`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorIsoIdentity`: `0 ⊗_R A ≅ S`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorProdModuleIso`:
  `(M × M') ⊗_R A ≅ (M ⊗_R A) ×_S (M' ⊗_R A)`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorProdIso`:
  `M ⊗_R (A ×_S A') ≅ (M ⊗_R A) ×_S (M ⊗_R A')`.

## References

* B. Conrad, *Gross–Zagier revisited*, §7, Theorem 7.2.
* C.-L. Chai, B. Conrad and F. Oort, *Complex multiplication and lifting problems*, §1.7.4.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonObj MulOpposite CategoryTheory.Preadditive

open scoped CategoryTheory.MonObj

universe w w' w'' v u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} {A A' A'' : AbelianScheme S} [IsCommMonObj A.toOver]
  [IsCommMonObj A'.toOver] [IsCommMonObj A''.toOver] {R : Type v} [Ring R]
  (ρ : R →+* End (CommGrp.mk A.toOver)) (ρ' : R →+* End (CommGrp.mk A'.toOver))
  (ρ'' : R →+* End (CommGrp.mk A''.toOver))
  {M : Type w} {M' : Type w'} {M'' : Type w''}
  [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M]
  [Module.Projective Rᵐᵒᵖ M] [AddCommGroup M'] [Module Rᵐᵒᵖ M'] [Module.Finite Rᵐᵒᵖ M']
  [Module.Projective Rᵐᵒᵖ M'] [AddCommGroup M''] [Module Rᵐᵒᵖ M''] [Module.Finite Rᵐᵒᵖ M'']
  [Module.Projective Rᵐᵒᵖ M'']

/-! ### Induced homomorphisms -/

/-- **The homomorphism `f ⊗ u : M ⊗_R A ⟶ M' ⊗_R A'`** induced by a linear map `f` of right modules
and an equivariant homomorphism `u` of abelian schemes. -/
def serreTensorMap (f : M →ₗ[Rᵐᵒᵖ] M') (u : A ⟶ A')
    (hu : ∀ r, (ρ r).asHom ≫ homEquivCommGrp A A' u = homEquivCommGrp A A' u ≫ (ρ' r).asHom) :
    serreTensor ρ M ⟶ serreTensor ρ' M' :=
  (homEquivCommGrp _ _).symm ((isUniversal_serreTensorBalancedHom ρ M).map
    (serreTensorBalancedHom ρ' M') f (homEquivCommGrp A A' u) hu)

section Map

variable {ρ ρ' ρ''} (f : M →ₗ[Rᵐᵒᵖ] M') (f' : M' →ₗ[Rᵐᵒᵖ] M'') (u : A ⟶ A') (u' : A' ⟶ A'')
  (hu : ∀ r, (ρ r).asHom ≫ homEquivCommGrp A A' u = homEquivCommGrp A A' u ≫ (ρ' r).asHom)
  (hu' : ∀ r, (ρ' r).asHom ≫ homEquivCommGrp A' A'' u' =
    homEquivCommGrp A' A'' u' ≫ (ρ'' r).asHom)

@[simp]
theorem homEquivCommGrp_serreTensorMap :
    homEquivCommGrp _ _ (serreTensorMap ρ ρ' f u hu) =
      (isUniversal_serreTensorBalancedHom ρ M).map (serreTensorBalancedHom ρ' M') f
        (homEquivCommGrp A A' u) hu :=
  (homEquivCommGrp _ _).apply_symm_apply _

/-- The homomorphism `f ⊗ u` sends `m ⊗ x` to `f m ⊗ u x`, as an identity of homomorphisms from `A`
to `M' ⊗_R A'`. -/
theorem serreTensorBalancedHom_comp_map (m : M) :
    (serreTensorBalancedHom ρ M).val m ≫ homEquivCommGrp _ _ (serreTensorMap ρ ρ' f u hu) =
      homEquivCommGrp A A' u ≫ (serreTensorBalancedHom ρ' M').val (f m) := by
  simp

/-- **The homomorphism `f ⊗ u` on points**: it sends `m ⊗ x` to `f m ⊗ u x`. -/
theorem toMul_serreTensorPointsEquiv_tmul_comp_map {T : (Over S)ᵒᵖ} (m : M)
    (x : (CommGrp.pointsModule ρ).obj T) (y : (CommGrp.pointsModule ρ').obj T)
    (hy : (CommGrp.pointsModuleEquiv ρ' T y).toMul =
      (CommGrp.pointsModuleEquiv ρ T x).toMul ≫ toOverHom u) :
    (serreTensorPointsEquiv ρ M T (BalancedTensorProduct.tmul ℤ R m x)).toMul ≫
        toOverHom (serreTensorMap ρ ρ' f u hu) =
      (serreTensorPointsEquiv ρ' M' T (BalancedTensorProduct.tmul ℤ R (f m) y)).toMul := by
  have h := congrArg (fun g ↦ g.hom.hom.hom) (serreTensorBalancedHom_comp_map f u hu m)
  simp only [CommGrp.comp_hom, Grp.comp_hom_hom, homEquivCommGrp_apply_hom_hom_hom] at h
  rw [toMul_serreTensorPointsEquiv_tmul, toMul_serreTensorPointsEquiv_tmul, hy, Category.assoc,
    Category.assoc, h]

variable (ρ M) in
/-- The identities induce the identity of the Serre tensor. -/
@[simp]
theorem serreTensorMap_id : serreTensorMap ρ ρ (.id : M →ₗ[Rᵐᵒᵖ] M) (𝟙 A) (by simp) = 𝟙 _ :=
  serreTensor_hom_ext fun m ↦ by simp

/-- **The Serre tensor is functorial.** -/
theorem serreTensorMap_comp :
    serreTensorMap ρ ρ'' (f' ∘ₗ f) (u ≫ u')
        (fun r ↦ by rw [homEquivCommGrp_comp, reassoc_of% hu r, hu' r, Category.assoc]) =
      serreTensorMap ρ ρ' f u hu ≫ serreTensorMap ρ' ρ'' f' u' hu' :=
  serreTensor_hom_ext fun m ↦ by simp

/-- The homomorphism `f ⊗ u` is additive in `f`. -/
theorem homEquivCommGrp_serreTensorMap_add_left (g : M →ₗ[Rᵐᵒᵖ] M') :
    homEquivCommGrp _ _ (serreTensorMap ρ ρ' (f + g) u hu) =
      homEquivCommGrp _ _ (serreTensorMap ρ ρ' f u hu) +
        homEquivCommGrp _ _ (serreTensorMap ρ ρ' g u hu) := by
  simp only [homEquivCommGrp_serreTensorMap, BalancedHom.IsUniversal.map_add_left]

/-- The homomorphism `f ⊗ u` is additive in `u`: if `w` is the sum of `u` and `t` for the group law
of `A'`, then `f ⊗ w` is the sum of `f ⊗ u` and `f ⊗ t`. -/
theorem homEquivCommGrp_serreTensorMap_add_right (t w : A ⟶ A')
    (ht : ∀ r, (ρ r).asHom ≫ homEquivCommGrp A A' t = homEquivCommGrp A A' t ≫ (ρ' r).asHom)
    (hw : homEquivCommGrp A A' w = homEquivCommGrp A A' u + homEquivCommGrp A A' t) :
    homEquivCommGrp _ _ (serreTensorMap ρ ρ' f w (fun r ↦ by simp [hw, hu r, ht r])) =
      homEquivCommGrp _ _ (serreTensorMap ρ ρ' f u hu) +
        homEquivCommGrp _ _ (serreTensorMap ρ ρ' f t ht) := by
  simp only [homEquivCommGrp_serreTensorMap, hw]
  exact (isUniversal_serreTensorBalancedHom ρ M).map_add_right f _ _ hu ht

variable (ρ ρ') in
/-- The isomorphism `M ⊗_R A ≅ M' ⊗_R A'` induced by a linear equivalence of right modules and an
equivariant isomorphism of abelian schemes. -/
@[expose, simps]
def serreTensorMapIso (f : M ≃ₗ[Rᵐᵒᵖ] M') (u : A ≅ A')
    (hu : ∀ r, (ρ r).asHom ≫ homEquivCommGrp A A' u.hom =
      homEquivCommGrp A A' u.hom ≫ (ρ' r).asHom) :
    serreTensor ρ M ≅ serreTensor ρ' M' where
  hom := serreTensorMap ρ ρ' f.toLinearMap u.hom hu
  inv := serreTensorMap ρ' ρ f.symm.toLinearMap u.inv fun r ↦ by
    have h : homEquivCommGrp A' A u.inv ≫ homEquivCommGrp A A' u.hom = 𝟙 _ := by
      rw [← homEquivCommGrp_comp, u.inv_hom_id, homEquivCommGrp_id]
    have h' : homEquivCommGrp A A' u.hom ≫ homEquivCommGrp A' A u.inv = 𝟙 _ := by
      rw [← homEquivCommGrp_comp, u.hom_inv_id, homEquivCommGrp_id]
    rw [← Category.id_comp (ρ' r).asHom, ← h]
    simp only [Category.assoc]
    rw [← reassoc_of% hu r, h', Category.comp_id]
  hom_inv_id := (serreTensorMap_comp f.toLinearMap f.symm.toLinearMap u.hom u.inv hu _).symm.trans
    (by simp)
  inv_hom_id := (serreTensorMap_comp f.symm.toLinearMap f.toLinearMap u.inv u.hom _ hu).symm.trans
    (by simp)

end Map

variable (M) in
/-- **The endomorphisms of the module act on the Serre tensor**, by `g ↦ g ⊗ 1`. Composing with
the action of a ring `O` on `M` which commutes with `R` gives an action of `O` on `M ⊗_R A`; for
commutative `R` and `O = R` this is the natural action of `R` on `M ⊗_R A`. -/
def serreTensorEndAction :
    Module.End Rᵐᵒᵖ M →+* End (CommGrp.mk (serreTensor ρ M).toOver) :=
  (isUniversal_serreTensorBalancedHom ρ M).mapEnd

/-- An endomorphism `g` of the module sends `m ⊗ x` to `g m ⊗ x`. -/
@[simp]
theorem serreTensorBalancedHom_comp_endAction (g : Module.End Rᵐᵒᵖ M) (m : M) :
    (serreTensorBalancedHom ρ M).val m ≫ (serreTensorEndAction ρ M g).asHom =
      (serreTensorBalancedHom ρ M).val (g m) := by
  simp [serreTensorEndAction]

variable (M) in
/-- Multiplication by an integer `n` on the module induces `[n]` on `M ⊗_R A`. -/
theorem serreTensorEndAction_intCast_apply_asHom_hom_hom_hom (n : ℤ) :
    (serreTensorEndAction ρ M n).asHom.hom.hom.hom = (serreTensor ρ M).mulBy n := by
  rw [map_intCast, CommGrp.intCast_hom_hom_hom, mulBy_eq_zpow]

/-! ### Regular, free and zero modules -/

/-- **`R ⊗_R A ≅ A`.** -/
def serreTensorRegularIso : serreTensor ρ R ≅ A :=
  serreTensorIsoOfIsUniversal (BalancedHom.isUniversal_ofLinearForm_id (ρ := ρ))

/-- The isomorphism `R ⊗_R A ≅ A` sends `r ⊗ x` to `r · x`. -/
@[simp]
theorem serreTensorBalancedHom_comp_regularIso_hom (r : R) :
    (serreTensorBalancedHom ρ R).val r ≫ homEquivCommGrp _ _ (serreTensorRegularIso ρ).hom =
      (ρ r).asHom :=
  (serreTensorBalancedHom_comp_isoOfIsUniversal_hom BalancedHom.isUniversal_ofLinearForm_id r).trans
    (by simp)

/-- **`Rⁿ ⊗_R A ≅ Aⁿ`**, including `n = 0`. -/
def serreTensorPiIso (n : ℕ) : serreTensor ρ (Fin n → R) ≅ A.pow n :=
  serreTensorIsoOfIsUniversal (BalancedHom.isUniversal_pi (ρ := ρ) (A.powBiconeIsBilimit n))

/-- The isomorphism `Rⁿ ⊗_R A ≅ Aⁿ` sends `m ⊗ x` to the point with coordinates `m i · x`. -/
@[simp]
theorem serreTensorBalancedHom_comp_piIso_hom_comp_powProj {n : ℕ} (m : Fin n → R) (i : Fin n) :
    (serreTensorBalancedHom ρ (Fin n → R)).val m ≫
      homEquivCommGrp _ _ (serreTensorPiIso ρ n).hom ≫ homEquivCommGrp _ _ (A.powProj i) =
        (ρ (m i)).asHom := by
  have h := serreTensorBalancedHom_comp_isoOfIsUniversal_hom
    (BalancedHom.isUniversal_pi (ρ := ρ) (A.powBiconeIsBilimit n)) m
  rw [← Category.assoc]
  exact (congrArg (· ≫ homEquivCommGrp _ _ (A.powProj i)) h).trans
    (BalancedHom.ofSplitting_id_val_apply_comp_π _ m i)

/-- The coordinate `i` of `Rⁿ ⊗_R A ≅ Aⁿ` is induced by the projection of `Rⁿ` to its coordinate
`i`. -/
@[reassoc (attr := simp)]
theorem serreTensorPiIso_hom_powProj {n : ℕ} (i : Fin n) :
    (serreTensorPiIso ρ n).hom ≫ A.powProj i =
      serreTensorMap ρ ρ (.proj i : (Fin n → R) →ₗ[Rᵐᵒᵖ] R) (𝟙 A) (by simp) ≫
        (serreTensorRegularIso ρ).hom :=
  serreTensor_hom_ext fun m ↦ by
    rw [homEquivCommGrp_comp, serreTensorBalancedHom_comp_piIso_hom_comp_powProj,
      homEquivCommGrp_comp, ← Category.assoc, serreTensorBalancedHom_comp_map,
      homEquivCommGrp_id, Category.id_comp, serreTensorBalancedHom_comp_regularIso_hom,
      LinearMap.proj_apply]

/-- **`0 ⊗_R A` is the identity abelian scheme `S`.** -/
def serreTensorIsoIdentity [Subsingleton M] : serreTensor ρ M ≅ identity S :=
  serreTensorIsoOfIsUniversal
    (BalancedHom.isUniversal_of_subsingleton (ρ := ρ) (isZero_commGrpMk_identity S) (0 : _))

/-! ### Products -/

variable (M M') in
/-- **The Serre tensor of a direct sum of modules is a product**:
`(M × M') ⊗_R A ≅ (M ⊗_R A) ×_S (M' ⊗_R A)`. -/
def serreTensorProdModuleIso :
    serreTensor ρ (M × M') ≅ (serreTensor ρ M).prod (serreTensor ρ M') :=
  serreTensorIsoOfIsUniversal ((isUniversal_serreTensorBalancedHom ρ M).sum
    (isUniversal_serreTensorBalancedHom ρ M')
    (prodBiconeIsBilimit (serreTensor ρ M) (serreTensor ρ M')))

/-- The first component of `(M × M') ⊗_R A ≅ (M ⊗_R A) ×_S (M' ⊗_R A)` is induced by the first
projection of `M × M'`. -/
@[reassoc (attr := simp)]
theorem serreTensorProdModuleIso_hom_fst :
    (serreTensorProdModuleIso ρ M M').hom ≫ prod.fst _ _ =
      serreTensorMap ρ ρ (.fst Rᵐᵒᵖ M M') (𝟙 A) (by simp) :=
  serreTensor_hom_ext fun m ↦ by
    have h := serreTensorBalancedHom_comp_isoOfIsUniversal_hom
      ((isUniversal_serreTensorBalancedHom ρ M).sum (isUniversal_serreTensorBalancedHom ρ M')
        (prodBiconeIsBilimit (serreTensor ρ M) (serreTensor ρ M'))) m
    rw [homEquivCommGrp_comp, ← Category.assoc]
    exact ((congrArg (· ≫ homEquivCommGrp _ _ (prod.fst _ _)) h).trans
      (BalancedHom.sum_val_apply_comp_fst _ _ (prodBicone _ _) m)).trans (by simp)

/-- The second component of `(M × M') ⊗_R A ≅ (M ⊗_R A) ×_S (M' ⊗_R A)` is induced by the second
projection of `M × M'`. -/
@[reassoc (attr := simp)]
theorem serreTensorProdModuleIso_hom_snd :
    (serreTensorProdModuleIso ρ M M').hom ≫ prod.snd _ _ =
      serreTensorMap ρ ρ (.snd Rᵐᵒᵖ M M') (𝟙 A) (by simp) :=
  serreTensor_hom_ext fun m ↦ by
    have h := serreTensorBalancedHom_comp_isoOfIsUniversal_hom
      ((isUniversal_serreTensorBalancedHom ρ M).sum (isUniversal_serreTensorBalancedHom ρ M')
        (prodBiconeIsBilimit (serreTensor ρ M) (serreTensor ρ M'))) m
    rw [homEquivCommGrp_comp, ← Category.assoc]
    exact ((congrArg (· ≫ homEquivCommGrp _ _ (prod.snd _ _)) h).trans
      (BalancedHom.sum_val_apply_comp_snd _ _ (prodBicone _ _) m)).trans (by simp)

section ProdObject

variable {ρ ρ'} {τ : R →+* End (CommGrp.mk (A.prod A').toOver)}
  (hfst : ∀ r, (τ r).asHom ≫ homEquivCommGrp _ _ (prod.fst A A') =
    homEquivCommGrp _ _ (prod.fst A A') ≫ (ρ r).asHom)
  (hsnd : ∀ r, (τ r).asHom ≫ homEquivCommGrp _ _ (prod.snd A A') =
    homEquivCommGrp _ _ (prod.snd A A') ≫ (ρ' r).asHom)

variable (M) in
/-- **The Serre tensor of a product of abelian schemes is a product**:
`M ⊗_R (A ×_S A') ≅ (M ⊗_R A) ×_S (M ⊗_R A')`, for the diagonal action of `R` on `A ×_S A'`, the
action for which both projections are equivariant. -/
def serreTensorProdIso :
    serreTensor τ M ≅ (serreTensor ρ M).prod (serreTensor ρ' M) :=
  serreTensorIsoOfIsUniversal ((isUniversal_serreTensorBalancedHom ρ M).biprod
    (b := A.prodBicone A') hfst hsnd (isUniversal_serreTensorBalancedHom ρ' M)
    (prodBiconeIsBilimit A A') (prodBiconeIsBilimit (serreTensor ρ M) (serreTensor ρ' M)))

/-- The first component of `M ⊗_R (A ×_S A') ≅ (M ⊗_R A) ×_S (M ⊗_R A')` is induced by the first
projection of `A ×_S A'`. -/
@[reassoc (attr := simp)]
theorem serreTensorProdIso_hom_fst :
    (serreTensorProdIso M hfst hsnd).hom ≫ prod.fst _ _ =
      serreTensorMap τ ρ (.id : M →ₗ[Rᵐᵒᵖ] M) (prod.fst A A') hfst :=
  serreTensor_hom_ext fun m ↦ by
    have h := serreTensorBalancedHom_comp_isoOfIsUniversal_hom
      ((isUniversal_serreTensorBalancedHom ρ M).biprod (b := A.prodBicone A') hfst hsnd
        (isUniversal_serreTensorBalancedHom ρ' M) (prodBiconeIsBilimit A A')
        (prodBiconeIsBilimit (serreTensor ρ M) (serreTensor ρ' M))) m
    rw [homEquivCommGrp_comp, ← Category.assoc]
    exact ((congrArg (· ≫ homEquivCommGrp _ _ (prod.fst _ _)) h).trans
      (BalancedHom.biprod_val_apply_comp_fst hfst hsnd _ _ (prodBicone _ _) m)).trans
        (serreTensorBalancedHom_comp_map .id _ hfst m).symm

/-- The second component of `M ⊗_R (A ×_S A') ≅ (M ⊗_R A) ×_S (M ⊗_R A')` is induced by the second
projection of `A ×_S A'`. -/
@[reassoc (attr := simp)]
theorem serreTensorProdIso_hom_snd :
    (serreTensorProdIso M hfst hsnd).hom ≫ prod.snd _ _ =
      serreTensorMap τ ρ' (.id : M →ₗ[Rᵐᵒᵖ] M) (prod.snd A A') hsnd :=
  serreTensor_hom_ext fun m ↦ by
    have h := serreTensorBalancedHom_comp_isoOfIsUniversal_hom
      ((isUniversal_serreTensorBalancedHom ρ M).biprod (b := A.prodBicone A') hfst hsnd
        (isUniversal_serreTensorBalancedHom ρ' M) (prodBiconeIsBilimit A A')
        (prodBiconeIsBilimit (serreTensor ρ M) (serreTensor ρ' M))) m
    rw [homEquivCommGrp_comp, ← Category.assoc]
    exact ((congrArg (· ≫ homEquivCommGrp _ _ (prod.snd _ _)) h).trans
      (BalancedHom.biprod_val_apply_comp_snd hfst hsnd _ _ (prodBicone _ _) m)).trans
        (serreTensorBalancedHom_comp_map .id _ hsnd m).symm

end ProdObject

/-! ### Base change -/

section BaseChange

variable {ρ ρ'} {T : Scheme.{u}} (s : T ⟶ S) (f : M →ₗ[Rᵐᵒᵖ] M') (u : A ⟶ A')
  (hu : ∀ r, (ρ r).asHom ≫ homEquivCommGrp A A' u = homEquivCommGrp A A' u ≫ (ρ' r).asHom)

/-- The naturality of the base-change isomorphism, for arbitrary actions `σ` and `σ'` on the base
changes, homomorphisms `i` and `i'` which carry the universal balanced maps to the pullbacks of
those of `M ⊗_R A` and `M' ⊗_R A'`, and homomorphisms `t` and `w` which are given on commutative
group schemes by the pullbacks of `u` and `f ⊗ u`. -/
private theorem serreTensorMap_comp_eq_comp_of_eq
    {σ : R →+* End (CommGrp.mk (A.baseChange s).toOver)}
    {σ' : R →+* End (CommGrp.mk (A'.baseChange s).toOver)}
    (i : serreTensor σ M ⟶ (serreTensor ρ M).baseChange s)
    (hi : ∀ m, (serreTensorBalancedHom σ M).val m ≫ homEquivCommGrp _ _ i =
      (Over.pullback s).mapCommGrp.map ((serreTensorBalancedHom ρ M).val m))
    (i' : serreTensor σ' M' ⟶ (serreTensor ρ' M').baseChange s)
    (hi' : ∀ m, (serreTensorBalancedHom σ' M').val m ≫ homEquivCommGrp _ _ i' =
      (Over.pullback s).mapCommGrp.map ((serreTensorBalancedHom ρ' M').val m))
    (t : A.baseChange s ⟶ A'.baseChange s)
    (ht : homEquivCommGrp _ _ t = (Over.pullback s).mapCommGrp.map (homEquivCommGrp A A' u))
    (ht' : ∀ r, (σ r).asHom ≫ homEquivCommGrp _ _ t = homEquivCommGrp _ _ t ≫ (σ' r).asHom)
    (w : (serreTensor ρ M).baseChange s ⟶ (serreTensor ρ' M').baseChange s)
    (hw : homEquivCommGrp _ _ w =
      (Over.pullback s).mapCommGrp.map (homEquivCommGrp _ _ (serreTensorMap ρ ρ' f u hu))) :
    serreTensorMap σ σ' f t ht' ≫ i' = i ≫ w :=
  serreTensor_hom_ext fun m ↦ by
    rw [homEquivCommGrp_comp, ← Category.assoc, serreTensorBalancedHom_comp_map, Category.assoc,
      hi', ht, homEquivCommGrp_comp, ← Category.assoc, hi, hw]
    exact (Functor.map_comp _ _ _).symm.trans ((congrArg (Over.pullback s).mapCommGrp.map
      (serreTensorBalancedHom_comp_map f u hu m).symm).trans (Functor.map_comp _ _ _))

/-- **The base-change isomorphism `M ⊗_R A_T ≅ (M ⊗_R A)_T` is natural** in the module and in the
abelian scheme with its action. -/
@[reassoc]
theorem serreTensorMap_comp_baseChangeIso_hom :
    serreTensorMap
        (RingHom.comp («γ» := End (CommGrp.mk (A.baseChange s).toOver))
          (GroupScheme.endBaseChange s A.toOver) ρ)
        (RingHom.comp («γ» := End (CommGrp.mk (A'.baseChange s).toOver))
          (GroupScheme.endBaseChange s A'.toOver) ρ') f ((baseChangeFunctor s).map u)
        (endBaseChange_comp_map s u hu) ≫ (serreTensorBaseChangeIso ρ' M' s).hom =
      (serreTensorBaseChangeIso ρ M s).hom ≫
        (baseChangeFunctor s).map (serreTensorMap ρ ρ' f u hu) :=
  serreTensorMap_comp_eq_comp_of_eq s f u hu _
    (fun m ↦ (serreTensorBalancedHom_comp_baseChangeIso_hom ρ M s m).trans
      (serreTensorBalancedHomBaseChange_val_apply ρ M s m)) _
    (fun m ↦ (serreTensorBalancedHom_comp_baseChangeIso_hom ρ' M' s m).trans
      (serreTensorBalancedHomBaseChange_val_apply ρ' M' s m)) _
    (homEquivCommGrp_baseChangeFunctor_map s u) _ _ (homEquivCommGrp_baseChangeFunctor_map s _)

end BaseChange

end TauCeti.AlgebraicGeometry.AbelianScheme

end
