/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Tensor.Product
public import TauCeti.Algebra.Coalgebra.Comodule.Monoidal

/-!
# The monoidal category of finitely generated comodules

This file equips finitely generated right comodules over a bialgebra with their standard
monoidal structure. The tensor product is the diagonal comodule constructed in
`TauCeti.Algebra.Coalgebra.Comodule.Finite.Tensor.Product`, and the tensor unit is the base
semiring with its trivial coaction.

The finitely generated comodules are a full monoidal subcategory of all comodules. Their associator,
unitors and coherence laws are those of `TauCeti.Algebra.Coalgebra.Comodule.Monoidal`.

## Main declarations

* `TauCeti.FGComoduleCat.tensorUnit`: the finitely generated trivial comodule on the base.
* `MonoidalCategory (TauCeti.FGComoduleCat R C)`: the standard monoidal category structure.
* `TauCeti.FGComoduleCat.monoidalIncl`: the inclusion into all comodules is monoidal, with identity
  comparisons `TauCeti.FGComoduleCat.incl_μ`, `incl_δ`, `incl_ε`, and `incl_η`.
* `LinearEquiv.toFGComoduleCatTensorUnitIso`: a comodule with trivial coaction and a linear
  equivalence to `R` is isomorphic to the tensor unit.
* `TauCeti.FGComoduleCat.tensorHom_tmul`: tensor products of morphisms on pure tensors.
* `TauCeti.FGComoduleCat.leftUnitor_hom_apply`,
  `TauCeti.FGComoduleCat.rightUnitor_hom_apply`, and
  `TauCeti.FGComoduleCat.associator_hom_apply`: concrete formulas for the coherence maps.
* `TauCeti.FGComoduleCat.smul_id_tensorUnit_bijective`: the endomorphisms of the tensor unit
  are exactly the scalar multiples of the identity.
* `TauCeti.FGComoduleCat.leftUnitor_hom_toLinearMap`,
  `TauCeti.FGComoduleCat.rightUnitor_hom_toLinearMap`, and
  `TauCeti.FGComoduleCat.associator_hom_toLinearMap`: the same formulas at the level of
  underlying linear maps, together with their inverse variants.

## References

The construction is standard; see Sweedler, *Hopf Algebras*, Chapter 2. The coherence laws are
those of `CategoryTheory.ObjectProperty.fullMonoidalSubcategory` in
`Mathlib.CategoryTheory.Monoidal.Subcategory`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open TensorProduct

namespace TauCeti

universe u v

namespace FGComoduleCat

variable (R : Type u) [CommSemiring R]
variable (C : Type v) [Semiring C] [Bialgebra R C]

attribute [local instance] Comodule.tensor

/-- The tensor unit in finitely generated right comodules: the base semiring with the trivial
coaction `r ↦ r ⊗ 1`. -/
noncomputable abbrev tensorUnit : FGComoduleCat.{u, v, u} R C :=
  letI : Comodule R C R := Comodule.trivial (R := R) (C := C) (M := R)
  of (R := R) (C := C) R

/-- The tensor product, trivial unit, associator, and unitors on finitely generated right
comodules over a bialgebra. -/
noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (FGComoduleCat.{u, v, u} R C) where
  tensorObj := tensor R C
  whiskerLeft M _ _ f := tensorMap (𝟙 M) f
  whiskerRight f M := tensorMap f (𝟙 M)
  tensorHom := tensorMap
  tensorUnit := tensorUnit R C
  associator M N P := ObjectProperty.isoMk _ (α_ M.obj N.obj P.obj)
  leftUnitor M := ObjectProperty.isoMk _ (λ_ M.obj)
  rightUnitor M := ObjectProperty.isoMk _ (ρ_ M.obj)

/-- The finitely generated comodules contain the tensor unit and are closed under tensor products.

This is not an instance, since `CategoryTheory.ObjectProperty.fullMonoidalSubcategory` would then
give `FGComoduleCat` a second monoidal structure. The simp lemmas of that structure rewrite the
underlying objects of tensor products inside the types of morphisms, and the formulas on elements
below would no longer apply. -/
theorem isMonoidal_isFG :
    (ComoduleCat.isFG R C : ObjectProperty (ComoduleCat.{u, v, u} R C)).IsMonoidal where
  prop_unit := (tensorUnit R C).property
  prop_tensor M N hM hN := (tensor R C ⟨M, hM⟩ ⟨N, hN⟩).property

/-- Finitely generated right comodules over a bialgebra form a monoidal category under the
diagonal tensor product. Over a field, these are precisely finite-dimensional comodules. -/
noncomputable instance instMonoidalCategory :
    MonoidalCategory (FGComoduleCat.{u, v, u} R C) :=
  letI := isMonoidal_isFG R C
  { (ComoduleCat.isFG R C : ObjectProperty (ComoduleCat.{u, v, u} R C)).fullMonoidalSubcategory with
    toMonoidalCategoryStruct := instMonoidalCategoryStruct R C }

/-- The inclusion of the finitely generated comodules into all comodules is monoidal. -/
noncomputable instance monoidalIncl :
    (incl : FGComoduleCat.{u, v, u} R C ⥤ ComoduleCat.{u, v, u} R C).Monoidal :=
  letI := isMonoidal_isFG R C
  (ComoduleCat.isFG R C : ObjectProperty (ComoduleCat.{u, v, u} R C)).monoidalι

-- As for `forget₂_semimoduleCat_μ` below, these equalities are for explicit rewriting only.
/-- The inclusion into all comodules has the identity tensor comparison. -/
theorem incl_μ (M N : FGComoduleCat.{u, v, u} R C) :
    Functor.LaxMonoidal.μ (incl (R := R) (C := C)) M N = 𝟙 _ :=
  (rfl)

/-- The inclusion into all comodules has the identity inverse tensor comparison. -/
theorem incl_δ (M N : FGComoduleCat.{u, v, u} R C) :
    Functor.OplaxMonoidal.δ (incl (R := R) (C := C)) M N = 𝟙 _ :=
  (rfl)

/-- The inclusion into all comodules has the identity unit comparison. -/
theorem incl_ε :
    Functor.LaxMonoidal.ε
      (incl : FGComoduleCat.{u, v, u} R C ⥤ ComoduleCat.{u, v, u} R C) = 𝟙 _ :=
  (rfl)

/-- The inclusion into all comodules has the identity inverse unit comparison. -/
theorem incl_η :
    Functor.OplaxMonoidal.η
      (incl : FGComoduleCat.{u, v, u} R C ⥤ ComoduleCat.{u, v, u} R C) = 𝟙 _ :=
  (rfl)

/-- The forgetful functor to semimodules is monoidal. -/
noncomputable instance monoidalForget₂SemimoduleCat :
    (forget₂ (FGComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)).Monoidal :=
  -- `hasForgetToSemimoduleCat` defines this functor as the composite, by `HasForget₂.trans`.
  inferInstanceAs (incl ⋙ forget₂ (ComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)).Monoidal

-- These equalities are for explicit rewriting: the comparison's source and target
-- objects agree only definitionally, and replacing it by an identity during simp can
-- prevent the monoidal cancellation lemmas from matching.
/-- The forgetful functor to semimodules has the identity tensor comparison. -/
theorem forget₂_semimoduleCat_μ (M N : FGComoduleCat.{u, v, u} R C) :
    Functor.LaxMonoidal.μ
      (forget₂ (FGComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)) M N = 𝟙 _ :=
  (rfl)

/-- The forgetful functor to semimodules has the identity inverse tensor comparison. -/
theorem forget₂_semimoduleCat_δ (M N : FGComoduleCat.{u, v, u} R C) :
    Functor.OplaxMonoidal.δ
      (forget₂ (FGComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)) M N = 𝟙 _ :=
  (rfl)

/-- The forgetful functor to semimodules has the identity unit comparison. -/
theorem forget₂_semimoduleCat_ε :
    Functor.LaxMonoidal.ε
      (forget₂ (FGComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)) = 𝟙 _ :=
  (rfl)

/-- The forgetful functor to semimodules has the identity inverse unit comparison. -/
theorem forget₂_semimoduleCat_η :
    Functor.OplaxMonoidal.η
      (forget₂ (FGComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)) = 𝟙 _ :=
  (rfl)

variable {R C}
variable {M M' N N' P : FGComoduleCat.{u, v, u} R C}

/-- The coaction of a tensor product of finitely generated comodules is the diagonal coaction, on
elements. -/
@[simp↓]
theorem tensorObj_coact_apply (z : M ⊗[R] N) :
    Comodule.coact (R := R) (C := C) (M := ↑(M ⊗ N)) z =
      Comodule.tensorCoact (R := R) (C := C) (M := M) (N := N) z :=
  ComoduleCat.tensorObj_coact_apply (M := M.obj) (N := N.obj) z

/-- The coaction of the tensor unit is the trivial coaction `r ↦ r ⊗ 1`. -/
@[simp↓]
theorem tensorUnit_coact_apply (r : R) :
    Comodule.coact (R := R) (C := C) (M := ↑(𝟙_ (FGComoduleCat.{u, v, u} R C))) r =
      r ⊗ₜ[R] (1 : C) :=
  ComoduleCat.tensorUnit_coact_apply r

/-- A comodule with coaction `x ↦ x ⊗ 1` and a linear equivalence to `R` is isomorphic to the unit
comodule. -/
noncomputable def _root_.LinearEquiv.toFGComoduleCatTensorUnitIso {X : FGComoduleCat.{u, v, u} R C}
    (e : X ≃ₗ[R] R) (hX : ∀ x : X, Comodule.coact (R := R) (C := C) x = x ⊗ₜ 1) :
    X ≅ 𝟙_ (FGComoduleCat.{u, v, u} R C) :=
  isoOfLinearEquiv (N := 𝟙_ (FGComoduleCat.{u, v, u} R C)) e <| LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hX, TensorProduct.map_tmul, LinearMap.id_apply]
    exact (tensorUnit_coact_apply (e x)).symm

/-- The forward map of `LinearEquiv.toFGComoduleCatTensorUnitIso` is the given linear
equivalence. -/
@[simp]
theorem _root_.LinearEquiv.toFGComoduleCatTensorUnitIso_hom_apply {X : FGComoduleCat.{u, v, u} R C}
    (e : X ≃ₗ[R] R) (hX : ∀ x : X, Comodule.coact (R := R) (C := C) x = x ⊗ₜ 1) (x : X) :
    (e.toFGComoduleCatTensorUnitIso hX).hom x = e x :=
  isoOfLinearEquiv_hom_apply ..

/-- The inverse map of `LinearEquiv.toFGComoduleCatTensorUnitIso` is the inverse linear
equivalence. -/
@[simp]
theorem _root_.LinearEquiv.toFGComoduleCatTensorUnitIso_inv_apply {X : FGComoduleCat.{u, v, u} R C}
    (e : X ≃ₗ[R] R) (hX : ∀ x : X, Comodule.coact (R := R) (C := C) x = x ⊗ₜ 1) (r : R) :
    (e.toFGComoduleCatTensorUnitIso hX).inv r = e.symm r :=
  isoOfLinearEquiv_inv_apply ..

/-- The monoidal tensor product of two finite-comodule morphisms is their ordinary tensor
product on underlying linear maps. -/
@[simp]
theorem tensorHom_toLinearMap (f : M ⟶ M') (g : N ⟶ N') : (f ⊗ₘ g).hom.toLinearMap =
      TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap :=
  rfl

/-- The monoidal tensor product of finite-comodule morphisms acts componentwise on pure
tensors. -/
@[simp]
theorem tensorHom_tmul (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    (f ⊗ₘ g) (m ⊗ₜ[R] n) = f m ⊗ₜ[R] g n :=
  rfl

/-- Left whiskering of a finite-comodule morphism is the tensor product with the identity on
underlying linear maps. -/
@[simp]
theorem whiskerLeft_toLinearMap (f : N ⟶ N') :
    (M ◁ f).hom.toLinearMap = TensorProduct.map LinearMap.id f.hom.toLinearMap :=
  rfl

/-- Right whiskering of a finite-comodule morphism is the tensor product with the identity on
underlying linear maps. -/
@[simp]
theorem whiskerRight_toLinearMap (f : M ⟶ M') :
    (f ▷ N).hom.toLinearMap = TensorProduct.map f.hom.toLinearMap LinearMap.id :=
  rfl

/-- Left whiskering of a finite-comodule morphism acts on the second factor of pure tensors. -/
@[simp]
theorem whiskerLeft_tmul (f : N ⟶ N') (m : M) (n : N) :
    (M ◁ f) (m ⊗ₜ[R] n) = m ⊗ₜ[R] f n :=
  rfl

/-- Right whiskering of a finite-comodule morphism acts on the first factor of pure tensors. -/
@[simp]
theorem whiskerRight_tmul (f : M ⟶ M') (m : M) (n : N) :
    (f ▷ N) (m ⊗ₜ[R] n) = f m ⊗ₜ[R] n :=
  rfl

/-- The left unitor acts by scalar multiplication. -/
@[simp]
theorem leftUnitor_hom_apply (r : R) (m : M) : (λ_ M).hom (r ⊗ₜ[R] m) = r • m :=
  ComoduleCat.leftUnitor_hom_apply (M := M.obj) r m

/-- The inverse left unitor sends `m` to `1 ⊗ m`. -/
@[simp]
theorem leftUnitor_inv_apply (m : M) : (λ_ M).inv m = 1 ⊗ₜ[R] m :=
  ComoduleCat.leftUnitor_inv_apply (M := M.obj) m

/-- The right unitor acts by scalar multiplication. -/
@[simp]
theorem rightUnitor_hom_apply (m : M) (r : R) : (ρ_ M).hom (m ⊗ₜ[R] r) = r • m :=
  ComoduleCat.rightUnitor_hom_apply (M := M.obj) m r

/-- The inverse right unitor sends `m` to `m ⊗ 1`. -/
@[simp]
theorem rightUnitor_inv_apply (m : M) : (ρ_ M).inv m = m ⊗ₜ[R] 1 :=
  ComoduleCat.rightUnitor_inv_apply (M := M.obj) m

/-- The associator sends `(m ⊗ n) ⊗ p` to `m ⊗ (n ⊗ p)`. -/
@[simp]
theorem associator_hom_apply (m : M) (n : N) (p : P) :
    (α_ M N P).hom (m ⊗ₜ[R] n ⊗ₜ[R] p) = m ⊗ₜ[R] (n ⊗ₜ[R] p) :=
  ComoduleCat.associator_hom_apply (M := M.obj) (N := N.obj) (P := P.obj) m n p

/-- The inverse associator sends `m ⊗ (n ⊗ p)` to `(m ⊗ n) ⊗ p`. -/
@[simp]
theorem associator_inv_apply (m : M) (n : N) (p : P) :
    (α_ M N P).inv (m ⊗ₜ[R] (n ⊗ₜ[R] p)) = m ⊗ₜ[R] n ⊗ₜ[R] p :=
  ComoduleCat.associator_inv_apply (M := M.obj) (N := N.obj) (P := P.obj) m n p

/-- The associator has the associativity equivalence of tensor products underneath. -/
@[simp]
theorem associator_hom_toLinearMap :
    ((α_ M N P).hom).hom.toLinearMap = (TensorProduct.assoc R M N P).toLinearMap :=
  ComoduleCat.associator_hom_toLinearMap (M := M.obj) (N := N.obj) (P := P.obj)

/-- The inverse associator has the inverse associativity equivalence underneath. -/
@[simp]
theorem associator_inv_toLinearMap :
    ((α_ M N P).inv).hom.toLinearMap = (TensorProduct.assoc R M N P).symm.toLinearMap :=
  ComoduleCat.associator_inv_toLinearMap (M := M.obj) (N := N.obj) (P := P.obj)

/-- The left unitor has the left tensor identity underneath. -/
@[simp]
theorem leftUnitor_hom_toLinearMap :
    ((λ_ M).hom).hom.toLinearMap = (TensorProduct.lid R M).toLinearMap :=
  ComoduleCat.leftUnitor_hom_toLinearMap (M := M.obj)

/-- The inverse left unitor has the inverse left tensor identity underneath. -/
@[simp]
theorem leftUnitor_inv_toLinearMap :
    ((λ_ M).inv).hom.toLinearMap = (TensorProduct.lid R M).symm.toLinearMap :=
  ComoduleCat.leftUnitor_inv_toLinearMap (M := M.obj)

/-- The right unitor has the right tensor identity underneath. -/
@[simp]
theorem rightUnitor_hom_toLinearMap :
    ((ρ_ M).hom).hom.toLinearMap = (TensorProduct.rid R M).toLinearMap :=
  ComoduleCat.rightUnitor_hom_toLinearMap (M := M.obj)

/-- The inverse right unitor has the inverse right tensor identity underneath. -/
@[simp]
theorem rightUnitor_inv_toLinearMap :
    ((ρ_ M).inv).hom.toLinearMap = (TensorProduct.rid R M).symm.toLinearMap :=
  ComoduleCat.rightUnitor_inv_toLinearMap (M := M.obj)

/-- The endomorphisms of the tensor unit of finitely generated comodules over a bialgebra are the
scalars: `r ↦ r • 𝟙 (𝟙_ _)` is a bijection from `R` onto the endomorphisms of `𝟙_ _`. -/
theorem smul_id_tensorUnit_bijective :
    Function.Bijective (fun r : R => r • 𝟙 (𝟙_ (FGComoduleCat.{u, v, u} R C))) := by
  -- An endomorphism `f` of the trivial comodule `R` is determined by the scalar `f 1`.
  refine ⟨fun r s h => ?_, fun f => ⟨f (1 : R), ?_⟩⟩
  · simpa using congrArg (fun f : 𝟙_ (FGComoduleCat.{u, v, u} R C) ⟶ _ => f (1 : R)) h
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [smul_apply, CategoryTheory.id_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul,
      smul_eq_mul, mul_one]

end FGComoduleCat

end TauCeti
