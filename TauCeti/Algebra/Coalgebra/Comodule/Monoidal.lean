/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct

/-!
# The monoidal category of comodules over a bialgebra

This file equips the right comodules over a bialgebra with their standard monoidal structure.
The tensor product is the diagonal comodule `TauCeti.Comodule.tensor`, and the tensor unit is the
trivial comodule `TauCeti.ComoduleCat.trivial` on the base semiring.

The associator and unitors are the usual tensor-product linear equivalences. For the associator and
the left unitor, compatibility with the diagonal coaction reduces on pure coaction tensors to
associativity and the left unit law in the coefficient bialgebra. The right unitor is the inverse of
the comodule morphism `TauCeti.Comodule.Hom.ridSymm`. A linear equivalence compatible with the
coactions has a compatible inverse, so each of the three is an isomorphism of comodules by
`TauCeti.ComoduleCat.isoOfLinearEquiv`. The coherence laws are inherited from `SemimoduleCat` along
the faithful forgetful functor.

## Main declarations

* `TauCeti.ComoduleCat.tensorAssociator`, `TauCeti.ComoduleCat.tensorLeftUnitor`, and
  `TauCeti.ComoduleCat.tensorRightUnitor`: the coherence isomorphisms, together with the
  `tensorAssociator_eq` family identifying them with `α_`, `λ_`, and `ρ_`.
* `MonoidalCategory (TauCeti.ComoduleCat R C)`: the standard monoidal category structure.
* `TauCeti.ComoduleCat.tensorObj_coact` and `TauCeti.ComoduleCat.tensorUnit_coact_apply`: the
  coactions on a tensor product and on the tensor unit.
* `TauCeti.ComoduleCat.forget₂_semimoduleCat_μ` and the forms for `δ`, `ε`, and `η`: the forgetful
  functor to semimodules is monoidal with identity comparisons.
* `TauCeti.ComoduleCat.tensorHom_tmul`, `TauCeti.ComoduleCat.whiskerLeft_tmul`, and
  `TauCeti.ComoduleCat.whiskerRight_tmul`: tensor products of morphisms on pure tensors.
* `TauCeti.ComoduleCat.leftUnitor_hom_apply`,
  `TauCeti.ComoduleCat.rightUnitor_hom_apply`, and
  `TauCeti.ComoduleCat.associator_hom_apply`: concrete formulas for the coherence maps.
* `TauCeti.ComoduleCat.leftUnitor_hom_toLinearMap`,
  `TauCeti.ComoduleCat.rightUnitor_hom_toLinearMap`, and
  `TauCeti.ComoduleCat.associator_hom_toLinearMap`: the same formulas at the level of
  underlying linear maps, together with their inverse variants.

## References

The construction is standard; see Sweedler, *Hopf Algebras*, Chapter 2. The categorical
packaging follows Mathlib's monoidal structure on `SemimoduleCat` in
`Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open TensorProduct

namespace TauCeti

universe u v

namespace ComoduleCat

variable (R : Type u) [CommSemiring R]
variable (C : Type v) [Semiring C] [Bialgebra R C]

attribute [local instance] Comodule.tensor

/-- The associator on comodules: the associativity
equivalence of tensor products, which intertwines the diagonal coactions because the coefficient
multiplication is associative. The user-facing form is `α_`, characterized by
`associator_hom_apply` below. -/
noncomputable def tensorAssociator (M N P : ComoduleCat.{u, v, u} R C) :
    of R C ((M ⊗[R] N) ⊗[R] P) ≅ of R C (M ⊗[R] (N ⊗[R] P)) :=
  isoOfLinearEquiv (R := R) (C := C) (TensorProduct.assoc R M N P) <| by
    -- The goal names the coactions of bundled objects; the coaction lemmas below are stated
    -- for the underlying modules, and the two agree definitionally.
    have h : TensorProduct.map (TensorProduct.assoc R M N P).toLinearMap
          (LinearMap.id : C →ₗ[R] C) ∘ₗ
          Comodule.coact (R := R) (C := C) (M := (M ⊗[R] N) ⊗[R] P) =
        Comodule.coact (R := R) (C := C) (M := M ⊗[R] (N ⊗[R] P)) ∘ₗ
          (TensorProduct.assoc R M N P).toLinearMap := by
      apply TensorProduct.ext_threefold
      intro m n p
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.assoc_tmul, Comodule.tensor_coact, Comodule.tensorCoact_tmul]
      exact Comodule.tensorCombine_assoc (R := R) (C := C)
        (Comodule.coact (R := R) (C := C) (M := M) m)
        (Comodule.coact (R := R) (C := C) (M := N) n)
        (Comodule.coact (R := R) (C := C) (M := P) p)
    exact h

/-- The left unitor on comodules: the equivalence
`R ⊗ M ≃ M`, which intertwines the diagonal coactions because `1` is a left unit for the
coefficient multiplication. The user-facing form is `λ_`, characterized by
`leftUnitor_hom_apply` below. -/
noncomputable def tensorLeftUnitor (M : ComoduleCat.{u, v, u} R C) :
    letI : Comodule R C R := Comodule.trivial
    of R C (R ⊗[R] M) ≅ M :=
  letI : Comodule R C R := Comodule.trivial
  isoOfLinearEquiv (R := R) (C := C) (TensorProduct.lid R M) <| by
    -- Unbundled restatement, as in `tensorAssociator`.
    have h : TensorProduct.map (TensorProduct.lid R M).toLinearMap
          (LinearMap.id : C →ₗ[R] C) ∘ₗ Comodule.coact (R := R) (C := C) (M := R ⊗[R] M) =
        Comodule.coact (R := R) (C := C) (M := M) ∘ₗ (TensorProduct.lid R M).toLinearMap := by
      apply TensorProduct.ext'
      intro r m
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_tmul, Comodule.tensor_coact, Comodule.tensorCoact_tmul,
        Comodule.trivial_coact_apply]
      rw [map_smul]
      exact Comodule.tensorCombine_lid (R := R) (C := C) r
        (Comodule.coact (R := R) (C := C) (M := M) m)
    exact h

/-- The right unitor on comodules: the equivalence `M ⊗ R ≃ M`, whose inverse is the comodule
morphism `TauCeti.Comodule.Hom.ridSymm`. The user-facing form is `ρ_`, characterized by
`rightUnitor_hom_apply` below. -/
noncomputable def tensorRightUnitor (M : ComoduleCat.{u, v, u} R C) :
    letI : Comodule R C R := Comodule.trivial
    of R C (M ⊗[R] R) ≅ M :=
  letI : Comodule R C R := Comodule.trivial
  isoOfLinearEquiv (R := R) (C := C) (M := of R C (M ⊗[R] R)) (N := M) (TensorProduct.rid R M) <|
    (Comodule.Hom.ridSymm R C M).map_coact_of_comp_eq_id (by simp) (by simp)

/-- The tensor product, trivial unit, associator, and unitors on right comodules over a
bialgebra. -/
noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (ComoduleCat.{u, v, u} R C) where
  tensorObj M N := of R C (M ⊗[R] N)
  whiskerLeft M _ _ f := ofHom (R := R) (C := C) (Comodule.Hom.tensorMap (Comodule.Hom.id R C M) f)
  whiskerRight f M := ofHom (R := R) (C := C) (Comodule.Hom.tensorMap f (Comodule.Hom.id R C M))
  tensorHom f g := ofHom (R := R) (C := C) (Comodule.Hom.tensorMap f g)
  tensorUnit := ComoduleCat.trivial R C
  associator := tensorAssociator R C
  leftUnitor := tensorLeftUnitor R C
  rightUnitor := tensorRightUnitor R C

/-- Right comodules over a bialgebra form a monoidal category under the diagonal tensor
product. -/
noncomputable instance instMonoidalCategory :
    MonoidalCategory (ComoduleCat.{u, v, u} R C) :=
  Monoidal.induced
    (forget₂ (ComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R))
    {
      μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      associator_eq _ _ _ := by
        ext1
        exact TensorProduct.ext (TensorProduct.ext rfl)
      leftUnitor_eq _ := by
        ext1
        exact TensorProduct.ext rfl
      rightUnitor_eq _ := by
        ext1
        exact TensorProduct.ext rfl
    }

-- These equalities are for explicit rewriting: the comparison's source and target
-- objects agree only definitionally, and replacing it by an identity during simp can
-- prevent the monoidal cancellation lemmas from matching.
/-- The forgetful functor to semimodules has the identity tensor comparison. -/
theorem forget₂_semimoduleCat_μ (M N : ComoduleCat.{u, v, u} R C) :
    Functor.LaxMonoidal.μ
      (forget₂ (ComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)) M N = 𝟙 _ :=
  (rfl)

/-- The forgetful functor to semimodules has the identity inverse tensor comparison. -/
theorem forget₂_semimoduleCat_δ (M N : ComoduleCat.{u, v, u} R C) :
    Functor.OplaxMonoidal.δ
      (forget₂ (ComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)) M N = 𝟙 _ :=
  (rfl)

/-- The forgetful functor to semimodules has the identity unit comparison. -/
theorem forget₂_semimoduleCat_ε :
    Functor.LaxMonoidal.ε
      (forget₂ (ComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)) = 𝟙 _ :=
  (rfl)

/-- The forgetful functor to semimodules has the identity inverse unit comparison. -/
theorem forget₂_semimoduleCat_η :
    Functor.OplaxMonoidal.η
      (forget₂ (ComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)) = 𝟙 _ :=
  (rfl)

variable {R C}
variable {M M' N N' P : ComoduleCat.{u, v, u} R C}

/-- The coaction of a tensor product of comodules is the diagonal coaction. -/
theorem tensorObj_coact :
    Comodule.coact (R := R) (C := C) (M := ↑(M ⊗ N)) =
      Comodule.tensorCoact (R := R) (C := C) (M := M) (N := N) :=
  Comodule.tensor_coact

/-- The coaction of a tensor product of comodules is the diagonal coaction, on elements. -/
@[simp↓]
theorem tensorObj_coact_apply (z : M ⊗[R] N) :
    Comodule.coact (R := R) (C := C) (M := ↑(M ⊗ N)) z =
      Comodule.tensorCoact (R := R) (C := C) (M := M) (N := N) z :=
  LinearMap.congr_fun tensorObj_coact z

/-- The coaction of the tensor unit is the trivial coaction `r ↦ r ⊗ 1`. -/
@[simp↓]
theorem tensorUnit_coact_apply (r : R) :
    Comodule.coact (R := R) (C := C) (M := ↑(𝟙_ (ComoduleCat.{u, v, u} R C))) r =
      r ⊗ₜ[R] (1 : C) :=
  Comodule.trivial_coact_apply r

/-- The monoidal associator is the named one. Rewriting in this direction sends the
implementation name to the notation, where `associator_hom_apply` and `associator_inv_apply`
take over. -/
@[simp]
theorem tensorAssociator_eq : tensorAssociator R C M N P = α_ M N P :=
  rfl

/-- The monoidal left unitor is the named one; see `tensorAssociator_eq`. -/
@[simp]
theorem tensorLeftUnitor_eq : tensorLeftUnitor R C M = λ_ M :=
  rfl

/-- The monoidal right unitor is the named one; see `tensorAssociator_eq`. -/
@[simp]
theorem tensorRightUnitor_eq : tensorRightUnitor R C M = ρ_ M :=
  rfl

/-- The monoidal tensor product of two comodule morphisms is their ordinary tensor
product on underlying linear maps. -/
@[simp]
theorem tensorHom_toLinearMap (f : M ⟶ M') (g : N ⟶ N') : (f ⊗ₘ g).toLinearMap =
      TensorProduct.map f.toLinearMap g.toLinearMap :=
  rfl

-- The formulas on elements are stated for `ComoduleCat.hom`, the form in which `simp` puts the
-- coercion of a categorical morphism by `ComoduleCat.hom_ofHom`.
/-- The monoidal tensor product of comodule morphisms acts componentwise on pure
tensors. -/
@[simp]
theorem tensorHom_tmul (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    hom R C (f ⊗ₘ g) (m ⊗ₜ[R] n) = hom R C f m ⊗ₜ[R] hom R C g n :=
  rfl

/-- Left whiskering of a comodule morphism is the tensor product with the identity on underlying
linear maps. -/
@[simp]
theorem whiskerLeft_toLinearMap (f : N ⟶ N') :
    (M ◁ f).toLinearMap = TensorProduct.map LinearMap.id f.toLinearMap :=
  rfl

/-- Right whiskering of a comodule morphism is the tensor product with the identity on underlying
linear maps. -/
@[simp]
theorem whiskerRight_toLinearMap (f : M ⟶ M') :
    (f ▷ N).toLinearMap = TensorProduct.map f.toLinearMap LinearMap.id :=
  rfl

/-- Left whiskering of a comodule morphism acts on the second factor of pure tensors. -/
@[simp]
theorem whiskerLeft_tmul (f : N ⟶ N') (m : M) (n : N) :
    hom R C (M ◁ f) (m ⊗ₜ[R] n) = m ⊗ₜ[R] hom R C f n :=
  rfl

/-- Right whiskering of a comodule morphism acts on the first factor of pure tensors. -/
@[simp]
theorem whiskerRight_tmul (f : M ⟶ M') (m : M) (n : N) :
    hom R C (f ▷ N) (m ⊗ₜ[R] n) = hom R C f m ⊗ₜ[R] n :=
  rfl

/-- The left unitor acts by scalar multiplication. -/
@[simp]
theorem leftUnitor_hom_apply (r : R) (m : M) : hom R C (λ_ M).hom (r ⊗ₜ[R] m) = r • m :=
  TensorProduct.lid_tmul m r

/-- The inverse left unitor sends `m` to `1 ⊗ m`. -/
@[simp]
theorem leftUnitor_inv_apply (m : M) : hom R C (λ_ M).inv m = 1 ⊗ₜ[R] m :=
  TensorProduct.lid_symm_apply m

/-- The right unitor acts by scalar multiplication. -/
@[simp]
theorem rightUnitor_hom_apply (m : M) (r : R) : hom R C (ρ_ M).hom (m ⊗ₜ[R] r) = r • m :=
  TensorProduct.rid_tmul m r

/-- The inverse right unitor sends `m` to `m ⊗ 1`. -/
@[simp]
theorem rightUnitor_inv_apply (m : M) : hom R C (ρ_ M).inv m = m ⊗ₜ[R] 1 :=
  TensorProduct.rid_symm_apply m

/-- The associator sends `(m ⊗ n) ⊗ p` to `m ⊗ (n ⊗ p)`. -/
@[simp]
theorem associator_hom_apply (m : M) (n : N) (p : P) :
    hom R C (α_ M N P).hom (m ⊗ₜ[R] n ⊗ₜ[R] p) = m ⊗ₜ[R] (n ⊗ₜ[R] p) :=
  TensorProduct.assoc_tmul m n p

/-- The inverse associator sends `m ⊗ (n ⊗ p)` to `(m ⊗ n) ⊗ p`. -/
@[simp]
theorem associator_inv_apply (m : M) (n : N) (p : P) :
    hom R C (α_ M N P).inv (m ⊗ₜ[R] (n ⊗ₜ[R] p)) = m ⊗ₜ[R] n ⊗ₜ[R] p :=
  TensorProduct.assoc_symm_tmul m n p

/-- The associator has the associativity equivalence of tensor products underneath. -/
@[simp]
theorem associator_hom_toLinearMap :
    ((α_ M N P).hom).toLinearMap = (TensorProduct.assoc R M N P).toLinearMap := by
  rw [← tensorAssociator_eq]
  exact isoOfLinearEquiv_hom_toLinearMap R C _ _

/-- The inverse associator has the inverse associativity equivalence underneath. -/
@[simp]
theorem associator_inv_toLinearMap :
    ((α_ M N P).inv).toLinearMap = (TensorProduct.assoc R M N P).symm.toLinearMap := by
  rw [← tensorAssociator_eq]
  exact isoOfLinearEquiv_inv_toLinearMap R C _ _

/-- The left unitor has the left tensor identity underneath. -/
@[simp]
theorem leftUnitor_hom_toLinearMap :
    ((λ_ M).hom).toLinearMap = (TensorProduct.lid R M).toLinearMap := by
  rw [← tensorLeftUnitor_eq]
  exact isoOfLinearEquiv_hom_toLinearMap R C _ _

/-- The inverse left unitor has the inverse left tensor identity underneath. -/
@[simp]
theorem leftUnitor_inv_toLinearMap :
    ((λ_ M).inv).toLinearMap = (TensorProduct.lid R M).symm.toLinearMap := by
  rw [← tensorLeftUnitor_eq]
  exact isoOfLinearEquiv_inv_toLinearMap R C _ _

/-- The right unitor has the right tensor identity underneath. -/
@[simp]
theorem rightUnitor_hom_toLinearMap :
    ((ρ_ M).hom).toLinearMap = (TensorProduct.rid R M).toLinearMap := by
  rw [← tensorRightUnitor_eq]
  exact isoOfLinearEquiv_hom_toLinearMap R C _ _

/-- The inverse right unitor has the inverse right tensor identity underneath. -/
@[simp]
theorem rightUnitor_inv_toLinearMap :
    ((ρ_ M).inv).toLinearMap = (TensorProduct.rid R M).symm.toLinearMap := by
  rw [← tensorRightUnitor_eq]
  exact isoOfLinearEquiv_inv_toLinearMap R C _ _

end ComoduleCat

end TauCeti
