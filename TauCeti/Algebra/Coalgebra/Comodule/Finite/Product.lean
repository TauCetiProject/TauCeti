/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.Algebra.Coalgebra.Pi
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Products of finitely generated comodules

The ambient category `ComoduleCat` has the product comodule on the cartesian product of the
underlying modules as its categorical binary product. Finite generation is preserved by binary
products of modules, so finite generation, as an object property of all comodules, is closed
under binary and finite products. Mathlib's `ObjectProperty` instances for full subcategories
then give `FGComoduleCat` binary and finite products, created by the inclusion into all
comodules, and over a commutative ring these products are biproducts. Downstream code uses
Mathlib's generic `M ⨯ N` / `M ⊞ N` API.

## Main declarations

* `TauCeti.ComoduleCat.isFG_isClosedUnderBinaryProducts`,
  `TauCeti.ComoduleCat.isFG_isClosedUnderFiniteProducts`: finite generation of comodules is
  closed under binary and finite products.
* `TauCeti.FGComoduleCat.hasBinaryBiproduct`: the ring/preadditive biproduct instance induced
  by the binary product.
* `TauCeti.FGComoduleCat.hasBinaryBiproducts`, `hasFiniteBiproducts`: aggregate
  ring/preadditive biproduct infrastructure.
* `TauCeti.Comodule.corestrict_piCoalgHomDesc`: a finite product of coalgebras, as a comodule along
  a map induced by coalgebra maps out of the factors, is the product of the factors.
* `TauCeti.FGComoduleCat.dualPiIso`: the dual of a finite product of finite projective comodules
  over a Hopf algebra is the direct sum of the duals.

## References

The products come from the direct-sum comodule in `TauCeti.Algebra.Coalgebra.Comodule.Product`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u v w

variable (R : Type u) [CommSemiring R]
variable (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]

namespace ComoduleCat

/-- Finitely generated comodules are closed under binary products: the categorical product is
isomorphic to the concrete product comodule on the product of the underlying modules. -/
instance isFG_isClosedUnderBinaryProducts :
    (isFG.{u, v, w} R C).IsClosedUnderBinaryProducts := by
  refine (isFG R C).isClosedUnderBinaryProducts_of_exists_isLimit fun M N hM hN ↦
    ⟨_, ⟨(binaryProductLimitCone M N).isLimit⟩, ?_⟩
  have : Module.Finite R M := (isFG_iff R C M).mp hM
  have : Module.Finite R N := (isFG_iff R C N).mp hN
  rw [binaryProductLimitCone_cone_pt]
  exact (isFG_iff R C (prod R C M N)).mpr (Module.Finite.prod : Module.Finite R (M × N))

/-- Finitely generated comodules are closed under finite products. -/
instance isFG_isClosedUnderFiniteProducts :
    (isFG.{u, v, w} R C).IsClosedUnderFiniteProducts :=
  .mk'

end ComoduleCat

namespace FGComoduleCat

section Ring

variable {R : Type u} [CommRing R]
variable {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The preadditive binary product is also a binary biproduct. -/
instance hasBinaryBiproduct (M N : FGComoduleCat.{u, v, w} R C) :
    Limits.HasBinaryBiproduct M N :=
  Limits.HasBinaryBiproduct.of_hasBinaryProduct M N

/-- Finitely generated comodules over a commutative ring have binary biproducts. -/
instance hasBinaryBiproducts : Limits.HasBinaryBiproducts (FGComoduleCat.{u, v, w} R C) :=
  Limits.HasBinaryBiproducts.of_hasBinaryProducts

/-- Finitely generated comodules over a commutative ring have finite biproducts. -/
instance hasFiniteBiproducts : Limits.HasFiniteBiproducts (FGComoduleCat.{u, v, w} R C) :=
  Limits.HasFiniteBiproducts.of_hasFiniteProducts

end Ring

section Corestrict

variable {R : Type*} [CommSemiring R] {H : Type*} [AddCommMonoid H] [Module R H] [Coalgebra R H]
  {J : Type*} [Fintype J] [DecidableEq J] {E : J → Type*} [∀ j, AddCommMonoid (E j)]
  [∀ j, Module R (E j)] [∀ j, Coalgebra R (E j)]

/-- A finite product of coalgebras `E j`, regarded as a comodule along the map induced by a family
of coalgebra maps `i j : E j → H`, is the product of the comodules `E j`. -/
theorem _root_.TauCeti.Comodule.corestrict_piCoalgHomDesc (i : ∀ j, E j →ₗc[R] H) :
    Comodule.Corestrict (Pi.coalgHomDesc i) =
      Comodule.pi (R := R) (C := H) E fun j ↦ Comodule.Corestrict (i j) := by
  have h (j : J) : (Pi.coalgHomDesc i).toLinearMap ∘ₗ LinearMap.single R E j =
      (i j).toLinearMap := LinearMap.ext fun e ↦ Pi.coalgHomDesc_single i j e
  refine Comodule.ext (LinearMap.ext fun x ↦ ?_)
  rw [Comodule.pi_coact_apply, Comodule.corestrict_coact_apply, Comodule.instSelf_coact,
    Pi.comul_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Comodule.corestrict_coact_apply, Comodule.instSelf_coact, TensorProduct.map_map,
    TensorProduct.map_map, h, LinearMap.id_comp, LinearMap.id_comp, LinearMap.comp_id]

end Corestrict

section Dual

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [HopfAlgebra R H]
  {J : Type} [Fintype J] [DecidableEq J] (M : J → Type w) [∀ j, AddCommMonoid (M j)]
  [∀ j, Module R (M j)] [c : ∀ j, Comodule R H (M j)] [∀ j, Module.Finite R (M j)]
  [∀ j, Module.Projective R (M j)]

attribute [local instance] Comodule.dual

/-- The bicone of the duals of a finite family of finite projective comodules, with cone point the
dual of their product. Its projections and inclusions are the transposes of the inclusions and
projections of the product. -/
noncomputable def dualPiBicone : Bicone fun j ↦ dual R H (of (M j)) :=
  letI := Comodule.pi (R := R) (C := H) M c
  { pt := dual R H (of (∀ j, M j))
    π j := ofHom (Comodule.piSingle M c j).dualMap
    ι j := ofHom (Comodule.piProj M c j).dualMap
    ι_π i j := by
      have h (φ : Module.Dual R (M i)) : (ofHom (Comodule.piProj M c i).dualMap ≫
          ofHom (Comodule.piSingle M c j).dualMap : dual R H (of (M i)) ⟶ _) φ =
            φ ∘ₗ LinearMap.proj i ∘ₗ LinearMap.single R M j := by
        rw [ConcreteCategory.comp_apply, ofHom_apply, ofHom_apply, Comodule.Hom.dualMap_apply,
          Comodule.Hom.dualMap_apply, Comodule.piProj_toLinearMap, Comodule.piSingle_toLinearMap,
          LinearMap.comp_assoc]
      split_ifs with hij
      · subst hij
        exact ConcreteCategory.hom_ext _ _ fun φ ↦ (h φ).trans <| by
          rw [LinearMap.proj_comp_single_same, eqToHom_refl, LinearMap.comp_id,
            ConcreteCategory.id_apply]
      · exact ConcreteCategory.hom_ext _ _ fun φ ↦ (h φ).trans <| by
          rw [LinearMap.proj_comp_single_ne _ _ _ _ hij, LinearMap.comp_zero, zero_apply] }

/-- **The dual of a finite product is the direct sum of the duals.** -/
noncomputable def dualPiIso :
    letI := Comodule.pi (R := R) (C := H) M c
    dual R H (of (∀ j, M j)) ≅ ⨁ fun j ↦ dual R H (of (M j)) :=
  letI := Comodule.pi (R := R) (C := H) M c
  have total : ∑ j, ofHom (Comodule.piSingle M c j).dualMap ≫
      ofHom (Comodule.piProj M c j).dualMap = 𝟙 (dual R H (of (∀ j, M j))) := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
    rw [sum_apply, ConcreteCategory.id_apply]
    refine LinearMap.ext fun m ↦ ?_
    rw [LinearMap.sum_apply]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      ((map_sum φ _ _).symm.trans (congrArg φ (Finset.univ_sum_single m)))
    rw [ConcreteCategory.comp_apply, ofHom_apply, ofHom_apply, Comodule.Hom.dualMap_apply,
      Comodule.Hom.dualMap_apply, Comodule.piProj_toLinearMap, Comodule.piSingle_toLinearMap]
    rfl
  biproduct.uniqueUpToIso _ (isBilimitOfTotal (dualPiBicone M) total)

/-- The components of `dualPiIso` restrict functionals to the factors. -/
@[reassoc (attr := simp)]
theorem dualPiIso_hom_π (j : J) :
    letI := Comodule.pi (R := R) (C := H) M c
    (dualPiIso M).hom ≫ biproduct.π _ j = ofHom (Comodule.piSingle M c j).dualMap :=
  biproduct.lift_π _ j

/-- The inverse of `dualPiIso` is composition with the projections on the summands. -/
@[reassoc (attr := simp)]
theorem ι_dualPiIso_inv (j : J) :
    letI := Comodule.pi (R := R) (C := H) M c
    biproduct.ι _ j ≫ (dualPiIso M).inv = ofHom (Comodule.piProj M c j).dualMap :=
  biproduct.ι_desc _ j

end Dual

end FGComoduleCat

end TauCeti
