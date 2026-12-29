/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Orbit
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Prod

/-!
# Contracted products as sheaves of diagonal orbits

Let `G` be a sheaf of groups on a site and `P` a `G`-torsor. The contracted product `P ×^G X` with a
sheaf of sets `X` with an action of `G` is the orbit sheaf `G\(P × X)` of the diagonal action.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.contractedProductIsoOrbitSheaf`: the isomorphism
  `P ×^G X ≅ G\(P × X)`.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace CategoryTheory.Sheaf.Torsor

open MulActionSheaf

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} (P : Torsor G) (X : MulActionSheaf G)

variable [HasWeakSheafify J (Type w)]

/-- The map `P ×^G X ⟶ G\(P × X)`, `[p, x] ↦ [(p, x)]`. -/
private def toOrbit :
    P.contractedProduct X ⟶ (((toMulActionSheaf G).obj P).prod X).orbitSheaf (𝟙 G) :=
  contractedProductDesc ((((toMulActionSheaf G).obj P).prod X).toOrbitSheaf (𝟙 G))
    fun U g p x ↦ by
      have h := congrArg (orbitSheafMk (𝟙 G))
        (MulActionSheaf.prod_smul (X := (toMulActionSheaf G).obj P) g p x)
      let t := ((((toMulActionSheaf G).obj P).prod X).toOrbitSheaf (𝟙 G)).hom.app U
      exact (congrArg t (prodMk_def (X := (toMulActionSheaf G).obj P) (Y := X)
        (g • p) (g • x)).symm).trans ((toOrbitSheaf_hom_app _ _).trans (h.symm.trans
        ((orbitSheafMk_id_smul g _).trans ((toOrbitSheaf_hom_app _ _).symm.trans
        (congrArg t (prodMk_def (X := (toMulActionSheaf G).obj P) (Y := X) p x))))))

private theorem toOrbit_mk {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (x : X.sheaf.obj.obj U) :
    (toOrbit P X).hom.app U (contractedProductMk p x) =
      orbitSheafMk (𝟙 G) (prodMk (X := (toMulActionSheaf G).obj P) p x) :=
  (contractedProductDesc_hom_app_contractedProductMk _ _ p x).trans
    ((congrArg (((((toMulActionSheaf G).obj P).prod X).toOrbitSheaf (𝟙 G)).hom.app U)
      (prodMk_def (X := (toMulActionSheaf G).obj P) (Y := X) p x).symm).trans
      (toOrbitSheaf_hom_app (𝟙 G) (prodMk (X := (toMulActionSheaf G).obj P) p x)))

/-- The map `G\(P × X) ⟶ P ×^G X`, `[(p, x)] ↦ [p, x]`. -/
private def ofOrbit :
    (((toMulActionSheaf G).obj P).prod X).orbitSheaf (𝟙 G) ⟶ P.contractedProduct X :=
  orbitSheafDesc (X := ((toMulActionSheaf G).obj P).prod X) (P.toContractedProduct X)
    fun U g a ↦ by
      obtain ⟨p, x, rfl⟩ := exists_prodMk_eq a
      rw [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, GrpCat.id_apply,
        MulActionSheaf.prod_smul, prodMk_def, prodMk_def]
      exact (P.toContractedProduct_hom_app X (g • p, g • x)).trans
        ((contractedProductMk_smul g p x).trans (P.toContractedProduct_hom_app X (p, x)).symm)

private theorem ofOrbit_mk {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (x : X.sheaf.obj.obj U) :
    (ofOrbit P X).hom.app U
        (orbitSheafMk (𝟙 G) (prodMk (X := (toMulActionSheaf G).obj P) p x)) =
      contractedProductMk p x :=
  (orbitSheafDesc_hom_app_orbitSheafMk _ _ (prodMk (X := (toMulActionSheaf G).obj P) p x)).trans
    ((congrArg ((P.toContractedProduct X).hom.app U)
      (prodMk_def (X := (toMulActionSheaf G).obj P) (Y := X) p x)).trans
      (P.toContractedProduct_hom_app X (p, x)))

/-- The contracted product `P ×^G X` is the orbit sheaf `G\(P × X)` of the diagonal action. -/
def contractedProductIsoOrbitSheaf :
    P.contractedProduct X ≅ (((toMulActionSheaf G).obj P).prod X).orbitSheaf (𝟙 G) where
  hom := toOrbit P X
  inv := ofOrbit P X
  hom_inv_id := contractedProduct_hom_ext (by
    ext U ⟨p, x⟩
    -- Evaluate the two composites at `(p, x)`.
    change (ofOrbit P X).hom.app U ((toOrbit P X).hom.app U
      ((P.toContractedProduct X).hom.app U (p, x))) = (P.toContractedProduct X).hom.app U (p, x)
    rw [toContractedProduct_hom_app, toOrbit_mk, ofOrbit_mk])
  inv_hom_id := orbitSheaf_hom_ext fun U a ↦ by
    obtain ⟨p, x, rfl⟩ := exists_prodMk_eq a
    exact (congrArg ((toOrbit P X).hom.app U) (ofOrbit_mk P X p x)).trans (toOrbit_mk P X p x)

variable {P X} in
/-- The isomorphism `P ×^G X ≅ G\(P × X)` sends `[p, x]` to the class of `(p, x)`. -/
@[simp]
theorem contractedProductIsoOrbitSheaf_hom_hom_app_contractedProductMk {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) (x : X.sheaf.obj.obj U) :
    (P.contractedProductIsoOrbitSheaf X).hom.hom.app U (contractedProductMk p x) =
      orbitSheafMk (𝟙 G) (prodMk (X := (toMulActionSheaf G).obj P) p x) :=
  toOrbit_mk P X p x

variable {P X} in
/-- The inverse of `P ×^G X ≅ G\(P × X)` sends the class of `(p, x)` to `[p, x]`. -/
@[simp]
theorem contractedProductIsoOrbitSheaf_inv_hom_app_orbitSheafMk {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) (x : X.sheaf.obj.obj U) :
    (P.contractedProductIsoOrbitSheaf X).inv.hom.app U
        (orbitSheafMk (𝟙 G) (prodMk (X := (toMulActionSheaf G).obj P) p x)) =
      contractedProductMk p x :=
  ofOrbit_mk P X p x

end CategoryTheory.Sheaf.Torsor
