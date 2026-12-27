/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Coset

/-!
# Contracted products as orbit sheaves

Let `G` be a sheaf of groups on a site and `P` a `G`-torsor. The contracted product `P ×^G X` with a
sheaf of sets `X` with an action of `G` is the orbit sheaf `G\(P × X)` of the diagonal action. For a
morphism `i : K ⟶ G` of sheaves of groups, it follows that the contracted product `P ×^G G/K` with
the coset sheaf is the orbit sheaf `K\P`: the class of `p` corresponds to `[p, K]`, and `[p, gK]`
corresponds to the class of `g⁻¹ • p`. The torsor is a left torsor; for a right torsor with
`g • p = p g⁻¹` this is the identification `P/K ≅ P ×^G G/K`.

The second statement is the case `X = P` of the isomorphism `K\X ≅ G\(X × G/K)`, which holds for
every sheaf of sets with an action of `G`
(`CategoryTheory.Sheaf.MulActionSheaf.orbitSheafIsoProdCoset`).

## Main declarations

* `CategoryTheory.Sheaf.Torsor.contractedProductIsoOrbitSheaf`: the isomorphism
  `P ×^G X ≅ G\(P × X)`.
* `CategoryTheory.Sheaf.Torsor.orbitSheafIsoContractedProduct`: the isomorphism
  `K\P ≅ P ×^G G/K`.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace CategoryTheory.Sheaf.Torsor

open MulActionSheaf

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K G : Sheaf J GrpCat.{w}} (P : Torsor G) (X : MulActionSheaf G)

variable [HasWeakSheafify J (Type w)]

/-- The map `P ×^G X ⟶ G\(P × X)`, `[p, x] ↦ [(p, x)]`. -/
private def toOrbit :
    P.contractedProduct X ⟶ (((toMulActionSheaf G).obj P).prod X).orbitSheaf (𝟙 G) :=
  contractedProductDesc ((((toMulActionSheaf G).obj P).prod X).toOrbitSheaf (𝟙 G))
    fun _ g p x ↦ (toOrbitSheaf_hom_app (𝟙 G) (X := ((toMulActionSheaf G).obj P).prod X)
      (g • p, g • x)).trans ((orbitSheafMk_smul (X := ((toMulActionSheaf G).obj P).prod X)
        (i := 𝟙 G) g (p, x)).trans
          (toOrbitSheaf_hom_app (𝟙 G) (X := ((toMulActionSheaf G).obj P).prod X) (p, x)).symm)

private theorem toOrbit_mk {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (x : X.sheaf.obj.obj U) :
    (toOrbit P X).hom.app U (contractedProductMk p x) =
      orbitSheafMk (X := ((toMulActionSheaf G).obj P).prod X) (𝟙 G) (p, x) :=
  (contractedProductDesc_hom_app_contractedProductMk _ _ p x).trans
    (toOrbitSheaf_hom_app (X := ((toMulActionSheaf G).obj P).prod X) (𝟙 G) (p, x))

/-- The map `G\(P × X) ⟶ P ×^G X`, `[(p, x)] ↦ [p, x]`. -/
private def ofOrbit :
    (((toMulActionSheaf G).obj P).prod X).orbitSheaf (𝟙 G) ⟶ P.contractedProduct X :=
  orbitSheafDesc (X := ((toMulActionSheaf G).obj P).prod X) (P.toContractedProduct X)
    fun _ g a ↦ (P.toContractedProduct_hom_app X (g • a.1, g • a.2)).trans
      ((contractedProductMk_smul g a.1 a.2).trans (P.toContractedProduct_hom_app X a).symm)

private theorem ofOrbit_mk {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (x : X.sheaf.obj.obj U) :
    (ofOrbit P X).hom.app U
        (orbitSheafMk (X := ((toMulActionSheaf G).obj P).prod X) (𝟙 G) (p, x)) =
      contractedProductMk p x :=
  (orbitSheafDesc_hom_app_orbitSheafMk (X := ((toMulActionSheaf G).obj P).prod X) _ _ (p, x)).trans
    (P.toContractedProduct_hom_app X (p, x))

/-- The contracted product `P ×^G X` is the orbit sheaf `G\(P × X)` of the diagonal action. -/
def contractedProductIsoOrbitSheaf :
    P.contractedProduct X ≅ (((toMulActionSheaf G).obj P).prod X).orbitSheaf (𝟙 G) where
  hom := toOrbit P X
  inv := ofOrbit P X
  hom_inv_id := contractedProduct_hom_ext (by
    ext U a
    have h := P.toContractedProduct_hom_app X a
    exact (congrArg (fun z ↦ (ofOrbit P X).hom.app U ((toOrbit P X).hom.app U z)) h).trans
      ((congrArg (fun z ↦ (ofOrbit P X).hom.app U z) (toOrbit_mk P X a.1 a.2)).trans
        ((ofOrbit_mk P X a.1 a.2).trans h.symm)))
  inv_hom_id := orbitSheaf_hom_ext fun U a ↦
    (congrArg (fun z ↦ (toOrbit P X).hom.app U z) (ofOrbit_mk P X a.1 a.2)).trans
      (toOrbit_mk P X a.1 a.2)

variable {P X} in
/-- The isomorphism `P ×^G X ≅ G\(P × X)` sends `[p, x]` to the class of `(p, x)`. -/
@[simp]
theorem contractedProductIsoOrbitSheaf_hom_hom_app_contractedProductMk {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) (x : X.sheaf.obj.obj U) :
    (P.contractedProductIsoOrbitSheaf X).hom.hom.app U (contractedProductMk p x) =
      orbitSheafMk (X := ((toMulActionSheaf G).obj P).prod X) (𝟙 G) (p, x) :=
  toOrbit_mk P X p x

variable {P X} in
/-- The inverse of `P ×^G X ≅ G\(P × X)` sends the class of `(p, x)` to `[p, x]`. -/
@[simp]
theorem contractedProductIsoOrbitSheaf_inv_hom_app_orbitSheafMk {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) (x : X.sheaf.obj.obj U) :
    (P.contractedProductIsoOrbitSheaf X).inv.hom.app U
        (orbitSheafMk (X := ((toMulActionSheaf G).obj P).prod X) (𝟙 G) (p, x)) =
      contractedProductMk p x :=
  ofOrbit_mk P X p x

variable [(J.W (A := Type w)).IsMonoidal] (i : K ⟶ G)

/-- The orbit sheaf `K\P` of a `G`-torsor `P` is the contracted product `P ×^G G/K`. -/
def orbitSheafIsoContractedProduct :
    ((toMulActionSheaf G).obj P).orbitSheaf i ≅ P.contractedProduct (coset i) :=
  ((toMulActionSheaf G).obj P).orbitSheafIsoProdCoset i ≪≫
    (P.contractedProductIsoOrbitSheaf (coset i)).symm

variable {P}

/-- The isomorphism `K\P ≅ P ×^G G/K` sends the class of `p` to `[p, K]`. -/
@[simp]
theorem orbitSheafIsoContractedProduct_hom_hom_app_orbitSheafMk {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) :
    (P.orbitSheafIsoContractedProduct i).hom.hom.app U
        (orbitSheafMk (X := (toMulActionSheaf G).obj P) i p) =
      contractedProductMk p (cosetMk i 1) :=
  (congrArg (fun a ↦ (P.contractedProductIsoOrbitSheaf (coset i)).inv.hom.app U a)
    (orbitSheafIsoProdCoset_hom_hom_app_orbitSheafMk ((toMulActionSheaf G).obj P) i p)).trans
    (contractedProductIsoOrbitSheaf_inv_hom_app_orbitSheafMk p (cosetMk i 1))

/-- The inverse of `K\P ≅ P ×^G G/K` sends `[p, gK]` to the class of `g⁻¹ • p`. -/
@[simp]
theorem orbitSheafIsoContractedProduct_inv_hom_app_contractedProductMk {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) (g : G.obj.obj U) :
    (P.orbitSheafIsoContractedProduct i).inv.hom.app U (contractedProductMk p (cosetMk i g)) =
      orbitSheafMk (X := (toMulActionSheaf G).obj P) i (g⁻¹ • p) :=
  (congrArg (fun a ↦ (((toMulActionSheaf G).obj P).orbitSheafIsoProdCoset i).inv.hom.app U a)
    (contractedProductIsoOrbitSheaf_hom_hom_app_contractedProductMk p (cosetMk i g))).trans
    (orbitSheafIsoProdCoset_inv_hom_app_orbitSheafMk ((toMulActionSheaf G).obj P) i p g)

end CategoryTheory.Sheaf.Torsor
