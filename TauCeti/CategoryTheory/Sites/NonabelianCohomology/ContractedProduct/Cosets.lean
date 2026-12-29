/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct.Orbit
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Coset

/-!
# Contracted products with coset sheaves

Let `G` be a sheaf of groups on a site, `P` a `G`-torsor and `i : K ⟶ G` a morphism of sheaves of
groups. The contracted product `P ×^G G/K` with the coset sheaf is the orbit sheaf `K\P`: the class
of `p` corresponds to `[p, K]`, and `[p, gK]` corresponds to the class of `g⁻¹ • p`. The torsor
is a left torsor; for a right torsor with `g • p = p g⁻¹` this is the identification
`P/K ≅ P ×^G G/K`.

This is the composite of the isomorphism `K\X ≅ G\(X × G/K)` for `X = P`, which holds for every
sheaf of sets with an action of `G` (`CategoryTheory.Sheaf.MulActionSheaf.orbitSheafIsoProdCoset`),
and the isomorphism `P ×^G X ≅ G\(P × X)` for `X = G/K`
(`CategoryTheory.Sheaf.Torsor.contractedProductIsoOrbitSheaf`).

## Main declarations

* `CategoryTheory.Sheaf.Torsor.orbitSheafIsoContractedProduct`: the isomorphism
  `K\P ≅ P ×^G G/K`.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace CategoryTheory.Sheaf.Torsor

open MulActionSheaf

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K G : Sheaf J GrpCat.{w}} (P : Torsor G)

variable [HasWeakSheafify J (Type w)]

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
