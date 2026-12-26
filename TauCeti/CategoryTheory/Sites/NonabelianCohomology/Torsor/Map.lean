/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Automorphisms
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence

/-!
# Extension of structure group: translations and isomorphisms

The extension functor `Torsor.mapFunctor` from `ContractedProduct` sends a translation to the
identity exactly when the translating section lies in the kernel. This supplies the automorphisms
in lifting fibres.
The proof uses the naturality of `Torsor.toMap` and its equivariance.

Along an isomorphism `α : G ≅ H`, the extension functor is isomorphic to the change of group
`Torsor.ofIsoFunctor α` of `Torsor.Equivalence`, which keeps the underlying sheaf
(`Torsor.mapFunctorIsoOfIsoFunctor`). Hence extension along an isomorphism is an equivalence of
categories of torsors (`Torsor.isEquivalence_mapFunctor`).

The contracted product convention is that of Giraud, *Cohomologie non abélienne*, III §1.3.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {G H : Sheaf J GrpCat.{w}}

/-- Translation by `s` extends to the identity exactly when `φ` kills `s`. -/
lemma mapFunctor_map_translationHom_eq_id_iff [∀ U, IsMulCommutative (G.obj.obj U)]
    (φ : G ⟶ H) (P : Torsor G) (s : (G.obj ⋙ forget GrpCat).sections) :
    (mapFunctor φ).map (P.translationHom s) = 𝟙 (P.map φ) ↔ GrpCat.sectionsMap φ.hom s = 1 := by
  -- On the image of a local section `p`, the extended translation acts by `φ s`.
  have key (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) :
      ((P.translationHom s).hom ≫ P.toMap φ).hom.app U p =
        φ.hom.app U (s.val U) • (P.toMap φ).hom.app U p :=
    (congrArg ((P.toMap φ).hom.app U) (P.translationHom_hom_app s U p)).trans
      (Torsor.toMap_smul φ P (s.val U) p)
  constructor
  · intro h
    have hm : (P.translationHom s).hom ≫ P.toMap φ = P.toMap φ := by
      rw [← toMap_mapFunctor_map, h]
      exact Category.comp_id _
    apply P.coversTop.sections_ext ((sheafCompose J (forget GrpCat.{w})).obj H)
    rintro ⟨U, ⟨p⟩⟩
    apply (P.map φ).smul_left_injective ((P.toMap φ).hom.app (op U) p)
    dsimp only
    rw [GrpCat.sectionsMap_apply, GrpCat.sections_one_val]
    exact (key (op U) p).symm.trans ((congrArg (fun k ↦ k.hom.app (op U) p) hm).trans
      (one_smul (H.obj.obj (op U)) _).symm)
  · intro h
    apply map_hom_ext
    rw [toMap_mapFunctor_map]
    ext U p
    have hU : φ.hom.app U (s.val U) = 1 := by
      simpa using congrArg (fun t ↦ t.val U) h
    refine (key U p).trans ?_
    rw [hU]
    exact one_smul _ _

/-- Extension of the structure group along an isomorphism `α : G ≅ H` is the change of group
`Torsor.ofIsoFunctor α`, which keeps the underlying sheaf: the component at `P` is the morphism
`P ×^G H ⟶ P` induced by the identity of the sheaf of `P`. -/
def mapFunctorIsoOfIsoFunctor (α : G ≅ H) : mapFunctor α.hom ≅ ofIsoFunctor α :=
  -- The sheaf of `ofIso α P` is only definitionally the sheaf of `P`, so `ofIso_smul` and the
  -- `toMap` lemmas are applied by unification rather than by `rw`.
  NatIso.ofComponents
    (fun P ↦ @asIso _ _ _ _ (P.mapLift (R := ofIso α P) (𝟙 P.sheaf) fun U g p ↦
      ((ofIso_smul α P (α.hom.hom.app U g) p).trans
        (congrArg (· • p) (congrArg (fun ψ : G ⟶ G ↦ ψ.hom.app U g) α.hom_inv_id))).symm)
      (IsGroupoid.all_isIso _))
    fun {P _} f ↦ map_hom_ext <| (toMap_mapFunctor_map_assoc _ _ _).trans <|
      (congrArg (f.hom ≫ ·) (toMap_mapLift _ _)).trans <| (Category.comp_id _).trans <|
        (Category.id_comp _).symm.trans
          (P.toMap_mapLift_assoc (R := ofIso α P) (𝟙 P.sheaf) _ _).symm

/-- The component of `mapFunctorIsoOfIsoFunctor α` at `P` is the identity on the image of `P` in
`P ×^G H`. -/
@[simp, reassoc]
lemma toMap_mapFunctorIsoOfIsoFunctor_hom_app (α : G ≅ H) (P : Torsor G) :
    P.toMap α.hom ≫ ((mapFunctorIsoOfIsoFunctor α).hom.app P).hom = 𝟙 P.sheaf :=
  P.toMap_mapLift (R := ofIso α P) (𝟙 P.sheaf) _

/-- The component of the inverse of `mapFunctorIsoOfIsoFunctor α` at `P` is the universal map of
`P` into `P ×^G H`. -/
@[simp]
lemma mapFunctorIsoOfIsoFunctor_inv_app_hom (α : G ≅ H) (P : Torsor G) :
    ((mapFunctorIsoOfIsoFunctor α).inv.app P).hom = P.toMap α.hom :=
  -- The sheaf of `ofIso α P` is only definitionally the sheaf of `P`.
  (Category.id_comp _).symm.trans <|
    (congrArg (· ≫ _) (toMap_mapFunctorIsoOfIsoFunctor_hom_app α P).symm).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (P.toMap α.hom ≫ ·)
          (congrArg Hom.hom ((mapFunctorIsoOfIsoFunctor α).hom_inv_id_app P))).trans
            (Category.comp_id _)

/-- Extension of the structure group along an isomorphism of sheaves of groups is an equivalence
of categories of torsors. -/
instance isEquivalence_mapFunctor (φ : G ⟶ H) [IsIso φ] : (mapFunctor φ).IsEquivalence :=
  have : (ofIsoFunctor (asIso φ)).IsEquivalence := (congr (asIso φ)).isEquivalence_functor
  Functor.isEquivalence_of_iso (mapFunctorIsoOfIsoFunctor (asIso φ)).symm

end CategoryTheory.Sheaf.Torsor
