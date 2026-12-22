/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Automorphisms

/-!
# Extension of translations along a homomorphism

The extension functor `Torsor.mapFunctor` from `ContractedProduct` sends a translation to the
identity exactly when the translating section lies in the kernel. This supplies the automorphisms
in lifting fibres.
The proof uses the naturality of `Torsor.toMap` and its equivariance.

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

end CategoryTheory.Sheaf.Torsor
