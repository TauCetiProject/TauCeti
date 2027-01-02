/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.Algebra.Homology.MacLaneCubical.Augmentation

import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory

/-!
# Mac Lane's cubical construction for sheaves

Let `J` be a Grothendieck topology on `K` and let `Φ : V ⥤ D` be a functor, not assumed additive,
from a preadditive category with finite products to an abelian category. Applying `Φ` to sections
and sheafifying gives a functor `Sheaf.composeAndSheafify J Φ : Sheaf J V ⥤ Sheaf J D`, whose
cubical construction (`CategoryTheory.Functor.macLaneComplex`) is computed from that of `Φ`: it is
the sheafification of the complex of presheaves `S ↦ Q(Φ)(A(S))`. This is the content of the two
isomorphisms

* `CategoryTheory.Sheaf.composeAndSheafifyMacLaneComplexIso`, which takes the sheafification out,
* `CategoryTheory.Functor.whiskeringRightMacLaneComplexEvaluationIso`, which computes sections of
  the complex of presheaves.

So universal constructions on `Q(Φ)` transfer to sheaves on any site. As a first instance, let
`G ⊣ U` be an adjunction with `U : D ⥤ T`, such as the free-forgetful adjunction of modules.
If the augmentation `Q(U ⋙ G)(M) ⟶ M[0]` given by the counit is a quasi-isomorphism in degree `0`
for all `M : D`, then so is the augmentation for the induced adjunction on sheaves
(`CategoryTheory.Sheaf.quasiIsoAt_macLaneAugmentation_adjunction_counit_app_zero`).

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture IV, for the
  passage from abelian groups to abelian group objects of a topos.
-/

public section

open CategoryTheory Limits TauCeti Functor

namespace CategoryTheory.Functor

variable {K V D : Type*} [Category* K] [Category* V] [Category* D] [Preadditive V]
  [HasFiniteProducts V] [Preadditive D] (Φ : V ⥤ D) (S : K)

/-- The value at `S` of the cubical construction of the functor `P ↦ P ⋙ Φ` on functor categories is
the cubical construction of `Φ` at `P(S)`. -/
noncomputable def whiskeringRightMacLaneComplexEvaluationIso :
    ((whiskeringRight K V D).obj Φ).macLaneComplex ⋙
        ((evaluation K D).obj S).mapHomologicalComplex _ ≅
      (evaluation K V).obj S ⋙ Φ.macLaneComplex :=
  macLaneComplexCompIso _ _ ≪≫ Φ.compMacLaneComplexIso ((evaluation K V).obj S)

@[simp]
theorem whiskeringRightMacLaneComplexEvaluationIso_hom_app_f (P : K ⥤ V) (n : ℕ) :
    ((Φ.whiskeringRightMacLaneComplexEvaluationIso S).hom.app P).f n =
      Φ.map (((evaluation K V).obj S).mapCubePowerIso P n).hom := by
  simp only [whiskeringRightMacLaneComplexEvaluationIso, Iso.trans_hom, NatTrans.comp_app,
    HomologicalComplex.comp_f, macLaneComplexCompIso_hom_app_f, compMacLaneComplexIso_hom_app_f]
  -- `rw` cannot remove the identity: it is on a term of a complex, which
  -- `macLaneComplex_obj_X` unfolds.
  exact Category.id_comp _

@[simp]
theorem whiskeringRightMacLaneComplexEvaluationIso_inv_app_f (P : K ⥤ V) (n : ℕ) :
    ((Φ.whiskeringRightMacLaneComplexEvaluationIso S).inv.app P).f n =
      Φ.map (((evaluation K V).obj S).mapCubePowerIso P n).inv := by
  simp only [whiskeringRightMacLaneComplexEvaluationIso, Iso.trans_inv, NatTrans.comp_app,
    HomologicalComplex.comp_f, macLaneComplexCompIso_inv_app_f, compMacLaneComplexIso_inv_app_f]
  -- `rw` cannot remove the identity: it is on a term of a complex, which
  -- `macLaneComplex_obj_X` unfolds.
  exact Category.comp_id _

end CategoryTheory.Functor

namespace CategoryTheory.Sheaf

variable {K : Type*} [Category* K] (J : GrothendieckTopology K) {V D T : Type*} [Category* V]
  [Category* D] [Category* T] [Abelian D] [HasSheafify J D]

/-- The cubical construction of `composeAndSheafify J Φ` at a sheaf `A` is the sheafification of the
cubical construction of the functor `P ↦ P ⋙ Φ` at the underlying presheaf of `A`. -/
noncomputable def composeAndSheafifyMacLaneComplexIso [Preadditive V] [HasFiniteProducts V]
    (Φ : V ⥤ D) :
    (composeAndSheafify J Φ).macLaneComplex ≅
      sheafToPresheaf J V ⋙ ((whiskeringRight Kᵒᵖ V D).obj Φ).macLaneComplex ⋙
        (presheafToSheaf J D).mapHomologicalComplex _ :=
  ((sheafToPresheaf J V ⋙ (whiskeringRight Kᵒᵖ V D).obj Φ).macLaneComplexCompIso
    (presheafToSheaf J D)).symm ≪≫
    isoWhiskerRight (Functor.compMacLaneComplexIso _ (sheafToPresheaf J V)) _

@[simp]
theorem composeAndSheafifyMacLaneComplexIso_hom_app_f [Preadditive V] [HasFiniteProducts V]
    (Φ : V ⥤ D) (A : Sheaf J V) (n : ℕ) :
    ((composeAndSheafifyMacLaneComplexIso J Φ).hom.app A).f n =
      (presheafToSheaf J D).map (((whiskeringRight Kᵒᵖ V D).obj Φ).map
        ((sheafToPresheaf J V).mapCubePowerIso A n).hom) := by
  simp only [composeAndSheafifyMacLaneComplexIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    HomologicalComplex.comp_f, macLaneComplexCompIso_inv_app_f, isoWhiskerRight_hom,
    whiskerRight_app, mapHomologicalComplex_map_f, compMacLaneComplexIso_hom_app_f]
  -- `rw` cannot remove the identity: it is on a term of a complex, which
  -- `macLaneComplex_obj_X` unfolds.
  exact Category.id_comp _

@[simp]
theorem composeAndSheafifyMacLaneComplexIso_inv_app_f [Preadditive V] [HasFiniteProducts V]
    (Φ : V ⥤ D) (A : Sheaf J V) (n : ℕ) :
    ((composeAndSheafifyMacLaneComplexIso J Φ).inv.app A).f n =
      (presheafToSheaf J D).map (((whiskeringRight Kᵒᵖ V D).obj Φ).map
        ((sheafToPresheaf J V).mapCubePowerIso A n).inv) := by
  simp only [composeAndSheafifyMacLaneComplexIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    HomologicalComplex.comp_f, macLaneComplexCompIso_hom_app_f, isoWhiskerRight_inv,
    whiskerRight_app, mapHomologicalComplex_map_f, compMacLaneComplexIso_inv_app_f]
  -- `rw` cannot remove the identity: it is on a term of a complex, which
  -- `macLaneComplex_obj_X` unfolds.
  exact Category.comp_id _

variable {U : D ⥤ T} {G : T ⥤ D} (adj : G ⊣ U)

/-- The deviation of `composeAndSheafify J Φ` is the sheafification of the deviation of `Φ` on
sections. -/
theorem composeAndSheafify_deviation [Preadditive V] (Φ : V ⥤ D) {A B : Sheaf J V} (f g : A ⟶ B) :
    (composeAndSheafify J Φ).deviation f g =
      (presheafToSheaf J D).map (((whiskeringRight Kᵒᵖ V D).obj Φ).deviation f.hom g.hom) := by
  rw [Functor.map_deviation]
  -- `composeAndSheafify J Φ` is by definition the composite of `sheafToPresheaf J V`, whiskering
  -- by `Φ` and `presheafToSheaf J D`.
  exact Functor.comp_deviation _ (sheafToPresheaf J V) f g

/-- Exactness of `G(U(M × M)) ⟶ G(U(M)) ⟶ M` for all `M : D` gives exactness of the corresponding
sequence of presheaves with values in `D`. -/
private theorem exact_additivityShortComplex_whiskerRight
    (h : ∀ M : D, (adj.counit.additivityShortComplex M).Exact) (P : Kᵒᵖ ⥤ D) :
    ((adj.whiskerRight Kᵒᵖ).counit.additivityShortComplex P).Exact := by
  refine (ShortComplex.exact_iff_evaluation _).2 fun S ↦ ?_
  let e := ((evaluation Kᵒᵖ D).obj S).mapCubePowerIso P 1
  have hf : (((adj.whiskerRight Kᵒᵖ).counit.additivityShortComplex P).map
      ((evaluation Kᵒᵖ D).obj S)).f = (U ⋙ G).deviation
        (((evaluation Kᵒᵖ D).obj S).map (Pi.π (fun _ : Fin 1 → Bool ↦ P) fun _ ↦ false))
        (((evaluation Kᵒᵖ D).obj S).map (Pi.π (fun _ : Fin 1 → Bool ↦ P) fun _ ↦ true)) := by
    rw [ShortComplex.map_f, NatTrans.additivityShortComplex_f]
    exact (U ⋙ G).whiskeringRight_obj_deviation_app _ _ S
  have hg : (((adj.whiskerRight Kᵒᵖ).counit.additivityShortComplex P).map
      ((evaluation Kᵒᵖ D).obj S)).g = adj.counit.app (P.obj S) := by
    rw [ShortComplex.map_g, NatTrans.additivityShortComplex_g]
    simp
  -- Below, the terms of the evaluated complex are `(U ⋙ G).obj (Q.obj S)` by definition, for `Q`
  -- the power `cubePower P 1` or `P`; `exact` is used where `rw` would need this syntactically.
  refine (ShortComplex.exact_iff_of_iso ?_).1 (h (P.obj S))
  refine ShortComplex.isoMk ((U ⋙ G).mapIso e.symm) (Iso.refl _) (Iso.refl _) ?_ ?_
  · rw [hf, Iso.refl_hom, Category.comp_id]
    exact (U ⋙ G).map_mapCubePowerIso_inv_comp_deviation ((evaluation Kᵒᵖ D).obj S) P 1 _ _
  · rw [hg, Iso.refl_hom, Iso.refl_hom, Category.comp_id, NatTrans.additivityShortComplex_g]
    exact Category.id_comp _

/-- Let `G ⊣ U` be an adjunction. If the cubical construction of `U ⋙ G` computes
`M` in degree `0` for every object `M`, then the cubical construction of the induced functor on
sheaves computes `A` in degree `0` for every sheaf `A`. -/
theorem quasiIsoAt_macLaneAugmentation_adjunction_counit_app_zero [J.HasSheafCompose U]
    (h : ∀ M : D, QuasiIsoAt (adj.counit.macLaneAugmentation.app M) 0) (A : Sheaf J D) :
    QuasiIsoAt ((Sheaf.adjunction J adj).counit.macLaneAugmentation.app A) 0 := by
  have (M : D) : Epi (adj.counit.app M) :=
    ((NatTrans.quasiIsoAt_macLaneAugmentation_app_zero_iff _ M).1 (h M)).2
  have : U.Faithful := adj.faithful_R_of_epi_counit_app
  have hP := exact_additivityShortComplex_whiskerRight (K := K) adj
    (fun M ↦ ((NatTrans.quasiIsoAt_macLaneAugmentation_app_zero_iff _ M).1 (h M)).1) A.obj
  rw [NatTrans.quasiIsoAt_macLaneAugmentation_app_zero_iff]
  refine ⟨(ShortComplex.exact_iff_of_iso ?_).1 (hP.map (presheafToSheaf J D)), inferInstance⟩
  let W := (whiskeringRight Kᵒᵖ D D).obj (U ⋙ G)
  let e := (sheafToPresheaf J D).mapCubePowerIso A 1
  have hf : ((Sheaf.adjunction J adj).counit.additivityShortComplex A).f =
      (presheafToSheaf J D).map (W.deviation
        ((sheafToPresheaf J D).map (Pi.π (fun _ : Fin 1 → Bool ↦ A) fun _ ↦ false))
        ((sheafToPresheaf J D).map (Pi.π (fun _ : Fin 1 → Bool ↦ A) fun _ ↦ true))) := by
    rw [NatTrans.additivityShortComplex_f]
    exact composeAndSheafify_deviation J (U ⋙ G) _ _
  have hg : ((Sheaf.adjunction J adj).counit.additivityShortComplex A).g =
      (presheafToSheaf J D).map ((adj.whiskerRight Kᵒᵖ).counit.app A.obj) ≫
        (sheafificationAdjunction J D).counit.app A := by
    rw [NatTrans.additivityShortComplex_g]
    refine Sheaf.hom_ext ?_
    simp
  -- Below, the terms of the sheafified complex are `(presheafToSheaf J D).obj (W.obj Q)` by
  -- definition, for `Q` the presheaf underlying `cubePower A 1` or `A`; `exact` is used where `rw`
  -- would need this syntactically.
  refine ShortComplex.isoMk ((presheafToSheaf J D).mapIso (W.mapIso e.symm)) (Iso.refl _)
    (asIso ((sheafificationAdjunction J D).counit.app A)) ?_ ?_
  · rw [hf, Iso.refl_hom, Category.comp_id, mapIso_hom, mapIso_hom, ← Functor.map_comp]
    exact congrArg (presheafToSheaf J D).map
      (W.map_mapCubePowerIso_inv_comp_deviation (sheafToPresheaf J D) A 1 _ _)
  · rw [hg, Iso.refl_hom]
    exact Category.id_comp _

end CategoryTheory.Sheaf
