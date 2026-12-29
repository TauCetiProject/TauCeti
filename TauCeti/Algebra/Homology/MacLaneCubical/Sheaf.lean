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
* `CategoryTheory.Sheaf.whiskeringRightMacLaneComplexEvaluationIso`, which computes sections of the
  complex of presheaves.

So universal constructions on `Q(Φ)` transfer to sheaves on any site. As a first instance, let
`G ⊣ U` be an adjunction with `U : D ⥤ T`, such as the free-forgetful adjunction of modules.
If the augmentation `Q(U ⋙ G)(M) ⟶ M[0]` given by the counit is a quasi-isomorphism in degree `0`
for all `M : D`, then so is the augmentation for the induced adjunction on sheaves
(`CategoryTheory.Sheaf.quasiIsoAt_macLaneAugmentation_adjunction_counit_app`).

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture IV, for the
  passage from abelian groups to abelian group objects of a topos.
-/

public section

open CategoryTheory Limits TauCeti Functor

namespace CategoryTheory.Sheaf

variable {K : Type*} [Category* K] (J : GrothendieckTopology K) {V D T : Type*} [Category* V]
  [Category* D] [Category* T]

/-- The sections over `S` of the cubical construction of the functor `P ↦ P ⋙ Φ` on presheaves are
the cubical construction of `Φ` at `P(S)`. -/
noncomputable def whiskeringRightMacLaneComplexEvaluationIso [Preadditive V] [HasFiniteProducts V]
    [Preadditive D] (Φ : V ⥤ D) (S : Kᵒᵖ) :
    ((whiskeringRight Kᵒᵖ V D).obj Φ).macLaneComplex ⋙
        ((evaluation Kᵒᵖ D).obj S).mapHomologicalComplex _ ≅
      (evaluation Kᵒᵖ V).obj S ⋙ Φ.macLaneComplex :=
  Functor.macLaneComplexCompIso _ _ ≪≫ Φ.compMacLaneComplexIso ((evaluation Kᵒᵖ V).obj S)

variable [Abelian D] [HasSheafify J D]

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

variable {U : D ⥤ T} {G : T ⥤ D} (adj : G ⊣ U)

/-- The deviation of `composeAndSheafify J Φ` is the sheafification of the deviation of `Φ` on
sections. -/
theorem composeAndSheafify_deviation [Preadditive V] (Φ : V ⥤ D) {A B : Sheaf J V} (f g : A ⟶ B) :
    (composeAndSheafify J Φ).deviation f g =
      (presheafToSheaf J D).map (((whiskeringRight Kᵒᵖ V D).obj Φ).deviation f.hom g.hom) := by
  rw [Functor.map_deviation]
  exact Functor.deviation_comp _ (sheafToPresheaf J V) f g

/-- Exactness of `G(U(M × M)) ⟶ G(U(M)) ⟶ M` for all `M : D` gives exactness of the corresponding
sequence of presheaves with values in `D`. -/
private theorem exact_additivityShortComplex_whiskerRight
    (h : ∀ M : D, (additivityShortComplex adj.counit M).Exact) (P : Kᵒᵖ ⥤ D) :
    (additivityShortComplex (adj.whiskerRight Kᵒᵖ).counit P).Exact := by
  refine (ShortComplex.exact_iff_evaluation _).2 fun S ↦ ?_
  let e := mapCubePowerIso ((evaluation Kᵒᵖ D).obj S) P 1
  have h₁₂ : (U ⋙ G).map e.inv ≫ (U ⋙ G).deviation
      (((evaluation Kᵒᵖ D).obj S).map (Pi.π (fun _ : Fin 1 → Bool ↦ P) fun _ ↦ false))
      (((evaluation Kᵒᵖ D).obj S).map (Pi.π (fun _ : Fin 1 → Bool ↦ P) fun _ ↦ true)) =
      (additivityShortComplex adj.counit (P.obj S)).f := by
    rw [map_comp_deviation, mapCubePowerIso_inv_map_π, mapCubePowerIso_inv_map_π]
    rfl
  refine (ShortComplex.exact_iff_of_iso ?_).1 (h (P.obj S))
  refine ShortComplex.isoMk ((U ⋙ G).mapIso e.symm) (Iso.refl _) (Iso.refl _) ?_ ?_
  · refine Eq.trans ?_ (h₁₂.trans (Category.comp_id _).symm)
    exact congrArg ((U ⋙ G).map e.inv ≫ ·) ((U ⋙ G).whiskeringRight_obj_deviation_app _ _ S)
  · refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    simp [additivityShortComplex]

/-- Let `G ⊣ U` be an adjunction. If the cubical construction of `U ⋙ G` computes
`M` in degree `0` for every object `M`, then the cubical construction of the induced functor on
sheaves computes `A` in degree `0` for every sheaf `A`. -/
theorem quasiIsoAt_macLaneAugmentation_adjunction_counit_app [J.HasSheafCompose U]
    (h : ∀ M : D, QuasiIsoAt ((macLaneAugmentation adj.counit).app M) 0) (A : Sheaf J D) :
    QuasiIsoAt ((macLaneAugmentation (Sheaf.adjunction J adj).counit).app A) 0 := by
  have (M : D) : Epi (adj.counit.app M) :=
    ((quasiIsoAt_macLaneAugmentation_app_iff _ M).1 (h M)).2
  have : U.Faithful := adj.faithful_R_of_epi_counit_app
  have hP := exact_additivityShortComplex_whiskerRight (K := K) adj
    (fun M ↦ ((quasiIsoAt_macLaneAugmentation_app_iff _ M).1 (h M)).1) A.obj
  rw [quasiIsoAt_macLaneAugmentation_app_iff]
  refine ⟨(ShortComplex.exact_iff_of_iso ?_).1 (hP.map (presheafToSheaf J D)), inferInstance⟩
  let W := (whiskeringRight Kᵒᵖ D D).obj (U ⋙ G)
  let e := mapCubePowerIso (sheafToPresheaf J D) A 1
  have h₁₂ : W.map e.inv ≫ W.deviation
      ((sheafToPresheaf J D).map (Pi.π (fun _ : Fin 1 → Bool ↦ A) fun _ ↦ false))
      ((sheafToPresheaf J D).map (Pi.π (fun _ : Fin 1 → Bool ↦ A) fun _ ↦ true)) =
      W.deviation (Pi.π (fun _ : Fin 1 → Bool ↦ A.obj) fun _ ↦ false) (Pi.π _ fun _ ↦ true) := by
    rw [map_comp_deviation, mapCubePowerIso_inv_map_π, mapCubePowerIso_inv_map_π]
    rfl
  refine ShortComplex.isoMk ((presheafToSheaf J D).mapIso (W.mapIso e.symm)) (Iso.refl _)
    (asIso ((sheafificationAdjunction J D).counit.app A)) ?_ ?_
  · refine Eq.trans ?_ (((Functor.map_comp _ _ _).symm.trans
      (congrArg (presheafToSheaf J D).map h₁₂)).trans (Category.comp_id _).symm)
    exact congrArg ((presheafToSheaf J D).map (W.map e.inv) ≫ ·)
      (composeAndSheafify_deviation J (U ⋙ G) _ _)
  · refine (Category.id_comp _).trans (Sheaf.hom_ext ?_)
    have h₂₃ : ((Sheaf.adjunction J adj).counit.app A).hom =
        sheafifyMap J ((adj.whiskerRight Kᵒᵖ).counit.app A.obj) ≫
          ((sheafificationAdjunction J D).counit.app A).hom := by
      rw [Sheaf.adjunction_counit_app_hom, sheafificationAdjunction_counit_app_val,
        sheafifyMap_sheafifyLift]
      exact congrArg (sheafifyLift J · A.property) (Category.comp_id _).symm
    exact h₂₃

end CategoryTheory.Sheaf
