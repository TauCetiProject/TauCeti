/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Desc
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Sequential

/-!
# Functors out of the 2-colimit of a sequence of categories

Functors `G n : C n ⥤ D` with isomorphisms `T n ⋙ G (n + 1) ≅ G n` induce a functor on
`TauCeti.CategoryTheory.SequentialColimit T`. No coherence condition between these isomorphisms
is needed. A functor on the 2-colimit that restricts to the `G n` compatibly with the successor
steps is isomorphic to the induced one. This is the universal property of the 2-colimit of a
sequence, with uniqueness up to isomorphism.

## Main definitions

* `TauCeti.CategoryTheory.SequentialColimit.desc`: the induced functor on the 2-colimit.
* `TauCeti.CategoryTheory.SequentialColimit.homOfStages`,
  `TauCeti.CategoryTheory.SequentialColimit.isoOfStages`: natural transformations and isomorphisms
  of functors on the 2-colimit from compatible ones on the stages.

## Main results

* `TauCeti.CategoryTheory.SequentialColimit.ιDescIso`: `desc` restricts to `G n` on each stage.
* `TauCeti.CategoryTheory.SequentialColimit.descUniqueIso`: uniqueness of `desc`.
* `TauCeti.CategoryTheory.SequentialColimit.faithful_desc_iff`,
  `TauCeti.CategoryTheory.SequentialColimit.full_desc_iff`: when `desc` is faithful or full.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §10.
-/

public section

universe w' w v' u'

namespace TauCeti.CategoryTheory.SequentialColimit

open _root_.CategoryTheory sequentialDiagram

variable {C : ℕ → Type u'} [∀ n, Category.{v'} (C n)] {T : ∀ n, C n ⥤ C (n + 1)}
  {D : Type w} [Category.{w'} D] (G : ∀ n, C n ⥤ D) (γ : ∀ n, T n ⋙ G (n + 1) ≅ G n)

/-- The isomorphisms `T n ⋙ G (n + 1) ≅ G n` compose to an isomorphism for each transition. -/
noncomputable def stageIso {i j : ℕ} (h : i ≤ j) : transition T h ⋙ G j ≅ G i :=
  Nat.leRec (motive := fun j h ↦ (transition T h ⋙ G j ≅ G i))
    (eqToIso (congrArg (· ⋙ G i) (transition_self T i)))
    (fun j h e ↦ eqToIso (congrArg (· ⋙ G (j + 1)) (transition_le_succ T h)) ≪≫
      Functor.isoWhiskerLeft (transition T h) (γ j) ≪≫ e) h

/-- The isomorphism `stageIso` for the identity transition. -/
@[simp]
theorem stageIso_self_hom_app (i : ℕ) (X : C i) :
    (stageIso G γ (le_refl i)).hom.app X =
      (G i).map (eqToHom (congrArg (·.obj X) (transition_self T i))) := by
  rw [stageIso, Nat.leRec_self, eqToIso.hom, eqToHom_app, eqToHom_map]

/-- The isomorphism `stageIso` for a transition with one more step. -/
theorem stageIso_le_succ_hom_app {i j : ℕ} (h : i ≤ j) (X : C i) :
    (stageIso G γ (Nat.le_succ_of_le h)).hom.app X =
      (G (j + 1)).map (eqToHom (congrArg (·.obj X) (transition_le_succ T h))) ≫
        (γ j).hom.app ((transition T h).obj X) ≫ (stageIso G γ h).hom.app X := by
  rw [stageIso, Nat.leRec_succ _ _ h, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.comp_app, eqToIso.hom, eqToHom_app, eqToHom_map]
  rfl

/-- The isomorphism `stageIso` for one step is the given isomorphism. -/
@[simp]
theorem stageIso_succ_hom_app (i : ℕ) (X : C i) :
    (stageIso G γ (Nat.le_succ i)).hom.app X =
      (G (i + 1)).map (eqToHom (congrArg (·.obj X) (transition_succ T i))) ≫
        (γ i).hom.app X := by
  have h := (γ i).hom.naturality (eqToHom (congrArg (·.obj X) (transition_self T i)))
  rw [stageIso_le_succ_hom_app G γ (le_refl i), stageIso_self_hom_app]
  refine (congrArg _ h.symm).trans ?_
  rw [Functor.comp_map, ← Functor.map_comp_assoc, eqToHom_map, eqToHom_trans]
  rfl

/-- The isomorphisms `stageIso` are compatible with composition. -/
theorem stageIso_trans_hom_app {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (X : C i) :
    (stageIso G γ (h.trans h')).hom.app X =
      (G k).map (eqToHom (congrArg (·.obj X) (transition_trans T h h'))) ≫
        (stageIso G γ h').hom.app ((transition T h).obj X) ≫ (stageIso G γ h).hom.app X := by
  induction k, h' using Nat.le_induction with
  | base =>
    rw [stageIso_self_hom_app, ← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp]
  | succ k h' ih =>
    have e := (γ k).hom.naturality (eqToHom (congrArg (·.obj X) (transition_trans T h h')))
    rw [Functor.comp_map] at e
    rw [stageIso_le_succ_hom_app G γ (h.trans h'), stageIso_le_succ_hom_app G γ h', ih,
      ← reassoc_of% e, ← Functor.map_comp_assoc, eqToHom_map, eqToHom_trans, Category.assoc,
      ← Functor.map_comp_assoc, eqToHom_trans]
    exact congrArg _ (Category.assoc _ _ _).symm

/-- Functors on the stages with isomorphisms at the successor steps form a pseudo-cocone. -/
noncomputable def cocone :
    FilteredTwoColimit.Cocone (sequentialDiagram T).toPseudofunctor' D where
  app := G
  iso a := stageIso G γ (leOfHom a)
  iso_comp_hom_app a b ab h X := by
    obtain rfl := h
    rw [(sequentialDiagram T).toPseudofunctor'_compIso_hom]
    exact stageIso_trans_hom_app G γ (leOfHom a) (leOfHom b) X

/-- **Existence in the universal property.** Functors `G n : C n ⥤ D` with isomorphisms
`T n ⋙ G (n + 1) ≅ G n` induce a functor on the 2-colimit. -/
noncomputable def desc : SequentialColimit T ⥤ D :=
  FilteredTwoColimit.desc (cocone G γ)

/-- The induced functor restricts to the given functor on each stage. -/
noncomputable def ιDescIso (n : ℕ) : ι T n ⋙ desc G γ ≅ G n :=
  FilteredTwoColimit.ιCompDescIso (cocone G γ) n

/-- The induced functor on the image of a morphism of a stage. -/
theorem desc_map_ι_map {n : ℕ} {X Y : C n} (f : X ⟶ Y) :
    (desc G γ).map ((ι T n).map f) =
      (ιDescIso G γ n).hom.app X ≫ (G n).map f ≫ (ιDescIso G γ n).inv.app Y :=
  (NatIso.naturality_2 (ιDescIso G γ n) f).symm

/-- The induced functor sends the comparison of a transition to `stageIso`. -/
theorem desc_map_ιTransitionIso_hom_app {i j : ℕ} (h : i ≤ j) (X : C i) :
    (desc G γ).map ((ιTransitionIso T h).hom.app X) ≫ (ιDescIso G γ i).hom.app X =
      (ιDescIso G γ j).hom.app ((transition T h).obj X) ≫ (stageIso G γ h).hom.app X := by
  rw [ιTransitionIso_def]
  exact (congrArg₂ (· ≫ ·)
    (FilteredTwoColimit.desc_map_ιCompIso_hom_app (cocone G γ) (homOfLE h) X)
    (FilteredTwoColimit.ιCompDescIso_hom_app (cocone G γ) i X)).trans
    ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (FilteredTwoColimit.ιCompDescIso_hom_app (cocone G γ) j _).symm)))

/-- The induced functor sends the comparison of a successor step to the given isomorphism. -/
theorem desc_map_ιSuccIso_hom_app (n : ℕ) (X : C n) :
    (desc G γ).map ((ιSuccIso T n).hom.app X) ≫ (ιDescIso G γ n).hom.app X =
      (ιDescIso G γ (n + 1)).hom.app ((T n).obj X) ≫ (γ n).hom.app X := by
  rw [ιSuccIso_hom_app, Functor.map_comp, Category.assoc, desc_map_ιTransitionIso_hom_app,
    stageIso_succ_hom_app, desc_map_ι_map]
  simp [eqToHom_map]

/-- The induced functor is faithful exactly when two morphisms of a stage with the same value
agree at a later stage. -/
theorem faithful_desc_iff :
    (desc G γ).Faithful ↔ ∀ ⦃n : ℕ⦄ ⦃X Y : C n⦄ (f g : X ⟶ Y), (G n).map f = (G n).map g →
      ∃ (m : ℕ) (h : n ≤ m), (transition T h).map f = (transition T h).map g :=
  (FilteredTwoColimit.faithful_desc_iff (cocone G γ)).trans
    ⟨fun H _ _ _ f g h ↦ have ⟨m, a, e⟩ := H f g h; ⟨m, leOfHom a, e⟩,
      fun H _ _ _ f g h ↦ have ⟨m, a, e⟩ := H f g h; ⟨m, homOfLE a, e⟩⟩

/-- The induced functor is full exactly when each morphism between values of the stages comes
from a later stage. -/
theorem full_desc_iff :
    (desc G γ).Full ↔ ∀ ⦃i j : ℕ⦄ (X : C i) (Y : C j) (g : (G i).obj X ⟶ (G j).obj Y),
      ∃ (k : ℕ) (hi : i ≤ k) (hj : j ≤ k)
        (φ : (transition T hi).obj X ⟶ (transition T hj).obj Y),
        (stageIso G γ hi).inv.app X ≫ (G k).map φ ≫ (stageIso G γ hj).hom.app Y = g :=
  (FilteredTwoColimit.full_desc_iff (cocone G γ)).trans
    ⟨fun H _ _ X Y g ↦ have ⟨k, a, b, φ, e⟩ := H X Y g; ⟨k, leOfHom a, leOfHom b, φ, e⟩,
      fun H _ _ X Y g ↦ have ⟨k, a, b, φ, e⟩ := H X Y g; ⟨k, homOfLE a, homOfLE b, φ, e⟩⟩

/-- The induced functor is faithful if the functors `G k` are faithful for all `k ≥ N`. -/
theorem faithful_desc_of_forall (N : ℕ) (hG : ∀ k, N ≤ k → (G k).Faithful) :
    (desc G γ).Faithful :=
  (faithful_desc_iff G γ).2 fun n _ _ f g h ↦ by
    refine ⟨max n N, le_max_left _ _, (hG _ (le_max_right _ _)).map_injective ?_⟩
    refine (NatIso.naturality_2 (stageIso G γ (le_max_left n N)) f).symm.trans ?_
    rw [h]
    exact NatIso.naturality_2 (stageIso G γ (le_max_left n N)) g

/-- The induced functor is full if the functors `G k` are full for all `k ≥ N`. -/
theorem full_desc_of_forall (N : ℕ) (hG : ∀ k, N ≤ k → (G k).Full) : (desc G γ).Full :=
  (full_desc_iff G γ).2 fun i j X Y g ↦ by
    have hi : i ≤ max (max i j) N := (le_max_left i j).trans (le_max_left _ _)
    have hj : j ≤ max (max i j) N := (le_max_right i j).trans (le_max_left _ _)
    have := hG _ (le_max_right (max i j) N)
    obtain ⟨φ, hφ⟩ := (G (max (max i j) N)).map_surjective
      ((stageIso G γ hi).hom.app X ≫ g ≫ (stageIso G γ hj).inv.app Y)
    exact ⟨_, hi, hj, φ, by simp [hφ]⟩

/-- The induced functor is faithful if the functors on the stages are. -/
instance faithful_desc [∀ n, (G n).Faithful] : (desc G γ).Faithful :=
  faithful_desc_of_forall G γ 0 fun _ _ ↦ inferInstance

/-- The induced functor is full if the functors on the stages are. -/
instance full_desc [∀ n, (G n).Full] : (desc G γ).Full :=
  full_desc_of_forall G γ 0 fun _ _ ↦ inferInstance

/-- The induced functor is essentially surjective exactly when each object comes from a stage. -/
theorem essSurj_desc_iff :
    (desc G γ).EssSurj ↔ ∀ d : D, ∃ (n : ℕ) (X : C n), Nonempty ((G n).obj X ≅ d) :=
  FilteredTwoColimit.essSurj_desc_iff (cocone G γ)

/-- If the functors `G k` are fully faithful for all `k ≥ N` and the stages reach each object,
then the induced functor is an equivalence. -/
theorem isEquivalence_desc (N : ℕ) (hF : ∀ k, N ≤ k → (G k).Faithful)
    (hF' : ∀ k, N ≤ k → (G k).Full)
    (h : ∀ d : D, ∃ (n : ℕ) (X : C n), Nonempty ((G n).obj X ≅ d)) :
    (desc G γ).IsEquivalence where
  faithful := faithful_desc_of_forall G γ N hF
  full := full_desc_of_forall G γ N hF'
  essSurj := (essSurj_desc_iff G γ).2 h

section Unique

variable {H H' : SequentialColimit T ⥤ D}

/-- Two natural transformations of functors on the 2-colimit are equal if they agree on the
stages. -/
theorem natTrans_ext {α β : H ⟶ H'}
    (h : ∀ (n : ℕ) (X : C n), α.app ((ι T n).obj X) = β.app ((ι T n).obj X)) : α = β :=
  FilteredTwoColimit.natTrans_ext h

/-- Compatibility at the successor steps implies compatibility with every transition. -/
private lemma stages_naturality (α : ∀ n, ι T n ⋙ H ⟶ ι T n ⋙ H')
    (hα : ∀ (n : ℕ) (X : C n), H.map ((ιSuccIso T n).hom.app X) ≫ (α n).app X =
      (α (n + 1)).app ((T n).obj X) ≫ H'.map ((ιSuccIso T n).hom.app X))
    {i j : ℕ} (h : i ≤ j) (X : C i) :
    H.map ((ιTransitionIso T h).hom.app X) ≫ (α i).app X =
      (α j).app ((transition T h).obj X) ≫ H'.map ((ιTransitionIso T h).hom.app X) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [ιTransitionIso_self_hom_app]
    exact (α i).naturality _
  | succ j h ih =>
    have e := (α (j + 1)).naturality (eqToHom (congrArg (·.obj X) (transition_le_succ T h)))
    rw [Functor.comp_map, Functor.comp_map] at e
    rw [ιTransitionIso_le_succ_hom_app, H.map_comp, H.map_comp, H'.map_comp, H'.map_comp,
      Category.assoc, Category.assoc, ih, reassoc_of% (hα j ((transition T h).obj X)),
      reassoc_of% e]

/-- The components on the stages are natural for every morphism of the 2-colimit. -/
private lemma stages_naturality_of_hom (α : ∀ n, ι T n ⋙ H ⟶ ι T n ⋙ H')
    (hα : ∀ (n : ℕ) (X : C n), H.map ((ιSuccIso T n).hom.app X) ≫ (α n).app X =
      (α (n + 1)).app ((T n).obj X) ≫ H'.map ((ιSuccIso T n).hom.app X))
    {i j : ℕ} (X : C i) (Y : C j) (f : (ι T i).obj X ⟶ (ι T j).obj Y) :
    H.map f ≫ (α j).app Y = (α i).app X ≫ H'.map f := by
  obtain ⟨k, hi, hj, φ, rfl⟩ := exists_ι_map T f
  have hX := CommSq.horiz_inv (f := H.mapIso ((ιTransitionIso T hi).app X))
    (i := H'.mapIso ((ιTransitionIso T hi).app X))
    (CommSq.mk (stages_naturality α hα hi X))
  have hφ := CommSq.mk ((α k).naturality φ)
  rw [H.map_comp, H.map_comp, H'.map_comp, H'.map_comp]
  exact (hX.horiz_comp (hφ.horiz_comp (CommSq.mk (stages_naturality α hα hj Y)))).w

/-- Natural transformations on the stages that are compatible at the successor steps give a
natural transformation of functors on the 2-colimit. -/
noncomputable def homOfStages (α : ∀ n, ι T n ⋙ H ⟶ ι T n ⋙ H')
    (hα : ∀ (n : ℕ) (X : C n), H.map ((ιSuccIso T n).hom.app X) ≫ (α n).app X =
      (α (n + 1)).app ((T n).obj X) ≫ H'.map ((ιSuccIso T n).hom.app X)) : H ⟶ H' where
  app X := (α X.stage).app X.obj
  naturality X Y f := stages_naturality_of_hom α hα X.obj Y.obj f

/-- The natural transformation `homOfStages` restricts to the given one on each stage. -/
@[simp]
theorem homOfStages_app_ι (α : ∀ n, ι T n ⋙ H ⟶ ι T n ⋙ H')
    (hα : ∀ (n : ℕ) (X : C n), H.map ((ιSuccIso T n).hom.app X) ≫ (α n).app X =
      (α (n + 1)).app ((T n).obj X) ≫ H'.map ((ιSuccIso T n).hom.app X)) (n : ℕ) (X : C n) :
    (homOfStages α hα).app ((ι T n).obj X) = (α n).app X :=
  (rfl)

/-- **Uniqueness in the universal property.** Two functors on the 2-colimit are isomorphic if
their restrictions to the stages are isomorphic, compatibly with the successor steps. -/
noncomputable def isoOfStages (α : ∀ n, ι T n ⋙ H ≅ ι T n ⋙ H')
    (hα : ∀ (n : ℕ) (X : C n), H.map ((ιSuccIso T n).hom.app X) ≫ (α n).hom.app X =
      (α (n + 1)).hom.app ((T n).obj X) ≫ H'.map ((ιSuccIso T n).hom.app X)) : H ≅ H' :=
  NatIso.ofComponents (fun X ↦ (α X.stage).app X.obj)
    fun f ↦ (homOfStages (fun n ↦ (α n).hom) hα).naturality f

/-- The isomorphism `isoOfStages` restricts to the given one on each stage. -/
@[simp]
theorem isoOfStages_hom_app_ι (α : ∀ n, ι T n ⋙ H ≅ ι T n ⋙ H')
    (hα : ∀ (n : ℕ) (X : C n), H.map ((ιSuccIso T n).hom.app X) ≫ (α n).hom.app X =
      (α (n + 1)).hom.app ((T n).obj X) ≫ H'.map ((ιSuccIso T n).hom.app X)) (n : ℕ) (X : C n) :
    (isoOfStages α hα).hom.app ((ι T n).obj X) = (α n).hom.app X :=
  (rfl)

/-- The inverse of `isoOfStages` restricts to the inverse of the given one on each stage. -/
@[simp]
theorem isoOfStages_inv_app_ι (α : ∀ n, ι T n ⋙ H ≅ ι T n ⋙ H')
    (hα : ∀ (n : ℕ) (X : C n), H.map ((ιSuccIso T n).hom.app X) ≫ (α n).hom.app X =
      (α (n + 1)).hom.app ((T n).obj X) ≫ H'.map ((ιSuccIso T n).hom.app X)) (n : ℕ) (X : C n) :
    (isoOfStages α hα).inv.app ((ι T n).obj X) = (α n).inv.app X :=
  (rfl)

/-- A functor on the 2-colimit that restricts to the functors `G n`, compatibly with the
successor steps, is isomorphic to the induced functor. -/
noncomputable def descUniqueIso (G : ∀ n, C n ⥤ D) (γ : ∀ n, T n ⋙ G (n + 1) ≅ G n)
    (H : SequentialColimit T ⥤ D) (α : ∀ n, ι T n ⋙ H ≅ G n)
    (hα : ∀ (n : ℕ) (X : C n), H.map ((ιSuccIso T n).hom.app X) ≫ (α n).hom.app X =
      (α (n + 1)).hom.app ((T n).obj X) ≫ (γ n).hom.app X) : H ≅ desc G γ :=
  isoOfStages (fun n ↦ α n ≪≫ (ιDescIso G γ n).symm) fun n X ↦ by
    have h := desc_map_ιSuccIso_hom_app G γ n X
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    rw [reassoc_of% (hα n X), Category.assoc]
    congr 1
    exact (Iso.comp_inv_eq ((ιDescIso G γ n).app X)).2 (by
      rw [Category.assoc]
      exact (Iso.eq_inv_comp ((ιDescIso G γ (n + 1)).app ((T n).obj X))).2 h.symm)

/-- The isomorphism `descUniqueIso` restricts on each stage to the given isomorphism. -/
@[simp]
theorem descUniqueIso_hom_app_ι (G : ∀ n, C n ⥤ D) (γ : ∀ n, T n ⋙ G (n + 1) ≅ G n)
    (H : SequentialColimit T ⥤ D) (α : ∀ n, ι T n ⋙ H ≅ G n)
    (hα : ∀ (n : ℕ) (X : C n), H.map ((ιSuccIso T n).hom.app X) ≫ (α n).hom.app X =
      (α (n + 1)).hom.app ((T n).obj X) ≫ (γ n).hom.app X) (n : ℕ) (X : C n) :
    (descUniqueIso G γ H α hα).hom.app ((ι T n).obj X) =
      (α n).hom.app X ≫ (ιDescIso G γ n).inv.app X :=
  (rfl)

end Unique

end TauCeti.CategoryTheory.SequentialColimit
