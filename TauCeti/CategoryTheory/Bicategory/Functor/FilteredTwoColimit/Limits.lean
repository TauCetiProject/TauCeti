/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit
import Mathlib.Data.Fintype.Sigma
import TauCeti.CategoryTheory.Filtered.Basic

/-!
# Finite limits and colimits in filtered 2-colimits

A stage functor preserves the limit or colimit of a finite diagram if all transitions
out of that stage preserve it. This applies to arbitrary parallel pairs and empty diagrams.
Represent the legs of a cone at a common stage. Its finitely many equations hold together
after one further transition. Use the universal property there for existence, and move
the finitely many equations for uniqueness to a common stage as well. The same argument
works for cocones. Neither argument uses additive structure.

A filtered 2-colimit has finite products if each stage has finite products and each stage
functor preserves them. Move a finite family to a common stage and take its product there.
Filteredness supplies a stage even for the empty family. Finite coproducts are dual.

Parallel pairs also lift to one stage. So if the stages have finite limits and the transitions
preserve them, then the 2-colimit has finite limits; the dual statement holds for finite
colimits.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor Limits

section Preservation

variable {J : Type u} [Category.{v} J] [IsFilteredOrEmpty J]
  {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}} {j : J}

variable {I : Type*} [SmallCategory I] [FinCategory I] {D : I ⥤ F.obj (.mk j)}

/-- Every cone over the mapped diagram factors through the image of the limit cone. -/
private lemma exists_lift_ι {t : Cone D} (ht : IsLimit t)
    [∀ {k : J} (a : j ⟶ k), PreservesLimit D (F.map a.toLoc).toFunctor]
    (s : Cone (D ⋙ ι F j)) :
    ∃ m : s.pt ⟶ (ι F j).obj t.pt, ∀ i, m ≫ (ι F j).map (t.π.app i) = s.π.app i := by
  choose k a b φ h using fun i ↦
    exists_homMk (X := s.pt) (Y := (ι F j).obj (D.obj i)) (s.π.app i)
  obtain ⟨r, x, y, e, hx, hy⟩ := IsFiltered.exists_common_refinement (i := s.pt.stage) (j := j) a b
  let ψ (i : I) := pushHom (φ i) (e i) x y (hx i) (hy i)
  have hs (i : I) : homMk (X := s.pt) (Y := (ι F j).obj (D.obj i)) x y (ψ i) = s.π.app i :=
    (homMk_pushHom (φ i) (e i) x y (hx i) (hy i)).trans (h i)
  have hw (i i' : I) (u : i ⟶ i') :
      (ι F r).map (ψ i ≫ (F.map y.toLoc).toFunctor.map (D.map u)) =
        (ι F r).map (ψ i') := by
    have H : s.π.app i ≫ (ι F j).map (D.map u) = s.π.app i' := s.w u
    rw [← hs i, ← hs i', ι_map_eq_homMk (D.map u) y, homMk_comp_homMk] at H
    simpa only [Functor.const_obj_obj, Functor.comp_obj, homMk_eq_ιCompIso_comp,
      cancel_epi, cancel_mono] using H
  obtain ⟨q, c, hc⟩ := exists_forall_map_eq_of_ι_map_eq (F := F) (k := r)
    (I := Σ i i' : I, i ⟶ i')
    (fun _ ↦ (F.map x.toLoc).toFunctor.obj s.pt.obj)
    (fun p ↦ (F.map y.toLoc).toFunctor.obj (D.obj p.2.1))
    (fun p ↦ ψ p.1 ≫ (F.map y.toLoc).toFunctor.map (D.map p.2.2))
    (fun p ↦ ψ p.2.1) (fun p ↦ hw _ _ p.2.2)
  let ac := x ≫ c
  let bc := y ≫ c
  let S : Cone (D ⋙ (F.map bc.toLoc).toFunctor) :=
    { pt := (F.map ac.toLoc).toFunctor.obj s.pt.obj
      π :=
        { app := fun i ↦ pushHom (ψ i) c ac bc rfl rfl
          naturality := by
            intro i i' u
            dsimp only [Functor.const_obj_map, Functor.const_obj_obj, Functor.comp_map,
              Functor.comp_obj]
            rw [Category.id_comp, ← pushHom_map (D.map u) (a := y) c bc rfl,
              ← pushHom_comp (ψ i) _ c ac bc bc rfl rfl rfl]
            rw [pushHom_eq, pushHom_eq, hc ⟨i, i', u⟩]
            -- Reduce the stage object and the projections of the indexing triple.
            rfl } }
  let H := isLimitOfPreserves (F.map bc.toLoc).toFunctor ht
  refine ⟨homMk (X := s.pt) (Y := (ι F j).obj t.pt) ac bc (H.lift S), fun i ↦ ?_⟩
  rw [ι_map_eq_homMk (t.π.app i) bc, homMk_comp_homMk, ← hs i]
  refine (congrArg (homMk (X := s.pt) (Y := (ι F j).obj (D.obj i)) ac bc) ?_).trans
    (homMk_pushHom (X := s.pt) (Y := (ι F j).obj (D.obj i)) (ψ i) c ac bc rfl rfl)
  exact H.fac S i

/-- The legs of the mapped limit cone are jointly monic. -/
private lemma cone_hom_ext {t : Cone D} (ht : IsLimit t)
    [∀ {k : J} (a : j ⟶ k), PreservesLimit D (F.map a.toLoc).toFunctor]
    {Z : FilteredTwoColimit F} (u v : Z ⟶ (ι F j).obj t.pt)
    (h : ∀ i, u ≫ (ι F j).map (t.π.app i) = v ≫ (ι F j).map (t.π.app i)) :
    u = v := by
  obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ u v
  have hw (i : I) :
      (ι F k).map (φ ≫ (F.map b.toLoc).toFunctor.map (t.π.app i)) =
        (ι F k).map (ψ ≫ (F.map b.toLoc).toFunctor.map (t.π.app i)) := by
    have H := h i
    rw [ι_map_eq_homMk (t.π.app i) b, homMk_comp_homMk, homMk_comp_homMk] at H
    simpa only [homMk_eq_ιCompIso_comp, cancel_epi, cancel_mono] using H
  obtain ⟨q, c, hc⟩ := exists_forall_map_eq_of_ι_map_eq (F := F) (k := k)
    (fun _ : I ↦ (F.map a.toLoc).toFunctor.obj Z.obj)
    (fun i ↦ (F.map b.toLoc).toFunctor.obj (D.obj i))
    (fun i ↦ φ ≫ (F.map b.toLoc).toFunctor.map (t.π.app i))
    (fun i ↦ ψ ≫ (F.map b.toLoc).toFunctor.map (t.π.app i)) hw
  let ac := a ≫ c
  let bc := b ≫ c
  refine homMk_eq_homMk_iff.mpr ⟨q, c, c, ac, bc, rfl, rfl, rfl, rfl, ?_⟩
  apply (isLimitOfPreserves (F.map bc.toLoc).toFunctor ht).hom_ext
  intro i
  -- The mapped cone legs reduce definitionally to images of the original legs.
  change pushHom φ c ac bc rfl rfl ≫ (F.map bc.toLoc).toFunctor.map (t.π.app i) =
    pushHom ψ c ac bc rfl rfl ≫ (F.map bc.toLoc).toFunctor.map (t.π.app i)
  rw [← pushHom_map (t.π.app i) (a := b) c bc rfl,
    ← pushHom_comp φ _ c ac bc bc rfl rfl rfl,
    ← pushHom_comp ψ _ c ac bc bc rfl rfl rfl]
  rw [pushHom_eq, pushHom_eq, hc i]

/-- A stage functor preserves the limit of a finite diagram if all outgoing transitions
preserve that limit. -/
theorem preservesLimit_ι (j : J) (D : I ⥤ F.obj (.mk j))
    [∀ {k : J} (a : j ⟶ k), PreservesLimit D (F.map a.toLoc).toFunctor] :
    PreservesLimit D (ι F j) where
  preserves ht := by
    refine ⟨IsLimit.ofExistsUnique fun s ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_lift_ι (F := F) ht s
    exact ⟨m, hm, fun n hn ↦ cone_hom_ext (F := F) ht n m fun i ↦ (hn i).trans (hm i).symm⟩

/-- If every transition out of a stage preserves finite limits, so does its stage functor. -/
instance preservesFiniteLimits_ι (j : J)
    [∀ {k : J} (a : j ⟶ k), PreservesFiniteLimits (F.map a.toLoc).toFunctor] :
    PreservesFiniteLimits (ι F j) where
  preservesFiniteLimits _ := ⟨fun {D} ↦ preservesLimit_ι (F := F) j D⟩

/-- Every cocone over the mapped diagram factors through the image of the colimit cocone. -/
private lemma exists_desc_ι {t : Cocone D} (ht : IsColimit t)
    [∀ {k : J} (a : j ⟶ k), PreservesColimit D (F.map a.toLoc).toFunctor]
    (s : Cocone (D ⋙ ι F j)) :
    ∃ m : (ι F j).obj t.pt ⟶ s.pt, ∀ i, (ι F j).map (t.ι.app i) ≫ m = s.ι.app i := by
  choose k a b φ h using fun i ↦
    exists_homMk (X := (ι F j).obj (D.obj i)) (Y := s.pt) (s.ι.app i)
  obtain ⟨r, x, y, e, hx, hy⟩ := IsFiltered.exists_common_refinement (i := j) (j := s.pt.stage) a b
  let ψ (i : I) := pushHom (φ i) (e i) x y (hx i) (hy i)
  have hs (i : I) : homMk (X := (ι F j).obj (D.obj i)) (Y := s.pt) x y (ψ i) = s.ι.app i :=
    (homMk_pushHom (φ i) (e i) x y (hx i) (hy i)).trans (h i)
  have hw (i i' : I) (u : i ⟶ i') :
      (ι F r).map ((F.map x.toLoc).toFunctor.map (D.map u) ≫ ψ i') =
        (ι F r).map (ψ i) := by
    have H : (ι F j).map (D.map u) ≫ s.ι.app i' = s.ι.app i := s.w u
    rw [← hs i, ← hs i', ι_map_eq_homMk (D.map u) x, homMk_comp_homMk] at H
    simpa only [Functor.const_obj_obj, Functor.comp_obj, homMk_eq_ιCompIso_comp,
      cancel_epi, cancel_mono] using H
  obtain ⟨q, c, hc⟩ := exists_forall_map_eq_of_ι_map_eq (F := F) (k := r)
    (I := Σ i i' : I, i ⟶ i')
    (fun p ↦ (F.map x.toLoc).toFunctor.obj (D.obj p.1))
    (fun _ ↦ (F.map y.toLoc).toFunctor.obj s.pt.obj)
    (fun p ↦ (F.map x.toLoc).toFunctor.map (D.map p.2.2) ≫ ψ p.2.1)
    (fun p ↦ ψ p.1) (fun p ↦ hw _ _ p.2.2)
  let ac := x ≫ c
  let bc := y ≫ c
  let S : Cocone (D ⋙ (F.map ac.toLoc).toFunctor) :=
    { pt := (F.map bc.toLoc).toFunctor.obj s.pt.obj
      ι :=
        { app := fun i ↦ pushHom (ψ i) c ac bc rfl rfl
          naturality := by
            intro i i' u
            dsimp only [Functor.const_obj_map, Functor.const_obj_obj, Functor.comp_map,
              Functor.comp_obj]
            rw [Category.comp_id, ← pushHom_map (D.map u) (a := x) c ac rfl,
              ← pushHom_comp _ (ψ i') c ac ac bc rfl rfl rfl]
            rw [pushHom_eq, pushHom_eq, hc ⟨i, i', u⟩]
            -- Reduce the stage object and the projections of the indexing triple.
            rfl } }
  let H := isColimitOfPreserves (F.map ac.toLoc).toFunctor ht
  refine ⟨homMk (X := (ι F j).obj t.pt) (Y := s.pt) ac bc (H.desc S), fun i ↦ ?_⟩
  rw [ι_map_eq_homMk (t.ι.app i) ac, homMk_comp_homMk, ← hs i]
  refine (congrArg (homMk (X := (ι F j).obj (D.obj i)) (Y := s.pt) ac bc) ?_).trans
    (homMk_pushHom (X := (ι F j).obj (D.obj i)) (Y := s.pt) (ψ i) c ac bc rfl rfl)
  exact H.fac S i

/-- The legs of the mapped colimit cocone are jointly epic. -/
private lemma cocone_hom_ext {t : Cocone D} (ht : IsColimit t)
    [∀ {k : J} (a : j ⟶ k), PreservesColimit D (F.map a.toLoc).toFunctor]
    {Z : FilteredTwoColimit F} (u v : (ι F j).obj t.pt ⟶ Z)
    (h : ∀ i, (ι F j).map (t.ι.app i) ≫ u = (ι F j).map (t.ι.app i) ≫ v) :
    u = v := by
  obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ u v
  have hw (i : I) :
      (ι F k).map ((F.map a.toLoc).toFunctor.map (t.ι.app i) ≫ φ) =
        (ι F k).map ((F.map a.toLoc).toFunctor.map (t.ι.app i) ≫ ψ) := by
    have H := h i
    rw [ι_map_eq_homMk (t.ι.app i) a, homMk_comp_homMk, homMk_comp_homMk] at H
    simpa only [homMk_eq_ιCompIso_comp, cancel_epi, cancel_mono] using H
  obtain ⟨q, c, hc⟩ := exists_forall_map_eq_of_ι_map_eq (F := F) (k := k)
    (fun i : I ↦ (F.map a.toLoc).toFunctor.obj (D.obj i))
    (fun _ ↦ (F.map b.toLoc).toFunctor.obj Z.obj)
    (fun i ↦ (F.map a.toLoc).toFunctor.map (t.ι.app i) ≫ φ)
    (fun i ↦ (F.map a.toLoc).toFunctor.map (t.ι.app i) ≫ ψ) hw
  let ac := a ≫ c
  let bc := b ≫ c
  refine homMk_eq_homMk_iff.mpr ⟨q, c, c, ac, bc, rfl, rfl, rfl, rfl, ?_⟩
  apply (isColimitOfPreserves (F.map ac.toLoc).toFunctor ht).hom_ext
  intro i
  -- The mapped cocone legs reduce definitionally to images of the original legs.
  change (F.map ac.toLoc).toFunctor.map (t.ι.app i) ≫ pushHom φ c ac bc rfl rfl =
    (F.map ac.toLoc).toFunctor.map (t.ι.app i) ≫ pushHom ψ c ac bc rfl rfl
  rw [← pushHom_map (t.ι.app i) (a := a) c ac rfl,
    ← pushHom_comp _ φ c ac ac bc rfl rfl rfl,
    ← pushHom_comp _ ψ c ac ac bc rfl rfl rfl]
  rw [pushHom_eq, pushHom_eq, hc i]

/-- A stage functor preserves the colimit of a finite diagram if all outgoing transitions
preserve that colimit. -/
theorem preservesColimit_ι (j : J) (D : I ⥤ F.obj (.mk j))
    [∀ {k : J} (a : j ⟶ k), PreservesColimit D (F.map a.toLoc).toFunctor] :
    PreservesColimit D (ι F j) where
  preserves ht := by
    refine ⟨IsColimit.ofExistsUnique fun s ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_desc_ι (F := F) ht s
    exact ⟨m, hm, fun n hn ↦ cocone_hom_ext (F := F) ht n m fun i ↦ (hn i).trans (hm i).symm⟩

/-- If every transition out of a stage preserves finite colimits, so does its stage functor. -/
instance preservesFiniteColimits_ι (j : J)
    [∀ {k : J} (a : j ⟶ k), PreservesFiniteColimits (F.map a.toLoc).toFunctor] :
    PreservesFiniteColimits (ι F j) where
  preservesFiniteColimits _ := ⟨fun {D} ↦ preservesColimit_ι (F := F) j D⟩

end Preservation

/-- A finite family of objects of the 2-colimit, as a discrete diagram, is isomorphic to the image
of a discrete diagram of one stage. -/
theorem exists_discreteFunctor_comp_ι_iso {J : Type u} [Category.{v} J] [IsFiltered J]
    {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}} {I : Type*} [Finite I]
    (K : Discrete I ⥤ FilteredTwoColimit F) :
    ∃ (k : J) (X : I → F.obj (.mk k)), Nonempty (Discrete.functor X ⋙ ι F k ≅ K) := by
  classical
  cases nonempty_fintype I
  let j (i : I) := (K.obj ⟨i⟩).stage
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  let a (i : I) : j i ⟶ k := (hk (Finset.mem_image_of_mem j (Finset.mem_univ i))).some
  exact ⟨k, fun i ↦ (F.map (a i).toLoc).toFunctor.obj (K.obj ⟨i⟩).obj,
    ⟨Discrete.natIso fun i ↦ (ιCompIso (F := F) (a i.as)).app (K.obj i).obj⟩⟩

/-- The filtered 2-colimit has finite products if each stage has finite products and each
stage functor preserves them. -/
instance hasFiniteProducts {I : Type u} [Category.{v} I] [IsFiltered I]
    {G : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}} [∀ i : I, HasFiniteProducts (G.obj (.mk i))]
    [∀ i : I, PreservesFiniteProducts (ι G i)] :
    HasFiniteProducts (FilteredTwoColimit G) where
  out n := by
    constructor
    intro K
    obtain ⟨k, X, ⟨e⟩⟩ := exists_discreteFunctor_comp_ι_iso K
    exact hasLimit_of_iso e

/-- The filtered 2-colimit has finite coproducts if each stage has finite coproducts and each
stage functor preserves them. -/
instance hasFiniteCoproducts {I : Type u} [Category.{v} I] [IsFiltered I]
    {G : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}} [∀ i : I, HasFiniteCoproducts (G.obj (.mk i))]
    [∀ i : I, PreservesFiniteCoproducts (ι G i)] :
    HasFiniteCoproducts (FilteredTwoColimit G) where
  out n := by
    constructor
    intro K
    obtain ⟨k, X, ⟨e⟩⟩ := exists_discreteFunctor_comp_ι_iso K
    exact hasColimit_of_iso e.symm

/-- A parallel pair in the filtered 2-colimit is isomorphic to the image of a parallel pair of one
stage. -/
theorem exists_parallelPair_comp_ι_iso {J : Type u} [Category.{v} J] [IsFiltered J]
    {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
    (K : WalkingParallelPair ⥤ FilteredTwoColimit F) :
    ∃ (k : J) (L : WalkingParallelPair ⥤ F.obj (.mk k)), Nonempty (L ⋙ ι F k ≅ K) := by
  obtain ⟨k, a, b, φ, ψ, hφ, hψ⟩ := exists_homMk₂ (K.map .left) (K.map .right)
  refine ⟨k, parallelPair φ ψ, ⟨parallelPair.ext ((ιCompIso (F := F) a).app (K.obj .zero).obj)
    ((ιCompIso (F := F) b).app (K.obj .one).obj) ?_ ?_⟩⟩
  · simp [← hφ, homMk_eq_ιCompIso_comp]
  · simp [← hψ, homMk_eq_ιCompIso_comp]

/-- The filtered 2-colimit has finite limits if each stage has finite limits and each transition
preserves them. -/
instance hasFiniteLimits {J : Type u} [Category.{v} J] [IsFiltered J]
    {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}} [∀ i : J, HasFiniteLimits (F.obj (.mk i))]
    [∀ {i k : J} (a : i ⟶ k), PreservesFiniteLimits (F.map a.toLoc).toFunctor] :
    HasFiniteLimits (FilteredTwoColimit F) := by
  have : HasEqualizers (FilteredTwoColimit F) := ⟨fun K ↦ by
    obtain ⟨k, L, ⟨e⟩⟩ := exists_parallelPair_comp_ι_iso K
    exact hasLimit_of_iso e⟩
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- The filtered 2-colimit has finite colimits if each stage has finite colimits and each
transition preserves them. -/
instance hasFiniteColimits {J : Type u} [Category.{v} J] [IsFiltered J]
    {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}} [∀ i : J, HasFiniteColimits (F.obj (.mk i))]
    [∀ {i k : J} (a : i ⟶ k), PreservesFiniteColimits (F.map a.toLoc).toFunctor] :
    HasFiniteColimits (FilteredTwoColimit F) := by
  have : HasCoequalizers (FilteredTwoColimit F) := ⟨fun K ↦ by
    obtain ⟨k, L, ⟨e⟩⟩ := exists_parallelPair_comp_ι_iso K
    exact hasColimit_of_iso e.symm⟩
  exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

end TauCeti.CategoryTheory.FilteredTwoColimit
