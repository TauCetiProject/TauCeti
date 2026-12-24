/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import TauCeti.CategoryTheory.Localization.Predicate
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# Localizations of simplicial sets at sets of edges

Let `C` be a simplicial set and `W` a set of edges of `C`. For a quasicategory `E`, the maps
`C ⟶ E` sending every edge of `W` to an equivalence span a full subquasicategory
`SSet.functorsInverting W E` of the functor quasicategory `Fun(C, E)`. A map `f : C ⟶ D` sending
`W` to isomorphisms of `ho D` is a *localization of `C` at `W`* (`SSet.IsLocalization f W`) when,
for every quasicategory `E`, precomposition with `f` is a categorical equivalence from `Fun(D, E)`
to `SSet.functorsInverting W E`. This is the functor-space universal property of the
`∞`-categorical localization `C[W⁻¹]`: sending `W` to isomorphisms of `ho D` is exactly what makes
every composite `C ⟶ D ⟶ E` with a quasicategory `E` send `W` to equivalences (test on
`E = N (ho D)`), and for a quasicategory `D` it means sending `W` to equivalences of `D`.

A localization induces a localization of homotopy categories
`ho C ⥤ ho D` at the classes of the edges of `W`, in the sense of Mathlib's
`CategoryTheory.Functor.IsLocalization`. To see this, the universal property is tested against the
nerves `E = N A` of categories: the comparison `ho Fun(X, N A) ⥤ (ho X ⥤ ho (N A))` is an
equivalence (`SSet.isEquivalence_ihomHoFunctor_nerve`), so the categorical equivalence
`Fun(D, N A) ⟶ SSet.functorsInverting W (N A)` says that precomposition with `ho f` reflects
isomorphisms of functors `ho D ⥤ A` and reaches every functor `ho C ⥤ A` inverting the classes of
`W` up to isomorphism. This recognizes a localization of categories
(`CategoryTheory.Functor.IsLocalization.of_exists_comp_iso_Q`).

## Main declarations

* `SSet.functorsInverting W E`: the full subquasicategory of `Fun(C, E)` on the maps sending every
  edge of `W` to an equivalence.
* `SSet.functorsInverting.precomp`: precomposition with a map `f : C ⟶ D` sending `W` to
  isomorphisms of `ho D`, as a map `Fun(D, E) ⟶ SSet.functorsInverting W E`.
* `SSet.functorsInverting.unionIso`: the maps inverting `W ∪ W'` are the full subquasicategory of
  `SSet.functorsInverting W E` on the maps that also invert `W'`.
* `SSet.IsLocalization f W`: `f` is a localization of `C` at `W`.
* `SSet.IsLocalization.exists_factorization_up_to_equivalence`: maps inverting the marked edges
  factor through a localization up to an equivalence edge.
* `SSet.IsLocalization.of_subset`: a localization at `W` is a localization at every larger set of
  edges that it inverts.
* `SSet.IsLocalization.isEquivalence_edgeMk_map`,
  `SSet.IsLocalization.isEquivalence_map_nerveMap_comp`: a localization of the nerve of a category
  at a class of maps, possibly after the nerve of a functor preserving the classes, sends the edges
  of the class to equivalences.
* `SSet.IsLocalization.of_isEquivalence`: transport localization along an equivalence edge.
* `SSet.IsLocalization.iff_of_isEquivalence`: naturally equivalent maps localize together.
* `SSet.IsLocalization.of_iso`: transport localization and its marked edges along isomorphisms.
* `SSet.IsLocalization.of_iso_preimage`: the same, with the transported marked edges written as a
  preimage under the inverse of the source isomorphism.
* `SSet.IsLocalization.of_functorCategoryIso`: transport the functor-space universal property
  through compatible isomorphisms of the functor quasicategories.
* `SSet.IsLocalization.comp_iff`: the property is invariant under categorical equivalences of
  the target.
* `SSet.IsLocalization.isLocalization_mapHomotopyCategory`: a localization `f` induces a
  localization of homotopy categories `ho C ⥤ ho D` at the classes of the edges of `W`.
* `SSet.isLocalization_id`: the identity of `D` is a localization at any set of edges invertible
  in `ho D`, for instance at the equivalences of a quasicategory.

## References

* J. Lurie, *Higher Algebra*, Definition 1.3.4.1.
* J. Lurie, *Higher Topos Theory*, §1.2.7 (functor `∞`-categories).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {C D : SSet.{u}} (W : Set (C _⦋1⦌))

/-- The full subquasicategory of the functor quasicategory `Fun(C, E)` on the maps `C ⟶ E` that
send every edge of `W` to an equivalence. Vertices correspond to maps via `SSet.ihomObj₀Equiv`. -/
def functorsInverting (E : SSet.{u}) : ((ihom C).obj E).Subcomplex :=
  ((ihom C).obj E).fullEnhancedSubcategory fun v ↦
    ∀ w ∈ W, ((Edge.mk' w).map (ihomObj₀Equiv _ _ v)).IsEquivalence

/-- `SSet.functorsInverting W E` is the full subquasicategory of `Fun(C, E)` on the vertices whose
corresponding maps send every edge of `W` to an equivalence. -/
lemma functorsInverting_def (E : SSet.{u}) :
    functorsInverting W E = ((ihom C).obj E).fullEnhancedSubcategory fun v ↦
      ∀ w ∈ W, ((Edge.mk' w).map (ihomObj₀Equiv _ _ v)).IsEquivalence :=
  (rfl)

/-- The vertex of `Fun(C, E)` given by a map `g : C ⟶ E` lies in `SSet.functorsInverting W E`
exactly when `g` sends every edge of `W` to an equivalence. -/
lemma ihomObj₀Equiv_symm_mem_functorsInverting_iff {E : SSet.{u}} (g : C ⟶ E) :
    (ihomObj₀Equiv _ _).symm g ∈ (functorsInverting W E).obj (op ⦋0⦌) ↔
      ∀ w ∈ W, ((Edge.mk' w).map g).IsEquivalence := by
  rw [functorsInverting, mem_fullEnhancedSubcategory_obj_zero_iff, Equiv.apply_symm_apply]

/-- A vertex of `Fun(C, E)` lies in `SSet.functorsInverting W E` exactly when the corresponding map
sends every edge of `W` to an equivalence. -/
@[simp]
lemma mem_functorsInverting_obj_zero_iff {E : SSet.{u}} (v : ((ihom C).obj E) _⦋0⦌) :
    v ∈ (functorsInverting W E).obj (op ⦋0⦌) ↔
      ∀ w ∈ W, ((Edge.mk' w).map (ihomObj₀Equiv _ _ v)).IsEquivalence :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ v

/-- A map to `Fun(C, E)` factors through `SSet.functorsInverting W E` exactly when the map
corresponding to each vertex of its image sends every edge of `W` to an equivalence. -/
lemma range_le_functorsInverting_iff {E Z : SSet.{u}} (g : Z ⟶ (ihom C).obj E) :
    Subcomplex.range g ≤ functorsInverting W E ↔
      ∀ z : Z _⦋0⦌, ∀ w ∈ W, ((Edge.mk' w).map (ihomObj₀Equiv _ _ (g.app _ z))).IsEquivalence :=
  range_le_fullEnhancedSubcategory_iff _ g

/-- A simplex of `Fun(C, E)` lies in `SSet.functorsInverting W E` exactly when each of its vertices
sends every edge of `W` to an equivalence. -/
lemma mem_functorsInverting_obj_iff {E : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (x : ((ihom C).obj E).obj n) : x ∈ (functorsInverting W E).obj n ↔
      ∀ v : ⦋0⦌ ⟶ n.unop, ∀ w ∈ W, ((Edge.mk' w).map
        (ihomObj₀Equiv _ _ (((ihom C).obj E).map v.op x))).IsEquivalence :=
  mem_fullEnhancedSubcategory_obj_iff _ x

instance (E : SSet.{u}) [Quasicategory E] : Quasicategory (functorsInverting W E : SSet) :=
  inferInstanceAs (Quasicategory (((ihom C).obj E).fullEnhancedSubcategory _ : SSet))

/-- A map sending every edge of `W` to an isomorphism of the homotopy category composes with any
map of simplicial sets to another such map. -/
lemma isIso_homotopyCategoryHomMk_map_comp {f : C ⟶ D}
    (hf : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f))) {E : SSet.{u}} (g : D ⟶ E) :
    ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map (f ≫ g))) :=
  fun w hw ↦ by
    have := hf w hw
    -- The class of the image of an edge under `g` is the image of its class under `ho g`.
    exact (inferInstance : IsIso ((mapHomotopyCategory g).map
      (HomotopyCategory.homMk ((Edge.mk' w).map f))))

/-- A map sending every edge of `W` to an isomorphism of the homotopy category, followed by a map
to a quasicategory, sends every edge of `W` to an equivalence. -/
lemma isEquivalence_map_comp {f : C ⟶ D}
    (hf : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f))) {E : SSet.{u}}
    [Quasicategory E] (g : D ⟶ E) :
    ∀ w ∈ W, ((Edge.mk' w).map (f ≫ g)).IsEquivalence :=
  fun w hw ↦ (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
    (isIso_homotopyCategoryHomMk_map_comp W hf g w hw)

namespace functorsInverting

variable {W}

/-- Precomposition `Fun(D, E) ⟶ Fun(C, E)` with a map `f : C ⟶ D` sending every edge of `W` to an
isomorphism of `ho D`, which lands in `SSet.functorsInverting W E` for a quasicategory `E`. -/
noncomputable def precomp (f : C ⟶ D)
    (hf : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f))) (E : SSet.{u})
    [Quasicategory E] : (ihom D).obj E ⟶ (functorsInverting W E : SSet) :=
  Subcomplex.lift ((pre f).app E) <| (range_le_fullEnhancedSubcategory_iff _ _).2 fun y ↦ by
    obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective y
    rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
    exact isEquivalence_map_comp W hf g

@[reassoc (attr := simp)]
lemma precomp_ι (f : C ⟶ D) (hf : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f)))
    (E : SSet.{u}) [Quasicategory E] :
    precomp f hf E ≫ (functorsInverting W E).ι = (pre f).app E :=
  (rfl)

/-- Precomposition with `f ≫ g` is precomposition with `g` followed by precomposition with `f`. -/
lemma precomp_comp {D' : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f))) (g : D ⟶ D') (E : SSet.{u})
    [Quasicategory E] :
    precomp (f ≫ g) (isIso_homotopyCategoryHomMk_map_comp W hf g) E =
      (pre g).app E ≫ precomp f hf E := by
  rw [← cancel_mono (functorsInverting W E).ι, precomp_ι, Category.assoc, precomp_ι, pre_map,
    NatTrans.comp_app]

/-- In the category of quasicategories, precomposition with `f ≫ g` is precomposition with `g`
followed by precomposition with `f`. -/
lemma homMk_precomp_comp {D' : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f))) (g : D ⟶ D') (E : SSet.{u})
    [Quasicategory E] :
    (ObjectProperty.homMk (precomp (f ≫ g) (isIso_homotopyCategoryHomMk_map_comp W hf g) E) :
      (⟨(ihom D').obj E, inferInstance⟩ : QCat.{u}) ⟶ ⟨functorsInverting W E, inferInstance⟩) =
    ObjectProperty.homMk (Y := (⟨(ihom D).obj E, inferInstance⟩ : QCat.{u})) ((pre g).app E) ≫
      ObjectProperty.homMk (precomp f hf E) := by
  ext1
  exact precomp_comp f hf g E

/-- Precomposition with `f` acts on vertices by precomposition with `f`. -/
@[simp]
lemma ihomObj₀Equiv_precomp_app (f : C ⟶ D)
    (hf : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f))) (E : SSet.{u})
    [Quasicategory E] (a : ((ihom D).obj E) _⦋0⦌) :
    ihomObj₀Equiv _ _ (dsimp% ((precomp f hf E).app _ a).val) = f ≫ ihomObj₀Equiv _ _ a := by
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective a
  have h := congr($(precomp_ι f hf E).app _ ((ihomObj₀Equiv _ _).symm g))
  simp only [NatTrans.comp_app_apply, Subfunctor.ι_app, TypeCat.ofHom_apply,
    pre_app_app_ihomObj₀Equiv_symm] at h
  rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable (W) in
/-- The maps inverting `W ∪ W'` form the full subquasicategory of `SSet.functorsInverting W E` on
the maps that also invert `W'`. -/
noncomputable def unionIso (W' : Set (C _⦋1⦌)) (E : SSet.{u}) :
    ((functorsInverting W E : SSet).fullEnhancedSubcategory fun g ↦
      ∀ w ∈ W', ((Edge.mk' w).map (ihomObj₀Equiv _ _ g.val)).IsEquivalence : SSet) ≅
      (functorsInverting (W ∪ W') E : SSet) where
  hom := Subcomplex.lift (Subcomplex.ι _ ≫ Subcomplex.ι _) <| by
    rw [range_le_functorsInverting_iff]
    rintro ⟨⟨g, hg⟩, hg'⟩ w (hw | hw)
    · exact (mem_functorsInverting_obj_zero_iff _ _).1 hg w hw
    · exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 hg' w hw
  inv := Subcomplex.lift (Subcomplex.lift (Subcomplex.ι _) (by
      rw [range_le_functorsInverting_iff]
      rintro ⟨g, hg⟩ w hw
      exact (mem_functorsInverting_obj_zero_iff _ _).1 hg w (Or.inl hw))) <| by
    rw [range_le_fullEnhancedSubcategory_iff]
    rintro ⟨g, hg⟩ w hw
    exact (mem_functorsInverting_obj_zero_iff _ _).1 hg w (Or.inr hw)
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), ← cancel_mono (Subcomplex.ι _)]
    simp
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp

variable (W) in
/-- The isomorphism `SSet.functorsInverting.unionIso` is the identity on the underlying maps. -/
@[reassoc (attr := simp)]
lemma unionIso_hom_ι (W' : Set (C _⦋1⦌)) (E : SSet.{u}) :
    (unionIso W W' E).hom ≫ (functorsInverting (W ∪ W') E).ι =
      Subcomplex.ι _ ≫ (functorsInverting W E).ι := by
  simp [unionIso]

variable (W) in
/-- The inverse of the isomorphism `SSet.functorsInverting.unionIso` is the identity on the
underlying maps. -/
@[reassoc (attr := simp)]
lemma unionIso_inv_ι_ι (W' : Set (C _⦋1⦌)) (E : SSet.{u}) :
    dsimp% ((unionIso W W' E).inv ≫ Subcomplex.ι _ ≫ (functorsInverting W E).ι) =
      (functorsInverting (W ∪ W') E).ι := by
  simp [unionIso]

private noncomputable def precompFamilyOfSubcomplex (A : ((ihom C).obj D).Subcomplex) (E : SSet.{u})
    (hA : ∀ v : (A : SSet) _⦋0⦌, ∀ g : D ⟶ E, ∀ w ∈ W,
      ((Edge.mk' w).map (ihomObj₀Equiv C D v.val ≫ g)).IsEquivalence) :
    (A : SSet) ⟶ (ihom ((ihom D).obj E)).obj (functorsInverting W E) := by
  let P := A.ι ≫
    curry ((β_ _ _).hom ≫ comp C D E)
  have hv (v : (A : SSet) _⦋0⦌) :
      ihomObj₀Equiv _ _ (P.app _ v) = (pre (ihomObj₀Equiv C D v.val)).app E := by
    simp only [P, NatTrans.comp_app_apply, Subfunctor.ι_app, TypeCat.ofHom_apply,
      curry_braiding_comp_app, Equiv.apply_symm_apply]
  have hL : Subcomplex.range (uncurry P) ≤ functorsInverting W E := by
    apply (range_le_fullEnhancedSubcategory_iff _ _).2
    rintro ⟨z, v⟩ w hw
    have hz := congrArg (fun k ↦ k.app (op ⦋0⦌) z)
      ((ihomObj₀Equiv_app P v).symm.trans (hv v))
    have heval : (uncurry P).app _ (z, v) =
        ((pre (ihomObj₀Equiv C D v.val)).app E).app _ z := by
      have hpair := lift_id_const_app_zero (W := (ihom D).obj E) v z
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, hpair] using hz
    rw [heval]
    obtain ⟨g, rfl⟩ := (ihomObj₀Equiv D E).symm.surjective z
    rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
    exact hA v g w hw
  exact curry (Subcomplex.lift (uncurry P) hL)

private lemma precompFamilyOfSubcomplex_ι (A : ((ihom C).obj D).Subcomplex) (E : SSet.{u})
    (hA : ∀ v : (A : SSet) _⦋0⦌, ∀ g : D ⟶ E, ∀ w ∈ W,
      ((Edge.mk' w).map (ihomObj₀Equiv C D v.val ≫ g)).IsEquivalence) :
    precompFamilyOfSubcomplex A E hA ≫ (ihom ((ihom D).obj E)).map (functorsInverting W E).ι =
      A.ι ≫ curry ((β_ _ _).hom ≫ comp C D E) := by
  apply uncurry_injective
  rw [uncurry_natural_right, precompFamilyOfSubcomplex, uncurry_curry]
  exact Subcomplex.lift_ι _ _

private lemma ihomObj₀Equiv_precompFamilyOfSubcomplex_app_ι
    (A : ((ihom C).obj D).Subcomplex) (E : SSet.{u})
    (hA : ∀ v : (A : SSet) _⦋0⦌, ∀ g : D ⟶ E, ∀ w ∈ W,
      ((Edge.mk' w).map (ihomObj₀Equiv C D v.val ≫ g)).IsEquivalence)
    (v : (A : SSet) _⦋0⦌) :
    ihomObj₀Equiv _ _ ((precompFamilyOfSubcomplex A E hA).app _ v) ≫
        (functorsInverting W E).ι = (pre (ihomObj₀Equiv C D v.val)).app E := by
  rw [← ihomObj₀Equiv_ihom_map_app, ← NatTrans.comp_app_apply,
    precompFamilyOfSubcomplex_ι, NatTrans.comp_app_apply, Subfunctor.ι_app,
    curry_braiding_comp_app, Equiv.apply_symm_apply, TypeCat.ofHom_apply]

private lemma ihomObj₀Equiv_precompFamilyOfSubcomplex_app
    (A : ((ihom C).obj D).Subcomplex) (E : SSet.{u}) [Quasicategory E]
    (hA : ∀ v : (A : SSet) _⦋0⦌, ∀ g : D ⟶ E, ∀ w ∈ W,
      ((Edge.mk' w).map (ihomObj₀Equiv C D v.val ≫ g)).IsEquivalence)
    (v : (A : SSet) _⦋0⦌)
    (hv : ∀ w ∈ W, IsIso (HomotopyCategory.homMk
      ((Edge.mk' w).map (ihomObj₀Equiv C D v.val)))) :
    ihomObj₀Equiv _ _ ((precompFamilyOfSubcomplex A E hA).app _ v) =
      precomp (ihomObj₀Equiv C D v.val) hv E := by
  rw [← cancel_mono (functorsInverting W E).ι, precomp_ι]
  exact ihomObj₀Equiv_precompFamilyOfSubcomplex_app_ι A E hA v

/-- Equivalent maps sending `W` to isomorphisms in `ho D` induce equivalent restricted
precomposition maps into `functorsInverting W E` for every quasicategory `E`. The inversion
condition need not put the maps in `functorsInverting W D` unless `D` is a quasicategory. -/
lemma exists_isEquivalence_between_precomps {f g : C ⟶ D}
    (hf : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f)))
    (α : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g))
    (hα : α.IsEquivalence) (E : SSet.{u}) [Quasicategory E] :
    ∃ e : Edge ((ihomObj₀Equiv _ _).symm (precomp f hf E))
      ((ihomObj₀Equiv _ _).symm (precomp g (fun w hw ↦
        (hα.isIso_homotopyCategoryHomMk_map_iff w).1 (hf w hw)) E)), e.IsEquivalence := by
  have hg : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map g)) :=
    fun w hw ↦ (hα.isIso_homotopyCategoryHomMk_map_iff w).1 (hf w hw)
  let P := fun v ↦ ∀ w ∈ W,
    IsIso (HomotopyCategory.homMk ((Edge.mk' w).map (ihomObj₀Equiv C D v)))
  let A := ((ihom C).obj D).fullEnhancedSubcategory P
  have hmem : α.edge ∈ A.obj _ := by
    rw [α.mem_fullEnhancedSubcategory_obj_iff P]
    dsimp only [P]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨hf, hg⟩
  let e := α.toSubcomplex A hmem
  have he : e.IsEquivalence :=
    (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P e).1
      ((Edge.isEquivalence_iff_of_edge_eq (by
        simp only [e, Edge.map_edge, Edge.toSubcomplex_edge, Subfunctor.ι_app,
          TypeCat.ofHom_apply])).2 hα)
  let F := precompFamilyOfSubcomplex A E fun v k ↦
    isEquivalence_map_comp W ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 v.property) k
  have hv (v : (A : SSet) _⦋0⦌) :
      F.app _ v = (ihomObj₀Equiv _ _).symm
        (precomp (ihomObj₀Equiv C D v.val)
          ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 v.property) E) := by
    apply (Equiv.eq_symm_apply _).2
    exact ihomObj₀Equiv_precompFamilyOfSubcomplex_app A E _ v _
  have hs := hv ⟨(ihomObj₀Equiv _ _).symm f,
    by rw [← α.src_eq]; exact A.map _ hmem⟩
  have ht := hv ⟨(ihomObj₀Equiv _ _).symm g,
    by rw [← α.tgt_eq]; exact A.map _ hmem⟩
  simp only [Equiv.apply_symm_apply] at hs ht
  exact ⟨(e.map F).ofEq hs ht, (Edge.isEquivalence_ofEq_iff _ _).2 (he.map _)⟩

end functorsInverting

/-- A map `f : C ⟶ D` is a *localization of `C` at the set of edges `W`* when it sends every edge of
`W` to an isomorphism of `ho D` and, for every quasicategory `E`, precomposition with `f` is a
categorical equivalence from the functor quasicategory `Fun(D, E)` to its full subquasicategory
`SSet.functorsInverting W E` on the maps sending `W` to equivalences (HA Definition 1.3.4.1).

The first condition says exactly that every composite of `f` with a map to a quasicategory sends
`W` to equivalences, as it must for precomposition to land in `SSet.functorsInverting W E`; for a
quasicategory `D` it says that `f` sends `W` to equivalences
(`SSet.Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk`). -/
structure IsLocalization (f : C ⟶ D) (W : Set (C _⦋1⦌)) : Prop where
  isIso_homotopyCategoryHomMk_map : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f))
  isCategoricalEquivalence (E : SSet.{u}) [Quasicategory E] :
    QCat.IsCategoricalEquivalence (X := ⟨(ihom D).obj E, inferInstance⟩)
      (Y := ⟨functorsInverting W E, inferInstance⟩)
      (ObjectProperty.homMk (functorsInverting.precomp f isIso_homotopyCategoryHomMk_map E))

namespace IsLocalization

variable {W}

/-- Transport the localization universal property through compatible isomorphisms of functor
quasicategories and their subcomplexes of maps inverting the marked edges. -/
theorem of_functorCategoryIso {X Y : SSet.{u}} {f : C ⟶ D} (hf : IsLocalization f W)
    (F : SSet.{u} → SSet.{u})
    (hF : ∀ (E : SSet.{u}), Quasicategory E → Quasicategory (F E))
    {f' : X ⟶ Y} {W' : Set (X _⦋1⦌)}
    (hW' : ∀ w ∈ W', IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f')))
    (Φ : ∀ (E : SSet.{u}) [Quasicategory E], (ihom Y).obj E ≅ (ihom D).obj (F E))
    (Ψ : ∀ (E : SSet.{u}) [Quasicategory E], (ihom X).obj E ≅ (ihom C).obj (F E))
    (hΦΨ : ∀ (E : SSet.{u}) [Quasicategory E],
      (pre f').app E ≫ (Ψ E).hom = (Φ E).hom ≫ (pre f).app (F E))
    (hΨ : ∀ (E : SSet.{u}) [Quasicategory E] (v : ((ihom X).obj E) _⦋0⦌),
      (∀ w ∈ W', ((Edge.mk' w).map (ihomObj₀Equiv _ _ v)).IsEquivalence) ↔
        ∀ w ∈ W, ((Edge.mk' w).map (ihomObj₀Equiv _ _ ((Ψ E).hom.app _ v))).IsEquivalence) :
    IsLocalization f' W' where
  isIso_homotopyCategoryHomMk_map := hW'
  isCategoricalEquivalence E hE := by
    have := hF E hE
    -- `Ψ E` restricts to an isomorphism `ψ` of the full subquasicategories of inverting maps,
    -- through which precomposition with `f'` becomes precomposition with `f`.
    have hpre : (functorsInverting W' E).preimage (Ψ E).inv =
        functorsInverting W (F E) := by
      simp only [functorsInverting, preimage_fullEnhancedSubcategory]
      congr 1
      funext v
      apply propext
      convert hΨ E ((Ψ E).inv.app _ v) using 1
      rw [Iso.inv_hom_id_app_apply]
    let ψ := Subcomplex.isoOfPreimageEq (Ψ E) hpre
    have hψ : functorsInverting.precomp f' hW' E ≫ ψ.hom =
        (Φ E).hom ≫ functorsInverting.precomp f hf.isIso_homotopyCategoryHomMk_map _ := by
      rw [← cancel_mono (functorsInverting W (F E)).ι]
      simp [ψ, hΦΨ]
    let A : QCat.{u} := ⟨(ihom Y).obj E, inferInstance⟩
    let A' : QCat.{u} := ⟨(ihom D).obj (F E), inferInstance⟩
    let B : QCat.{u} := ⟨functorsInverting W' E, inferInstance⟩
    let B' : QCat.{u} := ⟨functorsInverting W (F E), inferInstance⟩
    have heq : ObjectProperty.homMk (X := A) (Y := B) (functorsInverting.precomp f' hW' E) ≫
        ObjectProperty.homMk (X := B) (Y := B') ψ.hom =
        (ObjectProperty.isoMk (P := Quasicategory) (X := A) (Y := A') (Φ E)).hom ≫
          ObjectProperty.homMk (X := A') (Y := B')
            (functorsInverting.precomp f hf.isIso_homotopyCategoryHomMk_map _) := by
      ext1
      exact hψ
    have h : QCat.IsCategoricalEquivalence
        (ObjectProperty.homMk (X := A) (Y := B) (functorsInverting.precomp f' hW' E) ≫
          ObjectProperty.homMk (X := B) (Y := B') ψ.hom) :=
      heq ▸ (QCat.IsCategoricalEquivalence.of_isIso
        (ObjectProperty.isoMk (P := Quasicategory) (X := A) (Y := A') (Φ E)).hom).comp
        (hf.isCategoricalEquivalence (F E))
    exact (QCat.IsCategoricalEquivalence.of_isIso
      (ObjectProperty.isoMk (P := Quasicategory) (X := B) (Y := B') ψ).hom).of_comp_right h

/-- A localization with quasicategory target sends every marked edge to an equivalence. -/
lemma isEquivalence_map [Quasicategory D] {f : C ⟶ D} (hf : IsLocalization f W)
    (w : C _⦋1⦌) (hw : w ∈ W) : ((Edge.mk' w).map f).IsEquivalence :=
  (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
    (hf.isIso_homotopyCategoryHomMk_map w hw)

section Nerve

universe v₁ u₁

variable {A B : Type u₁} [Category.{v₁} A] [Category.{v₁} B] {X : SSet.{max u₁ v₁}}

/-- A localization of the nerve of `A` at the maps of a class `W`, with quasicategory target,
sends the edge of every map of `W` to an equivalence. -/
lemma isEquivalence_edgeMk_map [Quasicategory X] {W : MorphismProperty A} {L : nerve A ⟶ X}
    (hL : IsLocalization L {e | W e.hom}) {a b : A} {f : a ⟶ b} (hf : W f) :
    ((nerve.edgeMk f).map L).IsEquivalence :=
  -- Both edges are the image under `L` of the edge `mk₁ f` of the nerve.
  (Edge.isEquivalence_iff_of_edge_eq (by rfl)).1 (hL.isEquivalence_map (nerve.edgeMk f).edge hf)

/-- A functor `F : B ⥤ A` sending a class `W'` of maps of `B` into a class `W`, followed by a
localization `L` of the nerve of `A` at `W` with quasicategory target, sends every edge of `W'` to
an equivalence. This is the input of `SSet.IsLocalization.exists_factorization_up_to_equivalence`
for factoring `nerveMap F ≫ L` through a localization of the nerve of `B` at `W'`. -/
lemma isEquivalence_map_nerveMap_comp [Quasicategory X] {W : MorphismProperty A}
    {L : nerve A ⟶ X} (hL : IsLocalization L {e | W e.hom}) (F : B ⥤ A)
    {W' : MorphismProperty B} (hF : W' ≤ W.inverseImage F) :
    ∀ w ∈ {e : (nerve B) _⦋1⦌ | W' e.hom}, ((Edge.mk' w).map (nerveMap F ≫ L)).IsEquivalence :=
  -- Both edges are the image under `L` of the image of `w` under `nerveMap F`.
  fun w hw ↦ (Edge.isEquivalence_iff_of_edge_eq (by rfl)).1
    (hL.isEquivalence_map ((nerveMap F).app _ w) (hF _ hw))

end Nerve

/-- Localization is invariant under isomorphisms of the source and target. The marked edges
are transported by the source isomorphism. -/
theorem of_iso {f : C ⟶ D} (hf : IsLocalization f W) {C' D' : SSet.{u}}
    (i : C ≅ C') (j : D ≅ D') :
    IsLocalization (i.inv ≫ f ≫ j.hom) (i.hom.app _ '' W) := by
  refine hf.of_functorCategoryIso (fun E ↦ E) (fun _ h ↦ h) ?_
    (fun E ↦ asIso ((pre j.hom).app E)) (fun E ↦ asIso ((pre i.hom).app E))
    (fun E ↦ ?_) (fun E _ v ↦ ?_)
  · rintro _ ⟨w, hw, rfl⟩
    have h := isIso_homotopyCategoryHomMk_map_comp W hf.isIso_homotopyCategoryHomMk_map
      j.hom w hw
    refine (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq ?_).1 h
    simp only [Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app_apply, Iso.hom_inv_id_app_apply]
  · simp only [asIso_hom, ← NatTrans.comp_app, ← pre_map]
    simp
  · obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ E).symm.surjective v
    rw [asIso_hom, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    have key (w : C _⦋1⦌) : ((Edge.mk' (i.hom.app _ w)).map g).IsEquivalence ↔
        ((Edge.mk' w).map (i.hom ≫ g)).IsEquivalence :=
      Edge.isEquivalence_iff_of_edge_eq (by
        simp only [Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app_apply])
    rw [Set.forall_mem_image]
    exact forall₂_congr fun w _ ↦ key w

/-- Localization is invariant under isomorphisms of the source and target, with the marked edges
of the new source described as a preimage: if `g` is a localization of `C` at `W` and
`i.inv ≫ g ≫ j.hom = f`, then `f` is a localization of `C'` at the edges that `i.inv` sends into
`W`. -/
theorem of_iso_preimage {g : C ⟶ D} (hg : IsLocalization g W) {C' D' : SSet.{u}}
    (i : C ≅ C') (j : D ≅ D') {f : C' ⟶ D'} (hf : i.inv ≫ g ≫ j.hom = f) :
    IsLocalization f (i.inv.app _ ⁻¹' W) := by
  subst hf
  rw [← Set.image_eq_preimage_of_inverse (Iso.hom_inv_id_app_apply i _)
    (Iso.inv_hom_id_app_apply i _)]
  exact hg.of_iso i j

/-- **Invariance under categorical equivalences of the target**: for a categorical equivalence
`g : D ⟶ D'` of quasicategories, `f ≫ g` is a localization of `C` at `W` exactly when `f` is. -/
theorem comp_iff [Quasicategory D] {D' : SSet.{u}} [Quasicategory D'] {f : C ⟶ D} {g : D ⟶ D'}
    (hg : QCat.IsCategoricalEquivalence (X := ⟨D, inferInstance⟩) (Y := ⟨D', inferInstance⟩)
      (ObjectProperty.homMk g)) :
    IsLocalization (f ≫ g) W ↔ IsLocalization f W := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- The equivalence `ho g` reflects isomorphisms.
    have : (mapHomotopyCategory g).IsEquivalence := hg.isEquivalence_mapHomotopyCategory
    have hf (w) (hw : w ∈ W) : IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f)) := by
      rw [← isIso_iff_of_reflects_iso _ (mapHomotopyCategory g), mapHomotopyCategory_map_homMk]
      exact h.isIso_homotopyCategoryHomMk_map w hw
    exact ⟨hf, fun E _ ↦ (hg.pre_app E).of_comp_left
      (functorsInverting.homMk_precomp_comp f hf g E ▸ h.isCategoricalEquivalence E)⟩
  · exact ⟨isIso_homotopyCategoryHomMk_map_comp W h.isIso_homotopyCategoryHomMk_map g, fun E _ ↦
      functorsInverting.homMk_precomp_comp f h.isIso_homotopyCategoryHomMk_map g E ▸
        (hg.pre_app E).comp (h.isCategoricalEquivalence E)⟩

/-- Precomposition with `f` factors through the homotopy category of the full subcategory
of functors inverting `W`. -/
private lemma mapHomotopyCategory_pre_app_eq {f : C ⟶ D} (h : IsLocalization f W)
    (E : SSet.{u}) [Quasicategory E] :
    mapHomotopyCategory ((pre f).app E) =
      mapHomotopyCategory (functorsInverting.precomp f h.isIso_homotopyCategoryHomMk_map E) ⋙
        mapHomotopyCategory (functorsInverting W E).ι := by
  rw [← functorsInverting.precomp_ι f h.isIso_homotopyCategoryHomMk_map]
  exact mapHomotopyCategory_comp _ _

/-- Precomposition along a localization `f : C ⟶ D` is fully faithful from `ho Fun(D, E)` to
`ho Fun(C, E)`, where `E` is a quasicategory and `C` and `D` are arbitrary simplicial sets. -/
noncomputable def fullyFaithfulMapHomotopyCategoryPreApp {f : C ⟶ D} (h : IsLocalization f W)
    (E : SSet.{u}) [Quasicategory E] :
    (mapHomotopyCategory ((pre f).app E)).FullyFaithful := by
  have : (mapHomotopyCategory
      (functorsInverting.precomp f h.isIso_homotopyCategoryHomMk_map E)).IsEquivalence :=
    (h.isCategoricalEquivalence E).isEquivalence_mapHomotopyCategory
  have : IsFullyFaithful (functorsInverting W E).ι :=
    IsFullyFaithful.fullEnhancedSubcategory_ι _
  rw [mapHomotopyCategory_pre_app_eq h E]
  exact .ofFullyFaithful _

/-- Localization is preserved by an equivalence edge between functors, with no fibrancy
assumption on their common simplicial source or target. -/
theorem of_isEquivalence {f g : C ⟶ D} (hf : IsLocalization f W)
    (α : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g))
    (hα : α.IsEquivalence) : IsLocalization g W := by
  have hg : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map g)) :=
    fun w hw ↦ (hα.isIso_homotopyCategoryHomMk_map_iff w).1
      (hf.isIso_homotopyCategoryHomMk_map w hw)
  refine ⟨hg, fun E _ ↦ ?_⟩
  obtain ⟨e, he⟩ := functorsInverting.exists_isEquivalence_between_precomps
    hf.isIso_homotopyCategoryHomMk_map α hα E
  exact (hf.isCategoricalEquivalence E).of_isEquivalence e he

/-- Localization is invariant under equivalence edges between maps from a simplicial set. -/
theorem iff_of_isEquivalence {f g : C ⟶ D}
    (α : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g))
    (hα : α.IsEquivalence) : IsLocalization f W ↔ IsLocalization g W :=
  ⟨fun hf ↦ hf.of_isEquivalence α hα, fun hg ↦ hg.of_isEquivalence hα.invStruct.inv
    hα.invStruct.invStructInv.isEquivalence⟩

/-- Every map `C ⟶ E` into a quasicategory `E` that inverts the marked edges factors through a
localization `f : C ⟶ D`, up to an equivalence edge. No fibrancy assumption on `D` is needed. -/
theorem exists_factorization_up_to_equivalence {f : C ⟶ D} (hf : IsLocalization f W)
    {E : SSet.{u}} [Quasicategory E]
    (g : C ⟶ E) (hg : ∀ w ∈ W, ((Edge.mk' w).map g).IsEquivalence) :
    ∃ (h : D ⟶ E) (e : Edge ((ihomObj₀Equiv _ _).symm (f ≫ h))
      ((ihomObj₀Equiv _ _).symm g)), e.IsEquivalence := by
  let v : (functorsInverting W E : SSet) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ _).symm g, (ihomObj₀Equiv_symm_mem_functorsInverting_iff W g).2 hg⟩
  obtain ⟨x, e, he⟩ := (hf.isCategoricalEquivalence E).exists_isEquivalence v
  obtain ⟨h, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective x
  have hsrc : (functorsInverting W E).ι.app _
      ((functorsInverting.precomp f hf.isIso_homotopyCategoryHomMk_map E).app _
        ((ihomObj₀Equiv _ _).symm h)) = (ihomObj₀Equiv _ _).symm (f ≫ h) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, functorsInverting.precomp_ι,
      pre_app_app_ihomObj₀Equiv_symm]
  have htgt : (functorsInverting W E).ι.app _ v = (ihomObj₀Equiv _ _).symm g := by
    simp [v, Subfunctor.ι_app]
  exact ⟨h, (e.map (functorsInverting W E).ι).ofEq hsrc htgt,
    (Edge.isEquivalence_ofEq_iff _ _).2 (he.map _)⟩

/-- **Enlarging the marked edges.** A localization `f` of `C` at `W` is also a localization of `C`
at every larger set `W'` of edges that `f` sends to isomorphisms of `ho D`: a map to a
quasicategory inverting `W` factors through `f` up to an equivalence edge, so it inverts `W'`
too. -/
theorem of_subset {f : C ⟶ D} (hf : IsLocalization f W) {W' : Set (C _⦋1⦌)} (hWW' : W ⊆ W')
    (hW' : ∀ w ∈ W', IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f))) :
    IsLocalization f W' := by
  refine hf.of_functorCategoryIso (fun E ↦ E) (fun _ h ↦ h) hW' (fun E ↦ Iso.refl _)
    (fun E ↦ Iso.refl _) (fun E _ ↦ by simp) fun E _ v ↦ ?_
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ E).symm.surjective v
  simp only [Iso.refl_hom, NatTrans.id_app, types_id_apply]
  rw [Equiv.apply_symm_apply]
  refine ⟨fun hg w hw ↦ hg w (hWW' hw), fun hg w hw ↦ ?_⟩
  obtain ⟨k, α, hα⟩ := hf.exists_factorization_up_to_equivalence g hg
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  exact (hα.isIso_homotopyCategoryHomMk_map_iff w).1
    (isIso_homotopyCategoryHomMk_map_comp W' hW' k w hw)

section HomotopyCategory

variable {f : C ⟶ D} (h : IsLocalization f W) (A : Type u) [Category.{u} A]
include h

/-- Two functors `ho D ⥤ ho (N A)` are isomorphic as soon as their composites with `ho f` are. -/
private lemma nonempty_iso_of_nonempty_iso_comp
    (F₁ F₂ : D.HomotopyCategory ⥤ (nerve A).HomotopyCategory)
    (α : Nonempty (mapHomotopyCategory f ⋙ F₁ ≅ mapHomotopyCategory f ⋙ F₂)) :
    Nonempty (F₁ ≅ F₂) := by
  obtain ⟨α⟩ := α
  have := (fullyFaithfulMapHomotopyCategoryPreApp h (nerve A)).full
  have := (fullyFaithfulMapHomotopyCategoryPreApp h (nerve A)).faithful
  let ΘC := ihomHoFunctor C (nerve A)
  let ΘD := ihomHoFunctor D (nerve A)
  let M := mapHomotopyCategory ((pre f).app (nerve A))
  let β := eqToIso (ihomHoFunctor_obj_mapHomotopyCategory_pre_app f _) ≪≫
    Functor.isoWhiskerLeft _ (ΘD.objObjPreimageIso F₁) ≪≫ α ≪≫
    Functor.isoWhiskerLeft _ (ΘD.objObjPreimageIso F₂).symm ≪≫
    eqToIso (ihomHoFunctor_obj_mapHomotopyCategory_pre_app f _).symm
  exact ⟨(ΘD.objObjPreimageIso F₁).symm ≪≫ ΘD.mapIso (M.preimageIso (ΘC.preimageIso β)) ≪≫
    ΘD.objObjPreimageIso F₂⟩

/-- Every functor `ho C ⥤ ho (N A)` inverting the classes of `W` is isomorphic to the composite of
`ho f` with a functor `ho D ⥤ ho (N A)`. -/
private lemma exists_nonempty_iso_comp (F : C.HomotopyCategory ⥤ (nerve A).HomotopyCategory)
    (hF : (MorphismProperty.ofHoms fun w : W ↦
      HomotopyCategory.homMk (Edge.mk' (w : C _⦋1⦌))).IsInvertedBy F) :
    ∃ G : D.HomotopyCategory ⥤ (nerve A).HomotopyCategory,
      Nonempty (mapHomotopyCategory f ⋙ G ≅ F) := by
  let ΘC := ihomHoFunctor C (nerve A)
  -- The functor `F` is `ho g` up to isomorphism for a map `g : C ⟶ N A`, which sends `W` to
  -- equivalences since `F` inverts the classes of `W`.
  obtain ⟨v, hv⟩ : ∃ v, ΘC.objPreimage F = HomotopyCategory.mk v :=
    ⟨_, (HomotopyCategory.objEquiv.symm_apply_apply _).symm⟩
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective v
  let e : mapHomotopyCategory g ≅ F :=
    eqToIso (by rw [hv, ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm]) ≪≫ ΘC.objObjPreimageIso F
  have hg : ∀ w ∈ W, ((Edge.mk' w).map g).IsEquivalence := by
    intro w hw
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    exact (MorphismProperty.IsInvertedBy.iff_of_iso _ e).2 hF _ (.mk ⟨w, hw⟩)
  obtain ⟨k, α, hα⟩ := h.exists_factorization_up_to_equivalence g hg
  obtain ⟨i⟩ := HomotopyCategory.nonempty_iso_mk_iff.2 ⟨α, hα⟩
  refine ⟨mapHomotopyCategory k, ⟨eqToIso ?_ ≪≫ ΘC.mapIso i ≪≫ eqToIso ?_ ≪≫ e⟩⟩
  · rw [ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm]
    exact (mapHomotopyCategory_comp f k).symm
  · rw [ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm]

/-- **The homotopy category of a localization.** If `f : C ⟶ D` is a localization of `C` at `W`,
then the induced functor of homotopy categories `ho C ⥤ ho D` is a localization of categories at
the classes of the edges of `W`. -/
theorem isLocalization_mapHomotopyCategory :
    (mapHomotopyCategory f).IsLocalization
      (MorphismProperty.ofHoms fun w : W ↦ HomotopyCategory.homMk (Edge.mk' (w : C _⦋1⦌))) := by
  set W' := MorphismProperty.ofHoms fun w : W ↦ HomotopyCategory.homMk (Edge.mk' (w : C _⦋1⦌))
  have hL : W'.IsInvertedBy (mapHomotopyCategory f) := by
    rintro _ _ _ ⟨w⟩
    rw [mapHomotopyCategory_map_homMk]
    exact h.isIso_homotopyCategoryHomMk_map w w.property
  refine Functor.IsLocalization.of_exists_comp_iso_Q _ W' hL ?_ fun F₁ F₂ ⟨α⟩ ↦ ?_
  · -- Apply `exists_nonempty_iso_comp` to `W'.Q` followed by the inverse of the counit
    -- equivalence `ho (N W'.Localization) ≌ W'.Localization` (`nerveHomotopyCategoryEquiv`).
    let ε := nerveHomotopyCategoryEquiv W'.Localization
    obtain ⟨G, ⟨e⟩⟩ := exists_nonempty_iso_comp h W'.Localization (W'.Q ⋙ ε.inverse)
      (MorphismProperty.IsInvertedBy.of_comp _ _ W'.Q_inverts _)
    exact ⟨G ⋙ ε.functor, ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ε.counitIso ≪≫ Functor.rightUnitor _⟩⟩
  · -- Apply `nonempty_iso_of_nonempty_iso_comp` to `F₁` and `F₂` followed by the inverse of the
    -- counit equivalence `ho (N (ho D)) ≌ ho D` (`nerveHomotopyCategoryEquiv`).
    let ε := nerveHomotopyCategoryEquiv D.HomotopyCategory
    obtain ⟨β⟩ := nonempty_iso_of_nonempty_iso_comp h D.HomotopyCategory
      (F₁ ⋙ ε.inverse) (F₂ ⋙ ε.inverse)
      ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α _ ≪≫ Functor.associator _ _ _⟩
    exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ ε.counitIso.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight β _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ε.counitIso ≪≫ Functor.rightUnitor _⟩

end HomotopyCategory

end IsLocalization

/-- The identity of a simplicial set `D` is a localization of `D` at any set `W` of edges that are
invertible in `ho D`, for instance at the equivalences of a quasicategory `D`
(`SSet.Edge.IsEquivalence.isIso_homotopyCategoryHomMk`). -/
theorem isLocalization_id (W : Set (D _⦋1⦌))
    (hW : ∀ w ∈ W, IsIso (HomotopyCategory.homMk (Edge.mk' w))) :
    IsLocalization (𝟙 D) W := by
  -- The image of an edge under the identity is that edge, by definition.
  have hid : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map (𝟙 D))) := hW
  refine ⟨hid, fun E _ ↦ ?_⟩
  -- Every map out of `D` to a quasicategory sends `W` to equivalences (the edges `(𝟙 D ≫ g)(w)`
  -- and `g(w)` agree by definition), so the full subquasicategory is all of `Fun(D, E)` and
  -- precomposition with the identity is an isomorphism onto it.
  have htop : functorsInverting W E = ⊤ :=
    top_le_iff.1 ((le_fullEnhancedSubcategory_iff _ _).2 fun x _ w hw ↦
      (Edge.isEquivalence_iff_of_edge_eq rfl).1
        (isEquivalence_map_comp W hid (ihomObj₀Equiv _ _ x) w hw))
  have : IsIso (functorsInverting.precomp (𝟙 D) hid E) := by
    have : IsIso (functorsInverting W E).ι := by
      rw [htop]
      exact (Subcomplex.topIso _).isIso_hom
    have : IsIso (functorsInverting.precomp (𝟙 D) hid E ≫ (functorsInverting W E).ι) := by
      rw [functorsInverting.precomp_ι, pre_id, NatTrans.id_app]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (functorsInverting _ E).ι
  exact @QCat.IsCategoricalEquivalence.of_isIso ⟨_, inferInstance⟩ ⟨_, inferInstance⟩ _
    ⟨ObjectProperty.homMk (inv (functorsInverting.precomp (𝟙 D) hid E)), by ext1; simp,
      by ext1; simp⟩

end SSet
