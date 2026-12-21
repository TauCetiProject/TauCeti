/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excision
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Relative
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.Topology.Category.TopPair
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Topology.Closure

/-!
# Excision for relative singular homology

Let `(X, B)` be a topological pair and `A ⊆ X` a subset such that the interiors of `A` and `B`
cover `X`.  The inclusion of pairs `(A, A ∩ B) ⟶ (X, B)` induces an isomorphism on relative
singular homology in every degree, with coefficients in any object of an abelian category with
coproducts (`TopPair.isIso_singularHomologyMap_excisionMap`).  Equivalently, excising a set `Z`
whose closure lies in the interior of `B` does not change relative homology
(`TopPair.isIso_singularHomologyMap_excisionMap_compl`).  In particular, relative homology modulo
the complement of a closed set `K` may be computed in any open neighbourhood `U` of `K`:
`(U, U ∖ K) ⟶ (X, X ∖ K)` induces isomorphisms
(`TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset`). If `s` and `t` are
disjoint closed subsets of `X`, then relative to `s` the union `s ∪ t` has the homology of `t`: the
inclusion `(t, ∅) ⟶ (s ∪ t, s)` induces isomorphisms
(`TopPair.isIso_singularHomologyMap_ofInclusionMap_union_of_disjoint`).

All of these follow from a statement about an arbitrary map of topological pairs `f : P ⟶ P'`
whose map on ambient spaces is an embedding and whose subspace is the full preimage of the subspace
of `P'`: if the ambient space of `P'` has an open cover each of whose members lies in the subspace
of `P'` or in the image of `f`, then `f` induces isomorphisms on relative singular homology
(`TopPair.isIso_singularHomologyMap_of_open_cover`). In particular this holds when `f` is an open
embedding on ambient spaces and the subspace of `P'` is open and covers the complement of the image
of `f` (`TopPair.isIso_singularHomologyMap_of_isOpenEmbedding`), so an open embedding `f : U ⟶ X`
induces isomorphisms `Hₙ(U, f⁻¹ T) ≅ Hₙ(X, T)` for every open `T` whose complement lies in the
image of `f` (`TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding`).

Two intermediate results are available on their own.  The relative small-chain theorem
(`TopPair.isIso_homologyMap_restrictι_smallSingularSubcomplex`) identifies the relative homology
of a topological pair with that of its singular pair restricted to the simplices subordinate to
any open cover of the ambient space.  Under the hypotheses of
`TopPair.isIso_singularHomologyMap_of_open_cover`, the map `f` puts the simplices subordinate to
the pulled-back cover which do not lie in the subspace of `P` in bijection with the simplices
subordinate to the cover which do not lie in the subspace of `P'`
(`TopPair.relativeSimplex_restrictMap_bijective`); this is the form in which the hypotheses on `f`
and the cover enter, and it feeds the complementary-simplex criterion of simplicial excision.

A continuous map `g : X ⟶ Y` carrying `A` into `A'` and `B` into `B'` is a map of excision data:
it induces a map of pairs `TopPair.interPairMap g hA hB : (A, A ∩ B) ⟶ (A', A' ∩ B')`, functorial
in `g`, which together with `TopPair.ofSubsetMap g hB : (X, B) ⟶ (Y, B')` forms a commutative
square with the excision maps (`TopPair.interPairMap_comp_excisionMap`), so the excision
isomorphisms are natural in the data.
More generally, for `A ∩ B ⊆ C` the inclusion `(A, A ∩ B) ⟶ (X, C)` is
`TopPair.interPairMapOfSubset`; for `C = B` it is the excision map.
Compatibility with the connecting morphism of the pair is `TopPair.singularHomologyδ_naturality`
applied to the excision map.

For subsets `A ⊆ X` and `B ⊆ Y`, write `A × Y` and `X × B` for their preimages under the
projections of `X × Y`. The inclusion of pairs `(X × B, A × B) ⟶ (A × Y ∪ X × B, A × Y)` into the
inner pair of the triple `TopPair.prodUnionTripleFst` (`TopPair.prodExcisionFst`) is an excision
when the interiors of `A × Y` and `X × B` cover their union
(`TopPair.isIso_singularHomologyMap_prodExcisionFst`), in particular when `A` and `B` are open
(`TopPair.isIso_singularHomologyMap_prodExcisionFst_of_isOpen`). The excision map
`(A × Y, A × B) ⟶ (A × Y ∪ X × B, X × B)` of a product of pairs (`TopPair.prodExcisionMap`) is an
excision when the interiors of `A × Y` and `X × B` cover their union
(`TopPair.isIso_singularHomologyMap_prodExcisionMap`), in particular when `A` and `B` are open
(`TopPair.isIso_singularHomologyMap_prodExcisionMap_of_isOpen`).

Combined with the long exact sequence of the triple `(X, A, A ∩ B)`, excision shows that when the
interiors of `A` and `B` cover `X`, a morphism into `Hₙ(X, A ∩ B)` is determined by its images in
`Hₙ(X, A)` and `Hₙ(X, B)` (`TopPair.singularHomology_inter_hom_ext`): a morphism vanishing in
`Hₙ(X, A)` comes from `Hₙ(A, A ∩ B)`, which excision identifies with `Hₙ(X, B)`.
By induction on the number of sets, the same holds for finitely many subsets any two of whose
interiors cover `X`: a morphism into `Hₙ(X, ⋂ j, U j)` is determined by its images in the groups
`Hₙ(X, U j)` (`TopPair.singularHomology_iInter_hom_ext`). Dually, a class of `Hₙ(X, U)` vanishing
in `Hₙ(X, U ∪ V)`, for open `U` and `V`, comes from `Hₙ(V, V ∩ U)`
(`TopPair.exists_singularHomologyMap_excisionMap_eq`).

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Theorem 2.20 and Proposition 2.21.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter VII.
-/

public section

noncomputable section

open CategoryTheory Limits Topology

universe w v u

namespace TopPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

section Excision

variable {P P' : TopPair.{w}} (f : P ⟶ P') (hf : IsEmbedding (Hom.fst f))
  (hsnd : ∀ x, Hom.fst f x ∈ Set.range P'.map → x ∈ Set.range P.map)
  {ι : Type*} (U : ι → Set P'.fst) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
  (hUf : ∀ i, U i ⊆ Set.range P'.map ∨ U i ⊆ Set.range (Hom.fst f))

include hsnd in
/-- If the subspace of `P` is the full preimage of the subspace of `P'`, then a map of pairs sends
small simplices not lying in the subspace of `P` to small simplices not lying in the subspace of
`P'`. -/
lemma mem_relativeSimplex_restrictMap_right_app (n : ℕ)
    (x : ((toSSetPair.obj P).restrict
        (P.smallSingularSubcomplex (fun i ↦ Hom.fst f ⁻¹' U i))).RelativeSimplex n) :
    (SSetPair.restrictMap (toSSetPair.map f)
        (smallSingularSubcomplex_le_preimage f U)).right.app _ x.val ∈
      ((toSSetPair.obj P').restrict (P'.smallSingularSubcomplex U)).RelativeSimplex n := by
  intro hx
  obtain ⟨a, ha⟩ := (SSetPair.mem_range_restrict_hom_app_iff _ _ _).mp hx
  have hx' := (P'.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ _).mp
    ⟨a, ha.trans (SSetPair.restrictMap_right_app_coe _ _ x.val)⟩
  refine x.property ((mem_range_restrict_hom_app_iff P _ _).mpr ?_)
  rintro _ ⟨t, rfl⟩
  apply hsnd
  apply hx'
  exact ⟨t, rfl⟩

include hf hsnd hUf in
/-- **Complementary small simplices correspond.** For a map of pairs which is an embedding on
ambient spaces, whose subspace is the full preimage of the subspace of the target, and an open
cover of the target each of whose members lies in the subspace or in the image, the simplices small
for the pulled-back cover not lying in the subspace correspond bijectively to the simplices small
for the cover not lying in the subspace of the target. -/
lemma relativeSimplex_restrictMap_bijective (n : ℕ) :
    Function.Bijective (fun x : ((toSSetPair.obj P).restrict
        (P.smallSingularSubcomplex (fun i ↦ Hom.fst f ⁻¹' U i))).RelativeSimplex n ↦
      (⟨_, mem_relativeSimplex_restrictMap_right_app f hsnd U n x⟩ :
        ((toSSetPair.obj P').restrict (P'.smallSingularSubcomplex U)).RelativeSimplex n)) := by
  have : Mono (Hom.fst f) := (TopCat.mono_iff_injective _).mpr hf.injective
  constructor
  · intro x y hxy
    have h1 := congrArg (fun z : ((toSSetPair.obj P').restrict
        (P'.smallSingularSubcomplex U)).RelativeSimplex n ↦ z.val.val) hxy
    have h2 := (SSetPair.restrictMap_right_app_coe _ _ x.val).symm.trans
      (h1.trans (SSetPair.restrictMap_right_app_coe _ _ y.val))
    exact Subtype.ext (Subtype.ext (injective_of_mono ((TopCat.toSSet.map (Hom.fst f)).app _) h2))
  · intro y
    obtain ⟨i, hi⟩ := (P'.mem_smallSingularSubcomplex_iff U _).mp y.val.property
    have hy : ¬ Set.range (P'.fst.toSSetObjEquiv _ y.val.val) ⊆ Set.range P'.map := fun h ↦
      y.property ((mem_range_restrict_hom_app_iff P' _ _).mpr h)
    -- The simplex lies in a member of the cover, which lies in the image of `f` since the simplex
    -- does not lie in the subspace; as `f` is an embedding, the simplex is induced from `P`.
    have hsub : Set.range (P'.fst.toSSetObjEquiv _ y.val.val) ⊆ Set.range (Hom.fst f) := by
      rcases hUf i with h | h
      · exact (hy (hi.trans h)).elim
      · exact hi.trans h
    obtain ⟨σ, hσ⟩ := (hf.isInducing.mem_range_toSSet_map_app_iff _ _).mpr hsub
    have hσ' : (ConcreteCategory.hom (Hom.fst f)).comp (P.fst.toSSetObjEquiv _ σ) =
        P'.fst.toSSetObjEquiv _ y.val.val := by
      rw [← TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, hσ]
    rw [← hσ', ContinuousMap.coe_comp, Set.range_comp, Set.image_subset_iff] at hi
    have hσS : σ ∈ (P.smallSingularSubcomplex (fun i ↦ Hom.fst f ⁻¹' U i)).obj _ :=
      (P.mem_smallSingularSubcomplex_iff _ _).mpr ⟨i, hi⟩
    refine ⟨⟨⟨σ, hσS⟩, ?_⟩, ?_⟩
    · intro hσA
      have hσA' := (mem_range_restrict_hom_app_iff P _ _).mp hσA
      apply hy
      rw [← hσ', ContinuousMap.coe_comp, Set.range_comp]
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, rfl⟩ := hσA' ha
      exact ⟨Hom.snd f b, Hom.w_apply f b⟩
    · apply Subtype.ext
      apply Subtype.ext
      exact (SSetPair.restrictMap_right_app_coe _ _ _).trans hσ

include hf hsnd hU hcov hUf in
/-- **Excision for relative singular homology.** Let `f : P ⟶ P'` be a map of topological pairs
which is an embedding on ambient spaces and whose subspace is the full preimage of the subspace of
`P'`.  If the ambient space of `P'` has an open cover each of whose members lies in the subspace of
`P'` or in the image of `f`, then `f` induces isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_of_open_cover (n : ℕ) :
    IsIso (TopPair.singularHomologyMap f R n) := by
  have h₁ := isIso_homologyMap_restrictι_smallSingularSubcomplex R P' U hU hcov n
  have h₂ := isIso_homologyMap_restrictι_smallSingularSubcomplex R P
    (fun i ↦ Hom.fst f ⁻¹' U i) (fun i ↦ (hU i).preimage (Hom.fst f).hom.continuous)
    (by rw [← Set.preimage_iUnion, hcov, Set.preimage_univ]) n
  have h₃ : IsIso (SSetPair.homologyMap (SSetPair.restrictMap (toSSetPair.map f)
      (smallSingularSubcomplex_le_preimage f U)) R n) :=
    SSetPair.isIso_homologyMap_of_relativeSimplex_equiv _ R
      (fun m ↦ Equiv.ofBijective _ (relativeSimplex_restrictMap_bijective f hf hsnd U hUf m))
      (fun _ _ ↦ rfl) n
  have hsq := SSetPair.restrictMap_comp_restrictι (toSSetPair.map f)
    (smallSingularSubcomplex_le_preimage f U)
  have : IsIso (SSetPair.homologyMap ((toSSetPair.obj P).restrictι
      (P.smallSingularSubcomplex (fun i ↦ Hom.fst f ⁻¹' U i))) R n ≫
      TopPair.singularHomologyMap f R n) := by
    rw [← SSetPair.homologyMap_comp, ← hsq, SSetPair.homologyMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (SSetPair.homologyMap ((toSSetPair.obj P).restrictι
    (P.smallSingularSubcomplex (fun i ↦ Hom.fst f ⁻¹' U i))) R n) _

end Excision

section Subsets

variable {X : TopCat.{w}} (A B : Set X)

/-- The topological pair `(A, A ∩ B)`, with `A ∩ B` realised as the preimage of `B` in the
subspace `A`. -/
abbrev interPair : TopPair.{w} := ofSubset (X := TopCat.of A) (Subtype.val ⁻¹' B)

/-- The inclusion of pairs `(A, A ∩ B) ⟶ (X, B)`. -/
-- The body is exposed so that the ambient component of the excision maps for different `B` is the
-- same inclusion `A → X` up to unfolding: twisted chains of `(A, A ∩ B)` use the coefficient system
-- pulled back along it, and these must agree for all `B` and with other constructions on `A`.
@[expose]
def excisionMap : interPair A B ⟶ ofSubset B :=
  ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
    (TopCat.ofHom ⟨B.restrictPreimage Subtype.val, continuous_subtypeVal.restrictPreimage⟩)

@[simp]
lemma excisionMap_fst_apply (x : (interPair A B).fst) : Hom.fst (excisionMap A B) x = x.val := (rfl)

lemma excisionMap_snd_apply (x : (interPair A B).snd) :
    (Hom.snd (excisionMap A B) x).val = x.val.val := (rfl)

/-- The excision map is an embedding of ambient spaces. -/
lemma isEmbedding_fst_excisionMap : IsEmbedding (Hom.fst (excisionMap A B)) :=
  IsEmbedding.subtypeVal

/-- The excision map has image `A` on ambient spaces. -/
@[simp]
lemma range_fst_excisionMap : Set.range (Hom.fst (excisionMap A B)) = A :=
  Subtype.range_coe

/-- The subspace `A ∩ B` of `(A, A ∩ B)` is the full preimage of `B` under the excision map. -/
lemma mem_range_map_of_fst_excisionMap_mem (x : (interPair A B).fst)
    (hx : Hom.fst (excisionMap A B) x ∈ Set.range (ofSubset B).map) :
    x ∈ Set.range (interPair A B).map := by
  rw [range_ofSubset_map, excisionMap_fst_apply] at hx
  rw [range_ofSubset_map]
  exact hx

/-- If the interiors of `A` and `B` cover `X`, then each of them lies in the subspace `B` of
`(X, B)` or in the image of the excision map: this is the cover to which the general excision
theorems for maps of pairs are applied. -/
lemma interior_subset_range_or_subset_range_fst_excisionMap (b : Bool) :
    (bif b then interior A else interior B) ⊆ Set.range (ofSubset B).map ∨
      (bif b then interior A else interior B) ⊆ Set.range (Hom.fst (excisionMap A B)) := by
  cases b
  · exact Or.inl (interior_subset.trans (range_ofSubset_map (B := B)).ge)
  · exact Or.inr (interior_subset.trans (range_fst_excisionMap A B).ge)

/-- **Excision.** If the interiors of `A` and `B` cover `X`, the inclusion of pairs
`(A, A ∩ B) ⟶ (X, B)` induces isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_excisionMap (h : interior A ∪ interior B = Set.univ)
    (n : ℕ) : IsIso (TopPair.singularHomologyMap (excisionMap A B) R n) := by
  exact isIso_singularHomologyMap_of_open_cover R (excisionMap A B)
    (isEmbedding_fst_excisionMap A B) (mem_range_map_of_fst_excisionMap_mem A B)
    (fun b : Bool ↦ bif b then interior A else interior B)
    (fun b ↦ by cases b <;> exact isOpen_interior) (Set.union_eq_iUnion.symm.trans h)
    (interior_subset_range_or_subset_range_fst_excisionMap A B) n

/-- **Excision of a set with closure in the interior of the subspace.** If `closure Z ⊆ interior B`,
the inclusion of pairs `(X ∖ Z, B ∖ Z) ⟶ (X, B)` induces isomorphisms on relative singular
homology. -/
theorem isIso_singularHomologyMap_excisionMap_compl (Z : Set X) (h : closure Z ⊆ interior B)
    (n : ℕ) : IsIso (TopPair.singularHomologyMap (excisionMap Zᶜ B) R n) := by
  exact isIso_singularHomologyMap_excisionMap R Zᶜ B
    (TauCeti.interior_compl_union_interior_eq_univ_iff.2 h) n

/-- **Excision onto a neighbourhood of the closure.** If `U` is open and contains the closure of
`K`, the inclusion of pairs `(U, U ∖ K) ⟶ (X, X ∖ K)` induces isomorphisms on relative singular
homology. -/
theorem isIso_singularHomologyMap_excisionMap_of_closure_subset {U K : Set X} (hU : IsOpen U)
    (hKU : closure K ⊆ U) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (excisionMap U Kᶜ) R n) := by
  refine isIso_singularHomologyMap_excisionMap R U Kᶜ ?_ n
  rw [hU.interior_eq, interior_compl]
  exact Set.eq_univ_of_subset (Set.union_subset_union_left _ hKU) (Set.union_compl_self _)

/-- **Excision onto a neighbourhood.** If `U` is open and contains the closed set `K`, the
inclusion of pairs `(U, U ∖ K) ⟶ (X, X ∖ K)` induces isomorphisms on relative singular
homology. -/
theorem isIso_singularHomologyMap_excisionMap_of_isClosed_subset {U K : Set X} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (excisionMap U Kᶜ) R n) :=
  isIso_singularHomologyMap_excisionMap_of_closure_subset R hU (hK.closure_eq.symm ▸ hKU) n

variable {A B} {Y : TopCat.{w}} (g : X ⟶ Y) {A' B' : Set Y}
  (hA : Set.MapsTo g A A') (hB : Set.MapsTo g B B')

/-- A map of excision data: a continuous map `g : X ⟶ Y` carrying `A` into `A'` and `B` into `B'`
induces a map of pairs `(A, A ∩ B) ⟶ (A', A' ∩ B')`. -/
def interPairMap : interPair A B ⟶ interPair A' B' :=
  ofSubsetMap (TopCat.ofHom ⟨hA.restrict, g.hom.continuous.restrict hA⟩)
    (fun _ hx ↦ hB hx)

@[simp]
lemma interPairMap_fst_apply (x : (interPair A B).fst) :
    (Hom.fst (interPairMap g hA hB) x).val = g x.val :=
  congrArg Subtype.val (ofSubsetMap_fst_apply
    (TopCat.ofHom ⟨hA.restrict, g.hom.continuous.restrict hA⟩) (fun _ hx ↦ hB hx) x)

lemma interPairMap_snd_apply (x : (interPair A B).snd) :
    (Hom.snd (interPairMap g hA hB) x).val.val = g x.val.val :=
  congrArg Subtype.val (ofSubsetMap_snd_apply
    (TopCat.ofHom ⟨hA.restrict, g.hom.continuous.restrict hA⟩) (fun _ hx ↦ hB hx) x)

@[simp]
lemma interPairMap_id (hA : Set.MapsTo (𝟙 X) A A) (hB : Set.MapsTo (𝟙 X) B B) :
    interPairMap (𝟙 X) hA hB = 𝟙 (interPair A B) := by
  ext : 2
  · exact Subtype.ext (Subtype.ext (interPairMap_snd_apply _ _ _ _))
  · exact Subtype.ext (interPairMap_fst_apply _ _ _ _)

@[reassoc]
lemma interPairMap_comp {Z : TopCat.{w}} (g' : Y ⟶ Z) {A'' B'' : Set Z}
    (hA' : Set.MapsTo g' A' A'') (hB' : Set.MapsTo g' B' B'')
    (hA'' : Set.MapsTo (g ≫ g') A A'') (hB'' : Set.MapsTo (g ≫ g') B B'') :
    interPairMap (g ≫ g') hA'' hB'' = interPairMap g hA hB ≫ interPairMap g' hA' hB' := by
  ext : 2
  · exact Subtype.ext (Subtype.ext (by
      erw [MorphismProperty.Comma.comp_left, ConcreteCategory.comp_apply, interPairMap_snd_apply,
        interPairMap_snd_apply, interPairMap_snd_apply]
      rfl))
  · exact Subtype.ext (by
      erw [MorphismProperty.Comma.comp_right, ConcreteCategory.comp_apply, interPairMap_fst_apply,
        interPairMap_fst_apply, interPairMap_fst_apply]
      rfl)

/-- For subsets `U` and `B₁ ⊆ B₂` of `X`, the inclusion `(U, U ∩ B₁) ⟶ (U, U ∩ B₂)` is the map of
excision data induced by the identity of `X`. -/
lemma ofSubsetMap_id_eq_interPairMap {U B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    ofSubsetMap (𝟙 (TopCat.of U)) (B := Subtype.val ⁻¹' B₁) (B' := Subtype.val ⁻¹' B₂)
        (fun _ hz ↦ h hz) =
      interPairMap (𝟙 X) (Set.mapsTo_id U) h := by
  ext : 2 <;> rfl

/-- The excision maps are natural in the excision data. -/
@[reassoc]
lemma interPairMap_comp_excisionMap :
    interPairMap g hA hB ≫ excisionMap A' B' = excisionMap A B ≫ ofSubsetMap g hB := by
  ext : 2
  · refine Subtype.ext ?_
    erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact ((excisionMap_snd_apply A' B' _).trans ((interPairMap_snd_apply g hA hB _).trans
      (congrArg g (excisionMap_snd_apply A B _).symm))).trans (ofSubsetMap_snd_apply g hB _).symm
  · exact (interPairMap_fst_apply g hA hB _).trans (ofSubsetMap_fst_apply g hB _).symm

/-- The inclusion of pairs `(A, A ∩ B) ⟶ (X, C)` for `A ∩ B ⊆ C`. For `C = B` it is the excision
map `TopPair.excisionMap A B` (`TopPair.interPairMapOfSubset_eq_excisionMap`). -/
def interPairMapOfSubset {C : Set X} (h : A ∩ B ⊆ C) : interPair A B ⟶ ofSubset C :=
  ofSubsetMap (X := TopCat.of A) (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
    fun x hx ↦ h ⟨x.property, hx⟩

@[simp]
lemma interPairMapOfSubset_fst_apply {C : Set X} (h : A ∩ B ⊆ C) (x : (interPair A B).fst) :
    Hom.fst (interPairMapOfSubset h) x = x.val :=
  ofSubsetMap_fst_apply (X := TopCat.of A) _ _ x

lemma interPairMapOfSubset_snd_apply {C : Set X} (h : A ∩ B ⊆ C) (x : (interPair A B).snd) :
    (Hom.snd (interPairMapOfSubset h) x).val = x.val.val :=
  ofSubsetMap_snd_apply (X := TopCat.of A) _ _ x

lemma interPairMapOfSubset_fst {C : Set X} (h : A ∩ B ⊆ C) :
    Hom.fst (interPairMapOfSubset h) = TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :=
  ofSubsetMap_fst (X := TopCat.of A) _ _

/-- The inclusion `(A, A ∩ B) ⟶ (X, C)` is the map of pairs induced by the inclusion of `A`. -/
lemma interPairMapOfSubset_eq_ofSubsetMap {C : Set X} (h : A ∩ B ⊆ C) :
    interPairMapOfSubset h = ofSubsetMap (X := TopCat.of A)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) fun x hx ↦ h ⟨x.property, hx⟩ :=
  hom_ext_of_fst _ ((interPairMapOfSubset_fst h).trans (ofSubsetMap_fst _ _).symm)

@[simp]
lemma interPairMapOfSubset_eq_excisionMap :
    interPairMapOfSubset (Set.inter_subset_right : A ∩ B ⊆ B) = excisionMap A B :=
  hom_ext_of_fst _ (TopCat.ext fun x ↦
    (interPairMapOfSubset_fst_apply _ x).trans (excisionMap_fst_apply A B x).symm)

/-- Following the inclusion `(A, A ∩ B) ⟶ (X, C)` by the restriction `(X, C) ⟶ (X, C')` is the
inclusion `(A, A ∩ B) ⟶ (X, C')`. -/
@[simp]
lemma interPairMapOfSubset_comp_ofSubsetMap_id {C C' : Set X} (h : A ∩ B ⊆ C)
    (hC : Set.MapsTo (𝟙 X) C C') :
    interPairMapOfSubset h ≫ ofSubsetMap (𝟙 X) hC =
      interPairMapOfSubset (h.trans fun _ hx ↦ hC hx) :=
  ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)

/-- Following the excision map `(A, A ∩ B) ⟶ (X, B)` by the restriction `(X, B) ⟶ (X, C')` is the
inclusion `(A, A ∩ B) ⟶ (X, C')`. -/
@[simp]
lemma excisionMap_comp_ofSubsetMap_id {C' : Set X} (hC : Set.MapsTo (𝟙 X) B C') :
    excisionMap A B ≫ ofSubsetMap (𝟙 X) hC =
      interPairMapOfSubset (Set.inter_subset_right.trans fun _ hx ↦ hC hx) := by
  rw [← interPairMapOfSubset_eq_excisionMap, interPairMapOfSubset_comp_ofSubsetMap_id]

/-- Following the excision map `(A, A ∩ B) ⟶ (X, B)` by the map of pairs `(X, B) ⟶ (Y, B')` of
`g` is the map of pairs of the restriction of `g` to `A`. -/
lemma excisionMap_comp_ofSubsetMap :
    excisionMap A B ≫ ofSubsetMap g hB = ofSubsetMap (X := TopCat.of A)
      (TopCat.ofHom (g.hom.comp ⟨Subtype.val, continuous_subtypeVal⟩)) fun _ hx ↦ hB hx := by
  rw [← interPairMapOfSubset_eq_excisionMap, interPairMapOfSubset_eq_ofSubsetMap]
  exact ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl

omit hA hB in
/-- **Excision is compatible with shrinking the excised set.** Let `U` be open and let
`L₂ ⊆ L₁` with `closure L₁ ⊆ U`. The inclusion `(U, U ∖ L₁) ⟶ (U, U ∖ L₂)` induces isomorphisms on
relative singular homology exactly when `(X, X ∖ L₁) ⟶ (X, X ∖ L₂)` does, since both pairs in `U`
are carried isomorphically to the corresponding pairs in `X` by excision. -/
theorem isIso_singularHomologyMap_ofSubsetMap_compl_iff {U L₁ L₂ : Set X} (hU : IsOpen U)
    (hL₁U : closure L₁ ⊆ U) (h : L₂ ⊆ L₁) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofSubsetMap (𝟙 (TopCat.of U))
        (B := Subtype.val ⁻¹' L₁ᶜ) (B' := Subtype.val ⁻¹' L₂ᶜ)
        fun _ hz ↦ Set.compl_subset_compl.2 h hz) R n) ↔
      IsIso (TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) (Set.compl_subset_compl.2 h)) R n) := by
  have := isIso_singularHomologyMap_excisionMap_of_closure_subset R hU hL₁U n
  have := isIso_singularHomologyMap_excisionMap_of_closure_subset R hU
    ((closure_mono h).trans hL₁U) n
  have hw := congrArg (TopPair.singularHomologyMap · R n)
    (interPairMap_comp_excisionMap (𝟙 X) (Set.mapsTo_id U) (Set.compl_subset_compl.2 h))
  simp only [singularHomologyMap_comp] at hw
  rw [ofSubsetMap_id_eq_interPairMap]
  exact ⟨fun _ ↦ IsIso.of_isIso_fac_left hw.symm, fun _ ↦ IsIso.of_isIso_fac_right hw⟩

end Subsets

section DisjointUnion

variable {X : TopCat.{w}} {s t : Set X}

/-- **Excision of a closed summand.** If `s` and `t` are disjoint closed subsets of `X`, the
inclusion of pairs `(t, ∅) ⟶ (s ∪ t, s)` induces isomorphisms on relative singular homology:
relative to `s`, the union `s ∪ t` has the singular homology of `t`. Both `s` and `t` are open in
`s ∪ t`, so this is the excision of `s` from the pair `(s ∪ t, s)`. -/
theorem isIso_singularHomologyMap_ofInclusionMap_union_of_disjoint (hs : IsClosed s)
    (ht : IsClosed t) (hst : Disjoint s t) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofInclusionMap (Set.empty_subset t)
      (Set.subset_union_left : s ⊆ s ∪ t) (ContinuousMap.inclusion Set.subset_union_right)
      fun _ hx ↦ hx.elim) R n) := by
  refine isIso_singularHomologyMap_of_open_cover R _
    (by rw [ofInclusionMap_fst]; exact IsEmbedding.inclusion Set.subset_union_right) ?_
    (fun b : Bool ↦ bif b then (Subtype.val ⁻¹' t)ᶜ else (Subtype.val ⁻¹' s)ᶜ)
    (fun b ↦ by
      cases b
      · exact (hs.preimage continuous_subtypeVal).isOpen_compl
      · exact (ht.preimage continuous_subtypeVal).isOpen_compl) ?_ (fun b ↦ ?_) n
  · -- No point of `t` lies in `s`.
    rintro (x : t) ⟨(y : s), hy⟩
    have hyx : (y : X) = x :=
      congrArg Subtype.val (hy.trans (ofInclusionMap_fst_apply (ContinuousMap.inclusion _) _ x))
    exact (Set.disjoint_left.1 hst y.property (hyx ▸ x.property)).elim
  · refine Set.eq_univ_of_forall fun (x : ↥(s ∪ t)) ↦ Set.mem_iUnion.2 ?_
    by_cases hx : (x : X) ∈ s
    · exact ⟨true, fun hxt ↦ Set.disjoint_left.1 hst hx hxt⟩
    · exact ⟨false, hx⟩
  · cases b
    · -- A point of `s ∪ t` outside `s` lies in `t`, the image of the inclusion.
      exact Or.inr fun (x : ↥(s ∪ t)) hx ↦ ⟨⟨x, x.property.resolve_left hx⟩,
        ofInclusionMap_fst_apply (ContinuousMap.inclusion _) _ _⟩
    · -- A point of `s ∪ t` outside `t` lies in `s`, the subspace of the pair.
      exact Or.inl fun (x : ↥(s ∪ t)) hx ↦ ⟨⟨x, x.property.resolve_right hx⟩, rfl⟩

end DisjointUnion

section Inter

open TauCeti

variable {X : TopCat.{w}} (U V : Set X)

/-- The triple `(X, U, U ∩ V)`, with `U ∩ V` realised as the preimage of `V` in the subspace `U`,
so that its inner pair is `TopPair.interPair U V`. -/
private abbrev interTriple : TopTriple.{w} :=
  TopTriple.of (B := TopCat.of (Subtype.val ⁻¹' V : Set U)) (A := TopCat.of U) (X := X)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) IsEmbedding.subtypeVal
    IsEmbedding.subtypeVal

/-- The inner pair of `TopPair.interTriple U V` is `TopPair.interPair U V`. -/
private def interPairToInner : interPair U V ⟶ TopTriple.innerPair.obj (interTriple U V) :=
  ofHom (𝟙 _) (𝟙 _) rfl

/-- The outer pair of `TopPair.interTriple U V` is `(X, U)`. -/
private def subsetToOuter : ofSubset U ⟶ TopTriple.outerPair.obj (interTriple U V) :=
  ofHom (𝟙 _) (𝟙 _) rfl

/-- The identification of `(X, U ∩ V)` with the total pair of `TopPair.interTriple U V`. -/
private def interToTotal : ofSubset (U ∩ V) ⟶ TopTriple.totalPair.obj (interTriple U V) :=
  ofHom (𝟙 X) (TopCat.ofHom ⟨fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩, by fun_prop⟩)
      (by ext; rfl)

private instance : IsIso (interToTotal U V) :=
  have : IsIso (Hom.fst (interToTotal U V)) := inferInstanceAs (IsIso (𝟙 X))
  isIso_of_isIso_fst_of_surjective_snd _ fun y ↦ ⟨⟨y.val.val, y.val.property, y.property⟩, rfl⟩

private instance : IsIso (interPairToInner U V) :=
  have : IsIso (Hom.fst (interPairToInner U V)) := inferInstanceAs (IsIso (𝟙 (TopCat.of U)))
  isIso_of_isIso_fst_of_surjective_snd _ fun y ↦ ⟨y, rfl⟩

/-- The map from the total pair `(X, U ∩ V)` of `TopPair.interTriple U V` to the pair `(X, V)`. -/
private def totalToSubset : TopTriple.totalPair.obj (interTriple U V) ⟶ ofSubset V :=
  ofHom (𝟙 X) (TopCat.ofHom ⟨fun y ↦ ⟨y.val.val, y.property⟩, by fun_prop⟩) (by ext; rfl)

private lemma interPairToInner_comp_innerToTotal_comp_totalToSubset :
    interPairToInner U V ≫ TopTriple.innerToTotal.app (interTriple U V) ≫ totalToSubset U V =
      excisionMap U V := by
  ext x : 2
  · refine Subtype.ext (Eq.trans ?_ (excisionMap_snd_apply U V x).symm)
    exact congrArg (fun g ↦ (g x).val.val) (TopTriple.innerToTotal_app_snd (T := interTriple U V))
  · refine Eq.trans ?_ (excisionMap_fst_apply U V x).symm
    exact congrArg (fun g ↦ g x) (TopTriple.innerToTotal_app_fst (T := interTriple U V))

variable {U V}

private lemma interToTotal_comp_totalToOuter (hU : Set.MapsTo (𝟙 X) (U ∩ V) U) :
    interToTotal U V ≫ TopTriple.totalToOuter.app (interTriple U V) =
      ofSubsetMap (𝟙 X) hU ≫ subsetToOuter U V := by
  ext x : 2
  · refine Subtype.ext (Eq.trans ?_ (ofSubsetMap_snd_apply (𝟙 X) hU x).symm)
    exact congrArg (fun g ↦ (g (Hom.snd (interToTotal U V) x)).val)
      (TopTriple.totalToOuter_app_snd (T := interTriple U V))
  · refine Eq.trans ?_ (ofSubsetMap_fst_apply (𝟙 X) hU x).symm
    exact congrArg (fun g ↦ g x) (TopTriple.totalToOuter_app_fst (T := interTriple U V))

private lemma interToTotal_comp_totalToSubset (hV : Set.MapsTo (𝟙 X) (U ∩ V) V) :
    interToTotal U V ≫ totalToSubset U V = ofSubsetMap (𝟙 X) hV := by
  ext x : 2
  · exact Subtype.ext (ofSubsetMap_snd_apply (𝟙 X) hV x).symm
  · exact (ofSubsetMap_fst_apply (𝟙 X) hV x).symm

/-- **Relative homology of `(X, U ∩ V)` is detected on `(X, U)` and `(X, V)`** when the interiors
of `U` and `V` cover `X`: two morphisms into `Hₙ(X, U ∩ V)` agree as soon as their images in
`Hₙ(X, U)` and in `Hₙ(X, V)` agree.  By the long exact sequence of the triple `(X, U, U ∩ V)`, a
morphism vanishing in `Hₙ(X, U)` comes from `Hₙ(U, U ∩ V)`, which excision identifies with
`Hₙ(X, V)`.  As for `TopPair.ofSubsetMap_id`, the inclusions `hU` and `hV` are arguments, so that
the maps of pairs in the hypotheses match those of the caller. -/
theorem singularHomology_inter_hom_ext (h : interior U ∪ interior V = Set.univ)
    (hU : Set.MapsTo (𝟙 X) (U ∩ V) U) (hV : Set.MapsTo (𝟙 X) (U ∩ V) V) (n : ℕ) {M : A}
    {u v : M ⟶ (ofSubset (U ∩ V)).singularHomology R n}
    (hu : u ≫ TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hU) R n =
      v ≫ TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hU) R n)
    (hv : u ≫ TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hV) R n =
      v ≫ TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hV) R n) :
    u = v := by
  let T := interTriple U V
  rw [← sub_eq_zero, ← cancel_mono (TopPair.singularHomologyMap (interToTotal U V) R n), zero_comp]
  set w := (u - v) ≫ TopPair.singularHomologyMap (interToTotal U V) R n with hw
  have hw₁ : w ≫ TopPair.singularHomologyMap (TopTriple.totalToOuter.app T) R n = 0 := by
    rw [hw, Category.assoc, ← singularHomologyMap_comp,
      interToTotal_comp_totalToOuter hU, singularHomologyMap_comp, ← Category.assoc,
      Preadditive.sub_comp, hu, sub_self, zero_comp]
  have hw₂ : w ≫ TopPair.singularHomologyMap (totalToSubset U V) R n = 0 := by
    rw [hw, Category.assoc, ← singularHomologyMap_comp,
      interToTotal_comp_totalToSubset hV, Preadditive.sub_comp, hv, sub_self]
  -- The map `Hₙ(U, U ∩ V) ⟶ Hₙ(X, U ∩ V)` followed by `Hₙ(X, U ∩ V) ⟶ Hₙ(X, V)` is excision.
  have hiso : IsIso (TopPair.singularHomologyMap (TopTriple.innerToTotal.app T) R n ≫
      TopPair.singularHomologyMap (totalToSubset U V) R n) := by
    have := isIso_singularHomologyMap_excisionMap R U V h n
    rw [← interPairToInner_comp_innerToTotal_comp_totalToSubset, singularHomologyMap_comp,
      singularHomologyMap_comp] at this
    exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap (interPairToInner U V) R n) _
  have := mono_of_mono (TopPair.singularHomologyMap (TopTriple.innerToTotal.app T) R n)
    (TopPair.singularHomologyMap (totalToSubset U V) R n)
  obtain ⟨l, hl⟩ := (T.singularHomology_exact_total R n).lift' w hw₁
  have hl₀ : l = 0 := by
    rw [← cancel_mono (TopPair.singularHomologyMap (TopTriple.innerToTotal.app T) R n ≫
      TopPair.singularHomologyMap (totalToSubset U V) R n), zero_comp, ← Category.assoc]
    exact hl ▸ hw₂
  rw [← hl, hl₀, zero_comp]

/-- The induction behind `TopPair.singularHomology_iInter_hom_ext`, over the finite set `s` of
indices of the subsets intersected. -/
private theorem singularHomology_biInter_hom_ext {ι : Type*} {U : ι → Set X}
    (hU : Pairwise fun j k ↦ interior (U j) ∪ interior (U k) = Set.univ) (s : Finset ι)
    {W : Set X} (hW : W = ⋂ j ∈ s, U j) (n : ℕ) {M : A}
    {u v : M ⟶ (ofSubset W).singularHomology R n}
    (h : ∀ j ∈ s, ∀ hj : Set.MapsTo (𝟙 X) W (U j),
      u ≫ TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hj) R n =
        v ≫ TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hj) R n) :
    u = v := by
  classical
  induction s using Finset.induction_on generalizing W u v with
  | empty =>
    -- The intersection of no sets is everything, and `(X, X)` has no relative homology.
    subst hW
    refine (isZero_singularHomology_of_surjective_map _ R (Set.range_eq_univ.1 ?_) n).eq_of_tgt u v
    rw [range_ofSubset_map]
    ext
    exact ⟨fun _ ↦ trivial, fun _ ↦ by simp⟩
  | insert a s ha ih =>
    obtain rfl : W = U a ∩ ⋂ j ∈ s, U j := by rw [hW, Finset.set_biInter_insert]
    refine singularHomology_inter_hom_ext R ?_ (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2) n
      (h a (Finset.mem_insert_self a s) _) ?_
    · -- A point outside the interior of `U a` lies in the interior of every other `U j`.
      refine Set.eq_univ_of_forall fun x ↦ (em (x ∈ interior (U a))).imp id fun hx ↦ ?_
      rw [Finset.interior_iInter, Set.mem_iInter₂]
      intro j hj
      exact ((hU (i := j) (j := a) fun hja ↦ ha (hja ▸ hj)).ge (Set.mem_univ x)).resolve_right hx
    · refine ih rfl fun j hj hj' ↦ ?_
      have hV : Set.MapsTo (𝟙 X) (U a ∩ ⋂ j ∈ s, U j) (⋂ j ∈ s, U j) := fun _ hx ↦ hx.2
      rw [Category.assoc, Category.assoc, ← singularHomologyMap_comp,
        ofSubsetMap_comp_ofSubsetMap_of_comp_eq hV hj' (fun x hx ↦ hj' (hV hx))
          (Category.comp_id _)]
      exact h j (Finset.mem_insert_of_mem hj) _

/-- **Relative homology modulo a finite intersection is detected on the members.** Let `U j`, for
`j` in a finite type, be subsets of a space `X` such that the interiors of any two of them cover
`X`, and let `W = ⋂ j, U j`. Two morphisms into `Hₙ(X, W)` agree as soon as their images in every
`Hₙ(X, U j)` agree. For two sets this is `TopPair.singularHomology_inter_hom_ext`. The
intersection `W` is an argument with `hW : W = ⋂ j, U j`, and `h` quantifies over the inclusion
proofs, so that the maps of pairs in the hypotheses match those of the caller. -/
theorem singularHomology_iInter_hom_ext {ι : Type*} [Finite ι] {U : ι → Set X}
    (hU : Pairwise fun j k ↦ interior (U j) ∪ interior (U k) = Set.univ) {W : Set X}
    (hW : W = ⋂ j, U j) (n : ℕ) {M : A} {u v : M ⟶ (ofSubset W).singularHomology R n}
    (h : ∀ j (hj : Set.MapsTo (𝟙 X) W (U j)),
      u ≫ TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hj) R n =
        v ≫ TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hj) R n) :
    u = v := by
  have := Fintype.ofFinite ι
  exact singularHomology_biInter_hom_ext R hU Finset.univ (by simpa using hW) n
    fun j _ hj ↦ h j hj

end Inter

section Prod

variable {X Y : TopCat.{w}} (A : Set X) (B : Set Y)

open MonoidalCategory

/-- The triple `(X × Y, A × Y ∪ X × B, A × Y)`, with `A × Y` and `X × B` the preimages of `A` and
`B` under the projections. -/
abbrev prodUnionTripleFst : TauCeti.TopTriple.{w} :=
  TauCeti.TopTriple.ofSubset (X := X ⊗ Y)
    (A := CartesianMonoidalCategory.fst X Y ⁻¹' A ∪ CartesianMonoidalCategory.snd X Y ⁻¹' B)
    (B := CartesianMonoidalCategory.fst X Y ⁻¹' A) Set.subset_union_left

/-- The triple `(X × Y, A × Y ∪ X × B, X × B)`, with `A × Y` and `X × B` the preimages of `A` and
`B` under the projections. -/
abbrev prodUnionTripleSnd : TauCeti.TopTriple.{w} :=
  TauCeti.TopTriple.ofSubset (X := X ⊗ Y)
    (A := CartesianMonoidalCategory.fst X Y ⁻¹' A ∪ CartesianMonoidalCategory.snd X Y ⁻¹' B)
    (B := CartesianMonoidalCategory.snd X Y ⁻¹' B) Set.subset_union_right

/-- The inclusion of pairs `(X × B, A × B) ⟶ (A × Y ∪ X × B, A × Y)` into the inner pair of
`TopPair.prodUnionTripleFst`, an excision when the interiors of `A × Y` and `X × B` cover their
union (`TopPair.isIso_singularHomologyMap_prodExcisionFst`). -/
def prodExcisionFst :
    ofSubset (CartesianMonoidalCategory.fst X (ofSubset B).snd ⁻¹' A) ⟶
      TauCeti.TopTriple.innerPair.obj (prodUnionTripleFst A B) :=
  ofHom (TopCat.ofHom ⟨fun p ↦ ⟨(p.1, p.2.val), Or.inr p.2.property⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨(CartesianMonoidalCategory.fst X _ p.val,
      (CartesianMonoidalCategory.snd X (ofSubset B).snd p.val).val), p.property⟩, by fun_prop⟩)
    (by ext; rfl)

/-- On ambient spaces, `TopPair.prodExcisionFst` is the inclusion `X × B ⟶ A × Y ∪ X × B`. -/
theorem prodExcisionFst_fst :
    Hom.fst (prodExcisionFst A B) =
      TopCat.ofHom ⟨fun p ↦ ⟨(p.1, p.2.val), Or.inr p.2.property⟩, by fun_prop⟩ :=
  (rfl)

theorem prodExcisionFst_fst_apply (p : X × B) :
    Hom.fst (prodExcisionFst A B) p = ⟨(p.1, p.2.val), Or.inr p.2.property⟩ :=
  (rfl)

/-- On subspaces, `TopPair.prodExcisionFst` is the inclusion `A × B ⟶ A × Y`. -/
theorem prodExcisionFst_snd :
    Hom.snd (prodExcisionFst A B) =
      TopCat.ofHom ⟨fun p ↦ ⟨(CartesianMonoidalCategory.fst X _ p.val,
        (CartesianMonoidalCategory.snd X (ofSubset B).snd p.val).val), p.property⟩, by fun_prop⟩ :=
  (rfl)

theorem prodExcisionFst_snd_apply
    (p : CartesianMonoidalCategory.fst X (ofSubset B).snd ⁻¹' A) :
    Hom.snd (prodExcisionFst A B) p = ⟨(p.val.1, p.val.2.val), p.property⟩ :=
  (rfl)

/-- The isomorphism of pairs `(X × B, A × B) ≅ (B × X, B × A)` exchanging the factors, the source
of `TopPair.prodExcisionMap` for the pairs `(Y, B)` and `(X, A)`. -/
private def prodExcisionFstSwap :
    ofSubset (CartesianMonoidalCategory.fst X (ofSubset B).snd ⁻¹' A) ⟶
      (ofSubset A).prodLeft (ofSubset B).snd :=
  ofHom (TopCat.isoOfHomeo (Homeomorph.prodComm X (ofSubset B).snd)).hom
    (TopCat.ofHom ⟨fun p ↦ (CartesianMonoidalCategory.snd X (ofSubset B).snd p.val,
      ⟨CartesianMonoidalCategory.fst X _ p.val, p.property⟩), by fun_prop⟩) (by ext; rfl)

private instance : IsIso (prodExcisionFstSwap A B) := by
  have : IsIso (Hom.fst (prodExcisionFstSwap A B)) :=
    inferInstanceAs (IsIso (TopCat.isoOfHomeo _).hom)
  exact isIso_of_isIso_fst_of_surjective_snd _ fun y ↦ ⟨⟨(y.2.val, y.1), y.2.property⟩, rfl⟩

/-- The homeomorphism `B × X ∪ Y × A ≃ₜ A × Y ∪ X × B` exchanging the factors. -/
private def prodSubspaceSwap :
    (ofSubset B).prodSubspace (ofSubset A) ≃ₜ
      ↥(CartesianMonoidalCategory.fst X Y ⁻¹' A ∪ CartesianMonoidalCategory.snd X Y ⁻¹' B) :=
  (Homeomorph.prodComm Y X).subtype fun p ↦ by
    -- Both sides say that the first coordinate lies in `B` or the second lies in `A`.
    rw [prodSubspace, range_ofSubset_map, range_ofSubset_map]
    exact Or.comm

/-- The isomorphism of pairs `(B × X ∪ Y × A, Y × A) ≅ (A × Y ∪ X × B, A × Y)` exchanging the
factors, from the target of `TopPair.prodExcisionMap` for the pairs `(Y, B)` and `(X, A)` to the
inner pair of `TopPair.prodUnionTripleFst`. -/
private def prodExcisionPairSwap :
    (ofSubset B).prodExcisionPair (ofSubset A) ⟶
      TauCeti.TopTriple.innerPair.obj (prodUnionTripleFst A B) :=
  ofHom (TopCat.isoOfHomeo (prodSubspaceSwap A B)).hom
    (TopCat.ofHom ⟨fun p ↦ ⟨(p.2.val, p.1), p.2.property⟩, by fun_prop⟩) (by
      ext x
      refine Subtype.ext ?_
      exact (congrArg Prod.swap ((ofSubset B).coe_prodSubspaceInr_apply (ofSubset A) x)).symm)

private instance : IsIso (prodExcisionPairSwap A B) := by
  have : IsIso (Hom.fst (prodExcisionPairSwap A B)) :=
    inferInstanceAs (IsIso (TopCat.isoOfHomeo _).hom)
  exact isIso_of_isIso_fst_of_surjective_snd _ fun y ↦ ⟨(y.val.2, ⟨y.val.1, y.property⟩), rfl⟩

/-- `TopPair.prodExcisionFst` is `TopPair.prodExcisionMap` for the pairs `(Y, B)` and `(X, A)`, read
through the isomorphisms exchanging the factors. -/
private theorem prodExcisionFstSwap_comp_prodExcisionMap_comp_prodExcisionPairSwap :
    prodExcisionFstSwap A B ≫ (ofSubset B).prodExcisionMap (ofSubset A) ≫
      prodExcisionPairSwap A B = prodExcisionFst A B :=
  hom_ext_of_fst _ (by
    ext x
    rw [Hom.fst_comp, Hom.fst_comp, prodExcisionMap_fst]
    exact Subtype.ext (congrArg Prod.swap ((ofSubset B).coe_prodSubspaceInl_apply (ofSubset A) _)))

variable (P Q : TopPair.{w})

/-- **Excision for a product of pairs.** For pairs `P = (X, A)` and `Q = (Y, B)`, if the interiors
of `A × Y` and `X × B` in `A × Y ∪ X × B` cover it, then the excision map of pairs
`(A × Y, A × B) ⟶ (A × Y ∪ X × B, X × B)` (`TopPair.prodExcisionMap`) induces isomorphisms on
relative singular homology. -/
theorem isIso_singularHomologyMap_prodExcisionMap
    (h : interior ((↑) ⁻¹' (CartesianMonoidalCategory.fst P.fst Q.fst ⁻¹' Set.range P.map) :
        Set (P.prodSubspace Q)) ∪
      interior ((↑) ⁻¹' (CartesianMonoidalCategory.snd P.fst Q.fst ⁻¹' Set.range Q.map) :
        Set (P.prodSubspace Q)) = Set.univ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (P.prodExcisionMap Q) R n) := by
  refine isIso_singularHomologyMap_of_open_cover R (P.prodExcisionMap Q)
    (by rw [prodExcisionMap_fst]; exact P.isEmbedding_prodSubspaceInl Q) ?_ _ (fun b ↦ ?_)
    (Set.union_eq_iUnion.symm.trans h) (fun b ↦ ?_) n
  · -- A point `(a, y)` of `A × Y` lying in `X × B` lies in `A × B`.
    rintro ⟨a, y⟩ ⟨⟨x, b⟩, hxb⟩
    rw [prodExcisionMap_fst] at hxb
    -- In `X × Y`, `hxb` says `(x, Q.map b) = (P.map a, y)`; compare second coordinates.
    have hy : Q.map b = y := congrArg Prod.snd ((P.coe_prodSubspaceInr_apply Q _).symm.trans
      ((congrArg Subtype.val hxb).trans (P.coe_prodSubspaceInl_apply Q _)))
    exact ⟨(a, b), Prod.ext rfl hy⟩
  · cases b <;> exact isOpen_interior
  · cases b
    · -- Points with second coordinate in `B` lie in `X × B`.
      refine Or.inl fun x hx ↦ ?_
      obtain ⟨b, hb⟩ := interior_subset hx
      exact ⟨(x.val.1, b), Subtype.ext ((P.coe_prodSubspaceInr_apply Q _).trans (Prod.ext rfl hb))⟩
    · -- Points with first coordinate in `A` lie in `A × Y`.
      refine Or.inr fun x hx ↦ ?_
      obtain ⟨a, ha⟩ := interior_subset hx
      rw [prodExcisionMap_fst]
      exact ⟨(a, x.val.2), Subtype.ext ((P.coe_prodSubspaceInl_apply Q _).trans (Prod.ext ha rfl))⟩

/-- **Excision for a product of open pairs.** For pairs `P = (X, A)` and `Q = (Y, B)` with `A` open
in `X` and `B` open in `Y`, the excision map of pairs `(A × Y, A × B) ⟶ (A × Y ∪ X × B, X × B)`
(`TopPair.prodExcisionMap`) induces isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_prodExcisionMap_of_isOpen (hA : IsOpen (Set.range P.map))
    (hB : IsOpen (Set.range Q.map)) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (P.prodExcisionMap Q) R n) := by
  refine isIso_singularHomologyMap_prodExcisionMap R P Q ?_ n
  rw [(TopCat.isOpen_subtypeVal_preimage_preimage_fst_union hA).interior_eq,
    (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union hB).interior_eq]
  exact Set.eq_univ_of_forall fun x ↦ x.property

variable {A B} in
/-- **Excision onto `X × B`**: if the interiors of `A × Y` and `X × B` in `A × Y ∪ X × B` cover it,
then the inclusion of pairs `(X × B, A × B) ⟶ (A × Y ∪ X × B, A × Y)` induces isomorphisms on
relative singular homology. Up to exchanging the factors, it is the excision map
`TopPair.prodExcisionMap` of `(Y, B)` and `(X, A)`. -/
theorem isIso_singularHomologyMap_prodExcisionFst
    (h : interior ((↑) ⁻¹' (CartesianMonoidalCategory.fst X Y ⁻¹' A) :
        Set ↥(CartesianMonoidalCategory.fst X Y ⁻¹' A ∪ CartesianMonoidalCategory.snd X Y ⁻¹' B)) ∪
      interior ((↑) ⁻¹' (CartesianMonoidalCategory.snd X Y ⁻¹' B) :
        Set ↥(CartesianMonoidalCategory.fst X Y ⁻¹' A ∪ CartesianMonoidalCategory.snd X Y ⁻¹' B)) =
        Set.univ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (prodExcisionFst A B) R n) := by
  have := isIso_singularHomologyMap_prodExcisionMap R (ofSubset B) (ofSubset A) (by
    -- Exchanging the factors carries the cover of `A × Y ∪ X × B` to that of `B × X ∪ Y × A`.
    refine Set.eq_univ_of_forall fun p ↦ ?_
    rcases h ▸ Set.mem_univ (prodSubspaceSwap A B p) with hp | hp <;>
      rw [← Set.mem_preimage, Homeomorph.preimage_interior] at hp
    -- A point of `B × X ∪ Y × A` whose swap lies over `B` (respectively `A`) has its first
    -- (respectively second) coordinate in the range of the inclusion of `B` (respectively `A`).
    · refine Or.inr (interior_mono ?_ hp)
      exact fun q hq ↦ ⟨⟨_, hq⟩, rfl⟩
    · refine Or.inl (interior_mono ?_ hp)
      exact fun q hq ↦ ⟨⟨_, hq⟩, rfl⟩) n
  have := (singularHomologyMapIso R (asIso (prodExcisionFstSwap A B)) n).isIso_hom
  have := (singularHomologyMapIso R (asIso (prodExcisionPairSwap A B)) n).isIso_hom
  rw [← prodExcisionFstSwap_comp_prodExcisionMap_comp_prodExcisionPairSwap,
    singularHomologyMap_comp, singularHomologyMap_comp]
  infer_instance

variable {A B} in
/-- **Excision onto `X × B` for open sets**: for open `A` and `B`, the inclusion of pairs
`(X × B, A × B) ⟶ (A × Y ∪ X × B, A × Y)` induces isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_prodExcisionFst_of_isOpen (hA : IsOpen A) (hB : IsOpen B)
    (n : ℕ) : IsIso (TopPair.singularHomologyMap (prodExcisionFst A B) R n) := by
  refine isIso_singularHomologyMap_prodExcisionFst R ?_ n
  rw [(TopCat.isOpen_subtypeVal_preimage_preimage_fst_union hA).interior_eq,
    (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union hB).interior_eq]
  exact Set.eq_univ_of_forall fun x ↦ x.property

end Prod

section OpenEmbedding

/-- **Excision along an open embedding.** Let `f : P ⟶ Q` be a map of pairs which is an open
embedding on ambient spaces, with image `A`, and whose subspace is the full preimage of the
subspace of `Q`. If the subspace `B` of `Q` is open and `A ∪ B` is the ambient space of `Q`, then
`f` induces isomorphisms on relative singular homology: `A` and `B` are an open cover as in
`TopPair.isIso_singularHomologyMap_of_open_cover`. -/
theorem isIso_singularHomologyMap_of_isOpenEmbedding {P Q : TopPair.{w}} (f : P ⟶ Q)
    (hf : IsOpenEmbedding (Hom.fst f))
    (hsnd : ∀ x, Hom.fst f x ∈ Set.range Q.map → x ∈ Set.range P.map)
    (hB : IsOpen (Set.range Q.map))
    (hcov : Set.range (Hom.fst f) ∪ Set.range Q.map = Set.univ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap f R n) :=
  isIso_singularHomologyMap_of_open_cover R f hf.isEmbedding hsnd
    (fun b ↦ cond b (Set.range (Hom.fst f)) (Set.range Q.map))
    (Bool.forall_bool.2 ⟨hB, hf.isOpen_range⟩) (Set.union_eq_iUnion.symm.trans hcov)
    (Bool.forall_bool.2 ⟨Or.inl subset_rfl, Or.inr subset_rfl⟩) n

/-- **Excision along an open embedding.** Let `f : U ⟶ X` be an open embedding, `T ⊆ X` an open
set whose complement lies in the image of `f`, and `S ⊆ U` the preimage of `T`. Then the map of
pairs `(U, S) ⟶ (X, T)` induced by `f` is an isomorphism `Hₙ(U, S) ≅ Hₙ(X, T)` on relative
singular homology: the complement of `T` is excised to its preimage in the open set `f(U)`. -/
theorem isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding {U X : TopCat.{w}}
    {f : U ⟶ X} (hf : IsOpenEmbedding f) {S : Set U} {T : Set X} (hST : Set.MapsTo f S T)
    (hTS : f ⁻¹' T ⊆ S) (hT : IsOpen T) (hTf : Tᶜ ⊆ Set.range f) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofSubsetMap f hST) R n) := by
  refine isIso_singularHomologyMap_of_isOpenEmbedding R _ (by rwa [ofSubsetMap_fst])
    (fun x hx ↦ ?_) ?_ ?_ n
  · rw [ofSubsetMap_fst_apply, range_ofSubset_map] at hx
    rw [range_ofSubset_map]
    exact hTS hx
  · rwa [range_ofSubset_map]
  · rw [ofSubsetMap_fst, range_ofSubset_map, Set.union_comm, ← Set.compl_subset_iff_union]
    exact hTf

end OpenEmbedding

section Union

open TauCeti

variable {Λ : Type*} [Ring Λ] (R : ModuleCat.{w} Λ) {X : TopCat.{w}} {U V : Set X}

/-- The inclusion of pairs `(V, V ∩ U) ⟶ (U ∪ V, U)`, into the inner pair of the triple
`(X, U ∪ V, U)`. -/
private def interPairToUnion (h : U ⊆ U ∪ V) :
    interPair V U ⟶ TopTriple.innerPair.obj (TopTriple.ofSubset h) :=
  ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x.val, Or.inr x.property⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.val.val, x.property⟩, by fun_prop⟩) (by ext; rfl)

private lemma interPairToUnion_comp_innerToTotal (h : U ⊆ U ∪ V) :
    interPairToUnion h ≫ TopTriple.innerToTotal.app (TopTriple.ofSubset h) = excisionMap V U := by
  ext x : 2
  · exact Subtype.ext (excisionMap_snd_apply V U x).symm
  · exact (excisionMap_fst_apply V U x).symm

/-- **A class vanishing modulo a larger open set comes from the excised pair.** For open subsets
`U` and `V` of `X`, a class of `Hₙ(X, U)` whose image in `Hₙ(X, U ∪ V)` vanishes is the image of
a class of `Hₙ(V, V ∩ U)` under the excision map `(V, V ∩ U) ⟶ (X, U)`. By the long exact
sequence of the triple `(X, U ∪ V, U)` it comes from `Hₙ(U ∪ V, U)`, which excision identifies with
`Hₙ(V, V ∩ U)`. As for `TopPair.singularHomology_inter_hom_ext`, the inclusion `h` is an argument,
so that the map of pairs in the hypothesis matches that of the caller. -/
theorem exists_singularHomologyMap_excisionMap_eq (hU : IsOpen U) (hV : IsOpen V)
    (h : Set.MapsTo (𝟙 X) U (U ∪ V)) (n : ℕ)
    {y : ((ofSubset U).singularHomology R n : ModuleCat.{w} Λ)}
    (hy : (TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) h) R n).hom y = 0) :
    ∃ z : ((interPair V U).singularHomology R n : ModuleCat.{w} Λ),
      (TopPair.singularHomologyMap (excisionMap V U) R n).hom z = y := by
  have hUV : U ⊆ U ∪ V := Set.subset_union_left
  let T := TopTriple.ofSubset hUV
  -- The inclusion `(V, V ∩ U) ⟶ (U ∪ V, U)` is an excision: `U ∪ V` is covered by the open sets
  -- over `U` and over `V`.
  have hexc : IsIso (TopPair.singularHomologyMap (interPairToUnion hUV) R n) :=
    isIso_singularHomologyMap_of_open_cover R (interPairToUnion hUV)
      ((IsEmbedding.subtypeVal.of_comp_iff
        (f := fun x : V ↦ (⟨x.val, Or.inr x.property⟩ : ↥(U ∪ V)))).1
        IsEmbedding.subtypeVal)
      (fun x ⟨u, hu⟩ ↦
        ⟨⟨x, Set.mem_preimage.2 ((congrArg Subtype.val hu : u.val = x.val) ▸ u.property)⟩, rfl⟩)
      (fun b : Bool ↦ bif b then (Subtype.val ⁻¹' U : Set ↥(U ∪ V)) else Subtype.val ⁻¹' V)
      (fun b ↦ by cases b <;> exact continuous_subtypeVal.isOpen_preimage _ ‹_›)
      (Set.eq_univ_of_forall fun x ↦ by
        rcases x.property with hx | hx
        · exact Set.mem_iUnion.2 ⟨true, hx⟩
        · exact Set.mem_iUnion.2 ⟨false, hx⟩)
      (fun b ↦ by
        cases b
        · exact Or.inr fun x hx ↦ ⟨⟨x.val, hx⟩, rfl⟩
        · exact Or.inl fun x hx ↦ ⟨⟨x.val, hx⟩, rfl⟩) n
  -- By exactness of the triple at `Hₙ(X, U)`, `y` comes from `Hₙ(U ∪ V, U)`.
  have hy' : (TopPair.singularHomologyMap (TopTriple.totalToOuter.app T) R n).hom y = 0 := by
    rw [TopTriple.totalToOuter_app_ofSubset]
    exact hy
  obtain ⟨y₁, hy₁⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (T.singularHomology_exact_total R n) y hy'
  have key : TopPair.singularHomologyMap (excisionMap V U) R n =
      TopPair.singularHomologyMap (interPairToUnion hUV) R n ≫
        TopPair.singularHomologyMap (TopTriple.innerToTotal.app T) R n := by
    rw [← singularHomologyMap_comp, interPairToUnion_comp_innerToTotal]
    -- The two sides differ only in the target pair, `(X, U)` or the total pair of the triple,
    -- which agree definitionally.
    rfl
  refine ⟨(inv (TopPair.singularHomologyMap (interPairToUnion hUV) R n)).hom y₁, ?_⟩
  rw [key]
  -- A composite in `ModuleCat` is applied by applying its factors in turn.
  refine (congrArg (TopPair.singularHomologyMap (TopTriple.innerToTotal.app T) R n).hom ?_).trans
    hy₁
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id _) y₁

end Union

end TopPair
