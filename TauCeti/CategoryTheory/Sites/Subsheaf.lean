/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.JointlySurjective
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import TauCeti.CategoryTheory.Subfunctor.Image
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Membership and images of subsheaves

For a subfunctor `G` of a presheaf `F`, Mathlib defines the sieve `G.sieveOfSection s` of arrows
along which a section `s` lands in `G`, and the sheafification `G.sheafify J` as the sections whose
sieve covers. This file records both definitions as membership lemmas, together with membership
in the sieve of a section in a supremum of subfunctors. When both `F` and `G` are sheaves,
membership in `G` can be checked after restricting along a covering singleton. For a subcanonical
topology, a subfunctor of a sheaf whose inclusion is relatively representable is a sheaf.

For a family of morphisms of presheaves `φ i : P i ⟶ F`, the union of the images is locally all of
`F` if and only if every section of `F` lifts to the family on a covering sieve, and if and only if
the family is jointly epimorphic for morphisms from `F` to sheaves. The last statement assumes that
sheafification exists and inverts exactly the locally bijective morphisms.

Given a functor `S : C ⥤ Type t` and sets `U T x ⊆ S.obj (unop T)` for the sections `x` of `F` over
`T` that pull back exactly along all arrows, the sections with `U T x = univ` form a subfunctor. Its
sieve of a section `x` consists of the maps `f` such that the range of `S.map f` lies in `U T x`.
When `F` is a sheaf and the covering sieves are jointly surjective after applying `S`, it is a
subsheaf.

Passing to the image of a sheaf morphism preserves its kernel pair.

## Main results

* `CategoryTheory.Subfunctor.sheafify_iSup_range_eq_top_iff_exists_sieve` and
  `CategoryTheory.Subfunctor.sheafify_iSup_range_eq_top_iff_hom_ext`: the two descriptions of the
  families of morphisms of presheaves whose images locally cover the target.
* `CategoryTheory.Subfunctor.isSheaf_of_relativelyRepresentable_ι`: subfunctors of a sheaf with
  relatively representable inclusion are sheaves.
* `CategoryTheory.Subfunctor.mem_obj_of_sieveOfSection_mem`: a section of a separated presheaf which
  is locally in a subsheaf is in the subsheaf.
* `CategoryTheory.Subfunctor.preimage_comp_eq_preimage_comp_iff`: inverse images of a subsheaf under
  two morphisms can be compared after composing with a locally surjective morphism.
* `CategoryTheory.Subfunctor.ofEqUniv`: the subfunctor of the sections `x` with
  `U T x = univ`.
* `CategoryTheory.Subfunctor.mem_ofEqUniv_iff`: membership in this subfunctor.
* `CategoryTheory.Subfunctor.mem_sieveOfSection_ofEqUniv_iff`: the sieve of a section `x`
  consists of the maps `f` such that the range of `S.map f` lies in `U T x`.
* `CategoryTheory.Subfunctor.isSheaf_ofEqUniv`: the subfunctor is a subsheaf when `F` is a sheaf
  and the covering sieves are jointly surjective after applying `S`.

For a presheaf with natural evaluations on points, `CategoryTheory.Subfunctor.sectionsInSubset`
restricts to sections whose evaluations land in a fixed subset. If the presheaf is a sheaf and
covering sieves are jointly surjective on points,
`CategoryTheory.Subfunctor.isSheaf_sectionsInSubset`
shows that this restriction is a sheaf. The equivalence
`CategoryTheory.Subfunctor.sectionsInSubsetHomEquiv` describes maps into the restriction
without any sheaf hypothesis. The membership test is
`CategoryTheory.Subfunctor.mem_sectionsInSubset_iff`. The two directions are described by
`CategoryTheory.Subfunctor.sectionsInSubsetHomEquiv_apply_coe` and
`CategoryTheory.Subfunctor.sectionsInSubsetHomEquiv_symm_apply_ι`.

-/

public section

open Opposite

universe w v u t

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} (G : Subfunctor F)

/-- An arrow lies in the sieve of a section `s` iff `s` restricts along it into `G`. -/
theorem mem_sieveOfSection_iff {U : Cᵒᵖ} (s : F.obj U) {V : C} (f : V ⟶ Opposite.unop U) :
    G.sieveOfSection s f ↔ F.map f.op s ∈ G.obj (Opposite.op V) :=
  Iff.rfl

/-- An arrow lies in the sieve of a section `s` in a supremum of subfunctors iff `s` restricts along
it into one of them. -/
theorem mem_sieveOfSection_iSup_iff {ι : Sort*} {U : ι → Subfunctor F} {W : Cᵒᵖ} (s : F.obj W)
    {V : C} (f : V ⟶ Opposite.unop W) :
    (⨆ i, U i).sieveOfSection s f ↔ ∃ i, F.map f.op s ∈ (U i).obj (Opposite.op V) := by
  rw [mem_sieveOfSection_iff, iSup_obj, Set.mem_iUnion]

/-- A section lies in the sheafification of `G` iff its sieve in `G` is a covering sieve. -/
theorem mem_sheafify_iff (J : GrothendieckTopology C) {U : Cᵒᵖ} (s : F.obj U) :
    s ∈ (G.sheafify J).obj U ↔ G.sieveOfSection s ∈ J (Opposite.unop U) :=
  Iff.rfl

/-- The union of the images of a family of morphisms of presheaves `φ i : P i ⟶ F` is locally all
of `F` if and only if every section of `F` lifts to the family on a covering sieve. -/
theorem sheafify_iSup_range_eq_top_iff_exists_sieve (J : GrothendieckTopology C) {ι : Sort*}
    {P : ι → Cᵒᵖ ⥤ Type w} (φ : (i : ι) → P i ⟶ F) :
    (⨆ i, range (φ i)).sheafify J = ⊤ ↔
      ∀ (U : C) (x : F.obj (op U)), ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
        ∃ i, Presheaf.imageSieve (φ i) x f := by
  have h {U : C} (x : F.obj (op U)) {V : C} (f : V ⟶ U) :
      (⨆ i, range (φ i)).sieveOfSection x f ↔ ∃ i, Presheaf.imageSieve (φ i) x f := by
    simp [Presheaf.imageSieve_apply]
  refine ⟨fun hφ U x ↦ ⟨_, (mem_sheafify_iff _ J x).1 (by simp [hφ]), fun V f ↦ (h x f).1⟩,
    fun hφ ↦ eq_top_iff.2 fun U x _ ↦ (mem_sheafify_iff _ J x).2 ?_⟩
  obtain ⟨S, hS, hx⟩ := hφ U.unop x
  exact J.superset_covering (fun V f hf ↦ (h x f).2 (hx f hf)) hS

/-- The union of the images of a family of morphisms of presheaves `φ i : P i ⟶ F` is locally all
of `F` if and only if two morphisms from `F` to a sheaf are equal as soon as their composites with
all `φ i` are equal. -/
theorem sheafify_iSup_range_eq_top_iff_hom_ext (J : GrothendieckTopology C)
    [HasSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] {ι : Type*}
    {P : ι → Cᵒᵖ ⥤ Type w} (φ : (i : ι) → P i ⟶ F) :
    (⨆ i, range (φ i)).sheafify J = ⊤ ↔
      ∀ (W : Sheaf J (Type w)) (m m' : F ⟶ W.obj), (∀ i, φ i ≫ m = φ i ≫ m') → m = m' := by
  let G := ⨆ i, range (φ i)
  have hG : G.sheafify J = ⊤ ↔ Epi ((presheafToSheaf J (Type w)).map G.ι) := by
    rw [← Sheaf.isLocallySurjective_iff_epi, Presheaf.isLocallySurjective_presheafToSheaf_map_iff,
      Presheaf.isLocallySurjective_iff_range_sheafify_eq_top', range_ι]
  have hφ (i : ι) : lift (φ i) (le_iSup (fun i ↦ range (φ i)) i) ≫ G.ι = φ i := lift_ι _ _
  refine hG.trans ⟨fun _ W m m' hm ↦ ?_, fun h ↦ ⟨fun {W} m m' hm ↦ ?_⟩⟩
  · have hι : G.ι ≫ m = G.ι ≫ m' := hom_ext_iSup_range fun i ↦ by
      rw [reassoc_of% hφ i, reassoc_of% hφ i, hm]
    apply ((sheafificationAdjunction J (Type w)).homEquiv F W).symm.injective
    rw [← cancel_epi ((presheafToSheaf J (Type w)).map G.ι),
      ← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_left_symm, hι]
  · refine ((sheafificationAdjunction J (Type w)).homEquiv F W).injective (h W _ _ fun i ↦ ?_)
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left, ← hφ i]
    simp only [Functor.map_comp, Category.assoc, hm]

/-- A section belongs to a subsheaf if and only if its restriction along a covering
singleton does. -/
theorem mem_obj_iff_of_covering_singleton {J : GrothendieckTopology C} (hF : Presieve.IsSheaf J F)
    (hG : Presieve.IsSheaf J G.toFunctor) {U V : C} (j : U ⟶ V)
    (hj : Sieve.generate (Presieve.singleton j) ∈ J V) (s : F.obj (op V)) :
    s ∈ G.obj (op V) ↔ F.map j.op s ∈ G.obj (op U) := by
  refine ⟨fun h ↦ G.map j.op h, fun h ↦ (G.isSheaf_iff hF).mp hG _ s ?_⟩
  apply J.superset_covering _ hj
  rw [Sieve.generate_le_iff]
  intro Y i hi
  cases hi
  exact h

/-- For a subcanonical topology, a subfunctor of a sheaf whose inclusion is relatively representable
is a sheaf. -/
theorem isSheaf_of_relativelyRepresentable_ι {F : Cᵒᵖ ⥤ Type v} {G : Subfunctor F}
    {J : GrothendieckTopology C} [J.Subcanonical] (hF : Presieve.IsSheaf J F)
    (hG : yoneda.relativelyRepresentable G.ι) : Presieve.IsSheaf J G.toFunctor := by
  -- The inverse image of `G` under a section over `T` is a representable subfunctor of
  -- `yoneda.obj T`, hence a sheaf.
  refine (G.isSheaf_iff hF).2 fun T s hs ↦ ?_
  let a : yoneda.obj T.unop ⟶ F := yonedaEquiv.symm s
  have ha {V : C} (f : V ⟶ T.unop) :
      f ∈ (G.preimage a).obj (op V) ↔ F.map f.op s ∈ G.obj (op V) := by
    have h : a.app (op V) f = F.map f.op s := yonedaEquiv_symm_app_apply _ _ _
    rw [preimage_obj, Set.mem_preimage, h]
  have hsh : Presieve.IsSheaf J (G.preimage a).toFunctor :=
    Presieve.isSheaf_iso J ((hG.isPullback a).isoIsPullback _ _ (G.isPullback_fromPreimage a).flip)
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have hid := (isSheaf_iff _
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)).1 hsh T (𝟙 T.unop)
      (J.superset_covering (fun V f hf ↦ ?_) hs)
  · simpa using (ha (𝟙 T.unop)).1 hid
  · rw [mem_sieveOfSection_iff] at hf ⊢
    simpa using (ha f).2 hf

/-- Let `G` be a subfunctor of a separated presheaf `F`. If `G` is a sheaf, then a section of `F`
which is locally in `G` is in `G`. If `F` is a sheaf, this is one direction of
`Subfunctor.isSheaf_iff`. -/
theorem mem_obj_of_sieveOfSection_mem {G : Subfunctor F} {J : GrothendieckTopology C}
    (hF : Presieve.IsSeparated J F) (hG : Presieve.IsSheaf J G.toFunctor) {T : Cᵒᵖ} {x : F.obj T}
    (hx : G.sieveOfSection x ∈ J T.unop) : x ∈ G.obj T := by
  -- The section is the amalgamation in `G` of its restrictions.
  have hc := G.family_of_elements_compatible x
  have hy : ((hG _ hx).amalgamate _ hc).val = x := (hF _ hx).ext fun V f hf ↦
    congrArg Subtype.val ((hG _ hx).valid_glue hc f hf)
  exact hy ▸ ((hG _ hx).amalgamate _ hc).property

/-- Inverse images of a subsheaf of a separated presheaf under two morphisms `s, t : P ⟶ F` agree as
soon as they agree after composing with a locally surjective morphism `w : R ⟶ P`. -/
theorem preimage_comp_eq_preimage_comp_iff {R P F : Cᵒᵖ ⥤ Type w} {G : Subfunctor F}
    {J : GrothendieckTopology C} (hF : Presieve.IsSeparated J F)
    (hG : Presieve.IsSheaf J G.toFunctor) (w : R ⟶ P) [Presheaf.IsLocallySurjective J w]
    {s t : P ⟶ F} :
    G.preimage (w ≫ s) = G.preimage (w ≫ t) ↔ G.preimage s = G.preimage t := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [preimage_comp, preimage_comp, h]⟩
  have key {T V : C} (r : P.obj (op T)) (f : V ⟶ T) (hf : Presheaf.imageSieve w r f) :
      F.map f.op (s.app _ r) ∈ G.obj (op V) ↔ F.map f.op (t.app _ r) ∈ G.obj (op V) := by
    obtain ⟨x, hx⟩ := hf
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← hx]
    exact iff_of_eq (congrArg (fun H : Subfunctor R ↦ x ∈ H.obj (op V)) h)
  ext ⟨T⟩ r
  have hr := Presheaf.imageSieve_mem J w r
  exact ⟨fun hs ↦ mem_obj_of_sieveOfSection_mem hF hG (J.superset_covering (fun V f hf ↦
      (key r f hf).1 (G.map f.op hs)) hr),
    fun ht ↦ mem_obj_of_sieveOfSection_mem hF hG (J.superset_covering (fun V f hf ↦
      (key r f hf).2 (G.map f.op ht)) hr)⟩

section OfEqUniv

variable {S : C ⥤ Type t} (U : ∀ T : Cᵒᵖ, F.obj T → Set (S.obj (Opposite.unop T)))
  (hU : ∀ {T T' : Cᵒᵖ} (f : T ⟶ T') (x : F.obj T), U T' (F.map f x) = S.map f.unop ⁻¹' U T x)

/-- The subfunctor of the sections `x` whose set `U T x` is the whole of `S.obj (unop T)`,
where the sets `U T x` pull back exactly along all arrows. -/
def ofEqUniv : Subfunctor F where
  obj T := {x | U T x = Set.univ}
  map f x hx := by
    have h : U _ x = Set.univ := hx
    exact (hU f x).trans (by rw [h, Set.preimage_univ])

/-- A section lies in `ofEqUniv U hU` iff the set `U T x` is `univ`. -/
@[simp]
theorem mem_ofEqUniv_iff {T : Cᵒᵖ} {x : F.obj T} :
    x ∈ (ofEqUniv U hU).obj T ↔ U T x = Set.univ :=
  Iff.rfl

/-- An arrow `f` lies in the sieve of a section `x` in `ofEqUniv U hU` iff the range of `S.map f`
lies in the set `U T x`. -/
theorem mem_sieveOfSection_ofEqUniv_iff {T : Cᵒᵖ} (x : F.obj T) {V : C} (f : V ⟶ Opposite.unop T) :
    (ofEqUniv U hU).sieveOfSection x f ↔ Set.range (S.map f) ⊆ U T x := by
  rw [mem_sieveOfSection_iff, mem_ofEqUniv_iff U hU, hU f.op x, Quiver.Hom.unop_op,
    Set.preimage_eq_univ_iff]

/-- If `F` is a sheaf and the covering sieves of `J` are jointly surjective after applying `S`,
then the sections with `U T x = univ` form a subsheaf. -/
theorem isSheaf_ofEqUniv {J : GrothendieckTopology C} (hF : Presieve.IsSheaf J F)
    (hS : ∀ {T : C} {R : Sieve T}, R ∈ J T →
      R.arrows ∈ Types.jointlySurjectivePrecoverage.comap S T) :
    Presieve.IsSheaf J (ofEqUniv U hU).toFunctor := by
  refine ((ofEqUniv U hU).isSheaf_iff hF).mpr fun T x hx ↦ ?_
  rw [mem_ofEqUniv_iff U hU]
  refine Set.eq_univ_of_forall fun p ↦ ?_
  obtain ⟨V, f, hf, q, rfl⟩ :=
    (Presieve.mem_comap_jointlySurjectivePrecoverage_iff S).mp (hS hx) p
  exact (mem_sieveOfSection_ofEqUniv_iff U hU x f).mp hf ⟨q, rfl⟩

end OfEqUniv

section SectionsInSubset

universe z

variable {S : C ⥤ Type t} {Z : Type z}
  (e : ∀ T : Cᵒᵖ, F.obj T → S.obj (unop T) → Z)
  (he : ∀ {T T' : Cᵒᵖ} (f : T ⟶ T') (x : F.obj T),
    e T' (F.map f x) = e T x ∘ S.map f.unop)
  (D : Set Z)

include he in
private theorem sectionsInSubset_preimage {T T' : Cᵒᵖ} (f : T ⟶ T') (x : F.obj T) :
    e T' (F.map f x) ⁻¹' D = S.map f.unop ⁻¹' (e T x ⁻¹' D) := by
  rw [he f x, Set.preimage_comp]

/-- For evaluations `e` compatible with restriction by `he`, the subfunctor of sections
whose image lies in `D`. -/
def sectionsInSubset : Subfunctor F :=
  ofEqUniv (fun T x ↦ e T x ⁻¹' D) (sectionsInSubset_preimage e he D)

/-- For evaluations compatible with restriction, a section belongs to the subfunctor
exactly when its image lies in `D`. -/
@[simp]
theorem mem_sectionsInSubset_iff {T : Cᵒᵖ} {x : F.obj T} :
    x ∈ (sectionsInSubset e he D).obj T ↔ Set.range (e T x) ⊆ D := by
  exact (mem_ofEqUniv_iff _ (sectionsInSubset_preimage e he D)).trans
    Set.preimage_eq_univ_iff

/-- For evaluations compatible with restriction, if `F` is a sheaf and covering sieves
are jointly surjective under `S`, sections with image in `D` form a sheaf. -/
theorem isSheaf_sectionsInSubset {J : GrothendieckTopology C} (hF : Presieve.IsSheaf J F)
    (hS : ∀ {T : C} {R : Sieve T}, R ∈ J T →
      R.arrows ∈ Types.jointlySurjectivePrecoverage.comap S T) :
    Presieve.IsSheaf J (sectionsInSubset e he D).toFunctor := by
  exact isSheaf_ofEqUniv _ (sectionsInSubset_preimage e he D) hF hS

/-- For evaluations compatible with restriction, maps to the subfunctor correspond to maps
to `F` whose values all have image in `D`. -/
def sectionsInSubsetHomEquiv (X : Cᵒᵖ ⥤ Type w) :
    (X ⟶ (sectionsInSubset e he D).toFunctor) ≃
      {g : X ⟶ F // ∀ T (x : X.obj T), Set.range (e T (g.app T x)) ⊆ D} :=
  (homEquiv X (sectionsInSubset e he D)).trans (Equiv.subtypeEquivRight fun g ↦ by
    rw [le_def]
    exact forall_congr' fun T ↦ Set.range_subset_iff.trans
      (forall_congr' fun x ↦ mem_sectionsInSubset_iff e he D))

/-- For evaluations compatible with restriction, the forward map is composition with
the inclusion. -/
@[simp]
theorem sectionsInSubsetHomEquiv_apply_coe {X : Cᵒᵖ ⥤ Type w}
    (g : X ⟶ (sectionsInSubset e he D).toFunctor) :
    (sectionsInSubsetHomEquiv e he D X g).val = g ≫ (sectionsInSubset e he D).ι :=
  homEquiv_apply_coe g

/-- For evaluations compatible with restriction, the inverse gives the unique map whose
composite with the inclusion is the given map. -/
@[reassoc (attr := simp)]
theorem sectionsInSubsetHomEquiv_symm_apply_ι {X : Cᵒᵖ ⥤ Type w}
    (g : {g : X ⟶ F // ∀ T (x : X.obj T), Set.range (e T (g.app T x)) ⊆ D}) :
    (sectionsInSubsetHomEquiv e he D X).symm g ≫ (sectionsInSubset e he D).ι = g.val := by
  rw [← sectionsInSubsetHomEquiv_apply_coe, Equiv.apply_symm_apply]

end SectionsInSubset

end CategoryTheory.Subfunctor

namespace CategoryTheory.Sheaf

open Limits

/-- Factoring a sheaf morphism through its image does not change its kernel pairs. -/
theorem isKernelPair_toImage_iff {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R F G : Sheaf J (Type w)} (b : F ⟶ G) (p q : R ⟶ F) :
    IsKernelPair (toImage b) p q ↔ IsKernelPair b p q := by
  have : Mono (imageι b) := inferInstance
  constructor
  · intro h
    simpa only [toImage_ι] using h.comp_of_mono (f₂ := imageι b)
  · intro h
    apply IsKernelPair.cancel_right_of_mono (f₂ := imageι b)
    simpa only [toImage_ι] using h

end CategoryTheory.Sheaf
