/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.LevelRepresentation
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Monomorphisms and epimorphisms of pro-objects

A natural transformation of small cofiltered diagrams whose components are monomorphisms
(epimorphisms) induces a monomorphism (epimorphism) of pro-objects (`TauCeti.Pro.mono_lim_map`,
`TauCeti.Pro.epi_lim_map`). A morphism `h : X ⟶ X'` of pro-objects is an isomorphism exactly when
precomposition with `h` is a bijection on morphisms to every constant pro-object
(`TauCeti.Pro.isIso_iff_bijective_comp_const`): every pro-object is a cofiltered limit of constant
ones.

For pro-groups the converse of the first statement holds after re-presenting: a morphism of
pro-groups is a monomorphism exactly when it is isomorphic, as an arrow, to the pro-morphism induced
by a natural transformation of group-valued diagrams whose components are injective
(`TauCeti.Pro.mono_iff_exists_nonempty_arrow_mk_iso_lim_map_injective`). Given a level
representation `α : Y ⟶ Z` of a monomorphism (`TauCeti.Pro.exists_nonempty_arrow_mk_iso_lim_map`),
replace `Y` by the diagram of images of the components of `α`. The corestriction of `Y` to these
images is a levelwise surjection, so precomposition with it is injective on morphisms to constant
pro-groups. It is also surjective there: because the pro-morphism is a monomorphism, the kernels of
the components of `α` are pro-trivial, that is, for every stage `i` some later stage `k ⟶ i` sends
the kernel at `k` to the identity of `Y.obj i`, so every homomorphism from `Y.obj i` factors, at
the stage `k`, through the image. Hence the corestriction is a pro-isomorphism.

Such presentations of subobjects of pro-groups by levelwise subgroups are what one uses to build
the levelwise subgroup coverings of a pro-space attached to a sub-pro-group of its fundamental
pro-group.

## Main results

* `TauCeti.Pro.mono_lim_map`, `TauCeti.Pro.epi_lim_map`: levelwise monomorphisms (epimorphisms)
  induce monomorphisms (epimorphisms) of pro-objects.
* `TauCeti.Pro.isIso_iff_bijective_comp_const`: the isomorphism criterion on constant targets.
* `TauCeti.Pro.mono_iff_exists_nonempty_arrow_mk_iso_lim_map_injective`: monomorphisms of
  pro-groups are exactly the morphisms with a level representation by injective homomorphisms.

## References

* M. Artin and B. Mazur, *Étale homotopy*, Lecture Notes in Math. 100, Appendix, §3.
* D. C. Isaksen, *Calculating limits and colimits in pro-categories*, Fund. Math. 175 (2002),
  §§3–5.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

namespace Pro

universe v u

section General

variable {C : Type u} [Category.{v} C] {I : Type v} [SmallCategory I] [IsCofiltered I]

/-- The constant-object embedding preserves monomorphisms. -/
instance mono_const_map {A B : C} (m : A ⟶ B) [Mono m] : Mono (const.map m) := by
  refine ⟨fun {X} u v h ↦ ?_⟩
  obtain ⟨J, _, _, V, ⟨e⟩⟩ := exists_nonempty_iso_mk X
  rw [← cancel_epi e.inv]
  obtain ⟨i, g, hg⟩ := exists_π_comp_const_map_eq V (e.inv ≫ u)
  obtain ⟨i', g', hg'⟩ := exists_π_comp_const_map_eq V (e.inv ≫ v)
  have hgg' : π V i ≫ const.map (g ≫ m) = π V i' ≫ const.map (g' ≫ m) := by
    rw [const.map_comp, const.map_comp, ← Category.assoc, ← Category.assoc, hg, hg',
      Category.assoc, Category.assoc, h]
  obtain ⟨k, a, b, hab⟩ := (π_comp_const_map_eq_iff V _ _).1 hgg'
  rw [← hg, ← hg']
  exact (π_comp_const_map_eq_iff V g g').2
    ⟨k, a, b, (cancel_mono m).1 (by rw [Category.assoc, Category.assoc, hab])⟩

/-- **Levelwise monomorphisms are monomorphisms of pro-objects.** -/
instance mono_lim_map {F G : I ⥤ C} (α : F ⟶ G) [∀ i, Mono (α.app i)] : Mono (lim.map α) := by
  refine ⟨fun u v h ↦ hom_ext fun i ↦ ?_⟩
  rw [← cancel_mono (const.map (α.app i)), Category.assoc, Category.assoc, ← lim_map_π,
    reassoc_of% h]

/-- **Levelwise epimorphisms are epimorphisms of pro-objects.** -/
instance epi_lim_map {F G : I ⥤ C} (α : F ⟶ G) [∀ i, Epi (α.app i)] : Epi (lim.map α) := by
  refine ⟨fun {X} u v h ↦ ?_⟩
  obtain ⟨J, _, _, V, ⟨e⟩⟩ := exists_nonempty_iso_mk X
  rw [← cancel_mono e.hom]
  refine hom_ext fun j ↦ ?_
  -- Compare the two composites with the projection to the stage `j` of `X` through stage
  -- representatives on `G`, which agree after precomposition with the components of `α`.
  obtain ⟨i, g, hg⟩ := exists_π_comp_const_map_eq G (u ≫ e.hom ≫ π V j)
  obtain ⟨i', g', hg'⟩ := exists_π_comp_const_map_eq G (v ≫ e.hom ≫ π V j)
  have hgg' : π F i ≫ const.map (α.app i ≫ g) = π F i' ≫ const.map (α.app i' ≫ g') := by
    rw [const.map_comp, const.map_comp, ← lim_map_π_assoc, ← lim_map_π_assoc, hg, hg',
      reassoc_of% h]
  obtain ⟨k, a, b, hab⟩ := (π_comp_const_map_eq_iff F _ _).1 hgg'
  rw [Category.assoc, Category.assoc, ← hg, ← hg']
  refine (π_comp_const_map_eq_iff G g g').2 ⟨k, a, b, ?_⟩
  rw [← cancel_epi (α.app k), ← α.naturality_assoc, ← α.naturality_assoc, hab]

/-- **Isomorphisms of pro-objects are detected on constant targets.** A morphism `h : X ⟶ X'` of
pro-objects is an isomorphism exactly when, for every object `A`, precomposition with `h` is a
bijection from morphisms `X' ⟶ const.obj A` to morphisms `X ⟶ const.obj A`. -/
theorem isIso_iff_bijective_comp_const {X X' : Pro C} (h : X ⟶ X') :
    IsIso h ↔ ∀ A : C, Function.Bijective fun u : X' ⟶ const.obj A ↦ h ≫ u := by
  refine ⟨fun _ A ↦ ⟨fun u v huv ↦ (cancel_epi h).1 huv, fun w ↦ ⟨inv h ≫ w, by simp⟩⟩,
    fun H ↦ ?_⟩
  obtain ⟨J, _, _, V, ⟨e⟩⟩ := exists_nonempty_iso_mk X
  obtain ⟨J', _, _, V', ⟨e'⟩⟩ := exists_nonempty_iso_mk X'
  -- The stage projections of `X`, transported along `e`, extend uniquely along `h`; the
  -- extensions form a cone, whose induced map is the inverse of `h`.
  choose u hu using fun j ↦ (H (V.obj j)).2 (e.hom ≫ π V j)
  let c : Cone (V ⋙ const) :=
    { pt := X'
      π :=
        { app := u
          naturality j j' a := (H _).1 (by simp [hu, reassoc_of% (hu j)]) } }
  have hc : h ≫ lift c = e.hom := hom_ext fun j ↦ by simp [c, hu]
  refine ⟨⟨lift c ≫ e.inv, by rw [reassoc_of% hc, e.hom_inv_id], ?_⟩⟩
  rw [← cancel_mono e'.hom]
  exact hom_ext fun j' ↦ (H _).1 (by simp [reassoc_of% hc])

end General

section Grp

variable {K : Type v} [SmallCategory K] [IsCofiltered K] {Y Z : K ⥤ GrpCat.{v}} (α : Y ⟶ Z)

-- In the diagrams below, an element of a kernel or an image is mapped by the transition map of
-- `Y` or `Z`, restricted and corestricted; so a transition map of a composite sends `x` to
-- `Y.map b (Y.map a x)` (resp. `Z.map b (Z.map a x)`) by definition, after `Functor.map_comp`.

/-- The diagram of kernels of the components of `α`. -/
private def kerDiagram : K ⥤ GrpCat.{v} where
  obj k := GrpCat.of (α.app k).hom.ker
  map {k k'} a := GrpCat.ofHom <|
    ((Y.map a).hom.comp (α.app k).hom.ker.subtype).codRestrict _ fun x ↦ by
      simp [MonoidHom.mem_ker, NatTrans.naturality_apply α a x.val,
        (MonoidHom.mem_ker).1 x.property]
  map_id k := by ext; simp
  map_comp a b := by ext; simp only [Functor.map_comp]; rfl

/-- The inclusion of the kernels of the components of `α`. -/
private def kerι : kerDiagram α ⟶ Y where
  app k := GrpCat.ofHom (α.app k).hom.ker.subtype
  -- Both composites send `x` to `Y.map a x`.
  naturality _ _ _ := rfl

/-- The diagram of images of the components of `α`. -/
private def rangeDiagram : K ⥤ GrpCat.{v} where
  obj k := GrpCat.of (α.app k).hom.range
  map {k k'} a := GrpCat.ofHom <|
    ((Z.map a).hom.comp (α.app k).hom.range.subtype).codRestrict _ fun ⟨_, y, hy⟩ ↦
      ⟨Y.map a y, by simp [← hy, NatTrans.naturality_apply]⟩
  map_id k := by ext; simp
  map_comp a b := by ext; simp only [Functor.map_comp]; rfl

/-- The corestriction of the components of `α` to their images. -/
private def toRange : Y ⟶ rangeDiagram α where
  app k := GrpCat.ofHom (α.app k).hom.rangeRestrict
  -- The two composites send `x` to `α.app k' (Y.map a x)` and `Z.map a (α.app k x)`.
  naturality _ _ a := by ext x; exact Subtype.ext (NatTrans.naturality_apply α a x)

/-- The inclusion of the images of the components of `α`. -/
private def rangeι : rangeDiagram α ⟶ Z where
  app k := GrpCat.ofHom (α.app k).hom.range.subtype
  -- Both composites send `x` to `Z.map a x`.
  naturality _ _ _ := rfl

omit [IsCofiltered K] in
/-- The components of `α` factor through their images. -/
private theorem toRange_comp_rangeι : toRange α ≫ rangeι α = α :=
  -- Both sides send `x` to `α.app k x`.
  rfl

/-- If `α` induces a monomorphism of pro-groups, the kernels of its components are pro-trivial:
every stage `i` receives a map `a : k ⟶ i` killing the kernel of `α.app k`. -/
private theorem exists_map_apply_eq_one_of_mono [Mono (lim.map α)] (i : K) :
    ∃ (k : K) (a : k ⟶ i), ∀ x ∈ (α.app k).hom.ker, Y.map a x = 1 := by
  let triv : kerDiagram α ⟶ Y :=
    { app _ := GrpCat.ofHom 1
      -- Both composites send every element to `1`.
      naturality _ _ f := by ext; exact (map_one (Y.map f).hom).symm }
  -- The inclusion of the kernels and the trivial map agree after composing with `α`, hence
  -- after passing to pro-groups, since `lim.map α` is a monomorphism.
  have h : lim.map (kerι α) = lim.map triv := by
    rw [← cancel_mono (lim.map α), ← lim.map_comp, ← lim.map_comp]
    congr 1
    ext k x
    -- Both sides are `α.app k` applied to an element of its kernel, and to `1`.
    exact x.property.trans (map_one (α.app k).hom).symm
  have hi := congr($h ≫ π Y i)
  rw [lim_map_π, lim_map_π] at hi
  obtain ⟨k, a, b, hab⟩ := (π_comp_const_map_eq_iff _ _ _).1 hi
  -- At `⟨x, hx⟩`, the two sides of `hab` are `Y.map a x` and `1`.
  exact ⟨k, a, fun x hx ↦ congr($hab ⟨x, hx⟩)⟩

/-- If `α` induces a monomorphism of pro-groups, the corestriction to the images of its
components induces an isomorphism of pro-groups. -/
private theorem isIso_lim_map_toRange [Mono (lim.map α)] : IsIso (lim.map (toRange α)) := by
  have (k : K) : Epi ((toRange α).app k) :=
    (GrpCat.epi_iff_surjective _).2 (α.app k).hom.rangeRestrict_surjective
  refine (isIso_iff_bijective_comp_const _).2 fun A ↦
    ⟨fun u v huv ↦ (cancel_epi _).1 huv, fun u ↦ ?_⟩
  obtain ⟨i, g, rfl⟩ := exists_π_comp_const_map_eq Y u
  obtain ⟨k, a, ha⟩ := exists_map_apply_eq_one_of_mono α i
  -- `Y.map a ≫ g` kills the kernel of `α.app k`, so it factors through the image.
  have hker : (α.app k).hom.rangeRestrict.ker ≤ (Y.map a ≫ g).hom.ker := fun x hx ↦ by
    simp [ha x (by simpa [MonoidHom.ker_rangeRestrict] using hx)]
  have hsurj := (α.app k).hom.rangeRestrict_surjective
  obtain ⟨r, hr⟩ : ∃ r : (rangeDiagram α).obj k ⟶ A, (toRange α).app k ≫ r = Y.map a ≫ g :=
    ⟨GrpCat.ofHom <| (α.app k).hom.rangeRestrict.liftOfSurjective hsurj ⟨_, hker⟩, by
      -- `toRange α` is the corestriction `rangeRestrict` at each stage.
      ext x
      exact (α.app k).hom.rangeRestrict.liftOfRightInverse_comp_apply _
        (Function.rightInverse_surjInv hsurj) ⟨_, hker⟩ x⟩
  refine ⟨π (rangeDiagram α) k ≫ const.map r, ?_⟩
  dsimp only
  rw [lim_map_π_assoc, ← const.map_comp, hr, const.map_comp, π_naturality_assoc]

/-- **Monomorphisms of pro-groups have injective level representations.** A morphism of
pro-groups is a monomorphism exactly when it is isomorphic, as an arrow, to the pro-morphism
induced by a natural transformation of diagrams of groups, indexed by one small cofiltered
category, whose components are injective homomorphisms. -/
theorem mono_iff_exists_nonempty_arrow_mk_iso_lim_map_injective {X X' : Pro GrpCat.{v}}
    (f : X ⟶ X') :
    Mono f ↔ ∃ (K : Type v) (_ : SmallCategory K) (_ : IsCofiltered K) (F G : K ⥤ GrpCat.{v})
      (φ : F ⟶ G), (∀ k, Function.Injective (φ.app k)) ∧
        Nonempty (Arrow.mk f ≅ Arrow.mk (lim.map φ)) := by
  refine ⟨fun hf ↦ ?_, fun ⟨K, _, _, F, G, φ, hφ, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨K, _, _, F, G, φ, ⟨e⟩⟩ := exists_nonempty_arrow_mk_iso_lim_map f
    have : Mono (lim.map φ) := ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff e).1 hf
    have := isIso_lim_map_toRange φ
    refine ⟨K, inferInstance, inferInstance, rangeDiagram φ, G, rangeι φ,
      fun k ↦ Subtype.val_injective,
      ⟨e ≪≫ Arrow.isoMk (asIso (lim.map (toRange φ))) (Iso.refl _) ?_⟩⟩
    simp [← lim.map_comp, toRange_comp_rangeι]
  · have (k : K) : Mono (φ.app k) := (GrpCat.mono_iff_injective _).2 (hφ k)
    exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff e).2
      (inferInstanceAs (Mono (lim.map φ)))

end Grp

end Pro

end TauCeti
