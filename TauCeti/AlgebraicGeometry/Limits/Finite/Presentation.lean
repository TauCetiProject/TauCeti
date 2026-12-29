/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Descent of morphisms and their properties along cofiltered limits

For a cofiltered diagram of quasi-compact quasi-separated schemes with affine transition
maps, morphisms of finitely presented stage models descend from the limit to a finite stage.

Isomorphism and monomorphism inheritance require no finiteness assumptions on the members
of the base diagram. A locally finitely presented morphism from a quasi-compact source to a
quasi-compact quasi-separated target that is an isomorphism over the limit is eventually an
isomorphism. A quasi-compact locally finite type morphism from a quasi-compact quasi-separated
source that is monic over the limit is eventually monic. Base change along the target reduces
isomorphism inheritance to a diagram of quasi-compact quasi-separated schemes. Monomorphism
inheritance follows by applying isomorphism inheritance to the diagonal.

The descent of morphisms and of equalities of morphisms is also stated for the base change
functors `Over.pullback` between the over categories of the members and of the limit, through which
structures such as group laws are transported: a morphism between base changes to the limit is,
up to the identification `Over.pullbackCompIsoOfEq`, the base change of a morphism over some
member, and two morphisms over a member which agree over the limit agree over some later member.
Combining the two, a factorization of one base change to the limit through another is the base
change of a factorization over some member.

Under the hypotheses for morphism descent, a prescribed morphism can be descended with an
isomorphism-invariant property if stage morphisms between the two models that acquire the
property over the limit acquire it at some later stage. The comparison equation and the
property hold for the same lift.

## Main declarations

* `CategoryTheory.Limits.IsLimit.exists_pullbackMap_comp_eq`: morphism descent for finitely
  presented stage models over a quasi-compact quasi-separated affine-transition diagram.
* `CategoryTheory.Limits.IsLimit.exists_pullbackMap_comp_eq_with_property`: descent with an
  isomorphism-invariant property inherited at a later stage, with the base as the first factor.
* `CategoryTheory.Limits.IsLimit.exists_π_app_comp_eq_of_locallyOfFinitePresentation`: a morphism
  from the limit to a scheme locally of finite presentation over a member factors through a later
  member.
* `CategoryTheory.Limits.IsLimit.exists_π_app_comp_eq_of_locallyOfFinitePresentation_terminal_from`:
  the same for a scheme locally of finite presentation over `Spec ℤ`.
* `CategoryTheory.Limits.IsLimit.exists_section_pullback_snd_of_isPullback`: a section of the base
  change to the limit of a scheme locally of finite presentation over a member is the base change
  of a section over a later member.
* `CategoryTheory.Limits.IsLimit.exists_isIso_pullbackMap`: isomorphism inheritance for a
  locally finitely presented morphism between suitable quasi-compact stage models.
* `CategoryTheory.Limits.IsLimit.exists_isIso_overPullback`: the same for the base change functors
  of over categories.
* `CategoryTheory.Limits.IsLimit.exists_iso_pullback_of_iso`: isomorphism descent for finitely
  presented quasi-compact quasi-separated stage models.
* `CategoryTheory.Limits.IsLimit.exists_overPullback_iso_comp_eq`: the same for the base change
  functors of over categories.
* `CategoryTheory.Limits.IsLimit.exists_pullback_snd_of_isPullback`: a property stable under base
  change holds at a stage for a finitely presented `p` once the base change of `p` to the limit is
  the base change of a finitely presented morphism with the property at some stage.
* `CategoryTheory.Limits.IsLimit.exists_mono_pullbackMap`: monomorphism inheritance for a
  quasi-compact locally finite type morphism from a quasi-compact quasi-separated stage source.
* `CategoryTheory.Limits.IsLimit.exists_overPullback_map_comp_eq`: morphism descent for the base
  change functors of over categories, stated through `CategoryTheory.Limits.Cone.LiftsAlong`.
* `CategoryTheory.Limits.IsLimit.exists_overPullback_map_comp_eq_with_property`: descent of
  a prescribed morphism together with an isomorphism-invariant property inherited at a later stage.
* `CategoryTheory.Limits.IsLimit.exists_overPullback_map_eq_map`: descent of equalities of
  morphisms for the base change functors of over categories;
* `CategoryTheory.Limits.IsLimit.exists_comp_overPullback_map_eq`: descent of factorizations for
  the base change functors of over categories.
* `CategoryTheory.Limits.IsLimit.exists_map_op_homMk_eq_of_representableBy`: a section over the
  limit of a presheaf represented by a scheme locally of finite presentation comes from a member.
* `CategoryTheory.Limits.IsLimit.exists_map_op_homMk_eq_map_op_homMk_of_representableBy`: two
  sections over a member of a presheaf represented by a scheme locally of finite type which agree
  over the limit agree over a later member.

## References

* The Stacks Project, [Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM).
* The Stacks Project, [Tag 081E](https://stacks.math.columbia.edu/tag/081E).
* The Stacks Project, [Tag 07RQ](https://stacks.math.columbia.edu/tag/07RQ).
* The Stacks Project, [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC).
-/

public section

universe w u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {c : Cone D} (hc : IsLimit c)

include hc in
/-- Let `S = lim Dⱼ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps, and let `X` and `Y` be schemes over a member `Dᵢ`, with `X` quasi-compact and
quasi-separated over `Dᵢ` and `Y` locally of finite presentation over `Dᵢ`. Every morphism
`X ×_{Dᵢ} S ⟶ Y ×_{Dᵢ} S` over `S` is the base change of a morphism `X ×_{Dᵢ} Dⱼ ⟶ Y ×_{Dᵢ} Dⱼ`
over some `Dⱼ`. Stacks, Lemma 32.10.1 (01ZM), descent of morphisms. -/
theorem exists_pullbackMap_comp_eq [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {i : I} {X Y : Scheme.{u}} {p : X ⟶ D.obj i}
    {q : Y ⟶ D.obj i} [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation q]
    (a : pullback (c.π.app i) p ⟶ pullback (c.π.app i) q)
    (ha : a ≫ pullback.fst _ _ = pullback.fst _ _) :
    ∃ (j : I) (hji : j ⟶ i) (b : pullback (D.map hji) p ⟶ pullback (D.map hji) q),
      b ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        pullback.map (c.π.app i) p (D.map hji) p (c.π.app j) (𝟙 X) (𝟙 _) (by simp) (by simp) ≫ b =
          a ≫ pullback.map (c.π.app i) q (D.map hji) q (c.π.app j) (𝟙 Y) (𝟙 _) (by simp)
            (by simp) := by
  let t : D.pullbackOver p ⟶ (Functor.const (Over i)).obj (D.obj i) :=
    { app j := pullback.snd _ _ ≫ p
      naturality j k f := by simp [D.pullbackOver_map_snd_assoc p f] }
  -- The composite of `a` with the projection to `Y` descends to some member.
  obtain ⟨j, g', hg'₁, hg'₂⟩ :=
    AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
      (D.pullbackOver p) t q _ (hc.pullbackOver p)
      (a ≫ pullback.snd _ _ : pullback (c.π.app i) p ⟶ Y) (by
        ext j
        simp only [t, NatTrans.comp_app, Functor.const_obj_obj, Functor.const_map_app,
          Category.assoc]
        rw [Cone.pullbackOver_π_app_snd_assoc, ← pullback.condition, ← pullback.condition,
          reassoc_of% ha])
  refine ⟨j.left, j.hom, pullback.lift (pullback.fst _ _) g' (by rw [hg'₂]; exact
    pullback.condition), by simp, ?_⟩
  apply pullback.hom_ext
  · simp [reassoc_of% ha]
  · rw [Category.assoc, pullback.lift_snd]
    exact hg'₁.trans (by simp)

include hc in
/-- Let `S = lim Dⱼ` be a cofiltered limit of schemes with affine transition maps, and
`f : Y ⟶ Dᵢ` locally of finite presentation over a quasi-compact quasi-separated member `Dᵢ`.
Every morphism `a : S ⟶ Y` over `Dᵢ` factors as `S ⟶ Dⱼ ⟶ Y` through a morphism `Dⱼ ⟶ Y` over
`Dᵢ`, for some `j ⟶ i`. This is Mathlib's
`AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`
(Stacks, Tag 01ZC) for the diagram of members over `Dᵢ`, which are quasi-compact and
quasi-separated since the transition maps are affine. -/
theorem exists_π_app_comp_eq_of_locallyOfFinitePresentation {i : I} [CompactSpace (D.obj i)]
    [QuasiSeparatedSpace (D.obj i)] {Y : Scheme.{u}} (f : Y ⟶ D.obj i)
    [LocallyOfFinitePresentation f] (a : c.pt ⟶ Y) (ha : a ≫ f = c.π.app i) :
    ∃ (j : I) (g : j ⟶ i) (b : D.obj j ⟶ Y), c.π.app j ≫ b = a ∧ b ≫ f = D.map g := by
  let q : Over.forget i ⋙ D ⟶ (Functor.const _).obj (D.obj i) :=
    { app j := D.map j.hom
      naturality j k f := by simp [← D.map_comp] }
  obtain ⟨j, b, hb, hb'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (Over.forget i ⋙ D) q f _ ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc) a
    (by ext j; exact (c.w j.hom).trans ha.symm)
  exact ⟨j.left, j.hom, b, hb, hb'⟩

include hc in
/-- Let `S = lim Dⱼ` be a cofiltered limit of schemes with affine transition maps, one of whose
members `Dᵢ` is quasi-compact and quasi-separated, and let `X` be locally of finite presentation
over `Spec ℤ`. Every morphism `a : S ⟶ X` factors as `S ⟶ Dⱼ ⟶ X` for some `j ⟶ i` (Stacks, Tag
01ZC): this is `exists_π_app_comp_eq_of_locallyOfFinitePresentation` for `X ×_{Spec ℤ} Dᵢ`. -/
theorem exists_π_app_comp_eq_of_locallyOfFinitePresentation_terminal_from (i : I)
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)] {X : Scheme.{u}}
    [LocallyOfFinitePresentation (terminal.from X)] (a : c.pt ⟶ X) :
    ∃ (j : I) (_ : j ⟶ i) (b : D.obj j ⟶ X), c.π.app j ≫ b = a := by
  obtain ⟨j, t, b, hb, -⟩ := hc.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (pullback.snd (terminal.from X) (terminal.from (D.obj i)))
    (pullback.lift a (c.π.app i) (terminal.hom_ext _ _)) (pullback.lift_snd _ _ _)
  exact ⟨j, t, b ≫ pullback.fst _ _, by rw [← Category.assoc, hb, pullback.lift_fst]⟩

include hc in
/-- **Descent of a section.** Let `S = lim Dⱼ` be a cofiltered limit of schemes with affine
transition maps, and let `g` exhibit `f : X ⟶ S` as the base change of `p : Y ⟶ Dᵢ`, locally of
finite presentation over a quasi-compact quasi-separated member `Dᵢ`. Every section `σ` of `f` is,
for some `t : j ⟶ i`, the base change of a section `τ` of the base change of `p` to `Dⱼ`. -/
theorem exists_section_pullback_snd_of_isPullback {i : I} [CompactSpace (D.obj i)]
    [QuasiSeparatedSpace (D.obj i)] {X Y : Scheme.{u}} {f : X ⟶ c.pt} {p : Y ⟶ D.obj i}
    [LocallyOfFinitePresentation p] {g : X ⟶ Y} (H : IsPullback g f p (c.π.app i))
    {σ : c.pt ⟶ X} (hσ : σ ≫ f = 𝟙 _) :
    ∃ (j : I) (t : j ⟶ i) (g' : X ⟶ pullback p (D.map t)) (τ : D.obj j ⟶ pullback p (D.map t)),
      IsPullback g' f (pullback.snd p (D.map t)) (c.π.app j) ∧
        g' ≫ pullback.fst p (D.map t) = g ∧ τ ≫ pullback.snd p (D.map t) = 𝟙 _ ∧
        σ ≫ g' = c.π.app j ≫ τ := by
  obtain ⟨j, t, b, hb, hbp⟩ := hc.exists_π_app_comp_eq_of_locallyOfFinitePresentation p (σ ≫ g)
    (by rw [Category.assoc, H.w, reassoc_of% hσ])
  obtain ⟨g', H', hg'⟩ := c.exists_isPullback_pullback_snd t H
  refine ⟨j, t, g', pullback.lift b (𝟙 _) (by rw [hbp, Category.id_comp]), H', hg',
    pullback.lift_snd .., ?_⟩
  apply pullback.hom_ext
  · simp [hg', hb]
  · simp [H'.w, reassoc_of% hσ]

include hc in
/-- Let `S = lim Dⱼ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps, and `g : X ⟶ Y` a morphism of schemes over a member `Dᵢ`, with `X` locally of
finite presentation and quasi-compact over `Dᵢ`, and `Y` locally of finite type, quasi-compact and
quasi-separated over `Dᵢ`. If the base change of `g` to `S` is an isomorphism, then so is its base
change to some `Dⱼ`. Stacks, Lemma 32.8.11 (081E). -/
private theorem exists_isIso_pullbackMap_of_structure [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {i : I} {X Y : Scheme.{u}} {p : X ⟶ D.obj i}
    {q : Y ⟶ D.obj i} [LocallyOfFinitePresentation p] [QuasiCompact p] [LocallyOfFiniteType q]
    [QuasiCompact q] [QuasiSeparated q] (g : X ⟶ Y) (hg : g ≫ q = p)
    [IsIso (pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg]))] :
    ∃ (j : I) (hji : j ⟶ i),
      IsIso (pullback.map (D.map hji) p (D.map hji) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])) := by
  -- The members of `D` over `i` base changed to `X` and to `Y`, and their limits.
  let DX := D.pullbackOver p
  let DY := D.pullbackOver q
  have hcX := hc.pullbackOver p
  have hcY := hc.pullbackOver q
  let t {Z : Scheme.{u}} (r : Z ⟶ D.obj i) :
      D.pullbackOver r ⟶ (Functor.const (Over i)).obj (D.obj i) :=
    { app j := pullback.snd _ _ ≫ r
      naturality j k f := by simp [D.pullbackOver_map_snd_assoc r f] }
  -- The base change `φ` of `g` to the limit, and its base changes `φB j` to the members.
  let φ := pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])
  have : IsIso φ := ‹_›
  let φB (j : Over i) : DX.obj j ⟶ DY.obj j :=
    pullback.map (D.map j.hom) p (D.map j.hom) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])
  have φB_snd (j : Over i) : φB j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g := by simp [φB]
  have π_φB (j : Over i) :
      (c.pullbackOver p).π.app j ≫ φB j = φ ≫ (c.pullbackOver q).π.app j := by
    apply pullback.hom_ext <;> simp [φB, φ]
  have map_φB {j k : Over i} (f : j ⟶ k) : DX.map f ≫ φB k = φB j ≫ DY.map f := by
    apply pullback.hom_ext <;> simp [DX, DY, φB]
  have inv_fst : inv φ ≫ pullback.fst (c.π.app i) p = pullback.fst (c.π.app i) q := by
    rw [IsIso.inv_comp_eq]; simp [φ]
  have inv_snd : inv φ ≫ pullback.snd (c.π.app i) p ≫ g = pullback.snd (c.π.app i) q := by
    rw [IsIso.inv_comp_eq]; simp [φ]
  -- The inverse of `φ` followed by the projection to `X` descends to some member.
  obtain ⟨j, g', hg'₁, hg'₂⟩ :=
    AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation DY (t q) p _ hcY
      (inv φ ≫ pullback.snd _ _ : pullback (c.π.app i) q ⟶ X) (by
        ext j
        simp only [t, NatTrans.comp_app, Functor.const_obj_obj, Functor.const_map_app,
          Category.assoc]
        rw [Cone.pullbackOver_π_app_snd_assoc, ← pullback.condition, ← pullback.condition,
          reassoc_of% inv_fst])
  -- Both composites of `φB j` with this descent are the identity on the limit, hence on some
  -- later member.
  obtain ⟨k, hkj, hk⟩ :=
    AlgebraicGeometry.Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType DY (t q) q _ hcY
      (g' ≫ g) (pullback.snd _ _) (by simp [hg, hg'₂]) rfl (by
        rw [reassoc_of% hg'₁, Cone.pullbackOver_π_app_snd, inv_snd])
  obtain ⟨k', hk'j, hk'⟩ :=
    AlgebraicGeometry.Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType DX (t p) p _ hcX
      (φB j ≫ g') (pullback.snd _ _) (by simp [hg'₂, t, reassoc_of% φB_snd, hg]) rfl (by
        rw [reassoc_of% π_φB, hg'₁, IsIso.hom_inv_id_assoc, Cone.pullbackOver_π_app_snd])
  obtain ⟨l, hlk, hlk', hl⟩ := IsCofiltered.cospan hkj hk'j
  refine ⟨l.left, l.hom,
    ⟨pullback.lift (pullback.fst _ _) (DY.map (hlk ≫ hkj) ≫ g') ?_, ?_, ?_⟩⟩
  · rw [Category.assoc, hg'₂]
    simp [t, DY, pullback.condition]
  · apply pullback.hom_ext
    · simp
    · -- The base change of `g` to `Dₗ` in the goal is `φB l` by definition.
      change φB l ≫ _ ≫ _ = _
      rw [pullback.lift_snd, ← reassoc_of% map_φB, hl, Functor.map_comp_assoc, hk']
      simp [DX]
  · apply pullback.hom_ext
    · simp
    · -- The base change of `g` to `Dₗ` in the goal is `φB l` by definition.
      change _ ≫ φB l ≫ _ = _
      rw [φB_snd, pullback.lift_snd_assoc, Category.assoc, Functor.map_comp_assoc, hk]
      simp [DY]

include hc in
private theorem exists_isIso_pullback_snd [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {i : I} {X : Scheme.{u}} (q : X ⟶ D.obj i)
    [LocallyOfFinitePresentation q] [QuasiCompact q]
    [IsIso (pullback.snd q (c.π.app i))] :
    ∃ (j : I) (a : j ⟶ i), IsIso (pullback.snd q (D.map a)) := by
  let m (s : Scheme.{u}) (t : s ⟶ D.obj i) :=
    pullback.map t q t (𝟙 (D.obj i)) (𝟙 s) q (𝟙 (D.obj i)) (by simp) (by simp)
  have hcomp (s : Scheme.{u}) (t : s ⟶ D.obj i) :
      m s t ≫ pullback.fst t (𝟙 (D.obj i)) = pullback.fst t q := by
    simp [m]
  have : IsIso (pullback.fst (c.π.app i) q) := by
    have h : (pullbackSymmetry (c.π.app i) q).hom ≫
        pullback.snd q (c.π.app i) = pullback.fst (c.π.app i) q := by simp
    rw [← h]
    infer_instance
  have : IsIso (m c.pt (c.π.app i)) := by
    have : IsIso (m c.pt (c.π.app i) ≫
        pullback.fst (c.π.app i) (𝟙 (D.obj i))) := by
      rw [hcomp c.pt (c.π.app i)]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (pullback.fst (c.π.app i) (𝟙 (D.obj i)))
  have : IsIso (pullback.map (c.π.app i) q (c.π.app i) (𝟙 (D.obj i))
      (𝟙 c.pt) q (𝟙 (D.obj i)) (by simp) (by simp)) :=
    ‹IsIso (m c.pt (c.π.app i))›
  obtain ⟨j, a, ha⟩ := @exists_isIso_pullbackMap_of_structure
    I _ _ D _ c hc _ _ i X (D.obj i) q (𝟙 _) _ _ _ _ _ q (by simp)
    ‹IsIso (pullback.map (c.π.app i) q (c.π.app i) (𝟙 (D.obj i))
      (𝟙 c.pt) q (𝟙 (D.obj i)) (by simp) (by simp))›
  have : IsIso (m (D.obj j) (D.map a)) := ha
  have : IsIso (pullback.fst (D.map a) q) := by
    rw [← hcomp (D.obj j) (D.map a)]
    infer_instance
  have h : (pullbackSymmetry q (D.map a)).hom ≫ pullback.fst (D.map a) q =
      pullback.snd q (D.map a) := by simp
  refine ⟨j, a, ?_⟩
  rw [← h]
  infer_instance

include hc in
/-- A locally finitely presented morphism from a quasi-compact scheme to a quasi-compact
quasi-separated scheme becomes an isomorphism at a finite stage if it is one over the limit.
The members of the affine-transition base diagram need not be quasi-compact or quasi-separated.
Stacks, Lemma 32.8.11 (081E). -/
theorem exists_isIso_pullbackMap
    {i : I} {X Y : Scheme.{u}} {p : X ⟶ D.obj i} {q : Y ⟶ D.obj i}
    [CompactSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (g : X ⟶ Y) (hg : g ≫ q = p) [LocallyOfFinitePresentation g]
    [IsIso (pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _)
      (by simp) (by simp [hg]))] :
    ∃ (j : I) (a : j ⟶ i),
      IsIso (pullback.map (D.map a) p (D.map a) q (𝟙 _) g (𝟙 _)
        (by simp) (by simp [hg])) := by
  have : QuasiCompact g := inferInstance
  refine (MorphismProperty.isomorphisms Scheme.{u}).exists_pullbackMap_of_pullbackOver
    c g hg ?_ ‹_›
  intro b hb
  have : ∀ j, CompactSpace ((D.pullbackOver q).obj j) := fun j ↦
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map j.hom) q)
  have : ∀ j, QuasiSeparatedSpace ((D.pullbackOver q).obj j) := fun j ↦
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map j.hom) q)
  have : IsIso (pullback.snd (g ≫ b.inv)
      ((c.pullbackOver q).π.app (Over.mk (𝟙 i)))) := hb
  exact (hc.pullbackOver q).exists_isIso_pullback_snd (g ≫ b.inv)

include hc in
/-- Let `S = lim Dⱼ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps, and let `A` and `B` be schemes over a member `Dᵢ`, with `A` quasi-compact and
quasi-separated over `Dᵢ` and `B` locally of finite presentation over `Dᵢ`. Every morphism
`u : A ×_{Dᵢ} S ⟶ B ×_{Dᵢ} S` over `S` is the base change of a morphism
`v : A ×_{Dᵢ} Dⱼ ⟶ B ×_{Dᵢ} Dⱼ` over some `Dⱼ`, up to the identifications of
`(A ×_{Dᵢ} Dⱼ) ×_{Dⱼ} S` with `A ×_{Dᵢ} S` given by `Over.pullbackCompIsoOfEq`. Stacks,
Lemma 32.10.1 (01ZM), descent of morphisms. -/
theorem exists_overPullback_map_comp_eq [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {i : I} {A B : Over (D.obj i)} [QuasiCompact A.hom]
    [QuasiSeparated A.hom] [LocallyOfFinitePresentation B.hom]
    (u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B) :
    ∃ (j : I) (f : j ⟶ i), c.LiftsAlong u f := by
  have hu : u.left ≫ pullback.snd B.hom (c.π.app i) = pullback.snd A.hom (c.π.app i) := Over.w u
  -- Descend `u`, written with the base as the first factor of the pullbacks.
  obtain ⟨j, f, b, hb₁, hb₂⟩ := hc.exists_pullbackMap_comp_eq (p := A.hom) (q := B.hom)
    ((pullbackSymmetry _ _).hom ≫ u.left ≫ (pullbackSymmetry _ _).inv) (by simp [hu])
  refine ⟨j, f, (Cone.liftsAlong_iff u f).mpr
    ⟨Over.homMk ((pullbackSymmetry _ _).inv ≫ b ≫ (pullbackSymmetry _ _).hom) (by simp [hb₁]), ?_⟩⟩
  have hb := congrArg (· ≫ pullback.snd _ _) hb₂
  simp only [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSymmetry_inv_comp_snd]
    at hb
  -- The identity is checked on the two projections out of `B ×_{Dᵢ} S`.
  ext1
  apply pullback.hom_ext
  · simp [← Over.pullbackCompIsoOfEq_hom_app_left_symmetry_inv_map_assoc (c.w f) A, hb]
  · simp [hu]

include hc in
/-- Let `D` be a cofiltered diagram of quasi-compact quasi-separated schemes with affine
transition maps. Let `A` and `B` be schemes over `Dᵢ`. Over this member, assume that `A` is
quasi-compact and quasi-separated and `B` is locally of finite presentation. Let `P` be a
property of scheme morphisms that respects isomorphisms. Suppose that for every `j ⟶ i`,
a morphism between the base changes of `A` and `B` to `Dⱼ` that acquires `P` over the limit
acquires `P` over some `Dₖ` with `k ⟶ j`.

Then every morphism `u` between the base changes to the limit whose underlying scheme morphism
has `P` descends to a stage morphism with `P`. Its pullback recovers `u` under the canonical
isomorphisms `Over.pullbackCompIsoOfEq`. -/
theorem exists_overPullback_map_comp_eq_with_property [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {i : I}
    {A B : Over (D.obj i)} [QuasiCompact A.hom] [QuasiSeparated A.hom]
    [LocallyOfFinitePresentation B.hom] (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (hP : ∀ {j : I} (f : j ⟶ i)
      (v : (Over.pullback (D.map f)).obj A ⟶ (Over.pullback (D.map f)).obj B),
      P ((Over.pullback (c.π.app j)).map v).left →
        ∃ (k : I) (g : k ⟶ j), P ((Over.pullback (D.map g)).map v).left)
    (u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B)
    (hu : P u.left) :
    ∃ (j : I) (f : j ⟶ i)
      (v : (Over.pullback (D.map f)).obj A ⟶ (Over.pullback (D.map f)).obj B),
      P v.left ∧ (Over.pullback (c.π.app j)).map v ≫ (Over.pullbackCompIsoOfEq (c.w f)).hom.app B =
        (Over.pullbackCompIsoOfEq (c.w f)).hom.app A ≫ u := by
  obtain ⟨j, f, h⟩ := hc.exists_overPullback_map_comp_eq u
  obtain ⟨v, hv⟩ := (Cone.liftsAlong_iff u f).mp h
  obtain ⟨k, g, hg⟩ := hP f v (by
    rw [(Iso.eq_comp_inv ((Over.pullbackCompIsoOfEq (c.w f)).app B)).mpr hv, Iso.app_inv,
      Category.assoc]
    exact (P.overPullback_comp_hom_iff (c.w f) u).mpr hu)
  refine ⟨k, g ≫ f, _, ?_, c.overPullback_map_comp_eq_precomp g hv⟩
  simp only [Over.comp_left, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso, hg]

include hc in
/-- Under the hypotheses of `exists_overPullback_map_comp_eq_with_property`, a morphism
`a : S ×_{Dᵢ} X ⟶ S ×_{Dᵢ} Y` over the limit `S` with property `P` descends to a morphism
`b : Dⱼ ×_{Dᵢ} X ⟶ Dⱼ ×_{Dᵢ} Y` over some `Dⱼ` with `P`. The natural projections from the
pullbacks over `S` to those over `Dⱼ` intertwine `a` and `b`. In the inheritance hypothesis
`hP`, the base is also the first factor of each pullback. -/
theorem exists_pullbackMap_comp_eq_with_property [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {i : I}
    {X Y : Scheme.{u}} {p : X ⟶ D.obj i} {q : Y ⟶ D.obj i}
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation q]
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (hP : ∀ {j : I} (f : j ⟶ i)
      (g : pullback (D.map f) p ⟶ pullback (D.map f) q)
      (hg : g ≫ pullback.fst _ _ = pullback.fst _ _),
      P (pullback.map (c.π.app j) (pullback.fst (D.map f) p) (c.π.app j)
        (pullback.fst (D.map f) q) (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])) →
        ∃ (k : I) (t : k ⟶ j), P (pullback.map (D.map t) (pullback.fst (D.map f) p)
          (D.map t) (pullback.fst (D.map f) q) (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])))
    (a : pullback (c.π.app i) p ⟶ pullback (c.π.app i) q)
    (ha : a ≫ pullback.fst _ _ = pullback.fst _ _) (haP : P a) :
    ∃ (j : I) (hji : j ⟶ i) (b : pullback (D.map hji) p ⟶ pullback (D.map hji) q),
      P b ∧ b ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        pullback.map (c.π.app i) p (D.map hji) p (c.π.app j) (𝟙 X) (𝟙 _) (by simp) (by simp) ≫ b =
          a ≫ pullback.map (c.π.app i) q (D.map hji) q (c.π.app j) (𝟙 Y) (𝟙 _) (by simp)
            (by simp) := by
  -- Exchange the factors over the limit and at each stage by the same slice isomorphism.
  let e {T Z : Scheme.{u}} (t : T ⟶ D.obj i) (r : Z ⟶ D.obj i) :
      (Over.pullback t).obj (Over.mk r) ≅ Over.mk (pullback.fst t r) :=
    Over.isoMk (pullbackSymmetry t r).symm (by simp)
  let u := ((e (c.π.app i) p).homCongr (e (c.π.app i) q)).symm (Over.homMk a ha)
  have : QuasiCompact (Over.mk p).hom := by
    simpa only [Over.mk_hom] using ‹QuasiCompact p›
  have : QuasiSeparated (Over.mk p).hom := by
    simpa only [Over.mk_hom] using ‹QuasiSeparated p›
  have : LocallyOfFinitePresentation (Over.mk q).hom := by
    simpa only [Over.mk_hom] using ‹LocallyOfFinitePresentation q›
  obtain ⟨j, f, v, hv, he⟩ := hc.exists_overPullback_map_comp_eq_with_property
    (A := Over.mk p) (B := Over.mk q) P
    (fun f ↦ P.exists_overPullbackMap_of_pullbackMap (e (D.map f) p) (e (D.map f) q)
      (hP f)) u (by simp [u, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso, haP])
  let b := (e (D.map f) p).homCongr (e (D.map f) q) v
  have hb := Over.w b
  simp only [Over.mk_hom] at hb
  refine ⟨j, f, b.left, ?_, hb, ?_⟩
  · simp only [b, Iso.homCongr_apply, Over.comp_left, P.cancel_left_of_respectsIso,
      P.cancel_right_of_respectsIso, hv]
  -- Transport the two horizontal maps across the factor exchanges.
  have hvb : (e (D.map f) p).hom ≫ b = v ≫ (e (D.map f) q).hom :=
    (e (D.map f) p).eq_inv_comp.mp (Iso.homCongr_apply _ _ v)
  have hua : u ≫ (e (c.π.app i) q).hom = (e (c.π.app i) p).hom ≫
      Over.homMk (V := Over.mk (pullback.fst (c.π.app i) q)) a ha := by
    rw [← Iso.inv_comp_eq, ← Iso.homCongr_apply]
    exact Equiv.apply_symm_apply _ _
  replace hvb := congrArg Over.Hom.left hvb
  replace hua := congrArg Over.Hom.left hua
  simp only [Over.comp_left, Over.homMk_left, e, Over.isoMk_hom_left, Iso.symm_hom] at hvb hua
  -- Precompose with the comparison from the iterated pullback, then use the lift equation.
  have hp := Over.pullbackCompIsoOfEq_hom_app_left_symmetry_inv_map (c.w f) (Over.mk p)
  have hq := Over.pullbackCompIsoOfEq_hom_app_left_symmetry_inv_map (c.w f) (Over.mk q)
  simp only [Over.mk_hom, Over.mk_left] at hp hq
  have he' := congrArg Over.Hom.left he
  simp only [Over.comp_left] at he'
  rw [← cancel_epi (pullbackSymmetry (c.π.app i) p).inv,
    ← cancel_epi ((Over.pullbackCompIsoOfEq (c.w f)).hom.app (Over.mk p)).left,
    reassoc_of% hp, hvb, ← reassoc_of% hua, ← reassoc_of% he', hq]
  simp only [Over.pullback_map_left, Over.pullback_obj_hom, Over.mk_hom,
    pullback.lift_fst_assoc, Category.assoc]

include hc in
/-- Let `S = lim Dⱼ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps, and let `X` and `Y` be quasi-compact, quasi-separated and locally of finite
presentation over a member `Dᵢ`. Every isomorphism `S ×_{Dᵢ} X ≅ S ×_{Dᵢ} Y` over `S` is the base
change of an isomorphism `Dⱼ ×_{Dᵢ} X ≅ Dⱼ ×_{Dᵢ} Y` over some `Dⱼ`. Stacks, Lemmas 32.10.1
(01ZM) and 32.8.11 (081E). -/
theorem exists_iso_pullback_of_iso [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {i : I} {X Y : Scheme.{u}} {p : X ⟶ D.obj i}
    {q : Y ⟶ D.obj i} [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [QuasiCompact q] [QuasiSeparated q] [LocallyOfFinitePresentation q]
    (a : pullback (c.π.app i) p ≅ pullback (c.π.app i) q)
    (ha : a.hom ≫ pullback.fst _ _ = pullback.fst _ _) :
    ∃ (j : I) (t : j ⟶ i) (e : pullback (D.map t) p ≅ pullback (D.map t) q),
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        pullback.map (c.π.app i) p (D.map t) p (c.π.app j) (𝟙 X) (𝟙 _) (by simp) (by simp) ≫
          e.hom = a.hom ≫ pullback.map (c.π.app i) q (D.map t) q (c.π.app j) (𝟙 Y) (𝟙 _)
            (by simp) (by simp) := by
  obtain ⟨j, f, b, hb, hw, he⟩ := hc.exists_pullbackMap_comp_eq_with_property
    (.isomorphisms Scheme) (by
      intro j f g hg h
      have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst (D.map f) q)
      have := locallyOfFinitePresentation_of_comp g (pullback.fst (D.map f) q)
        (hfg := by rw [hg]; infer_instance)
      simp only [MorphismProperty.isomorphisms.iff] at h ⊢
      exact hc.exists_isIso_pullbackMap g hg)
    a.hom ha ((MorphismProperty.isomorphisms.iff _).mpr inferInstance)
  have : IsIso b := (MorphismProperty.isomorphisms.iff _).mp hb
  refine ⟨j, f, asIso b, ?_⟩
  simpa only [asIso_hom] using And.intro hw he

include hc in
/-- Let `S = lim Dᵢ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps, and let `p : X ⟶ D_{i₀}` be quasi-compact, quasi-separated and locally of finite
presentation. If the base change of `p` to `S` is the base change of a morphism `q : Y ⟶ Dⱼ` with
the same finiteness properties and a property `P` stable under base change, then the base change
of `p` to some `Dₖ` has `P`. -/
theorem exists_pullback_snd_of_isPullback (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {i₀ : I} {X : Scheme.{u}}
    (p : X ⟶ D.obj i₀) [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    {j : I} {Y : Scheme.{u}} (q : Y ⟶ D.obj j) [QuasiCompact q] [QuasiSeparated q]
    [LocallyOfFinitePresentation q] (hq : P q) {g : pullback p (c.π.app i₀) ⟶ Y}
    (sq : IsPullback g (pullback.snd p (c.π.app i₀)) q (c.π.app j)) :
    ∃ (k : I) (a : k ⟶ i₀), P (pullback.snd p (D.map a)) := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  -- Base change `p` and `q` to a common stage `Dₖ`; their base changes to `S` are isomorphic.
  obtain ⟨k, ki, kj, -⟩ := IsCofilteredOrEmpty.cone_objs i₀ j
  let p₁ := pullback.snd p (D.map ki)
  let q₁ := pullback.snd q (D.map kj)
  have h₁ := (IsPullback.of_hasPullback (c.π.app k) p₁).flip.paste_horiz
    (IsPullback.of_hasPullback p (D.map ki))
  rw [c.w ki] at h₁
  have h₂ := (IsPullback.of_hasPullback (c.π.app k) q₁).flip.paste_horiz
    (IsPullback.of_hasPullback q (D.map kj))
  rw [c.w kj] at h₂
  let e := h₁.isoPullback ≪≫ sq.isoPullback ≪≫ h₂.isoPullback.symm
  have he : e.hom ≫ pullback.fst (c.π.app k) q₁ = pullback.fst (c.π.app k) p₁ := by
    simp [e]
  -- The isomorphism descends to a later stage `Dₗ`, where the base change of `q` has `P`.
  obtain ⟨l, t, e', he', -⟩ := hc.exists_iso_pullback_of_iso e he
  have hl : P (pullback.fst (D.map t) p₁) := by
    rw [← he']
    exact (P.cancel_left_of_respectsIso _ _).2 (P.pullback_fst _ _ (P.pullback_snd _ _ hq))
  have hl' : P (pullback.snd p₁ (D.map t)) := by
    rw [← pullbackSymmetry_hom_comp_fst]
    exact (P.cancel_left_of_respectsIso _ _).2 hl
  refine ⟨l, t ≫ ki, ?_⟩
  rw [D.map_comp]
  exact MorphismProperty.pullback_snd_comp_of_iterated_pullback _ _ _ hl'

include hc in
/-- A locally finitely presented morphism `g : X ⟶ Y` of schemes over a member `Dᵢ`, from a
quasi-compact scheme to a quasi-compact quasi-separated one, whose base change to the cone point is
an isomorphism has an isomorphism as base change to some member. This is
`CategoryTheory.Limits.IsLimit.exists_isIso_pullbackMap` for the base change functors of over
categories. -/
theorem exists_isIso_overPullback
    {i : I} {X Y : Over (D.obj i)}
    [CompactSpace X.left] [CompactSpace Y.left] [QuasiSeparatedSpace Y.left]
    (g : X ⟶ Y) [LocallyOfFinitePresentation g.left]
    [IsIso ((Over.pullback (c.π.app i)).map g).left] :
    ∃ (j : I) (a : j ⟶ i), IsIso ((Over.pullback (D.map a)).map g).left := by
  let P := MorphismProperty.isomorphisms Scheme.{u}
  have hg : IsIso ((Over.pullback (c.π.app i)).map g).left := inferInstance
  have h := (P.pullbackMap_iff_overPullbackMap (c.π.app i) g).mpr hg
  let := (MorphismProperty.isomorphisms.iff _).mp h
  obtain ⟨j, a, ha⟩ := hc.exists_isIso_pullbackMap g.left (Over.w g)
  exact ⟨j, a, (P.pullbackMap_iff_overPullbackMap (D.map a) g).mp ha⟩

include hc in
/-- Let `S = lim Dⱼ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps, and let `A` and `B` be quasi-compact, quasi-separated and locally of finite
presentation over a member `Dᵢ`. Every isomorphism over `S` between the base changes of `A` and `B`
is the base change of an isomorphism over some `Dⱼ`. This is
`CategoryTheory.Limits.IsLimit.exists_iso_pullback_of_iso` for the base change functors of over
categories. -/
theorem exists_overPullback_iso_comp_eq [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {i : I} {A B : Over (D.obj i)} [QuasiCompact A.hom]
    [QuasiSeparated A.hom] [LocallyOfFinitePresentation A.hom] [QuasiCompact B.hom]
    [QuasiSeparated B.hom] [LocallyOfFinitePresentation B.hom]
    (u : (Over.pullback (c.π.app i)).obj A ≅ (Over.pullback (c.π.app i)).obj B) :
    ∃ (j : I) (f : j ⟶ i) (v : (Over.pullback (D.map f)).obj A ≅ (Over.pullback (D.map f)).obj B),
      (Over.pullback (c.π.app j)).map v.hom ≫ (Over.pullbackCompIsoOfEq (c.w f)).hom.app B =
        (Over.pullbackCompIsoOfEq (c.w f)).hom.app A ≫ u.hom := by
  obtain ⟨j, f, v, hv, hvu⟩ := hc.exists_overPullback_map_comp_eq_with_property
    (.isomorphisms Scheme) (fun {j} f v hv ↦ by
      have : IsIso ((Over.pullback (c.π.app j)).map v).left := hv
      have : QuasiCompact ((Over.pullback (D.map f)).obj A).hom :=
        inferInstanceAs (QuasiCompact (pullback.snd A.hom (D.map f)))
      have : QuasiCompact ((Over.pullback (D.map f)).obj B).hom :=
        inferInstanceAs (QuasiCompact (pullback.snd B.hom (D.map f)))
      have : QuasiSeparated ((Over.pullback (D.map f)).obj B).hom :=
        inferInstanceAs (QuasiSeparated (pullback.snd B.hom (D.map f)))
      have : LocallyOfFinitePresentation ((Over.pullback (D.map f)).obj A).hom :=
        inferInstanceAs (LocallyOfFinitePresentation (pullback.snd A.hom (D.map f)))
      have : LocallyOfFinitePresentation ((Over.pullback (D.map f)).obj B).hom :=
        inferInstanceAs (LocallyOfFinitePresentation (pullback.snd B.hom (D.map f)))
      have := QuasiCompact.compactSpace_of_compactSpace ((Over.pullback (D.map f)).obj A).hom
      have := QuasiCompact.compactSpace_of_compactSpace ((Over.pullback (D.map f)).obj B).hom
      have := quasiSeparatedSpace_of_quasiSeparated ((Over.pullback (D.map f)).obj B).hom
      have := locallyOfFinitePresentation_of_comp v.left ((Over.pullback (D.map f)).obj B).hom
        (hfg := by rw [Over.w]; infer_instance)
      exact hc.exists_isIso_overPullback v)
    u.hom (inferInstanceAs (IsIso ((Over.forget _).mapIso u).hom))
  have : IsIso ((Over.forget _).map v) := hv
  have : IsIso v := isIso_of_reflects_iso v (Over.forget _)
  exact ⟨j, f, asIso v, hvu⟩

include hc in
private theorem exists_mono_pullback_snd {i : I}
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] (p : X ⟶ D.obj i)
    [LocallyOfFiniteType p] [QuasiCompact p]
    [Mono (pullback.snd p (c.π.app i))] :
    ∃ (j : I) (a : j ⟶ i), Mono (pullback.snd p (D.map a)) := by
  have hlim : (MorphismProperty.isomorphisms Scheme.{u}).diagonal
      (pullback.snd p (c.π.app i)) := by
    rw [MorphismProperty.diagonal_isomorphisms]
    exact ‹Mono (pullback.snd p (c.π.app i))›
  let P := MorphismProperty.isomorphisms Scheme.{u}
  let g : Over.mk p ⟶ Over.mk (pullback.snd p p ≫ p) := Over.homMk (pullback.diagonal p)
  have : CompactSpace (Over.mk p : Over (D.obj i)).left := ‹CompactSpace X›
  have : CompactSpace (Over.mk (pullback.snd p p ≫ p) : Over (D.obj i)).left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd p p)
  have : QuasiSeparatedSpace (Over.mk (pullback.snd p p ≫ p) : Over (D.obj i)).left :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd p p)
  have : LocallyOfFinitePresentation g.left := locallyOfFinitePresentation_diagonal p
  have : IsIso ((Over.pullback (c.π.app i)).map g).left :=
    (P.diagonal_pullback_snd_iff_overPullback (c.π.app i) p).mp hlim
  obtain ⟨j, a, ha⟩ := exists_isIso_overPullback hc g
  refine ⟨j, a, ?_⟩
  simpa only [P, MorphismProperty.diagonal_isomorphisms] using
    (P.diagonal_pullback_snd_iff_overPullback (D.map a) p).mpr ha

include hc in
/-- For a cofiltered diagram with affine transition maps, a quasi-compact locally finite type
stage morphism with quasi-compact quasi-separated source becomes a monomorphism at a finite stage
if it is one over the limit. Stacks, Lemma 32.8.14 (07RQ). -/
theorem exists_mono_pullbackMap
    {i : I} {X Y : Scheme.{u}} {p : X ⟶ D.obj i} {q : Y ⟶ D.obj i}
    [CompactSpace X] [QuasiSeparatedSpace X]
    (g : X ⟶ Y) (hg : g ≫ q = p) [QuasiCompact g] [LocallyOfFiniteType g]
    [Mono (pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _)
      (by simp) (by simp [hg]))] :
    ∃ (j : I) (a : j ⟶ i),
      Mono (pullback.map (D.map a) p (D.map a) q (𝟙 _) g (𝟙 _)
        (by simp) (by simp [hg])) := by
  refine (MorphismProperty.monomorphisms Scheme.{u}).exists_pullbackMap_of_pullbackOver
    c g hg ?_ ‹_›
  intro b hb
  have : Mono (pullback.snd (g ≫ b.inv)
      ((c.pullbackOver q).π.app (Over.mk (𝟙 i)))) := hb
  exact exists_mono_pullback_snd (hc.pullbackOver q) (g ≫ b.inv)

include hc in
/-- Let `S = lim Dⱼ` be a cofiltered limit of quasi-compact schemes with affine transition maps,
and let `u v : A ⟶ B` be morphisms of schemes over a member `Dⱼ`, with `A` quasi-compact and `B`
locally of finite type over `Dⱼ`. If the base changes of `u` and `v` to `S` agree, then so do their
base changes to some `Dₖ`. This is Mathlib's
`AlgebraicGeometry.Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType` (Stacks, Tag 01ZC) for
the base change functors of over categories. -/
theorem exists_overPullback_map_eq_map [∀ i, CompactSpace (D.obj i)] {j : I}
    {A B : Over (D.obj j)} [QuasiCompact A.hom] [LocallyOfFiniteType B.hom] (u v : A ⟶ B)
    (huv : (Over.pullback (c.π.app j)).map u = (Over.pullback (c.π.app j)).map v) :
    ∃ (k : I) (g : k ⟶ j),
      (Over.pullback (D.map g)).map u = (Over.pullback (D.map g)).map v := by
  let t : D.pullbackOver A.hom ⟶ (Functor.const (Over j)).obj (D.obj j) :=
    { app k := pullback.snd _ _ ≫ A.hom
      naturality k l f := by simp [D.pullbackOver_map_snd_assoc A.hom f] }
  have hlim := (Over.pullback_map_eq_map_iff _ u v).mp huv
  obtain ⟨k, _, e⟩ := AlgebraicGeometry.Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (D.pullbackOver A.hom) t B.hom _ (hc.pullbackOver A.hom) (i := Over.mk (𝟙 j))
    (pullback.snd _ _ ≫ u.left) (pullback.snd _ _ ≫ v.left) (by simp [t]) (by simp [t])
    (by simpa [Cone.pullbackOver_π_app_snd_assoc] using
      congrArg ((pullbackSymmetry (c.π.app j) A.hom).hom ≫ ·) hlim)
  refine ⟨k.left, k.hom, (Over.pullback_map_eq_map_iff _ u v).mpr ?_⟩
  simpa [D.pullbackOver_map_snd_assoc] using
    congrArg ((pullbackSymmetry A.hom (D.map k.hom)).hom ≫ ·) e

include hc in
/-- **Factorizations spread out.** Let `S = lim Dⱼ` be a cofiltered limit of quasi-compact
quasi-separated schemes with affine transition maps, and let `a : A ⟶ X` and `b : B ⟶ X` be
morphisms of schemes over a member `Dᵢ`, with `A` quasi-compact and quasi-separated, `B` locally of
finite presentation and `X` locally of finite type over `Dᵢ`. If the base change of `a` to `S`
factors through the base change of `b`, then so does the base change of `a` to some `Dⱼ`. -/
theorem exists_comp_overPullback_map_eq [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {i : I} {A B X : Over (D.obj i)} [QuasiCompact A.hom]
    [QuasiSeparated A.hom] [LocallyOfFinitePresentation B.hom] [LocallyOfFiniteType X.hom]
    (a : A ⟶ X) (b : B ⟶ X)
    (u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B)
    (hu : u ≫ (Over.pullback (c.π.app i)).map b = (Over.pullback (c.π.app i)).map a) :
    ∃ (j : I) (f : j ⟶ i) (v : (Over.pullback (D.map f)).obj A ⟶ (Over.pullback (D.map f)).obj B),
      v ≫ (Over.pullback (D.map f)).map b = (Over.pullback (D.map f)).map a := by
  obtain ⟨j, f, hjf⟩ := hc.exists_overPullback_map_comp_eq u
  obtain ⟨v, hv⟩ := (Cone.liftsAlong_iff u f).mp hjf
  let C := Over.pullbackCompIsoOfEq (c.w f)
  -- The base changes to `S` of the two morphisms `(A ×_{Dᵢ} Dⱼ) ⟶ (X ×_{Dᵢ} Dⱼ)` agree.
  have e : (Over.pullback (c.π.app j)).map (v ≫ (Over.pullback (D.map f)).map b) =
      (Over.pullback (c.π.app j)).map ((Over.pullback (D.map f)).map a) := by
    rw [← cancel_mono (C.hom.app X), Functor.map_comp, Category.assoc,
      ← Functor.comp_map (Over.pullback (D.map f)) (Over.pullback (c.π.app j)) b, C.hom.naturality,
      reassoc_of% hv, hu, ← Functor.comp_map, C.hom.naturality]
  have : QuasiCompact ((Over.pullback (D.map f)).obj A).hom := by
    simpa only [Over.pullback_obj_hom] using
      (inferInstanceAs (QuasiCompact (pullback.snd A.hom (D.map f))))
  have : LocallyOfFiniteType ((Over.pullback (D.map f)).obj X).hom := by
    simpa only [Over.pullback_obj_hom] using
      (inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom (D.map f))))
  obtain ⟨k, h, e'⟩ := hc.exists_overPullback_map_eq_map _ _ e
  -- Transport the factorization over `Dₖ` along `(A ×_{Dᵢ} Dⱼ) ×_{Dⱼ} Dₖ ≅ A ×_{Dᵢ} Dₖ`.
  let C' := Over.pullbackCompIsoOfEq (D.map_comp h f).symm
  refine ⟨k, h ≫ f, C'.inv.app A ≫ (Over.pullback (D.map h)).map v ≫ C'.hom.app B, ?_⟩
  rw [Category.assoc, Category.assoc, ← C'.hom.naturality, Functor.comp_map,
    ← Functor.map_comp_assoc, e', ← Functor.comp_map, C'.hom.naturality, Iso.inv_hom_id_app_assoc]

include hc in
/-- **Sections of a locally finitely presented representable presheaf spread out.** Let
`S = lim Dⱼ` be a cofiltered limit of schemes with affine transition maps, let `e : Dᵢ ⟶ T` be a
morphism from a quasi-compact quasi-separated member, and let `F` be a presheaf on schemes over `T`
represented by a scheme locally of finite presentation over `T`. Every section of `F` over `S` is,
for some `j ⟶ i`, the restriction of a section of `F` over `Dⱼ` (Stacks, Tag 01ZC). -/
theorem exists_map_op_homMk_eq_of_representableBy {i : I} [CompactSpace (D.obj i)]
    [QuasiSeparatedSpace (D.obj i)] {T : Scheme.{u}} (e : D.obj i ⟶ T)
    {F : (Over T)ᵒᵖ ⥤ Type w} {Z : Over T} (r : F.RepresentableBy Z)
    [LocallyOfFinitePresentation Z.hom] (x : F.obj (Opposite.op (Over.mk (c.π.app i ≫ e)))) :
    ∃ (j : I) (g : j ⟶ i) (y : F.obj (Opposite.op (Over.mk (D.map g ≫ e)))),
      F.map (Over.homMk (c.π.app j) (c.w_assoc g e) :
        Over.mk (c.π.app i ≫ e) ⟶ Over.mk (D.map g ≫ e)).op y = x := by
  let a := r.homEquiv.symm x
  -- `a` is a morphism `S ⟶ Z ×_T Dᵢ` over `Dᵢ`, which factors through a later member.
  obtain ⟨j, g, b, hb, hbg⟩ := hc.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (pullback.snd Z.hom e) (pullback.lift a.left (c.π.app i) (Over.w a)) (pullback.lift_snd _ _ _)
  refine ⟨j, g, r.homEquiv (Over.homMk (b ≫ pullback.fst _ _)
    (by simp [pullback.condition, reassoc_of% hbg])), ?_⟩
  apply r.homEquiv.symm.injective
  rw [← r.comp_homEquiv_symm, Equiv.symm_apply_apply]
  ext
  simp [reassoc_of% hb, a]

include hc in
/-- **Equalities of sections of a locally finite type representable presheaf spread out.** Let
`S = lim Dⱼ` be a cofiltered limit of schemes with affine transition maps, let `s : Dⱼ ⟶ T` be a
morphism from a quasi-compact member, and let `F` be a presheaf on schemes over `T` represented by
a scheme locally of finite type over `T`. Two sections of `F` over `Dⱼ` whose restrictions to `S`
agree have equal restrictions to some `Dₖ`, for some `k ⟶ j` (Stacks, Tag 01ZC). -/
theorem exists_map_op_homMk_eq_map_op_homMk_of_representableBy {j : I} [CompactSpace (D.obj j)]
    {T : Scheme.{u}} (s : D.obj j ⟶ T) {F : (Over T)ᵒᵖ ⥤ Type w} {Z : Over T}
    (r : F.RepresentableBy Z) [LocallyOfFiniteType Z.hom] {y y' : F.obj (Opposite.op (Over.mk s))}
    (h : F.map (Over.homMk (c.π.app j) : Over.mk (c.π.app j ≫ s) ⟶ Over.mk s).op y =
      F.map (Over.homMk (c.π.app j) : Over.mk (c.π.app j ≫ s) ⟶ Over.mk s).op y') :
    ∃ (k : I) (g : k ⟶ j),
      F.map (Over.homMk (D.map g) : Over.mk (D.map g ≫ s) ⟶ Over.mk s).op y =
        F.map (Over.homMk (D.map g) : Over.mk (D.map g ≫ s) ⟶ Over.mk s).op y' := by
  let u := r.homEquiv.symm y
  let u' := r.homEquiv.symm y'
  have huu' : c.π.app j ≫ u.left = c.π.app j ≫ u'.left := by
    have := congrArg r.homEquiv.symm h
    rw [← r.comp_homEquiv_symm, ← r.comp_homEquiv_symm] at this
    simpa using congrArg CommaMorphism.left this
  -- Restrict to the members over `Dⱼ`, all of which map to `T` through `Dⱼ`.
  let t := ((D.mapCocone (Over.forgetCocone j)).extend s).ι
  obtain ⟨k, g, hg⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType (Over.forget j ⋙ D)
    t Z.hom _ ((Functor.Initial.isLimitWhiskerEquiv (Over.forget j) c).symm hc)
    (i := Over.mk (𝟙 j)) u.left u'.left (by simp [t, u]) (by simp [t, u']) huu'
  have hk : g.left = k.hom := by simpa using Over.w g
  refine ⟨k.left, k.hom, r.homEquiv.symm.injective ?_⟩
  rw [← r.comp_homEquiv_symm, ← r.comp_homEquiv_symm]
  ext
  simpa [← hk] using hg

end CategoryTheory.Limits.IsLimit
