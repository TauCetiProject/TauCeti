/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ZariskiDescent
public import TauCeti.CategoryTheory.Elements.TautologicalSection

/-!
# Unit-ideal point loci and Zariski locality for families of ideals

For `X : C ⥤ Type w`, `ι : C ⥤ CommRingCat`, and `I : IdealFamily (Functor.Elements.π X ⋙ ι)`, we
define `IdealFamily.topPoints` (the open subfunctor of points where `I = ⊤`), section lifts
`Functor.sectionLift`, `Functor.sectionNatTrans`, and `IdealFamily.pullbackSection`, and prove the
Zariski-locality comparison criterion `IdealFamily.isZariskiLocallyTop_preimage_topLocus_inf_sup`
(and its specialization `isZariskiLocallyTop_preimage_topLocus_pullbackSection_inf_sup`).

## Provenance

Adapted from `New.Variety.IdealFamily.topPoints` and
`New.Variety.IdealFamily.isZariskiLocallyTop_preimage_topLocus_inf_sup`
(`src/Lib/PadicComparison/Duality/LineIntegration.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
arbitrary categories and universe levels.
-/

public section

open CategoryTheory

universe w w' v u v' u'

namespace CategoryTheory

section Sections

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  (X : C ⥤ Type w) (g : C' ⥤ C)

/-- Lift a functor `g : C' ⥤ C` equipped with a section `q : (g ⋙ X).sections` to a functor
`C' ⥤ X.Elements` sending `c' ↦ Functor.elementsMk X (g.obj c') (q.val c')`. -/
def Functor.sectionLift (q : (g ⋙ X).sections) : C' ⥤ X.Elements where
  obj c' := Functor.elementsMk X (g.obj c') (q.val c')
  map f := ⟨g.map f, q.property f⟩

@[simp]
theorem Functor.sectionLift_obj (q : (g ⋙ X).sections) (c' : C') :
    (Functor.sectionLift X g q).obj c' = Functor.elementsMk X (g.obj c') (q.val c') :=
  (rfl)

/-- Composing `Functor.sectionLift X g q` with `Functor.Elements.π X` recovers `g`. -/
@[simp]
theorem Functor.sectionLift_comp_π (q : (g ⋙ X).sections) :
    Functor.sectionLift X g q ⋙ Functor.Elements.π X = g :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

/-- View a section `q : (g ⋙ X).sections` as a natural transformation
`(Functor.const C').obj PUnit.{w + 1} ⟶ g ⋙ X`. -/
def Functor.sectionNatTrans (q : (g ⋙ X).sections) :
    (Functor.const C').obj PUnit.{w + 1} ⟶ g ⋙ X where
  app c' := TypeCat.ofHom fun _ ↦ q.val c'
  naturality _ _ f := by ext; exact (q.property f).symm

-- `show` normalizes the domain/codomain to `PUnit ⟶ X.obj (g.obj c')` for `simpNF`.
@[simp]
theorem Functor.sectionNatTrans_app_apply (q : (g ⋙ X).sections) (c' : C') (p : PUnit.{w + 1}) :
    (show PUnit.{w + 1} ⟶ X.obj (g.obj c') from (Functor.sectionNatTrans X g q).app c') p =
      q.val c' :=
  (rfl)

end Sections

namespace IdealFamily

section TopPoints

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{w'}} {X : C ⥤ Type w}
  (I : IdealFamily (Functor.Elements.π X ⋙ ι))

/-- For a compatible family `I` of ideals on `X.Elements`, the subfunctor of `X` of points
`x ∈ X.obj c` at which `I` is the unit ideal. -/
def topPoints : Subfunctor X where
  obj c := {x : X.obj c | I.ideal (Functor.elementsMk X c x) = ⊤}
  map {a b} f := fun x hx ↦
    I.ideal_eq_top_of_hom (⟨f, rfl⟩ : Functor.elementsMk X a x ⟶ Functor.elementsMk X b (X.map f x))
      hx

/-- A point `x ∈ X.obj c` lies in `I.topPoints` iff `I.ideal (Functor.elementsMk X c x) = ⊤`. -/
@[simp]
theorem mem_topPoints_iff {c : C} (x : X.obj c) :
    x ∈ I.topPoints.obj c ↔ I.ideal (Functor.elementsMk X c x) = ⊤ :=
  Iff.rfl

/-- On `X.Elements`, `I.topLocus` is the preimage of `I.topPoints` along `tautologicalSection X`. -/
theorem topLocus_eq_preimage_tautologicalSection :
    I.topLocus.{w} = (I.topPoints.whiskerLeft (Functor.Elements.π X)).preimage
      (Functor.tautologicalSection X) := by
  ext a p
  exact (I.mem_topLocus_iff p).trans
    (Functor.mem_preimage_tautologicalSection_iff X I.topPoints a p).symm

/-- Pull back a family of ideals `I` on `X.Elements` along a section `q : (g ⋙ X).sections` to a
family of ideals over `g ⋙ ι`. -/
def pullbackSection {C' : Type u'} [Category.{v'} C'] (g : C' ⥤ C) (q : (g ⋙ X).sections) :
    IdealFamily (g ⋙ ι) where
  ideal c' := I.ideal (Functor.elementsMk X (g.obj c') (q.val c'))
  map_eq f := I.map_eq (⟨g.map f, q.property f⟩ :
    Functor.elementsMk X (g.obj _) (q.val _) ⟶ Functor.elementsMk X (g.obj _) (q.val _))

@[simp]
theorem pullbackSection_ideal {C' : Type u'} [Category.{v'} C'] (g : C' ⥤ C)
    (q : (g ⋙ X).sections) (c' : C') :
    (I.pullbackSection g q).ideal c' = I.ideal (Functor.elementsMk X (g.obj c') (q.val c')) :=
  (rfl)

/-- The unit-ideal locus of `I.pullbackSection g q` is the preimage of `I.topPoints` along
`Functor.sectionNatTrans X g q`. -/
theorem topLocus_pullbackSection {C' : Type u'} [Category.{v'} C'] (g : C' ⥤ C)
    (q : (g ⋙ X).sections) :
    (I.pullbackSection g q).topLocus.{w} =
      (I.topPoints.whiskerLeft g).preimage (Functor.sectionNatTrans X g q) := by
  ext c' p
  rw [(I.pullbackSection g q).mem_topLocus_iff p, pullbackSection_ideal,
    Subfunctor.preimage_obj, Set.mem_preimage, Subfunctor.mem_whiskerLeft_obj_iff,
    mem_topPoints_iff]
  exact (congrArg (fun x ↦ I.ideal (Functor.elementsMk X (g.obj c') x) = ⊤)
    (Functor.sectionNatTrans_app_apply X g q c' p)).to_iff.symm

end TopPoints

section ZariskiLocal

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{w'}}

/-- If every maximal ideal `m` of a ring `ι.obj c` is the kernel of `ι.map f` for some `f : c ⟶ c'`
(`hmax`), and `L, L' : IdealFamily ι` agree at every object where `J : IdealFamily ι` is zero, then
inside `L'.topLocus` the locus `L.topLocus ⊔ J.topLocus` is Zariski-locally everything. -/
theorem isZariskiLocallyTop_preimage_topLocus_inf_sup
    (hmax : ∀ (c : C) (m : Ideal (ι.obj c)), m.IsMaximal →
      ∃ (c' : C) (f : c ⟶ c'), RingHom.ker (ι.map f).hom = m)
    {L L' J : IdealFamily ι} (heq : ∀ c : C, J.ideal c = ⊥ → L.ideal c = L'.ideal c) :
    ((L'.topLocus.{w} ⊓ (L.topLocus.{w} ⊔ J.topLocus.{w})).preimage
      L'.topLocus.{w}.ι).IsZariskiLocallyTop ι := by
  rw [Subfunctor.isZariskiLocallyTop_iff]
  intro c y m hm
  obtain ⟨c', f, hf⟩ := hmax c m hm
  have bot_iff (T : IdealFamily ι) : T.ideal c' = ⊥ ↔ T.ideal c ≤ m := by
    rw [← T.map_eq f, ← hf, Ideal.map_eq_bot_iff_le_ker]
  have hnot : ¬L.ideal c ≤ m ∨ ¬J.ideal c ≤ m := not_and_or.mp fun ⟨hL, hJ⟩ ↦ hm.ne_top <|
    eq_top_mono ((bot_iff L').mp ((heq c' ((bot_iff J).mpr hJ)).symm.trans ((bot_iff L).mpr hL)))
      ((L'.mem_topLocus_iff y.val).mp y.property)
  rcases hnot with hL | hJ
  · obtain ⟨a, ha, htop⟩ := L.exists_notMem_eq_top hL
    exact ⟨a, ha, fun d g hg ↦ ⟨Subtype.prop _, Or.inl ((L.mem_topLocus_iff _).mpr (htop d g hg))⟩⟩
  · obtain ⟨a, ha, htop⟩ := J.exists_notMem_eq_top hJ
    exact ⟨a, ha, fun d g hg ↦ ⟨Subtype.prop _, Or.inr ((J.mem_topLocus_iff _).mpr (htop d g hg))⟩⟩

/-- Specialization of `isZariskiLocallyTop_preimage_topLocus_inf_sup` to two sections `s, s'` of
`g ⋙ X` that agree wherever `J.ideal c' = ⊥`. -/
theorem isZariskiLocallyTop_preimage_topLocus_pullbackSection_inf_sup
    {C' : Type u'} [Category.{v'} C'] {g : C' ⥤ C} {X : C ⥤ Type w}
    (I : IdealFamily (Functor.Elements.π X ⋙ ι))
    (hmax : ∀ (c' : C') (m : Ideal ((g ⋙ ι).obj c')), m.IsMaximal →
      ∃ (d' : C') (f : c' ⟶ d'), RingHom.ker ((g ⋙ ι).map f).hom = m)
    {J : IdealFamily (g ⋙ ι)} {s s' : (g ⋙ X).sections}
    (hagree : ∀ c' : C', J.ideal c' = ⊥ → s.val c' = s'.val c') :
    let L := I.pullbackSection g s
    let L' := I.pullbackSection g s'
    ((L'.topLocus.{w} ⊓ (L.topLocus.{w} ⊔ J.topLocus.{w})).preimage
      L'.topLocus.{w}.ι).IsZariskiLocallyTop (g ⋙ ι) :=
  isZariskiLocallyTop_preimage_topLocus_inf_sup hmax fun c' hc' ↦ by
    rw [pullbackSection_ideal, pullbackSection_ideal, hagree c' hc']

end ZariskiLocal

end IdealFamily

end CategoryTheory
