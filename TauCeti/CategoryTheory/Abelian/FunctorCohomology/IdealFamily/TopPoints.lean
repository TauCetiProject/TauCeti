/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.RelativeProduct
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
public import TauCeti.CategoryTheory.Elements.TautologicalSection

/-!
# Unit-ideal point loci and Zariski locality for families of ideals

For `X : C ⥤ Type w`, `ι : C ⥤ CommRingCat`, and `I : IdealFamily (Functor.Elements.π X ⋙ ι)`, we
define `IdealFamily.topPoints` (the subfunctor of points where `I = ⊤`) and
`IdealFamily.pullbackSection` (pulling `I` back along a section `q : (g ⋙ X).sections`), and prove
the Zariski-locality comparison criterion
`IdealFamily.isZariskiLocallyTop_preimage_topLocus_inf_sup`
(and its specialization `isZariskiLocallyTop_preimage_topLocus_pullbackSection_inf_sup`).

`IdealFamily.exists_ext_lift_relFreeToTensor_of_botLocus_inf_le_botLocus` uses this criterion to
transport the support of a relative cup product. For coefficients with Zariski descent and a diagram
realizing maximal ideals as kernels, if the zero locus of `L'` contains the common zero locus of `L`
and `J`, the diagonal pullback of a class relative to the unit loci of `L` and `J` lifts to the
relative quotient for the unit locus of `L'`. The diagonal first factors through the quotient
relative to the intersection of the unit locus of `L'` with the union of those of `L` and `J`.
Excision extends the class to the desired quotient.

## Provenance

Adapted from `New.Variety.IdealFamily.topPoints` and
`New.Variety.IdealFamily.isZariskiLocallyTop_preimage_topLocus_inf_sup`
(`src/Lib/PadicComparison/Duality/LineIntegration.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
arbitrary categories and universe levels.

The support transport theorem adapts the support step in
`New.Variety.IdealFamily.exists_move_kernel_of_eq_imp_eq`
(`src/Lib/PadicComparison/Duality/LineIntegration.lean`) in
[riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6),
Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory

universe t w w' v u v' u'

namespace CategoryTheory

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

/-- The unit-ideal locus of `I.pullbackSection g q` is the preimage of `I.topPoints` along the
natural transformation `((g ⋙ X).sectionsEquivHom PUnit.{w + 1}) q`. -/
theorem topLocus_pullbackSection {C' : Type u'} [Category.{v'} C'] (g : C' ⥤ C)
    (q : (g ⋙ X).sections) :
    (I.pullbackSection g q).topLocus.{w} =
      (I.topPoints.whiskerLeft g).preimage (((g ⋙ X).sectionsEquivHom PUnit.{w + 1}) q) := by
  ext c' p
  rw [(I.pullbackSection g q).mem_topLocus_iff p, pullbackSection_ideal,
    Subfunctor.preimage_obj, Set.mem_preimage, Subfunctor.mem_whiskerLeft_obj_iff,
    mem_topPoints_iff]
  -- Unfolds `Functor.sectionsEquivHom` and `TypeCat.ofHom`, under which
  -- `(((g ⋙ X).sectionsEquivHom PUnit.{w + 1}) q).app c' p` is definitionally `q.val c'`.
  rfl

end TopPoints

section ZariskiLocal

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{w'}}

/-- If every maximal ideal `m` of a ring `ι.obj c` is the kernel of `ι.map f` for some `f : c ⟶ c'`
(`hmax`), and `L' : IdealFamily ι` is zero at every object where both `L` and `J` are zero, then
inside `L'.topLocus` the locus `L.topLocus ⊔ J.topLocus` is Zariski-locally everything. -/
theorem isZariskiLocallyTop_preimage_topLocus_inf_sup
    (hmax : ∀ (c : C) (m : Ideal (ι.obj c)), m.IsMaximal →
      ∃ (c' : C) (f : c ⟶ c'), RingHom.ker (ι.map f).hom = m)
    {L L' J : IdealFamily ι}
    (hbot : ∀ c : C, L.ideal c = ⊥ → J.ideal c = ⊥ → L'.ideal c = ⊥) :
    ((L'.topLocus.{w} ⊓ (L.topLocus.{w} ⊔ J.topLocus.{w})).preimage
      L'.topLocus.{w}.ι).IsZariskiLocallyTop ι := by
  rw [Subfunctor.isZariskiLocallyTop_iff]
  intro c y m hm
  obtain ⟨c', f, hf⟩ := hmax c m hm
  have bot_iff (T : IdealFamily ι) : T.ideal c' = ⊥ ↔ T.ideal c ≤ m := by
    rw [← T.map_eq f, ← hf, Ideal.map_eq_bot_iff_le_ker]
  have hnot : ¬L.ideal c ≤ m ∨ ¬J.ideal c ≤ m := not_and_or.mp fun ⟨hL, hJ⟩ ↦ hm.ne_top <|
    eq_top_mono ((bot_iff L').mp (hbot c' ((bot_iff L).mpr hL) ((bot_iff J).mpr hJ)))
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
    (((I.pullbackSection g s').topLocus.{w} ⊓
      ((I.pullbackSection g s).topLocus.{w} ⊔ J.topLocus.{w})).preimage
      (I.pullbackSection g s').topLocus.{w}.ι).IsZariskiLocallyTop (g ⋙ ι) :=
  isZariskiLocallyTop_preimage_topLocus_inf_sup hmax fun c' hs hJ ↦ by
    rwa [pullbackSection_ideal, hagree c' hJ, ← pullbackSection_ideal] at hs

section SupportTransport

open Limits Abelian

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]

local notation "Q[" U "]" => cokernel (Functor.whiskerRight (Subfunctor.ι U) AddCommGrpCat.free)
local notation "π[" U "]" =>
  cokernel.π (Functor.whiskerRight (Subfunctor.ι U) AddCommGrpCat.free)

/-- If `L'` is zero wherever both `L` and `J` are zero, a diagonal pullback of a class from the
tensor of the relative quotients for `L.topLocus` and `J.topLocus` has a lift to the relative
quotient for `L'.topLocus`. This requires Zariski descent for `F` and a morphism realizing each
maximal ideal of `ι.obj c` as the kernel of its ring map. The two sides are compared after
forgetting supports. -/
theorem exists_ext_lift_relFreeToTensor_of_botLocus_inf_le_botLocus
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    (hmax : ∀ (c : C) (m : Ideal (ι.obj c)), m.IsMaximal →
      ∃ (d : C) (f : c ⟶ d), RingHom.ker (ι.map f).hom = m)
    {L L' J : IdealFamily ι}
    (hbot : ∀ c : C, L.ideal c = ⊥ → J.ideal c = ⊥ → L'.ideal c = ⊥)
    {n : ℕ} (δ : Ext.{t} (((objectwiseTensor C).obj Q[L.topLocus.{max u v w}]).obj
      Q[J.topLocus.{max u v w}]) F n) :
    ∃ γ : Ext.{t} Q[L'.topLocus.{max u v w}] F n,
      (Ext.mk₀ π[L'.topLocus.{max u v w}]).comp γ (zero_add n) =
        (Ext.mk₀ (π[⊥] ≫
          Subfunctor.relFreeToTensor L.topLocus.{max u v w} J.topLocus
            (𝟙 _) (𝟙 _) bot_le)).comp δ
          (zero_add n) := by
  let U := L.topLocus.{max u v w}
  let U' := L'.topLocus.{max u v w}
  let V := J.topLocus.{max u v w}
  refine Subfunctor.exists_ext_lift_relFreeToTensor_of_isDenseFor U V U' (𝟙 _) (𝟙 _) ?_ δ
  rw [U.preimage_id, V.preimage_id]
  exact (hasZariskiDescent_iff ι F).mp hF _
    (isZariskiLocallyTop_preimage_topLocus_inf_sup hmax hbot)

end SupportTransport

end ZariskiLocal

end IdealFamily

end CategoryTheory
