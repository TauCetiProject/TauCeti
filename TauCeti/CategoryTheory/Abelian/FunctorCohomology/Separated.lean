/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Ideal.Maps

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Functors with a closed diagonal

Let `C` be a category whose objects carry commutative rings through a functor
`ι : C ⥤ CommRingCat`, for instance the commutative rings themselves (`ι = 𝟭`) or the commutative
algebras over a ring `k` (`ι` the forgetful functor). A functor `X : C ⥤ Type w` is *separated*,
or has a *closed diagonal* (`CategoryTheory.Functor.IsSeparated X ι`), if for any two points
`x, y ∈ X(A)` there is an ideal `J` of `ι A` such that a map `f : A ⟶ B` makes the images of `x`
and `y` in `X(B)` agree exactly when `ι f` kills `J`.

For the functor of points of a separated scheme, tested on affine schemes, `J` cuts out the
closed subscheme where the two points agree, the preimage of the diagonal.

## Main results

* `CategoryTheory.Functor.IsSeparated.of_mono`: a functor with a monomorphism to a separated
  functor is separated; in particular subfunctors of separated functors are separated.
* `CategoryTheory.Functor.IsSeparated.whiskerLeft`: separatedness is stable under restriction
  along a functor `φ : C' ⥤ C`.
* `CategoryTheory.Functor.IsSeparated.eq_of_forall_map_eq`: two points of a separated functor
  agree if their images agree under a family of maps whose images under `ι` have no common
  kernel.
* `CategoryTheory.Functor.IsSeparated.map_injective_of_injective`: a separated functor sends
  morphisms whose image under `ι` is injective to injective maps.
* `CategoryTheory.Functor.IsSeparated.of_isPullback`: the pullback of two morphisms from
  separated functors is separated.
* `CategoryTheory.Functor.IsSeparated.exists_map_eq_and_factor`: for a separated functor `W` on
  `CommRingCat` and points `w₁ ∈ W(P)` and `w₂ ∈ W(Q)`, constructs a ring `R` with maps from `P`
  and `Q` equalizing `w₁` and `w₂` through which every equalizing pair `(f, l)` factors uniquely.
* `CategoryTheory.Functor.IsSeparated.relativelyRepresentable_uliftCoyonedaEquiv_symm`: a point
  `a ∈ W(T)` of a separated functor `W` on `CommRingCat` is an affine map `Hom(T, -) ⟶ W`.
* `CategoryTheory.Functor.CorepresentableBy.isSeparated`: a corepresentable functor is separated
  when `ι` is faithful.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, Masson, 1970, Chapitre I, §1 (closed
  subfunctors and separated functors).
* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/General/Geometry/EtaleCharts.lean` (declaration `New.Variety.IsSeparatedFunctor`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The definition follows the description of this
  declaration and is stated for an arbitrary category with a ring-valued functor.
* https://github.com/TauCetiProject/TauCeti/pull/46737 (Dharmavati213): the definition,
  `IsSeparated.of_mono`, `IsSeparated.whiskerLeft`, and `CorepresentableBy.isSeparated` are taken
  from the separated-functor part of its `OpenSubfunctor.lean`. The remaining lemmas
  (`IsSeparated.eq_of_forall_map_eq`, `IsSeparated.map_injective_of_injective`,
  `IsSeparated.of_isPullback`, and `IsSeparated.exists_map_eq_and_factor`) are new here.
* `riemann-hypothesis`, https://github.com/leanprover-community/riemann-hypothesis at commit
  `bc0e48a9c6`, file `src/Lib/Cohomology/Etale/ProperFunctors.lean`
  (`New.Variety.IsProperOver.isRelAffine_pointMap`); Apache 2.0, descended from `grh-lean`,
  Copyright 2026 Anthropic, PBC. `IsSeparated.relativelyRepresentable_uliftCoyonedaEquiv_symm`
  states its conclusion for separated functors; the proof here represents the pull-back by a
  quotient of the coproduct instead of passing through the diagonal.
-/

public section

open CategoryTheory Opposite

universe w v u v' u' w'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

/-- A functor `X : C ⥤ Type w` is *separated* for the rings `ι A`, or has a *closed diagonal*, if
for all points `x, y ∈ X(A)` there is an ideal `J` of `ι A` such that a map `f : A ⟶ B` makes
`X(f)(x) = X(f)(y)` exactly when `ι f` kills `J`. -/
def IsSeparated (X : C ⥤ Type w) (ι : C ⥤ CommRingCat.{w'}) : Prop :=
  ∀ ⦃A : C⦄ (x y : X.obj A), ∃ J : Ideal (ι.obj A), ∀ ⦃B : C⦄ (f : A ⟶ B),
    X.map f x = X.map f y ↔ J ≤ RingHom.ker (ι.map f).hom

variable {ι : C ⥤ CommRingCat.{w'}} {X X' : C ⥤ Type w}

/-- Unfolds `CategoryTheory.Functor.IsSeparated`. -/
lemma isSeparated_iff : X.IsSeparated ι ↔ ∀ ⦃A : C⦄ (x y : X.obj A),
    ∃ J : Ideal (ι.obj A), ∀ ⦃B : C⦄ (f : A ⟶ B),
      X.map f x = X.map f y ↔ J ≤ RingHom.ker (ι.map f).hom :=
  Iff.rfl

namespace IsSeparated

/-- A functor with a monomorphism to a separated functor is separated. In particular every
subfunctor `V` of a separated functor is separated (`hX.of_mono V.ι`). -/
lemma of_mono (hX : X.IsSeparated ι) (g : X' ⟶ X) [Mono g] : X'.IsSeparated ι := by
  intro A x y
  obtain ⟨J, hJ⟩ := hX (g.app A x) (g.app A y)
  refine ⟨J, fun B f ↦ ?_⟩
  rw [← hJ f, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact ((mono_iff_injective (g.app B)).1 inferInstance).eq_iff.symm

/-- Restricting a separated functor along `φ : C' ⥤ C` gives a separated functor, for the rings
`ι (φ A')`. -/
lemma whiskerLeft (hX : X.IsSeparated ι) {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C) :
    (φ ⋙ X).IsSeparated (φ ⋙ ι) := fun _ x y ↦ by
  obtain ⟨J, hJ⟩ := hX x y
  exact ⟨J, fun _ f ↦ hJ (φ.map f)⟩

/-- Two points of a separated functor agree if their images agree under a family of maps
`f i : A ⟶ B i` whose images under `ι` have no common kernel, for instance the projections from a
product of rings. -/
lemma eq_of_forall_map_eq (hX : X.IsSeparated ι) {A : C} {κ : Type*} {B : κ → C}
    (f : ∀ i, A ⟶ B i) (hf : ⨅ i, RingHom.ker (ι.map (f i)).hom = ⊥) {x y : X.obj A}
    (h : ∀ i, X.map (f i) x = X.map (f i) y) : x = y := by
  obtain ⟨J, hJ⟩ := hX x y
  have hJ_le : J ≤ ⊥ := hf ▸ le_iInf fun i ↦ (hJ (f i)).1 (h i)
  simpa using (hJ (𝟙 A)).2 (hJ_le.trans bot_le)

/-- If `X` is separated for `ι` and `ι.map f` is injective, then `X.map f` is injective. -/
lemma map_injective_of_injective (hX : X.IsSeparated ι) {A B : C} (f : A ⟶ B)
    (hf : Function.Injective (ι.map f)) : Function.Injective (X.map f) := fun _ _ hxy ↦
  hX.eq_of_forall_map_eq (κ := Unit) (fun _ ↦ f)
    (by simpa using (RingHom.injective_iff_ker_eq_bot (ι.map f).hom).mp hf) fun _ ↦ hxy

/-- The pullback of two morphisms whose sources `Z` and `Y` are separated is separated: two points
of the pullback agree after `f` iff their projections to `Z` and `Y` both agree after `f`, which is
cut out by the join of the two ideals. -/
lemma of_isPullback {V Z Y W : C ⥤ Type w} {q : V ⟶ Z} {v : V ⟶ Y} {u : Z ⟶ W} {p : Y ⟶ W}
    (hZ : Z.IsSeparated ι) (hY : Y.IsSeparated ι) (hpb : IsPullback q v u p) :
    V.IsSeparated ι := by
  intro A x y
  obtain ⟨I, hI⟩ := hZ (q.app A x) (q.app A y)
  obtain ⟨I', hI'⟩ := hY (v.app A x) (v.app A y)
  refine ⟨I ⊔ I', fun B f ↦ ?_⟩
  have heq : V.map f x = V.map f y ↔
      q.app B (V.map f x) = q.app B (V.map f y) ∧
        v.app B (V.map f x) = v.app B (V.map f y) :=
    ⟨fun h ↦ by simp [h], fun ⟨hq, hv⟩ ↦ Limits.Types.ext_of_isPullback (hpb.app B) hq hv⟩
  rw [heq, NatTrans.naturality_apply, NatTrans.naturality_apply,
    NatTrans.naturality_apply, NatTrans.naturality_apply, hI f, hI' f, sup_le_iff]

/-- For a functor `W` on `CommRingCat` with a closed diagonal and points `w₁ ∈ W(P)` and
`w₂ ∈ W(Q)`, there is a ring `R` with maps `φP : P ⟶ R` and `φQ : Q ⟶ R` equalizing `w₁` and `w₂`
in `W(R)` through which every pair of maps `f : P ⟶ O`, `l : Q ⟶ O` equalizing `w₁` and `w₂` in
`W(O)` factors uniquely. The construction takes for `R` the quotient of the coproduct of `P` and
`Q` by the ideal that the closed diagonal attaches to the images of `w₁` and `w₂`. -/
lemma exists_map_eq_and_factor {W : CommRingCat.{u} ⥤ Type w}
    (hW : W.IsSeparated (𝟭 CommRingCat.{u})) {P Q : CommRingCat.{u}}
    (w₁ : W.obj P) (w₂ : W.obj Q) :
    ∃ (R : CommRingCat.{u}) (φP : P ⟶ R) (φQ : Q ⟶ R),
      W.map φP w₁ = W.map φQ w₂ ∧
      ∀ ⦃O : CommRingCat.{u}⦄ (f : P ⟶ O) (l : Q ⟶ O),
        W.map f w₁ = W.map l w₂ → ∃! k : R ⟶ O, φP ≫ k = f ∧ φQ ≫ k = l := by
  let cocone := CommRingCat.coproductCocone P Q
  let hcolim := CommRingCat.coproductCoconeIsColimit P Q
  obtain ⟨I, hI⟩ := (isSeparated_iff.1 hW) (W.map cocone.inl w₁) (W.map cocone.inr w₂)
  let R : CommRingCat.{u} := CommRingCat.of (cocone.pt ⧸ I)
  let π : cocone.pt ⟶ R := CommRingCat.ofHom (Ideal.Quotient.mk I)
  refine ⟨R, cocone.inl ≫ π, cocone.inr ≫ π, ?_, fun O f l hfl ↦ ?_⟩
  · rw [Functor.map_comp_apply, Functor.map_comp_apply]
    exact (hI π).2 (fun r hr ↦ (Ideal.Quotient.eq_zero_iff_mem).2 hr)
  · let h : cocone.pt ⟶ O := Limits.BinaryCofan.IsColimit.desc hcolim f l
    have h_inl : cocone.inl ≫ h = f := Limits.BinaryCofan.IsColimit.inl_desc hcolim f l
    have h_inr : cocone.inr ≫ h = l := Limits.BinaryCofan.IsColimit.inr_desc hcolim f l
    have hI_ker : I ≤ RingHom.ker h.hom := (hI h).1 (by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, h_inl, h_inr, hfl])
    let k : R ⟶ O := CommRingCat.ofHom (Ideal.Quotient.lift I h.hom hI_ker)
    have hπk : π ≫ k = h := CommRingCat.hom_ext
      ((CommRingCat.hom_comp π k).trans (Ideal.Quotient.lift_comp_mk I h.hom hI_ker))
    refine ⟨k, ⟨by rw [Category.assoc, hπk, h_inl], by rw [Category.assoc, hπk, h_inr]⟩,
      fun k' ⟨h₁, h₂⟩ ↦ ?_⟩
    -- maps out of `R` are determined by their composites with `π`, and those by the two
    -- composites with the coproduct inclusions
    have : π ≫ k' = π ≫ k := Limits.BinaryCofan.IsColimit.hom_ext hcolim
      (by rw [← Category.assoc, h₁, hπk, h_inl]) (by rw [← Category.assoc, h₂, hπk, h_inr])
    exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (congrArg CommRingCat.Hom.hom this))

/-- A point `a ∈ W(T)` of a functor `W` on rings with a closed diagonal is an affine map
`Hom(T, -) ⟶ W`: its pull-back along any map `Hom(B, -) ⟶ W`, that is, along any point
`y ∈ W(B)`, is representable by a ring. The construction uses the ring of
`exists_map_eq_and_factor` for `a` and `y`. -/
theorem relativelyRepresentable_uliftCoyonedaEquiv_symm {W : CommRingCat.{u} ⥤ Type (max w u)}
    (hW : W.IsSeparated (𝟭 CommRingCat.{u})) {T : CommRingCat.{u}} (a : W.obj T) :
    uliftCoyoneda.{w}.relativelyRepresentable
      (uliftCoyonedaEquiv.symm a : uliftCoyoneda.{w}.obj (op T) ⟶ W) := by
  intro B g
  obtain ⟨y, rfl⟩ := uliftCoyonedaEquiv.symm.surjective g
  obtain ⟨R, φT, φB, hR, hfac⟩ := hW.exists_map_eq_and_factor a y
  -- a map `k : R ⟶ C` read in `Hom(T, -)` is its composite with `φT`
  have hmap {X : CommRingCat.{u}} (φ : X ⟶ R) {C : CommRingCat.{u}} (k : R ⟶ C) :
      (uliftCoyoneda.{w}.map φ.op).app C (ULift.up k) = ULift.up (φ ≫ k) := rfl
  have happ {X : CommRingCat.{u}} (x : W.obj X) {C : CommRingCat.{u}} (f : X ⟶ C) :
      (uliftCoyonedaEquiv.{w}.symm x).app C (ULift.up f) = W.map f x := by
    rw [uliftCoyonedaEquiv_symm_apply_app, TypeCat.ofHom_apply]
  have hsq : uliftCoyoneda.{w}.map φT.op ≫ uliftCoyonedaEquiv.symm a =
      uliftCoyoneda.{w}.map φB.op ≫ uliftCoyonedaEquiv.symm y := by
    rw [← uliftCoyonedaEquiv_symm_map, ← uliftCoyonedaEquiv_symm_map, hR]
  refine ⟨op R, φB.op, uliftCoyoneda.map φT.op,
    IsPullback.of_forall_isPullback_app fun C ↦ (Limits.Types.isPullback_iff _ _ _ _).2
      ⟨NatTrans.congr_app hsq C, ?_, ?_⟩⟩
  · -- maps out of `R` are determined by their composites with `φT` and `φB`
    rintro ⟨k⟩ ⟨k'⟩ ⟨h₁, h₂⟩
    rw [hmap, hmap] at h₁ h₂
    have hk : W.map (φT ≫ k) a = W.map (φB ≫ k) y := by
      rw [Functor.map_comp_apply, Functor.map_comp_apply, hR]
    exact congrArg ULift.up ((hfac _ _ hk).unique ⟨rfl, rfl⟩
      ⟨(ULift.up_inj.1 h₁).symm, (ULift.up_inj.1 h₂).symm⟩)
  · -- a pair of maps equalizing `a` and `y` factors through `R`
    rintro ⟨f⟩ ⟨l⟩ hfl
    rw [happ, happ] at hfl
    obtain ⟨k, ⟨hk₁, hk₂⟩, -⟩ := hfac f l hfl
    exact ⟨ULift.up k, by rw [hmap, hk₁], by rw [hmap, hk₂]⟩

end IsSeparated

/-- For a functor corepresented by `R` with faithful `ι`, two points `x, y ∈ X(A)` agree after
`f : A ⟶ B` exactly when `ι f` kills the ideal generated by the differences
`ι (e.homEquiv.symm x) r - ι (e.homEquiv.symm y) r`. -/
lemma CorepresentableBy.map_eq_map_iff_span_le [ι.Faithful] {R : C} (e : X.CorepresentableBy R)
    {A B : C} (f : A ⟶ B) (x y : X.obj A) :
    X.map f x = X.map f y ↔
      Ideal.span (Set.range fun r ↦
        ι.map (e.homEquiv.symm x) r - ι.map (e.homEquiv.symm y) r) ≤
        RingHom.ker (ι.map f).hom := by
  -- The points agree after `f` exactly when the maps `R ⟶ B` do, hence their images under `ι`.
  rw [← e.homEquiv.symm.injective.eq_iff, ← e.homEquiv_symm_comp, ← e.homEquiv_symm_comp,
    ← ι.map_injective.eq_iff]
  simp [Ideal.span_le, Set.range_subset_iff, CommRingCat.hom_ext_iff, RingHom.ext_iff, sub_eq_zero]

/-- A functor corepresented by an object `R` is separated when `ι` is faithful: two points
`x, y ∈ X(A)` are maps `φ, ψ : R ⟶ A`, and they agree after `f : A ⟶ B` exactly when `ι f` kills
the ideal generated by the differences `ι φ r - ι ψ r`. -/
lemma CorepresentableBy.isSeparated [ι.Faithful] {R : C} (e : X.CorepresentableBy R) :
    X.IsSeparated ι := fun _ x y ↦
  ⟨_, fun _ f ↦ e.map_eq_map_iff_span_le f x y⟩

end CategoryTheory.Functor
