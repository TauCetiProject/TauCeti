/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.WeilRestriction.Cover
public import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Closed conditions on sections over a field

Suppose a scheme over a field represents the sections of a family over
another scheme over that field. A closed immersion into the family imposes
a closed condition on the representing scheme. Its ideal is the closed
Weil restriction of the pullback of the defining ideal along evaluation.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- If sections of a scheme over a fixed scheme over a field are represented,
the sections that factor through a closed subscheme are represented by a
closed subscheme of the original section scheme. -/
theorem exists_closedImmersion_sectionScheme {A C : Over X} (j : A ⟶ C)
    [IsClosedImmersion j.left] {W : Over (Spec (.of k))}
    (ev : (Over.pullback f).obj W ⟶ C)
    (hb : ∀ T : Over (Spec (.of k)), Function.Bijective
      (fun t : T ⟶ W ↦ (Over.pullback f).map t ≫ ev)) :
    ∃ (R : Over (Spec (.of k))) (i : R ⟶ W) (_ : IsClosedImmersion i.left)
      (e : (Over.pullback f).obj R ⟶ A), e ≫ j = (Over.pullback f).map i ≫ ev ∧
        ∀ T : Over (Spec (.of k)),
          Function.Bijective (fun t : T ⟶ R ↦ (Over.pullback f).map t ≫ e) := by
  let p := pullback.fst W.hom f
  let I := j.left.ker.comap ev.left
  let J := I.weilRestriction p
  have hJ : J.IsWeilRestriction p I :=
    Scheme.IdealSheafData.isWeilRestriction_of_isPullback_spec_field
      (IsPullback.of_hasPullback W.hom f) I
  have hI {T : Over (Spec (.of k))} (t : T ⟶ W) :
      J ≤ t.left.ker ↔ j.left.ker ≤ ((Over.pullback f).map t ≫ ev).left.ker := by
    rw [hJ.le_ker_iff_of_isPullback (Over.isPullback_pullback_map_left f t).flip,
      ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_ker, Over.comp_left]
  let R := Over.mk (J.subschemeι ≫ W.hom)
  let i : R ⟶ W := Over.homMk J.subschemeι rfl
  have hi : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion J.subschemeι)
  have hker : J ≤ i.left.ker := (J.ker_subschemeι).ge
  let e := TauCeti.closedImmersionOverLift j ((Over.pullback f).map i ≫ ev) ((hI i).mp hker)
  have he : e ≫ j = (Over.pullback f).map i ≫ ev := TauCeti.closedImmersionOverLift_comp _ _ _
  have : Mono j := Over.mono_of_mono_left j
  have : Mono i := Over.mono_of_mono_left i
  refine ⟨R, i, hi, e, he, fun T ↦ ⟨?_, ?_⟩⟩
  · intro a b h
    apply (cancel_mono i).mp
    apply (hb T).1
    simpa only [Functor.map_comp, Category.assoc, ← he] using congrArg (· ≫ j) h
  · intro s
    obtain ⟨t, ht⟩ := (hb T).2 (s ≫ j)
    change (Over.pullback f).map t ≫ ev = s ≫ j at ht
    have htker : J ≤ t.left.ker := (hI t).mpr (by
      rw [ht, Over.comp_left]
      exact Scheme.Hom.le_ker_comp _ _)
    have ht' : i.left.ker ≤ t.left.ker := J.ker_subschemeι.le.trans htker
    let a := TauCeti.closedImmersionOverLift i t ht'
    have ha : a ≫ i = t := TauCeti.closedImmersionOverLift_comp _ _ _
    refine ⟨a, (cancel_mono j).mp ?_⟩
    rw [Category.assoc, he, ← Functor.map_comp_assoc, ha, ht]

end AlgebraicGeometry
