/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AlmostSplit.Sequence
public import TauCeti.CategoryTheory.Exact.YonedaExt.Basic
public import TauCeti.CategoryTheory.Minimal

/-!
# Minimality and almost split conflations

In an exact category a conflation is almost split as soon as its deflation is minimal
right almost split, or its inflation is minimal left almost split. The pushout argument uses only
conflations, so it applies in particular to the induced exact structure of an extension-closed
subcategory.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), V.1.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {S : ShortComplex C}

namespace ExactStructure

variable [HasZeroObject C] [HasBinaryBiproducts C] (E : ExactStructure C)

private theorem isAlmostSplit_of_minimal_deflation {X Z : C} (e : E.Extension Z X)
    (hg : IsRightAlmostSplit e.shortComplex.g) (hmin : IsRightMinimal e.shortComplex.g) :
    e.shortComplex.IsAlmostSplit := by
  refine ⟨e.shortExact, isLeftAlmostSplit_iff.2 ⟨?_, ?_⟩, hg⟩
  · exact fun h ↦ hg.not_isSplitEpi
      ((Ext1.mk_eq_zero_iff_isSplitEpi e).1 ((Ext1.mk_eq_zero_iff_isSplitMono e).2 h))
  · intro W f hf
    apply (Ext1.mk_pushout_eq_zero_iff e f).mp
    rw [Ext1.pushout_mk, Ext1.mk_eq_zero_iff_isSplitEpi]
    by_contra hp
    -- A nonsplit pushout would give an endomorphism fixing the original deflation.
    obtain ⟨t, ht⟩ := hg.factors _ (e.pushout f).g hp
    have hb : (e.pushoutInl f ≫ t) ≫ e.g = e.g := by simp [Category.assoc, ht]
    have := hmin.isIso _ hb
    have hinv := (IsIso.inv_comp_eq (e.pushoutInl f ≫ t)).2 hb.symm
    have hzero : ((e.pushout f).f ≫ t ≫ inv (e.pushoutInl f ≫ t)) ≫ e.g = 0 := by
      simp [Category.assoc, hinv, ht]
    let r := e.isKernelCokernelPair.lift _ hzero
    have hr : r ≫ e.f = (e.pushout f).f ≫ t ≫ inv (e.pushoutInl f ≫ t) :=
      e.isKernelCokernelPair.lift_f _ hzero
    have := e.isKernelCokernelPair.mono_f
    apply hf
    refine IsSplitMono.mk' ⟨r, (cancel_mono e.f).1 ?_⟩
    rw [Category.assoc, hr, ← e.f_pushoutInl_assoc, Category.id_comp]
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- A conflation whose deflation is minimal right almost split is almost split. -/
theorem isAlmostSplit_of_isRightAlmostSplit (hS : E.Conflation S) (hg : IsRightAlmostSplit S.g)
    (hmin : IsRightMinimal S.g) : S.IsAlmostSplit := by
  revert hg hmin
  simpa only [Extension.ofConflation_shortComplex] using
    E.isAlmostSplit_of_minimal_deflation (Extension.ofConflation S hS)

/-- A conflation whose inflation is minimal left almost split is almost split. -/
theorem isAlmostSplit_of_isLeftAlmostSplit (hS : E.Conflation S) (hf : IsLeftAlmostSplit S.f)
    (hmin : IsLeftMinimal S.f) : S.IsAlmostSplit :=
  ShortComplex.isAlmostSplit_op_iff.mp
    (E.op.isAlmostSplit_of_isRightAlmostSplit ((E.op_conflation_op_iff S).mpr hS)
      (isRightAlmostSplit_op_iff.mpr hf) ((isRightMinimal_op_iff _).mpr hmin))

end ExactStructure

end TauCeti
