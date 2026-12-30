/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Extension.Class
import TauCeti.Data.ZMod.Two
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Real

/-!
# Recognition of the real Weil extension

For an extension of `Gal(ℂ/ℝ)` by `ℂˣ` inducing the natural Galois action,
`GroupExtension.nonempty_equiv_weilGroupReal_iff` characterizes equivalence to the
real Weil extension by the absence of a splitting.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* `TauCeti.GroupExtension.nonempty_equiv_iff_cohomologyClass_factorSet_eq`.
* `TauCeti.ClassFieldTheory.realBrEquivRelative` and `TauCeti.ClassFieldTheory.realInvEquiv`.
-/

public section

open TauCeti.GroupExtension

namespace TauCeti.ClassFieldTheory.WeilGroupReal

/-- An extension of the real Galois group by the complex units inducing the natural action
is equivalent to the real Weil extension if and only if it does not split. -/
theorem _root_.GroupExtension.nonempty_equiv_weilGroupReal_iff
    {E : Type*} [Group E] (S : GroupExtension ℂˣ E (ℂ ≃ₐ[ℝ] ℂ)) (hS : S.InducesAction) :
    Nonempty (S.Equiv extension) ↔ ¬ Nonempty S.Splitting := by
  let σ := normalizeSection S.surjInvRightHom
  let τ := normalizeSection extension.surjInvRightHom
  have hσ : σ 1 = 1 := normalizeSection_one _
  have hτ : τ 1 = 1 := normalizeSection_one _
  rw [nonempty_equiv_iff_cohomologyClass_factorSet_eq σ τ hσ hτ hS inducesAction_extension,
    σ.nonempty_splitting_iff_cohomologyClass_factorSet_eq_zero hσ hS]
  have hw := τ.cohomologyClass_factorSet_weilGroupReal_ne_zero hτ
  constructor
  · intro h
    rw [h]
    exact hw
  · intro h
    let i := realBrEquivRelative.symm.trans realInvEquiv
    apply i.injective
    rw [ZMod.ne_zero_iff_eq_one.mp ((map_ne_zero_iff i i.injective).mpr h),
      ZMod.ne_zero_iff_eq_one.mp ((map_ne_zero_iff i i.injective).mpr hw)]

end TauCeti.ClassFieldTheory.WeilGroupReal
