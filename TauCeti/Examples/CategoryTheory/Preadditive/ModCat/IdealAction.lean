/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.SingleObj
public import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.TNilpotent
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.TNilpotent.SingleObj

/-!
# The action of `2ℤ` on `ℚ` is not superfluous

Nakayama's lemma for all modules says that `I · M` is superfluous in every module `M` as soon as
the left ideal `I` is T-nilpotent. This file shows that T-nilpotence cannot be dropped. Let `I` be
the left morphism ideal of `SingleObj ℤᵐᵒᵖ` corresponding to the ideal `2ℤ`, and let `Q` be the
module over `SingleObj ℤᵐᵒᵖ` corresponding to the abelian group `ℚ`. Since `ℚ` is divisible,
`I · Q = Q`, and `Q` is nonzero, so `I · Q` is not superfluous in `Q`. By Nakayama's lemma, `I` is
not T-nilpotent, and transporting back along the one-object correspondence, neither is the ideal
`2ℤ` of `ℤ`.

## References

* F. W. Anderson, K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., GTM 13, Springer
  (1992), Lemma 28.3, pp. 314–315: a left ideal `J` is left T-nilpotent exactly when `J M ≠ M` for
  every nonzero left module `M`.
-/

public section

open CategoryTheory Limits

namespace TauCeti

open LeftMorphismIdeal

/-- The ideal `2ℤ` acts on `ℚ` with image all of `ℚ`, because `ℚ` is divisible. -/
theorem span_two_smul_top_rat :
    Ideal.span {(2 : ℤ)} • (⊤ : Submodule ℤ ℚ) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  have hx : x = (2 : ℤ) • (x / 2) := by
    rw [zsmul_eq_mul, Int.cast_two, mul_div_cancel₀ x two_ne_zero]
  rw [hx]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) Submodule.mem_top

/-- Over `SingleObj ℤᵐᵒᵖ`, the left ideal corresponding to `2ℤ` acts on the module corresponding to
`ℚ` with image the whole module. -/
theorem smul_singleObjOrderIso_span_two_rat :
    (singleObjOrderIso ℤ (Ideal.span {2})).smul
        ((moduleCatEquivModCat ℤ).functor.obj (ModuleCat.of ℤ ℚ)) = ⊤ := by
  rw [← Ideal.smul_singleObjOrderIso]
  -- The carrier of `ModuleCat.of ℤ ℚ` is `ℚ` by definition, so the ring statement applies.
  exact (congrArg _ span_two_smul_top_rat).trans (map_top _)

/-- The module over `SingleObj ℤᵐᵒᵖ` corresponding to `ℚ` is nonzero. -/
theorem not_isZero_moduleCatEquivModCat_rat :
    ¬ IsZero ((moduleCatEquivModCat ℤ).functor.obj (ModuleCat.of ℤ ℚ)) := fun h ↦ by
  have hQ : IsZero (ModuleCat.of ℤ ℚ) :=
    ((moduleCatEquivModCat ℤ).unitIso.app _).isZero_iff.2
      ((moduleCatEquivModCat ℤ).inverse.map_isZero h)
  have : Subsingleton ℚ := (ModuleCat.isZero_iff_subsingleton).1 hQ
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- Over `SingleObj ℤᵐᵒᵖ`, the action of the left ideal corresponding to `2ℤ` on the module
corresponding to `ℚ` is not superfluous. -/
theorem not_isSuperfluous_smul_singleObjOrderIso_span_two_rat :
    ¬ IsSuperfluous ((singleObjOrderIso ℤ (Ideal.span {2})).smul
        ((moduleCatEquivModCat ℤ).functor.obj (ModuleCat.of ℤ ℚ))) := by
  have : Nontrivial (Subobject ((moduleCatEquivModCat ℤ).functor.obj (ModuleCat.of ℤ ℚ))) :=
    Subobject.nontrivial_of_not_isZero not_isZero_moduleCatEquivModCat_rat
  have : Nontrivial (ModCat.Submodule
      ((moduleCatEquivModCat ℤ).functor.obj (ModuleCat.of ℤ ℚ))) :=
    (ModCat.Submodule.orderIsoSubobject _).toEquiv.nontrivial
  rw [smul_singleObjOrderIso_span_two_rat]
  exact not_isSuperfluous_top

/-- The left morphism ideal of `SingleObj ℤᵐᵒᵖ` corresponding to `2ℤ` is not T-nilpotent: by
Nakayama's lemma for all modules its action on every module would be superfluous, which fails for
the module corresponding to `ℚ`. -/
theorem not_isTNilpotent_singleObjOrderIso_span_two :
    ¬ (singleObjOrderIso ℤ (Ideal.span {2})).IsTNilpotent := fun h ↦
  not_isSuperfluous_smul_singleObjOrderIso_span_two_rat (h.isSuperfluous_smul _)

/-- The ideal `2ℤ` of `ℤ` is not left T-nilpotent, deduced from the one-object category
`SingleObj ℤᵐᵒᵖ`. -/
theorem not_isLeftTNilpotent_span_two :
    ¬ IsLeftTNilpotent (Ideal.span {(2 : ℤ)} : Set ℤ) := by
  rw [← isTNilpotent_singleObjOrderIso_iff]
  exact not_isTNilpotent_singleObjOrderIso_span_two

end TauCeti
