/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Reverse
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Reverse
import TauCeti.CategoryTheory.Monoidal.Ext

/-!
# The braiding of the F-symbol model given by reversed R-symbols

R-symbols `Q` for F-symbols `P` give a braiding on the model of `P`. The reversed R-symbols
`Q.reverse` give the reversed braiding, whose isomorphism `V ⊗ W ≅ W ⊗ V` is the inverse of the
original isomorphism `W ⊗ V ≅ V ⊗ W`. For a pivotal structure on the model whose twist is ribbon,
reversing the R-symbols replaces the scalar `θ_a` of the twist by `θ_a⁻¹`.

## Main results

* `TauCeti.PreRSymbols.reverse_braiding`: the isomorphism given by reversed pre-R-symbols.
* `TauCeti.RSymbols.reverse_braidedCategory`: the braided category structure given by `Q.reverse`
  is Mathlib's `CategoryTheory.reverseBraiding` of the one given by `Q`.
* `TauCeti.RSymbols.twistScalar_reverse`: on an object whose endomorphisms are exactly the scalars,
  the scalar of a ribbon twist for `Q.reverse` is inverse to the one for `Q`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 8.1.4
  and (8.3), p. 195, for the reversed braiding.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti

open FSymbols

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {P : FSymbols R N}

/-- The isomorphism `V ⊗ W ≅ W ⊗ V` given by reversed pre-R-symbols is the inverse of the
isomorphism `W ⊗ V ≅ V ⊗ W` given by the original ones. -/
@[simp]
theorem PreRSymbols.reverse_braiding (X : PreRSymbols P) (V W : Model P.toPreFSymbols) :
    X.reverse.braiding V W = (X.braiding W V).symm := by
  ext c ⟨a, b, v, w, i⟩ ⟨b', a', w', v', j⟩
  rw [Iso.symm_hom]
  by_cases h : a = a' ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := h
    rw [braiding_hom_entry, braiding_inv_entry, reverse_Rinv]
    simp only [and_comm]
  · rw [not_and_or] at h
    rw [braiding_hom_entry_of_grade_ne _ _ _ _ _ _ _ _ _ h,
      braiding_inv_entry_of_grade_ne _ _ _ _ _ _ _ _ _ h.symm]

/-- **The reversed braiding of the model.** The braided category structure given by the reversed
R-symbols is the reversed braiding of the one given by the original R-symbols. -/
@[simp]
theorem RSymbols.reverse_braidedCategory (Q : RSymbols P) :
    Q.reverse.braidedCategory =
      letI := Q.braidedCategory
      reverseBraiding (Model P.toPreFSymbols) := by
  refine BraidedCategory.ext fun V W ↦ ?_
  rw [braidedCategory_braiding, reverse_toPreRSymbols, PreRSymbols.reverse_braiding,
    ← braidedCategory_braiding]
  -- The braiding of the reducible definition `reverseBraiding` is `(β_ W V).symm`.
  rfl

/-- **The twist of reversed R-symbols.** Fix a pivotal structure on the model, and let `V` be an
object whose endomorphisms are exactly the scalars, so that the twist at `V` is a scalar `θ_V`. If
the twist at `Vᘁ` is the mate of the twist at `V`, then replacing the R-symbols `Q` by `Q.reverse`
replaces `θ_V` by `θ_V⁻¹`. If the twist is ribbon, the condition on the mate holds for every object,
by `TauCeti.RibbonCategory.twist_rightDual`, but the condition on the endomorphisms is still needed.
For `V = simple P a` the theorem says that reversal replaces `θ_a` by `θ_a⁻¹`. -/
theorem RSymbols.twistScalar_reverse {R : Type v} [CommRing R] {P : FSymbols R N} (Q : RSymbols P)
    [RigidCategory (Model P.toPreFSymbols)] [PivotalCategory (Model P.toPreFSymbols)]
    {V : Model P.toPreFSymbols}
    (h : letI := Q.braidedCategory;
      (balancedOfBraidedPivotal (Model P.toPreFSymbols)).twist.hom.app (Vᘁ) =
        ((balancedOfBraidedPivotal (Model P.toPreFSymbols)).twist.hom.app V)ᘁ)
    (hV : Function.Bijective (algebraMap R (End V))) :
    (letI := Q.reverse.braidedCategory;
      letI := balancedOfBraidedPivotal (Model P.toPreFSymbols);
      BalancedCategory.twistScalar hV) =
    (letI := Q.braidedCategory;
      letI := balancedOfBraidedPivotal (Model P.toPreFSymbols);
      BalancedCategory.twistScalar hV)⁻¹ := by
  rw [Q.reverse_braidedCategory]
  let := Q.braidedCategory
  exact twistScalar_reverseBraiding h hV

end TauCeti
