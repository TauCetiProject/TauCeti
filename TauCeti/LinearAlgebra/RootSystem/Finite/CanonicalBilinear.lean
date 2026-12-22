/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# The sign of the canonical bilinear form on two roots

For a finite root pairing over a linearly ordered commutative ring, the canonical bilinear form
`RootPairing.RootForm` of two roots `αᵢ`, `αⱼ` has the same sign as the pairing `⟨αᵢ, αⱼ^∨⟩`.
Mathlib records this for the form `RootPairing.posRootForm` restricted to the span of the roots
and for `RootPairing.pairingIn`; this file states it for `RootPairing.RootForm` and
`RootPairing.pairing` themselves, with no integrality hypothesis. It also bounds the values of the
roots by the canonical form.

## Main results

* `RootPairing.zero_lt_rootForm_root_root_iff`: `0 < B(αᵢ, αⱼ) ↔ 0 < ⟨αᵢ, αⱼ^∨⟩`.
* `RootPairing.rootForm_root_root_le_zero_iff`: `B(αᵢ, αⱼ) ≤ 0 ↔ ⟨αᵢ, αⱼ^∨⟩ ≤ 0`.
* `RootPairing.rootForm_root_self_mul_coroot'`: `B(αₖ, αₖ) ⟨x, αₖ^∨⟩ = 2 B(αₖ, x)`, the pointwise
  form of Mathlib's `RootPairing.rootForm_self_smul_coroot`.
* `RootPairing.abs_root'_le_of_corootForm_le`: a bound for the roots at `y`, when the canonical form
  is at most as large at `y` as at `x`.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [Fintype ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) {i j : ι}

/-- The canonical bilinear form of two roots is positive exactly when their pairing is. -/
lemma zero_lt_rootForm_root_root_iff :
    0 < P.RootForm (P.root i) (P.root j) ↔ 0 < P.pairing i j := by
  have h₁ := P.algebraMap_posRootForm_posForm R (P.rootSpanMem R i) (P.rootSpanMem R j)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h₁
  rw [← h₁, ← pairingIn_eq_pairing]
  exact (P.posRootForm R).zero_lt_apply_root_root_iff i j

/-- The canonical bilinear form of two roots is nonpositive exactly when their pairing is. -/
lemma rootForm_root_root_le_zero_iff :
    P.RootForm (P.root i) (P.root j) ≤ 0 ↔ P.pairing i j ≤ 0 := by
  rw [← not_iff_not, not_le, not_le, zero_lt_rootForm_root_root_iff]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- For the canonical bilinear form, `B(αₖ, αₖ) ⟨x, αₖ^∨⟩ = 2 B(αₖ, x)`. This is the pointwise
form of `RootPairing.rootForm_self_smul_coroot`. -/
lemma rootForm_root_self_mul_coroot' (k : ι) (x : M) :
    P.RootForm (P.root k) (P.root k) * P.coroot' k x = 2 * P.RootForm (P.root k) x := by
  simpa [two_mul, toLinearMap_apply_apply_Polarization, -Polarization_apply] using
    congrArg (P.toLinearMap x) (P.rootForm_self_smul_coroot k)

/-- If the canonical form at `y` is at most its value at `x`, and `C` bounds every root at `x`, then
`|Φ| C` bounds every root at `y`. -/
theorem abs_root'_le_of_corootForm_le {x y : N} {C : R} (hC : ∀ j, |P.root' j x| ≤ C)
    (h : P.CorootForm y y ≤ P.CorootForm x x) (j : ι) : |P.root' j y| ≤ Fintype.card ι * C := by
  rw [corootForm_apply_apply, corootForm_apply_apply] at h
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC j)
  -- Each of the `|Φ|` squares in the form at `x` is at most `C²`.
  have hx : ∑ i, P.root' i x * P.root' i x ≤ Fintype.card ι * C ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (C ^ 2) fun i _ ↦ ?_).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ])
    rw [← pow_two]
    exact sq_le_sq' (abs_le.mp (hC i)).1 (abs_le.mp (hC i)).2
  have hcard : (1 : R) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  -- One square is at most the form at `y`, hence at most the form at `x`.
  calc P.root' j y ^ 2 ≤ ∑ i, P.root' i y * P.root' i y := by
        rw [pow_two]
        exact Finset.single_le_sum (f := fun i ↦ P.root' i y * P.root' i y)
          (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
    _ ≤ Fintype.card ι * C ^ 2 := h.trans hx
    _ ≤ Fintype.card ι * (Fintype.card ι * C ^ 2) :=
        le_mul_of_one_le_left (by positivity) hcard
    _ = (Fintype.card ι * C) ^ 2 := by ring

end RootPairing
