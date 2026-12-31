/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Square classes of radicands with the same Galois action

Let `F/K` be a Galois extension, and let `s`, `r`, `r'` be square roots in `F`
of elements `b`, `β`, `β'` of `K`. If the automorphisms fixing `s` act in the same way on `r` and
`r'`, then `β'` lies in the square class of `β` or of `b β`. This is Kummer theory for `K(s, r)`
over `K(s)`. In characteristic two all three elements are squares in `K`.

## Main results

* `TauCeti.isSquare_mul_or_isSquare_mul_mul_of_forall_apply_eq_iff`: `β β'` or `b β β'` is a square
  in `K`.
-/

public section

open IntermediateField

namespace TauCeti

/-- Let `F/K` be a Galois extension, and let `s`, `r`, `r'` in `F` be square roots of `b`, `β`, `β'`
in `K`. If an automorphism fixing `s` fixes `r` exactly when it fixes `r'`, then `β β'` or `b β β'`
is a square in `K`. -/
theorem isSquare_mul_or_isSquare_mul_mul_of_forall_apply_eq_iff {K F : Type*} [Field K] [Field F]
    [Algebra K F] [IsGalois K F] {b β β' : K} {s r r' : F}
    (hs : s ^ 2 = algebraMap K F b) (hr : r ^ 2 = algebraMap K F β)
    (hr' : r' ^ 2 = algebraMap K F β') (h : ∀ σ : F ≃ₐ[K] F, σ s = s → (σ r = r ↔ σ r' = r')) :
    IsSquare (β * β') ∨ IsSquare (b * (β * β')) := by
  have hrr : (r * r') ^ 2 = algebraMap K F (β * β') := by rw [mul_pow, hr, hr', map_mul]
  -- The product `r r'` is fixed by the automorphisms that fix `s`, so it lies in `K(s)`.
  have hmem : r * r' ∈ K⟮s⟯ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K⟮s⟯, mem_fixedField_iff]
    intro σ hσ
    rw [fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hσ
    rcases σ.apply_eq_or_eq_neg_of_sq_eq hr with h1 | h1
    · rw [map_mul, h1, (h σ hσ).mp h1]
    rcases σ.apply_eq_or_eq_neg_of_sq_eq hr' with h2 | h2
    · rw [map_mul, h2, (h σ hσ).mpr h2]
    · rw [map_mul, h1, h2, neg_mul_neg]
  -- In characteristic two, automorphisms fix square roots of elements of `K`.
  have hbot₂ (h2 : (2 : K) = 0) : r * r' ∈ (⊥ : IntermediateField K F) := by
    have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
      (by rw [← map_ofNat (algebraMap K F) 2, h2, map_zero])
    refine (InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ ↦ ?_
    exact (σ.apply_eq_or_eq_neg_of_sq_eq hrr).elim id fun h ↦ h.trans (CharTwo.neg_eq _)
  by_cases hbot : r * r' ∈ (⊥ : IntermediateField K F)
  · exact .inl ((TauCeti.IntermediateField.adjoin_simple_eq_bot_iff_isSquare hrr).mp
      (adjoin_simple_eq_bot_iff.mpr hbot))
  · have : NeZero (2 : K) := ⟨fun h2 ↦ hbot (hbot₂ h2)⟩
    -- Now `r r' = q s` with `q ∈ K`, so `b β β' = (q b)²`.
    obtain ⟨q, hq⟩ := TauCeti.IntermediateField.exists_algebraMap_mul_eq_of_mem_adjoin_simple
      hs hrr hmem hbot
    refine .inr ⟨q * b, (algebraMap K F).injective ?_⟩
    rw [map_mul, ← hrr, ← hq, mul_pow, hs]
    simp only [map_mul]
    ring

end TauCeti
