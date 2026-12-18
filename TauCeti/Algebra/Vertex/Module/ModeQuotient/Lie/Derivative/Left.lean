/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.LoopBracket
import TauCeti.RingTheory.Binomial
import TauCeti.Algebra.Vertex.Truncation

/-!
# Left derivative descent of the mode bracket

The raw bracket vanishes when its first argument belongs to the image of
the translation-plus-loop derivative.

`TauCeti.Ring.sum_range_choose_smul_single_nat_mul_shift` handles the binomial-weighted
index shift, including its zero endpoint.
`TauCeti.Ring.sum_range_succ_mul_choose_succ_smul_single_add` handles successor-weighted
recombination. Left and right derivative descent use these two Finsupp shift identities.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.Ring

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- Shift the finite binomial-weighted derivative sum by one, including its zero endpoint. -/
theorem sum_range_choose_smul_single_nat_mul_shift
    {V : Type*} [AddCommMonoid V] [Module R V]
    (m k : ℤ) (f : ℤ → V) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), _root_.Ring.choose (m : R) i •
      Finsupp.single (m + k - i) ((i : R) • f ((i : ℤ) - 1))) =
      ∑ i ∈ Finset.range N,
        (((i : R) + 1) * _root_.Ring.choose (m : R) (i + 1)) •
          Finsupp.single (m + k - i - 1) (f (i : ℤ)) := by
  classical
  rw [Finset.sum_range_succ' (fun i ↦ _root_.Ring.choose (m : R) i •
    Finsupp.single (m + k - i) ((i : R) • f ((i : ℤ) - 1))) N]
  simp only [Nat.cast_zero, zero_smul, Finsupp.single_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finsupp.smul_single, smul_smul]
  push_cast
  rw [sub_add_eq_sub_sub, add_sub_cancel_right]
  congr 2
  ring

/-- Combine a successor-weighted binomial sum with a scalar multiple of the unshifted sum. -/
theorem sum_range_succ_mul_choose_succ_smul_single_add
    {V : Type*} [AddCommMonoid V] [Module R V]
    (m k : ℤ) (f : ℕ → V) (N : ℕ) (hN : f N = 0) :
    (∑ i ∈ Finset.range N, (((i : R) + 1) * _root_.Ring.choose (m : R) (i + 1)) •
      Finsupp.single (m + k - i - 1) (f i)) +
      (k : R) • (∑ i ∈ Finset.range (N + 1), _root_.Ring.choose (m : R) i •
        Finsupp.single (m + k - i - 1) (f i)) =
      ∑ i ∈ Finset.range (N + 1), _root_.Ring.choose (m : R) i •
        ((m + k - i : ℤ) : R) • Finsupp.single (m + k - i - 1) (f i) := by
  classical
  rw [Finset.sum_range_succ, hN, Finsupp.single_zero, smul_zero, add_zero,
    Finset.sum_range_succ, hN, Finsupp.single_zero, smul_zero, smul_zero, add_zero,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [succ_mul_choose_succ, smul_smul, smul_smul, ← add_smul]
  congr 1
  push_cast
  have hchoose := choose_mul_add_one_eq (m - 1 : R) i
  simp only [sub_add_cancel] at hchoose
  calc
    (m : R) * _root_.Ring.choose ((m : R) - 1) i +
        (k : R) * _root_.Ring.choose (m : R) i =
      _root_.Ring.choose (m - 1 : R) i * (m : R) +
        _root_.Ring.choose (m : R) i * (k : R) := by ring
    _ = _root_.Ring.choose (m : R) i * ((m : R) - (i : R)) +
        _root_.Ring.choose (m : R) i * (k : R) := by rw [hchoose]
    _ = _root_.Ring.choose (m : R) i * ((m : R) + (k : R) - (i : R)) := by ring


end TauCeti.Ring

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]

private theorem translated_sum (A : FormalVertexAxioms 𝕜 V)
    (m k : ℤ) (a b : V) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), Ring.choose (R := ℤ) m i •
      Finsupp.single (m + k - i) (((A.field (A.translation a))[[(i : ℤ)]]) b)) =
      ∑ i ∈ Finset.range N,
        -(((i : ℤ) + 1) * Ring.choose (R := ℤ) m (i + 1)) •
          Finsupp.single (m + k - i - 1) (((A.field a)[[(i : ℤ)]]) b) := by
  classical
  have ht (i : ℕ) : ((A.field (A.translation a))[[(i : ℤ)]]) b =
      -(i : ℤ) • ((A.field a)[[(i : ℤ) - 1]]) b := by
    rw [A.ncoeff_field_translation, LinearMap.smul_apply]
  rw [Finset.sum_congr rfl (fun i _ ↦ by rw [ht i])]
  simpa only [neg_smul, Finsupp.single_neg, smul_neg, Finset.sum_neg_distrib, Int.cast_id] using
    congrArg Neg.neg (TauCeti.Ring.sum_range_choose_smul_single_nat_mul_shift
      (R := ℤ) m k (fun i ↦ ((A.field a)[[i]]) b) N)

/-- A derivative generator brackets to zero from the left, already on the raw mode space. -/
theorem rawBracket_modeDerivation_single_left_eq_zero (A : FormalVertexAxioms 𝕜 V)
    (m k : ℤ) (a b : V) :
    rawBracket A (A.modeDerivation (Finsupp.single m a)) (Finsupp.single k b) = 0 := by
  classical
  obtain ⟨N, hN⟩ := A.exists_product_cutoff_finset_nat
    {(a, b), (A.translation a, b)} Prod.fst Prod.snd
  have hb (i : ℕ) (hi : N ≤ i) : ((A.field a)[[(i : ℤ)]]) b = 0 :=
    hN (a, b) (by simp) i hi
  have ht (i : ℕ) (hi : N ≤ i) : ((A.field (A.translation a))[[(i : ℤ)]]) b = 0 :=
    hN (A.translation a, b) (by simp) i hi
  rw [A.modeDerivation_single, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply,
    rawBracket_single_eq_sum_intCast A m k (A.translation a) b (N := N + 1)
      (fun i hi ↦ ht i (by omega)),
    rawBracket_single_eq_sum_intCast A (m - 1) k a b (N := N + 1)
      (fun i hi ↦ hb i (by omega))]
  simp only [Int.cast_smul_eq_zsmul]
  rw [translated_sum]
  rw [Finset.sum_range_succ, hb N le_rfl, Finsupp.single_zero, smul_zero, add_zero,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hc : ((i : ℤ) + 1) * Ring.choose (R := ℤ) m (i + 1) =
      m * Ring.choose (R := ℤ) (m - 1) i := by
    simpa only using
      TauCeti.Ring.succ_mul_choose_succ (R := ℤ) m i
  -- Match the loop index of the shifted translation sum before adding the two terms.
  -- rw does not normalize these integer expressions, so the explicit equality aligns them.
  rw [show (m - 1) + k - (i : ℤ) = m + k - i - 1 by ring,
    smul_smul, ← add_smul, hc, neg_add_cancel, zero_smul]

/-- The full derivative image is a null-relation for bracketing from the left. -/
theorem rawBracket_modeDerivation_left_eq_zero (A : FormalVertexAxioms 𝕜 V)
    (x y : ℤ →₀ V) : rawBracket A (A.modeDerivation x) y = 0 := by
  have h : (rawBracket A).comp A.modeDerivation = 0 := by
    apply Finsupp.lhom_ext
    intro m a
    apply Finsupp.lhom_ext
    intro k b
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      rawBracket_modeDerivation_single_left_eq_zero A m k a b
  exact LinearMap.congr_fun₂ h x y

end TauCeti.FormalVertexAxioms.ModeQuotient
