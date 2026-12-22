/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Embeddings
import TauCeti.NumberTheory.Cyclotomic.DistributionRelation

/-!
# Relative normalized traces of cyclotomic powers

For a primitive p^(n+2)-th root ζ whose cyclotomic polynomial is irreducible over K,
the normalized trace to K(ζ^p) kills positive powers below p of ζ and sends
(ζ − 1)^j to (−1)^j for j < p. These identities hold in algebraic extensions of K.
-/

public section

open Polynomial Algebra IntermediateField

namespace TauCeti

section RelativeTrace

variable (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L]
  [CharZero K] [Algebra.IsAlgebraic K L]

/-- The relative normalized trace kills the strictly positive powers below p of a primitive
root at the next cyclotomic level, provided the p^(n+2)-th cyclotomic polynomial
is irreducible over K. -/
theorem normalizedTrace_primitiveRoot_succ_pow_eq_zero_of_irreducible
    {n k : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (n + 2)))
    (hirr : Irreducible (cyclotomic (p ^ (n + 2)) K)) (hk0 : 0 < k) (hkp : k < p) :
    normalizedTrace K⟮ζ ^ p⟯ L (ζ ^ k) = 0 := by
  let E := K⟮ζ ^ p⟯
  let μ : E := ⟨ζ ^ p, mem_adjoin_simple_self K (ζ ^ p)⟩
  have hμ : IsPrimitiveRoot μ (p ^ (n + 1)) := by
    apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap E L) _ (algebraMap E L).injective
    exact hζ.pow (pow_pos (Fact.out : p.Prime).pos _) (pow_succ' p (n + 1))
  let ξ : E := μ ^ p ^ n
  have hξ : IsPrimitiveRoot ξ p :=
    hμ.pow (pow_pos (Fact.out : p.Prime).pos _) (by ring)
  have hroot : aeval (ζ * (ξ : L)) (minpoly E ζ) = 0 := by
    have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have hζ' : IsPrimitiveRoot ζ (p ^ (n + 1) * p) := by simpa [pow_succ] using hζ
    have hirr' : Irreducible (cyclotomic (p ^ (n + 1) * p) K) := by
      simpa [pow_succ] using hirr
    have hmin := hζ'.minpoly_adjoin_pow_eq_X_pow_sub_C_of_dvd hirr'
      (dvd_pow_self p (Nat.succ_ne_zero n))
    rw [hmin]
    simp [E, mul_pow, ← SubmonoidClass.coe_pow, hξ.pow_eq_one]
  have hint : IsIntegral E ζ := Algebra.IsIntegral.isIntegral (R := E) ζ
  let y : (minpoly E ζ).rootSet L := ⟨ζ * (ξ : L), (minpoly.monic hint).mem_rootSet.mpr hroot⟩
  let τ := rootSetEquivAlgHomAdjoin E L hint y
  let gen := AdjoinSimple.gen E ζ
  have h := (normalizedTrace_map E L τ (gen ^ k)).trans
    (normalizedTrace_map E L (E⟮ζ⟯).val (gen ^ k)).symm
  rw [map_pow τ, show τ gen = ζ * (ξ : L) from rootSetEquivAlgHomAdjoin_apply_gen E L hint y,
    map_pow (E⟮ζ⟯).val, show (E⟮ζ⟯).val gen = ζ from AdjoinSimple.coe_gen E ζ] at h
  rw [mul_pow, mul_comm (ζ ^ k),
    show ((ξ : L) ^ k) = algebraMap E L (ξ ^ k) by simp, ← Algebra.smul_def, map_smul,
    smul_eq_mul] at h
  have hne : ξ ^ k ≠ 1 := hξ.pow_ne_one_of_pos_of_lt hk0.ne' hkp
  have : (ξ ^ k - 1) * normalizedTrace E L (ζ ^ k) = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

/-- The relative normalized trace of the j-th power of ζ − 1 is (−1)^j for j < p, provided
the p^(n+2)-th cyclotomic polynomial is irreducible over K. -/
theorem normalizedTrace_primitiveRoot_succ_sub_one_pow_of_irreducible
    {n j : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (n + 2)))
    (hirr : Irreducible (cyclotomic (p ^ (n + 2)) K)) (hj : j < p) :
    normalizedTrace K⟮ζ ^ p⟯ L ((ζ - 1) ^ j) = (-1) ^ j := by
  let E := K⟮ζ ^ p⟯
  have hdeg : ((X - C (1 : E)) ^ j).natDegree < p := by
    rwa [natDegree_pow, natDegree_X_sub_C, mul_one]
  have h := aeval_eq_sum_range' hdeg ζ
  rw [map_pow, map_sub, aeval_X, aeval_C, map_one] at h
  rw [h, map_sum, Finset.sum_eq_single 0 (fun i hi hi0 ↦ by
      rw [map_smul, normalizedTrace_primitiveRoot_succ_pow_eq_zero_of_irreducible p K L hζ hirr
        (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi), smul_zero])
    (fun h ↦ absurd (Finset.mem_range.mpr (Fact.out : p.Prime).pos) h)]
  rw [pow_zero, map_smul, ← map_one (algebraMap E L), normalizedTrace_algebraMap_apply_eq_self,
    smul_eq_mul, mul_one, coeff_zero_eq_eval_zero]
  simp

end RelativeTrace

end TauCeti
