/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BlockHorizontal
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PureNormalForm.Basic

/-!
# Laurent comparison for pure rational-slope normal forms

For the rank-`r` system obtained from a rank-one equation on `z = u ^ r`, the `k`-th
Frobenius iterate sends `u ^ j` to a scalar multiple of `u ^ (j + k a)`. At a multiple
of the rank the matrix is therefore diagonal with a common power of `z`.

Applying the calculation at `r s` to two normal forms of ranks `r` and `s` proves that
every formal horizontal matrix lifts uniquely to a meromorphic one. Neither fraction
needs to be reduced. Only equal slopes require an infinite-order dilation.

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations* (2007), §1.
-/

public section

open Matrix MonoidHom
open scoped LaurentSeries

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable [CompleteSpace 𝕜]
local notation "K" => meromorphicGerms 𝕜 0
variable (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)
local notation "M" => pureNormalForm q r p hp a c
local notation "b" => pureNormalFormBasis q r p hp a c
local notation "e" => pureNormalFormCarrierEquiv q r p hp a c
local notation "u" => Ramified.parameter 𝕜 r
local notation "ι" => algebraMap K (Ramified 𝕜 r)

/-- Constant factor in the `k`-th Frobenius iterate on the ramified monomial `u ^ j`. -/
def pureNormalFormIterateCoeff (p c : 𝕜ˣ) (a : ℤ) (k j : ℕ) : 𝕜ˣ :=
  c⁻¹ ^ k * p ^ ((k : ℤ) * j + a * k.choose 2)

/-- The iterate on a basis monomial before reducing the exponent modulo the rank. -/
theorem pureNormalForm_iterate (k : ℕ) (j : Fin r) :
    e ((M).frobenius^[k] (b j)) =
      ι (algebraMap 𝕜 K (pureNormalFormIterateCoeff p c a k j : 𝕜)) * u ^ ((j : ℤ) + k * a) := by
  induction k with
  | zero => simp [pureNormalFormIterateCoeff]
  | succ k ih =>
    have he : pureNormalFormIterateCoeff p c a (k + 1) j =
        c⁻¹ * pureNormalFormIterateCoeff p c a k j * p ^ ((j : ℤ) + k * a) := by
      unfold pureNormalFormIterateCoeff
      rw [pow_succ', ← mul_assoc c⁻¹, mul_assoc (c⁻¹ * c⁻¹ ^ k), ← _root_.zpow_add]
      congr 2
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      ring
    rw [Function.iterate_succ_apply', pureNormalFormCarrierEquiv_frobenius,
      ramifiedRankOne_frobenius, ih, map_mul, Ramified.rescale_algebraMap, AlgEquiv.commutes,
      Ramified.rescale_parameter_zpow, he, Units.val_mul, Units.val_mul,
      Units.val_zpow_eq_zpow_val, map_mul, map_mul, map_mul, map_mul,
      show (j : ℤ) + (↑(k + 1) : ℤ) * a = a + ((j : ℤ) + k * a) by push_cast; ring,
      zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r) a]
    ring

/-- An iterate divisible by the rank maps each basis vector to a scalar multiple of itself. -/
theorem pureNormalForm_iterate_mul (k : ℕ) (j : Fin r) :
    (M).frobenius^[(r : ℕ) * k] (b j) =
      (coordinate (0 : 𝕜) ^ ((k : ℤ) * a) *
        algebraMap 𝕜 K (pureNormalFormIterateCoeff p c a ((r : ℕ) * k) j : 𝕜)) • b j := by
  apply (e).injective
  rw [pureNormalForm_iterate, map_smul, pureNormalFormCarrierEquiv_pureNormalFormBasis,
    Algebra.smul_def, map_mul, map_zpow₀, ← Ramified.parameter_pow,
    zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r), zpow_natCast, Nat.cast_mul, mul_assoc,
    _root_.zpow_mul, zpow_natCast]
  ring

/-- The twisted norm of the inverse system matrix is a monomial times a diagonal matrix
at every multiple of the rank. -/
theorem twistedNorm_pureNormalForm (k : ℕ) :
    twistedNorm (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom ((r : ℕ) * k)
      (((M).systemMatrix (b))⁻¹).val =
        coordinate (0 : 𝕜) ^ ((k : ℤ) * a) •
          (diagonal (fun j : Fin r ↦ (pureNormalFormIterateCoeff p c a ((r : ℕ) * k) j : 𝕜))).map
            (algebraMap 𝕜 K) := by
  rw [FrobeniusModuleCat.coe_systemMatrix_inv_eq_toMatrix,
    Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_smul]
  exact LinearMap.twistedNorm_toMatrix_eq_diagonal
    (Φ := (M).frobenius) (pureNormalForm_iterate_mul q r p hp a c k)

/-- Laurent expansion gives a bijection on horizontal matrices for two rational-slope
normal forms with arbitrary ranks, exponents, roots and constants. -/
theorem bijOn_horizontal_pureNormalForm (s : ℕ+) (t : 𝕜ˣ) (ht : t ^ (s : ℕ) = q)
    (a' : ℤ) (c' : 𝕜ˣ)
    (hq : (s : ℤ) * a = (r : ℤ) * a' → ¬ IsOfFinOrder q) :
    let A := (((M).systemMatrix (b))⁻¹).val
    let B := (((pureNormalForm q s t ht a' c').systemMatrix
      (pureNormalFormBasis q s t ht a' c'))⁻¹).val
    Set.BijOn (fun Y : Matrix (Fin r) (Fin s) K ↦ Y.map (laurentSeries 0))
      {Y | A * Y.map (rescale q) = Y * B}
      {X | A.map (laurentSeries 0) * X.map (TauCeti.LaurentSeries.rescale q) =
        X * B.map (laurentSeries 0)} := by
  have ha := twistedNorm_pureNormalForm q r p hp a c s
  have hb := twistedNorm_pureNormalForm q s t ht a' c' r
  rw [Nat.mul_comm (s : ℕ) (r : ℕ)] at hb
  have hc : IsUnit (diagonal (fun j : Fin r ↦
      (pureNormalFormIterateCoeff p c a ((r : ℕ) * s) j : 𝕜))) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun _ ↦ Units.isUnit _)
  rw [← neg_neg ((s : ℤ) * a)] at ha
  rw [← neg_neg ((r : ℤ) * a')] at hb
  refine bijOn_horizontal_of_twistedNorm (q := q) (m := -((s : ℤ) * a))
    (n := -((r : ℤ) * a')) ((r : ℕ) * s) ha hb (fun _ ↦ hc) (fun _ ↦ ?_) ?_
  · exact Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun _ ↦ Units.isUnit _)
  intro h
  refine ⟨?_, Or.inl hc⟩
  exact fun hf ↦ hq (neg_injective h) (hf.of_pow (by positivity))

end TauCeti.meromorphicGerms
