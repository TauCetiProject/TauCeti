/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.SeparablyGenerated
import TauCeti.FieldTheory.Separable.GeometricallyReduced

/-!
# Geometric reducedness from `p⁻¹`-linear maps

Let `p` be a prime number and `A` a commutative ring of characteristic `p`. An additive map
`φ : A → A` is `p⁻¹`-linear if `φ (a ^ p * x) = a * φ x`. A `p⁻¹`-linear map with `φ 1 = 1` is a
Frobenius splitting of `A`.

Let `L / K` be an extension of fields of characteristic `p`. If `L` has a `p⁻¹`-linear map `φ` with
`φ 1 ≠ 0` which maps `K` into itself, then `L` is geometrically reduced over `K`. By MacLane's
criterion it is enough that the `p`-th powers of `K`-linearly independent elements `aᵢ` of `L` are
linearly independent. If `∑ cᵢ aᵢ ^ p = 0` with `cᵢ ∈ K`, then `∑ φ (y cᵢ) aᵢ = 0` for all `y ∈ K`,
so `φ (y cᵢ) = 0` for all `y ∈ K`, and `y = cᵢ⁻¹` shows that `cᵢ = 0`. No finiteness of `K` over
`K ^ p` is needed.

Every field of characteristic `p` has a Frobenius splitting, and so has a polynomial ring in one
variable over it. A `p⁻¹`-linear map of a domain extends to its field of fractions.

## Main results

* `TauCeti.isGeometricallyReduced_of_map_pow_mul`: the criterion for geometric reducedness.
* `TauCeti.exists_map_pow_mul_and_map_one_of_field` and
  `TauCeti.exists_map_pow_mul_and_map_one_polynomial`: Frobenius splittings of a field and of the
  polynomial ring over it.
* `TauCeti.exists_map_pow_mul_and_map_algebraMap`: extension to the field of fractions.

## References

* [The Stacks project, Tag 030W](https://stacks.math.columbia.edu/tag/030W)
-/

public section

namespace TauCeti

section Criterion

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **A criterion for geometric reducedness.** Let `L / K` be an extension of fields of
characteristic `p`, and `φ` an additive map of `L` with `φ (a ^ p * x) = a * φ x` and `φ 1 ≠ 0`. If
`φ` maps `K` into itself, then `L` is geometrically reduced over `K`. -/
theorem isGeometricallyReduced_of_map_pow_mul (p : ℕ) [Fact p.Prime] [CharP K p] (φ : L →+ L)
    (hφ : ∀ a x, φ (a ^ p * x) = a * φ x) (hφ1 : φ 1 ≠ 0)
    (hK : ∀ c : K, φ (algebraMap K L c) ∈ (algebraMap K L).range) :
    Algebra.IsGeometricallyReduced K L := by
  have hp : p.Prime := Fact.out
  have : ExpChar K p := .prime hp
  choose ψ hψ using hK
  rw [isGeometricallyReduced_iff_isTranscendentalSeparable]
  refine ⟨fun E _ ↦ ?_⟩
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType
      (k := K) (K := E) p hp fun s hs ↦ by
    rw [linearIndepOn_finset_iff] at hs ⊢
    intro c hc
    have hE (a : K) (x : E) : E.val (a • x) = algebraMap K L a * E.val x := by
      rw [map_smul, Algebra.smul_def]
    -- Applying `φ (y * ·)` to the relation gives a relation between the elements of `s`.
    have h (y : K) : ∀ i ∈ s, ψ (y * c i) = 0 := by
      refine hs (fun i ↦ ψ (y * c i)) (E.val.injective ?_)
      change E.val (∑ i ∈ s, _) = E.val 0
      have hc' := congrArg (fun x : E ↦ φ (algebraMap K L y * E.val x)) hc
      simp only [map_zero, mul_zero, map_sum, Finset.mul_sum] at hc' ⊢
      rw [← hc']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : algebraMap K L y * E.val (c i • i ^ p) = E.val i ^ p * algebraMap K L (y * c i) := by
        rw [hE, map_pow, map_mul]
        ring
      rw [this, hφ, ← hψ, hE, mul_comm, id]
    intro i hi
    by_contra hci
    have h1 := hψ ((c i)⁻¹ * c i)
    rw [h _ i hi, inv_mul_cancel₀ hci, map_zero, map_one] at h1
    exact hφ1 h1.symm
  exact ⟨s, hs, hsep⟩

end Criterion

section Splitting

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]

/-- Every field `k` of characteristic `p` has a Frobenius splitting: an additive map `φ` with
`φ (a ^ p * x) = a * φ x` and `φ 1 = 1`. -/
theorem exists_map_pow_mul_and_map_one_of_field :
    ∃ φ : k →+ k, (∀ a x, φ (a ^ p * x) = a * φ x) ∧ φ 1 = 1 := by
  have : ExpChar k p := .prime Fact.out
  -- A linear retraction of `k` onto its subfield of `p`-th powers, followed by the `p`-th root.
  let k₀ := (frobenius k p).fieldRange
  let e : k ≃+* k₀ := (frobenius k p).rangeRestrictFieldEquiv
  obtain ⟨g, hg⟩ := (Algebra.linearMap k₀ k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k₀ k).injective)
  have hg (c : k₀) : g c = c := LinearMap.congr_fun hg c
  refine ⟨e.symm.toAddMonoidHom.comp g.toAddMonoidHom, fun a x ↦ ?_, ?_⟩
  · have h : a ^ p * x = e a • x := rfl
    simp [h]
  · have h : g 1 = 1 := mod_cast hg 1
    simp [h]

open Polynomial in
/-- The polynomial ring over a field `k` of characteristic `p` has a Frobenius splitting: an
additive map `φ` with `φ (a ^ p * x) = a * φ x` and `φ 1 = 1`. -/
theorem exists_map_pow_mul_and_map_one_polynomial :
    ∃ φ : k[X] →+ k[X], (∀ a x, φ (a ^ p * x) = a * φ x) ∧ φ 1 = 1 := by
  have hp : p.Prime := Fact.out
  have : ExpChar k p := .prime hp
  obtain ⟨g, hg, hg1⟩ := exists_map_pow_mul_and_map_one_of_field p k
  -- `φ` sends `c * X ^ (p * n)` to `g c * X ^ n`, and `c * X ^ n` to `0` if `p` does not divide
  -- `n`.
  let φ : k[X] →+ k[X] := (lsum fun n ↦
    if p ∣ n then ((monomial (n / p)).toAddMonoidHom.comp g).toNatLinearMap else 0).toAddMonoidHom
  have hφ (n : ℕ) (c : k) : φ (monomial n c) = if p ∣ n then monomial (n / p) (g c) else 0 := by
    simp only [φ, LinearMap.toAddMonoidHom_coe, lsum_apply]
    rw [sum_monomial_index _ _ (by simp)]
    split_ifs <;> simp
  refine ⟨φ, fun a x ↦ ?_, ?_⟩
  · induction a using Polynomial.induction_on' with
    | add a b ha hb => rw [add_pow_expChar, add_mul, map_add, ha, hb, add_mul]
    | monomial m a =>
      induction x using Polynomial.induction_on' with
      | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
      | monomial n c =>
        simp only [monomial_pow, monomial_mul_monomial, hφ, hg,
          Nat.dvd_add_right (dvd_mul_left p m)]
        split_ifs with h
        · rw [monomial_mul_monomial, mul_comm m p, Nat.mul_add_div hp.pos]
        · rw [mul_zero]
  · rw [← monomial_zero_one, hφ]
    simp [hg1]

end Splitting

section FractionField

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- An additive map `φ₀` of a domain `A` with `φ₀ (a ^ p * x) = a * φ₀ x` extends to an additive map
of its field of fractions with the same property. -/
theorem exists_map_pow_mul_and_map_algebraMap {p : ℕ} (hp : p ≠ 0) (φ₀ : A →+ A)
    (hφ₀ : ∀ a x, φ₀ (a ^ p * x) = a * φ₀ x) :
    ∃ φ : K →+ K, (∀ a x, φ (a ^ p * x) = a * φ x) ∧
      ∀ a, φ (algebraMap A K a) = algebraMap A K (φ₀ a) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp
  have hinj := IsFractionRing.injective A K
  choose u v hv huv using IsFractionRing.div_surjective A (K := K)
  let f (x : K) : K := algebraMap A K (φ₀ (u x * v x ^ n)) / algebraMap A K (v x)
  -- The formula for `f` holds for every way of writing `x` as a fraction.
  have hf (a b : A) (hb : b ≠ 0) : f (algebraMap A K a / algebraMap A K b) =
      algebraMap A K (φ₀ (a * b ^ n)) / algebraMap A K b := by
    generalize hx : algebraMap A K a / algebraMap A K b = x
    have hvx : v x ≠ 0 := nonZeroDivisors.ne_zero (hv x)
    have hvx' : algebraMap A K (v x) ≠ 0 := by simpa using hvx
    have hb' : algebraMap A K b ≠ 0 := by simpa using hb
    have h : u x * b = a * v x := by
      rw [← huv x, div_eq_div_iff hb' hvx', ← map_mul, ← map_mul] at hx
      exact (hinj hx).symm
    rw [div_eq_div_iff hvx' hb', ← map_mul, ← map_mul, mul_comm _ b, mul_comm _ (v x), ← hφ₀,
      ← hφ₀]
    congr 2
    linear_combination b ^ n * v x ^ n * h
  have hadd (x y : K) : f (x + y) = f x + f y := by
    have hvx := nonZeroDivisors.ne_zero (hv x)
    have hvy := nonZeroDivisors.ne_zero (hv y)
    have hvx' : algebraMap A K (v x) ≠ 0 := by simpa using hvx
    have hvy' : algebraMap A K (v y) ≠ 0 := by simpa using hvy
    have hx : x = algebraMap A K (u x * v y) / algebraMap A K (v x * v y) := by
      rw [map_mul, map_mul, mul_div_mul_right _ _ hvy', huv]
    have hy : y = algebraMap A K (u y * v x) / algebraMap A K (v x * v y) := by
      rw [map_mul, map_mul, mul_comm (algebraMap A K (v x)), mul_div_mul_right _ _ hvx', huv]
    have hxy : x + y = algebraMap A K (u x * v y + u y * v x) / algebraMap A K (v x * v y) := by
      rw [map_add, add_div, ← hx, ← hy]
    have h0 := mul_ne_zero hvx hvy
    rw [hxy, hf _ _ h0, add_mul, map_add, map_add, add_div, ← hf _ _ h0, ← hf _ _ h0, ← hx, ← hy]
  have hmul (a : A) (x : K) : f (algebraMap A K a ^ (n + 1) * x) = algebraMap A K a * f x := by
    have hvx := nonZeroDivisors.ne_zero (hv x)
    conv_lhs => rw [← huv x, ← mul_div_assoc, ← map_pow, ← map_mul, hf _ _ hvx, mul_assoc, hφ₀]
    rw [map_mul, mul_div_assoc]
  refine ⟨.mk' f hadd, fun a x ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective A a
    have hc' : algebraMap A K c ≠ 0 := by simpa using nonZeroDivisors.ne_zero hc
    change f _ = _ * f x
    rw [← mul_right_inj' hc', ← hmul, ← mul_assoc, ← mul_pow, ← mul_assoc,
      mul_div_cancel₀ _ hc', hmul]
  · simpa using hf a 1 one_ne_zero

end FractionField

end TauCeti
