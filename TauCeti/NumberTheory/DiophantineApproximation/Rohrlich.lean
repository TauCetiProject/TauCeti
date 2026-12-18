/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Padic
import TauCeti.NumberTheory.Padics.PadicNorm
import TauCeti.NumberTheory.Padics.PadicNormProductFormula

/-!
# Rohrlich's lattice-point count

Let `P` be a finite set of primes and, for `p ∈ P`, let `α_p, β_p ∈ ℤ_[p]`. For a positive
integer `q` and `t ≥ 0`, Rohrlich's count `M(q, t)` (`TauCeti.rohrlichCount`) is the number of
integer pairs `(u, v)` in the box `|u|, |v| ≤ t` such that, for every `p ∈ P`, the `p`-adic
integer `u β_p - v α_p` is nonzero and divisible by `q`.

When the `α_p` and `β_p` are algebraic over `ℚ`, **Rohrlich's first bound**
(`TauCeti.rohrlichCount_eq_zero`) says that for every `c < 1 / 2` the count `M(q, q ^ c)` vanishes
for all sufficiently large `q` all of whose prime factors lie in `P`. These counts control the
non-conjugation-stable ideals in the Galois averages of the central values `L(1, φρ)` of
anticyclotomic twists of a Hecke character of an imaginary quadratic field, in Rohrlich's
nonvanishing theorem for these central values.

The proof follows Rohrlich. A counted pair is `m (a, b)` for a rational number `a / b` in lowest
terms (or the direction `(1, 0)`), and its `p`-adic distance to the line through `(α_p, β_p)`
controls the approximation of the algebraic number `α_p / β_p` by `a / b`. Divisibility by `q`
at every prime of `P` makes the product of these approximations at most `q⁻¹ |m|`, and the box
bounds `|m|` and the height of `a / b` by `q ^ c`. Since `1 / c > 2`, Ridout's theorem
(`Rat.finite_setOfPred_prod_padic_onePointApprox_le`) leaves only finitely many directions `a / b`,
and along a fixed direction the divisibility by `q` forces `q ^ (1 - c)` to be bounded.

## Main definitions and results

* `TauCeti.rohrlichSet`, `TauCeti.rohrlichCount`: the pairs counted by `M(q, t)`, and their number.
* `TauCeti.rohrlichCount_mono`, `TauCeti.rohrlichCount_le_of_dvd`: `M(q, t)` is monotone in `t`
  and antitone for divisibility in `q`.
* `TauCeti.rohrlichCount_unit_mul`: `M(q, t)` is unchanged when `(α_p, β_p)` is rescaled by a
  unit of `ℤ_[p]`.
* `TauCeti.rohrlichCount_eq_zero`: Rohrlich's first bound.

## References

* D. E. Rohrlich, *On L-functions of elliptic curves and anticyclotomic towers*, Invent. Math. 75
  (1984), 383–408, §3, Proposition 1.
* D. Ridout, *The p-adic generalisation of the Thue–Siegel–Roth theorem*,
  Mathematika 5 (1958), 40–48.
-/

public section

open Finset Filter Height
open scoped OnePoint

namespace TauCeti

/-- The pairs counted by Rohrlich's `M(q, t)`: the integer pairs `(u, v)` with `|u|, |v| ≤ t`
such that, for every `p ∈ P`, `u β_p - v α_p` is nonzero and divisible by `q` in `ℤ_[p]`. -/
def rohrlichSet (P : Finset Nat.Primes) (α β : (p : Nat.Primes) → ℤ_[p]) (q : ℕ) (t : ℝ) :
    Set (ℤ × ℤ) :=
  {x | |(x.1 : ℝ)| ≤ t ∧ |(x.2 : ℝ)| ≤ t ∧ ∀ p ∈ P,
    (x.1 : ℤ_[p]) * β p - x.2 * α p ∈ Ideal.span {(q : ℤ_[p])} ∧
      (x.1 : ℤ_[p]) * β p - x.2 * α p ≠ 0}

/-- **Rohrlich's count** `M(q, t)`: the number of integer pairs `(u, v)` with `|u|, |v| ≤ t` such
that, for every `p ∈ P`, `u β_p - v α_p` is nonzero and divisible by `q` in `ℤ_[p]`. -/
noncomputable def rohrlichCount (P : Finset Nat.Primes) (α β : (p : Nat.Primes) → ℤ_[p])
    (q : ℕ) (t : ℝ) : ℕ :=
  (rohrlichSet P α β q t).ncard

variable {P : Finset Nat.Primes} {α β : (p : Nat.Primes) → ℤ_[p]} {q : ℕ} {t : ℝ}

@[simp]
theorem mem_rohrlichSet {x : ℤ × ℤ} :
    x ∈ rohrlichSet P α β q t ↔ |(x.1 : ℝ)| ≤ t ∧ |(x.2 : ℝ)| ≤ t ∧ ∀ p ∈ P,
      (x.1 : ℤ_[p]) * β p - x.2 * α p ∈ Ideal.span {(q : ℤ_[p])} ∧
        (x.1 : ℤ_[p]) * β p - x.2 * α p ≠ 0 :=
  Iff.rfl

/-- Rohrlich's count is the cardinality of the counted set. -/
theorem rohrlichCount_def :
    rohrlichCount P α β q t = (rohrlichSet P α β q t).ncard := by
  rw [rohrlichCount]

/-- The counted pairs lie in a bounded box, so there are finitely many. -/
theorem finite_rohrlichSet : (rohrlichSet P α β q t).Finite := by
  refine ((Set.finite_Icc (-⌈t⌉) ⌈t⌉).prod (Set.finite_Icc (-⌈t⌉) ⌈t⌉)).subset ?_
  rintro ⟨u, v⟩ ⟨hu, hv, -⟩
  have hu' : |u| ≤ ⌈t⌉ := by exact_mod_cast hu.trans (Int.le_ceil t)
  have hv' : |v| ≤ ⌈t⌉ := by exact_mod_cast hv.trans (Int.le_ceil t)
  exact ⟨abs_le.mp hu', abs_le.mp hv'⟩

/-- Enlarging the box enlarges the counted set. -/
theorem rohrlichSet_mono {t' : ℝ} (h : t ≤ t') : rohrlichSet P α β q t ⊆ rohrlichSet P α β q t' :=
  fun _ ⟨hu, hv, hx⟩ ↦ ⟨hu.trans h, hv.trans h, hx⟩

/-- `M(q, t)` is monotone in `t`. -/
theorem rohrlichCount_mono {t' : ℝ} (h : t ≤ t') :
    rohrlichCount P α β q t ≤ rohrlichCount P α β q t' :=
  Set.ncard_le_ncard (rohrlichSet_mono h) finite_rohrlichSet

/-- Replacing `q` by a multiple shrinks the counted set. -/
theorem rohrlichSet_subset_of_dvd {q' : ℕ} (h : q ∣ q') :
    rohrlichSet P α β q' t ⊆ rohrlichSet P α β q t := by
  refine fun _ ⟨hu, hv, hx⟩ ↦ ⟨hu, hv, fun p hp ↦ ⟨?_, (hx p hp).2⟩⟩
  exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd (Nat.castRingHom _) h) (hx p hp).1

/-- `M(q, t)` decreases when `q` is replaced by a multiple. -/
theorem rohrlichCount_le_of_dvd {q' : ℕ} (h : q ∣ q') :
    rohrlichCount P α β q' t ≤ rohrlichCount P α β q t :=
  Set.ncard_le_ncard (rohrlichSet_subset_of_dvd h) finite_rohrlichSet

/-- Rescaling every `(α_p, β_p)` by a unit `γ_p` of `ℤ_[p]` does not change the counted pairs. -/
theorem rohrlichSet_unit_mul (γ : (p : Nat.Primes) → ℤ_[p]ˣ) :
    rohrlichSet P (fun p ↦ γ p * α p) (fun p ↦ γ p * β p) q t = rohrlichSet P α β q t := by
  ext x
  have h (p : Nat.Primes) : (x.1 : ℤ_[p]) * (γ p * β p) - x.2 * (γ p * α p) =
      γ p * ((x.1 : ℤ_[p]) * β p - x.2 * α p) := by ring
  simp only [mem_rohrlichSet, h, Ideal.unit_mul_mem_iff_mem _ (γ _).isUnit, ne_eq,
    Units.mul_right_eq_zero]

/-- `M(q, t)` is unchanged when every `(α_p, β_p)` is rescaled by a unit of `ℤ_[p]`. -/
theorem rohrlichCount_unit_mul (γ : (p : Nat.Primes) → ℤ_[p]ˣ) :
    rohrlichCount P (fun p ↦ γ p * α p) (fun p ↦ γ p * β p) q t = rohrlichCount P α β q t := by
  rw [rohrlichCount, rohrlichSet_unit_mul, rohrlichCount]

/-! ### Proof of Rohrlich's first bound -/

section Proof

open scoped Classical in
/-- The target of the approximation at `p`: the slope `α / β` of the line through `(α, β)`, or
infinity if `β = 0`. -/
private noncomputable def target {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) : OnePoint ℚ_[p] :=
  if b = 0 then ∞ else ↑(a / b)

open scoped Classical in
/-- The constant comparing the approximation of `target a b` to the distance to the line. -/
private noncomputable def approxConst {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) : ℝ :=
  if b = 0 then ‖a‖⁻¹ else max 1 ‖a / b‖ / ‖b‖

/-- The truncated `p`-adic distance from a rational number `x` to `γ` is at most
`max 1 ‖γ‖ ‖x.den‖ ‖x - γ‖`, that is, `max 1 ‖γ‖ ‖x.num - x.den γ‖`. -/
private theorem min_one_norm_sub_le {p : ℕ} [Fact p.Prime] (x : ℚ) (γ : ℚ_[p]) :
    min 1 ‖(x : ℚ_[p]) - γ‖ ≤ max 1 ‖γ‖ * (‖(x.den : ℚ_[p])‖ * ‖(x : ℚ_[p]) - γ‖) := by
  set D := ‖(x.den : ℚ_[p])‖
  set E := ‖(x : ℚ_[p]) - γ‖
  set M := max 1 ‖γ‖
  by_cases hMD : 1 ≤ M * D
  · calc min 1 E ≤ E := min_le_right _ _
      _ ≤ M * D * E := le_mul_of_one_le_left (norm_nonneg _) hMD
      _ = M * (D * E) := mul_assoc _ _ _
  -- Otherwise `D < 1`, so the numerator is a unit and `x.num - x.den γ` has norm at least `1`.
  rw [not_le] at hMD
  have hM : 1 ≤ M := le_max_left _ _
  have hD1 : D < 1 := lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) hM) hMD
  have hnum : ‖(x.num : ℚ_[p])‖ = 1 := by
    have hd : D = padicNorm p x.den := by simpa using Padic.eq_padicNorm (p := p) (x.den : ℚ)
    rcases padicNorm.num_eq_one_or_den_eq_one (p := p) x with h | h
    · simpa [h] using Padic.eq_padicNorm (p := p) (x.num : ℚ)
    · exact absurd (by rw [hd, h, Rat.cast_one]) hD1.ne
  have hdγ : ‖(x.den : ℚ_[p]) * γ‖ < 1 := by
    rw [norm_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hMD
  have hDE : 1 ≤ D * E := by
    have h := IsUltrametricDist.norm_add_le_max ((x.num : ℚ_[p]) - x.den * γ) (x.den * γ)
    have hx : (x : ℚ_[p]) * x.den = x.num := by exact_mod_cast x.mul_den_eq_num
    rw [sub_add_cancel, hnum, ← hx, mul_comm (x : ℚ_[p]), ← mul_sub, norm_mul] at h
    exact (le_max_iff.mp h).resolve_right hdγ.not_ge
  calc min 1 E ≤ 1 := min_le_left _ _
    _ ≤ M * (D * E) := one_le_mul_of_one_le_of_one_le hM hDE

/-- The local approximation of `target a b` by a rational number `x` is bounded by a constant
times the norm of `x.num * b - x.den * a`, the `p`-adic distance from `(x.num, x.den)` to the line
through `(a, b)`. -/
private theorem onePointApprox_target_le {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (hab : a ≠ 0 ∨ b ≠ 0) (x : ℚ) :
    (NormedField.toAbsoluteValue ℚ_[p]).onePointApprox (x : ℚ_[p]) (target a b) ≤
      approxConst a b * ‖(x.num : ℚ_[p]) * b - x.den * a‖ := by
  have hx : (x : ℚ_[p]) * x.den = x.num := by exact_mod_cast x.mul_den_eq_num
  by_cases hb : b = 0
  · -- At infinity the local factor is the norm of the denominator.
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    have hinf : (max 1 ‖(x : ℚ_[p])‖)⁻¹ = ‖(x.den : ℚ_[p])‖ := by
      have hd : ‖(x.den : ℚ_[p])‖ = padicNorm p x.den := by
        simpa using Padic.eq_padicNorm (p := p) (x.den : ℚ)
      rw [hd, padicNorm.den_eq_inv_max_one, Padic.eq_padicNorm, Rat.cast_inv, Rat.cast_max,
        Rat.cast_one]
    simp only [target, approxConst, hb, ite_true, AbsoluteValue.onePointApprox_infty,
      NormedField.toAbsoluteValue_apply, hinf, mul_zero, zero_sub, norm_neg, norm_mul]
    rw [mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), mul_one]
  · simp only [target, approxConst, hb, ite_false, AbsoluteValue.onePointApprox_coe,
      NormedField.toAbsoluteValue_apply]
    have hline : ‖(x.num : ℚ_[p]) * b - x.den * a‖ =
        ‖b‖ * (‖(x.den : ℚ_[p])‖ * ‖(x : ℚ_[p]) - a / b‖) := by
      rw [← hx, show (x : ℚ_[p]) * x.den * b - x.den * a = b * (x.den * (x - a / b)) by
        field_simp, norm_mul, norm_mul]
    rw [hline, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hb)]
    exact min_one_norm_sub_le x (a / b)

/-- For a nonzero integer `m` and a positive integer `q` all of whose prime factors lie in `P`, if
`q` divides `m y_p` at every `p ∈ P`, then `q ∏_{p ∈ P} ‖y_p‖ ≤ |m|`. -/
private theorem natCast_mul_prod_norm_le (hq : q ≠ 0)
    (hqP : ∀ r : ℕ, r.Prime → r ∣ q → ∃ p ∈ P, (p : ℕ) = r) {m : ℤ} (hm : m ≠ 0)
    (y : (p : Nat.Primes) → ℤ_[p]) (h : ∀ p ∈ P, (m : ℤ_[p]) * y p ∈ Ideal.span {(q : ℤ_[p])}) :
    (q : ℝ) * ∏ p ∈ P, ‖y p‖ ≤ |(m : ℝ)| := by
  have hnorm (n : ℤ) (p : Nat.Primes) : ‖(n : ℤ_[p])‖ = (padicNorm p n : ℝ) := by
    rw [PadicInt.norm_intCast_eq_padic_norm, ← Padic.eq_padicNorm, Rat.cast_intCast]
  -- The product formula for `q` and the lower bound for `m`.
  have hq' : (q : ℝ) * ∏ p ∈ P, ‖((q : ℤ) : ℤ_[p])‖ = 1 := by
    have := Int.abs_mul_prod_padicNorm_eq_one (m := q) (by exact_mod_cast hq) (S := P)
      fun p hp ↦ by
        obtain ⟨p', hp', hpp'⟩ := hqP p p.prop (by exact_mod_cast hp)
        rwa [Nat.Primes.coe_nat_injective hpp'] at hp'
    simp_rw [hnorm]
    exact_mod_cast (by simpa using this)
  have hm' : 1 ≤ |(m : ℝ)| * ∏ p ∈ P, ‖(m : ℤ_[p])‖ := by
    simp_rw [hnorm]
    exact_mod_cast Int.one_le_abs_mul_prod_padicNorm hm P
  have hle : (∏ p ∈ P, ‖(m : ℤ_[p])‖) * ∏ p ∈ P, ‖y p‖ ≤ ∏ p ∈ P, ‖((q : ℤ) : ℤ_[p])‖ := by
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (h p hp)
    rw [← norm_mul, ← hz, norm_mul, Int.cast_natCast]
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one z)
  have hP : 0 < ∏ p ∈ P, ‖(m : ℤ_[p])‖ := by
    refine lt_of_le_of_ne (prod_nonneg fun _ _ ↦ norm_nonneg _) fun h0 ↦ ?_
    rw [← h0, mul_zero] at hm'
    exact absurd hm' (by norm_num)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  refine le_of_mul_le_mul_left ?_ hP
  calc (∏ p ∈ P, ‖(m : ℤ_[p])‖) * ((q : ℝ) * ∏ p ∈ P, ‖y p‖)
      = q * ((∏ p ∈ P, ‖(m : ℤ_[p])‖) * ∏ p ∈ P, ‖y p‖) := by ring
    _ ≤ q * ∏ p ∈ P, ‖((q : ℤ) : ℤ_[p])‖ := mul_le_mul_of_nonneg_left hle hq0.le
    _ = 1 := hq'
    _ ≤ |(m : ℝ)| * ∏ p ∈ P, ‖(m : ℤ_[p])‖ := hm'
    _ = _ := mul_comm _ _

/-- If `q Y ≤ q ^ c` with `q, Y > 0`, then `q ^ (1 - c) ≤ Y⁻¹`. -/
private theorem rpow_one_sub_le_inv {q Y c : ℝ} (hq : 0 < q) (hY : 0 < Y) (h : q * Y ≤ q ^ c) :
    q ^ (1 - c) ≤ Y⁻¹ := by
  rw [Real.rpow_sub hq, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hq c),
    ← div_eq_inv_mul, le_div_iff₀ hY]
  exact h

variable {c : ℝ}

/-- Along a fixed direction: if a pair counted by `M(q, q ^ c)`, for `q` supported on a nonempty
`P`, satisfies `u β_p - v α_p = m y_p` at every `p ∈ P` with `|m| ≤ q ^ c`, then
`q ^ (1 - c) ≤ (∏_{p ∈ P} ‖y_p‖)⁻¹`. -/
private theorem rpow_one_sub_le_inv_prod_norm (hq : q ≠ 0)
    (hqP : ∀ r : ℕ, r.Prime → r ∣ q → ∃ p ∈ P, (p : ℕ) = r) (hP : P.Nonempty) {u v : ℤ}
    (huv : (u, v) ∈ rohrlichSet P α β q ((q : ℝ) ^ c)) (m : ℤ) (y : (p : Nat.Primes) → ℤ_[p])
    (hy : ∀ p ∈ P, (u : ℤ_[p]) * β p - v * α p = m * y p) (hm : |(m : ℝ)| ≤ (q : ℝ) ^ c) :
    (q : ℝ) ^ (1 - c) ≤ (∏ p ∈ P, ‖y p‖)⁻¹ := by
  obtain ⟨-, -, hx⟩ := huv
  obtain ⟨p₀, hp₀⟩ := hP
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (hx p₀ hp₀).2 (by rw [hy p₀ hp₀, Int.cast_zero, zero_mul])
  have hY : 0 < ∏ p ∈ P, ‖y p‖ := prod_pos fun p hp ↦ norm_pos_iff.mpr fun h0 ↦
    (hx p hp).2 (by rw [hy p hp, h0, mul_zero])
  have := natCast_mul_prod_norm_le hq hqP hm0 y fun p hp ↦ hy p hp ▸ (hx p hp).1
  exact rpow_one_sub_le_inv (by exact_mod_cast Nat.pos_of_ne_zero hq) hY (this.trans hm)

/-- The slope `u / v` of a pair counted by `M(q, q ^ c)` with `v ≠ 0`, for `q` supported on `P`,
is one of the exceptions of Ridout's theorem for the targets `α_p / β_p` and the exponent `1 / c`.
-/
private theorem prod_onePointApprox_le_of_mem_rohrlichSet (hne : ∀ p ∈ P, α p ≠ 0 ∨ β p ≠ 0)
    (hq : q ≠ 0) (hqP : ∀ r : ℕ, r.Prime → r ∣ q → ∃ p ∈ P, (p : ℕ) = r) (hc₀ : 0 < c)
    (hc : c ≤ 1) {u v : ℤ} (hv : v ≠ 0) (huv : (u, v) ∈ rohrlichSet P α β q ((q : ℝ) ^ c)) :
    ∏ p ∈ P, (NormedField.toAbsoluteValue ℚ_[p]).onePointApprox ((u / v : ℚ) : ℚ_[p])
        (target (α p : ℚ_[p]) (β p)) ≤
      (∏ p ∈ P, approxConst (α p : ℚ_[p]) (β p)) * mulHeight₁ (u / v : ℚ) ^ (-(1 / c)) := by
  obtain ⟨hu, hv', hx⟩ := huv
  dsimp only at hu hv' hx
  obtain ⟨m, hum, hvm⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den u hv
  set x : ℚ := u / v
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hv (hvm.trans (zero_mul _))
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  -- Divisibility by `q` bounds the distances of `(x.num, x.den)` to the lines by `|m| / q`.
  have hmY : (q : ℝ) * ∏ p ∈ P, ‖(x.num : ℤ_[p]) * β p - x.den * α p‖ ≤ |(m : ℝ)| := by
    refine natCast_mul_prod_norm_le hq hqP hm0 _ fun p hp ↦ ?_
    convert (hx p hp).1 using 1
    rw [hum, hvm]; push_cast; ring
  -- The box bounds `|m| H(x)` by `q ^ c`, hence `|m| H(x) ^ (1 / c)` by `q`.
  have hmH : |(m : ℝ)| * mulHeight₁ x ≤ (q : ℝ) ^ c := by
    rw [Rat.mulHeight₁_eq_max, Nat.cast_max, mul_max_of_nonneg _ _ (abs_nonneg _)]
    refine max_le ?_ ?_
    · rw [Nat.cast_natAbs, Int.cast_abs, ← abs_mul, ← Int.cast_mul, ← hum]
      exact hu
    · rw [← Nat.abs_cast, ← abs_mul, ← Int.cast_natCast, ← Int.cast_mul, ← hvm]
      exact hv'
  have hmq : |(m : ℝ)| * mulHeight₁ x ^ (1 / c) ≤ q := by
    calc |(m : ℝ)| * mulHeight₁ x ^ (1 / c)
        ≤ |(m : ℝ)| ^ (1 / c) * mulHeight₁ x ^ (1 / c) := by
          gcongr
          exact Real.self_le_rpow_of_one_le hm1 (by rw [le_div_iff₀ hc₀]; linarith)
      _ = (|(m : ℝ)| * mulHeight₁ x) ^ (1 / c) :=
          (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ ((q : ℝ) ^ c) ^ (1 / c) := by gcongr
      _ = q := by rw [← Real.rpow_mul hq0.le, mul_one_div_cancel hc₀.ne', Real.rpow_one]
  have hK : 0 ≤ ∏ p ∈ P, approxConst (α p : ℚ_[p]) (β p) := prod_nonneg fun p _ ↦ by
    unfold approxConst; split_ifs <;> positivity
  calc _ ≤ ∏ p ∈ P, approxConst (α p : ℚ_[p]) (β p) * ‖(x.num : ℤ_[p]) * β p - x.den * α p‖ := by
        refine prod_le_prod₀ (fun _ _ ↦ AbsoluteValue.onePointApprox_nonneg _ _ _) fun p hp ↦ ?_
        refine (onePointApprox_target_le (by simpa using hne p hp) x).trans_eq ?_
        simp only [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_intCast,
          PadicInt.coe_natCast]
    _ = (∏ p ∈ P, approxConst (α p : ℚ_[p]) (β p)) *
          ∏ p ∈ P, ‖(x.num : ℤ_[p]) * β p - x.den * α p‖ := prod_mul_distrib
    _ ≤ (∏ p ∈ P, approxConst (α p : ℚ_[p]) (β p)) * (|(m : ℝ)| / q) := by
        gcongr
        rw [le_div_iff₀ hq0, mul_comm]
        exact hmY
    _ ≤ _ := by
        gcongr
        rw [Real.rpow_neg (by positivity), div_le_iff₀ hq0, ← div_eq_inv_mul,
          le_div_iff₀ (by positivity)]
        exact hmq

/-- Rohrlich's first bound for `0 < c < 1 / 2` when no `(α_p, β_p)` vanishes: the counted set is
empty for all large `q` supported on `P`. -/
private theorem rohrlichSet_eq_empty (hα : ∀ p ∈ P, IsAlgebraic ℚ (α p : ℚ_[p]))
    (hβ : ∀ p ∈ P, IsAlgebraic ℚ (β p : ℚ_[p])) (hne : ∀ p ∈ P, α p ≠ 0 ∨ β p ≠ 0)
    (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → (∀ r : ℕ, r.Prime → r ∣ q → ∃ p ∈ P, (p : ℕ) = r) →
      rohrlichSet P α β q ((q : ℝ) ^ c) = ∅ := by
  classical
  -- Ridout's theorem leaves finitely many slopes `u / v` of counted pairs.
  have hE := Rat.finite_setOfPred_prod_padic_onePointApprox_le P
    (fun p ↦ target (α p : ℚ_[p]) (β p))
    (fun p hp z hz ↦ by
      unfold target at hz
      split_ifs at hz
      · exact absurd hz (OnePoint.infty_ne_coe _)
      · rw [← OnePoint.coe_eq_coe.mp hz]
        exact (hα p hp).mul (hβ p hp).inv)
    (κ := 1 / c) (by rw [lt_div_iff₀ hc₀]; linarith) (∏ p ∈ P, approxConst (α p : ℚ_[p]) (β p))
  -- Along each of these slopes, and along `(1, 0)`, `q ^ (1 - c)` is bounded by `B`.
  let Y (x : ℚ) : ℝ := ∏ p ∈ P, ‖(x.num : ℤ_[p]) * β p - x.den * α p‖
  let B := (∏ p ∈ P, ‖β p‖)⁻¹ + ∑ x ∈ hE.toFinset, (Y x)⁻¹
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp <| (eventually_ge_atTop 2).and <|
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - c)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop B)
  refine ⟨Q, fun q hqQ hqP ↦ Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro ⟨u, v⟩ huv
  obtain ⟨hq2, hBq⟩ := hQ q hqQ
  have hq : q ≠ 0 := by omega
  -- `P` is nonempty, since `q ≥ 2` has a prime factor.
  obtain ⟨r, hr, hrq⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  obtain ⟨p₀, hp₀, -⟩ := hqP r hr hrq
  by_cases hv0 : v = 0
  · subst hv0
    refine (hBq.trans_le (rpow_one_sub_le_inv_prod_norm hq hqP ⟨p₀, hp₀⟩ huv u β
      (fun p _ ↦ by push_cast; ring) huv.1)).not_ge ?_
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ by positivity)
  · obtain ⟨m, hum, hvm⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den u hv0
    set x : ℚ := u / v
    have hmv : |(m : ℝ)| ≤ |(v : ℝ)| := by
      rw [hvm, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
      exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast Rat.den_pos _)
    have hx : x ∈ hE.toFinset := hE.mem_toFinset.mpr
      (prod_onePointApprox_le_of_mem_rohrlichSet hne hq hqP hc₀ (by linarith) hv0 huv)
    refine (hBq.trans_le (rpow_one_sub_le_inv_prod_norm hq hqP ⟨p₀, hp₀⟩ huv m
      (fun p ↦ (x.num : ℤ_[p]) * β p - x.den * α p) (fun p _ ↦ by rw [hum, hvm]; push_cast; ring)
      (hmv.trans huv.2.1))).not_ge ?_
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact single_le_sum (f := fun x ↦ (Y x)⁻¹) (fun _ _ ↦ by positivity) hx

end Proof

/-- **Rohrlich's first bound** (Rohrlich 1984, §3, Proposition 1). Let `P` be a finite set of
primes and, for `p ∈ P`, let `α_p, β_p ∈ ℤ_[p]` be algebraic over `ℚ`. For every `c < 1 / 2`,
Rohrlich's count `M(q, q ^ c)` vanishes for all sufficiently large `q` all of whose prime factors
lie in `P`. -/
theorem rohrlichCount_eq_zero (P : Finset Nat.Primes) (α β : (p : Nat.Primes) → ℤ_[p])
    (hα : ∀ p ∈ P, IsAlgebraic ℚ (α p : ℚ_[p])) (hβ : ∀ p ∈ P, IsAlgebraic ℚ (β p : ℚ_[p]))
    {c : ℝ} (hc : c < 1 / 2) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → (∀ r : ℕ, r.Prime → r ∣ q → ∃ p ∈ P, (p : ℕ) = r) →
      rohrlichCount P α β q ((q : ℝ) ^ c) = 0 := by
  -- If some `(α_p, β_p)` vanishes, no pair is counted.
  by_cases hzero : ∃ p ∈ P, α p = 0 ∧ β p = 0
  · obtain ⟨p, hp, hαp, hβp⟩ := hzero
    refine ⟨0, fun q _ _ ↦ ?_⟩
    rw [rohrlichCount, Set.ncard_eq_zero finite_rohrlichSet, Set.eq_empty_iff_forall_notMem]
    rintro x ⟨-, -, hx⟩
    exact (hx p hp).2 (by rw [hαp, hβp, mul_zero, mul_zero, sub_zero])
  have hne : ∀ p ∈ P, α p ≠ 0 ∨ β p ≠ 0 := fun p hp ↦ by
    by_contra h
    exact hzero ⟨p, hp, by simpa [not_or] using h⟩
  -- Enlarging `c` to be positive only enlarges the box.
  obtain ⟨Q, hQ⟩ := rohrlichSet_eq_empty hα hβ hne (c := max c (1 / 4))
    (lt_max_of_lt_right (by norm_num)) (max_lt hc (by norm_num))
  refine ⟨max Q 1, fun q hq hqP ↦ Nat.eq_zero_of_le_zero ?_⟩
  rw [← Set.ncard_empty (ℤ × ℤ), ← hQ q (le_of_max_le_left hq) hqP]
  refine rohrlichCount_mono (Real.rpow_le_rpow_of_exponent_le ?_ (le_max_left _ _))
  exact_mod_cast le_of_max_le_right hq

end TauCeti
