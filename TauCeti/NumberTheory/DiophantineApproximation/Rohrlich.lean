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

**Rohrlich's second bound** (`TauCeti.rohrlichCount_lt`) says that `M(q, q ^ d) < q ^ s` for all
sufficiently large `q` supported on `P` whenever `4 d - 2 < s`; this contains Rohrlich's range
`1 / 2 < d < 3 / 5`, `5 d / 2 - 1 < s`. It follows from the explicit bound
`M(q, q ^ d) ≤ (2 q ^ (d - c) + 1) ^ 2` for `c + d < 1` (`TauCeti.rohrlichCount_le_sq`). The
argument is not Rohrlich's covering by squares but a lattice-point count in the same spirit: the
pairs satisfying the congruences form a subgroup of `ℤ²` all of whose nonzero determinants are at
least a constant times `q`. For `c < 1 / 2`, cut the box of side `q ^ d` into cells of side
`q ^ c`. The difference `w` of two counted pairs in one cell is short and satisfies the
congruences, so by the first bound its linear form vanishes at some `p`. Its determinant with
either pair is then at most `2 q ^ (c + d)`, below the lower bound `q ∏_{p ∈ P} max ‖α_p‖ ‖β_p‖`
that every nonzero determinant satisfies, so it vanishes; that pair then lies on the same line
through the origin and is excluded. Hence each cell contains at most one counted pair. For
`c ≥ 1 / 2` we have `d < 1 / 2`, and the first bound applies.

## Main definitions and results

* `TauCeti.rohrlichSet`, `TauCeti.rohrlichCount`: the pairs counted by `M(q, t)`, and their number.
* `TauCeti.rohrlichCount_mono`, `TauCeti.rohrlichCount_le_of_dvd`: `M(q, t)` is monotone in `t`
  and antitone for divisibility in `q`.
* `TauCeti.rohrlichCount_unit_mul`: `M(q, t)` is unchanged when `(α_p, β_p)` is rescaled by a
  unit of `ℤ_[p]`.
* `TauCeti.rohrlichCount_eq_zero`: Rohrlich's first bound.
* `TauCeti.rohrlichCount_le_sq`: `M(q, q ^ d) ≤ (2 q ^ (d - c) + 1) ^ 2` for `c + d < 1` and
  large `q` supported on `P`.
* `TauCeti.rohrlichCount_lt`: Rohrlich's second bound.

## References

* D. E. Rohrlich, *On L-functions of elliptic curves and anticyclotomic towers*, Invent. Math. 75
  (1984), 383–408, §3, Propositions 1 and 2.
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

/-- If `α_p = β_p = 0` for some `p ∈ P`, no pair is counted. -/
private theorem rohrlichCount_eq_zero_of_eq_zero {p : Nat.Primes} (hp : p ∈ P) (hαp : α p = 0)
    (hβp : β p = 0) : rohrlichCount P α β q t = 0 := by
  rw [rohrlichCount, Set.ncard_eq_zero finite_rohrlichSet, Set.eq_empty_iff_forall_notMem]
  rintro x ⟨-, -, hx⟩
  exact (hx p hp).2 (by rw [hαp, hβp, mul_zero, mul_zero, sub_zero])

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
        simpa only [Rat.cast_natCast] using Padic.eq_padicNorm (p := p) (x.den : ℚ)
      rw [hd, Padic.eq_padicNorm]
      exact_mod_cast (padicNorm.den_eq_inv_max_one (p := p) x).symm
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
    exact Rat.min_one_norm_sub_le x (a / b)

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
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have h := (natCast_mul_prod_norm_le hqP hm0 y fun p hp ↦ hy p hp ▸ (hx p hp).1).trans hm
  rw [Real.rpow_sub hq0, Real.rpow_one, le_inv_comm₀ (by positivity) hY]
  simpa only [inv_div] using (le_div_iff₀ hq0).mpr (by simpa only [mul_comm] using h)

/-- Decompose an integer pair along its reduced rational slope, with a nonzero scalar
bounded by the denominator coordinate and a factorization of every local linear form. -/
private theorem exists_slope_factor {u v : ℤ} (hv : v ≠ 0) :
    ∃ m : ℤ, u = m * (u / v : ℚ).num ∧ v = m * (u / v : ℚ).den ∧ m ≠ 0 ∧
      |(m : ℝ)| ≤ |(v : ℝ)| ∧ ∀ p : Nat.Primes,
        (u : ℤ_[p]) * β p - v * α p =
          m * (((u / v : ℚ).num : ℤ_[p]) * β p - (u / v : ℚ).den * α p) := by
  obtain ⟨m, hum, hvm⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den u hv
  set x : ℚ := u / v
  refine ⟨m, hum, hvm, ?_, ?_, fun p ↦ ?_⟩
  · rintro rfl
    exact hv (hvm.trans (zero_mul _))
  · have hd : (1 : ℝ) ≤ x.den := by exact_mod_cast x.den_pos
    rw [hvm]
    push_cast
    simpa only [abs_mul, Nat.abs_cast, mul_one] using
      mul_le_mul_of_nonneg_left hd (abs_nonneg (m : ℝ))
  · rw [hum, hvm]
    push_cast
    ring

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
  obtain ⟨m, hum, hvm, hm0, -, hline⟩ := exists_slope_factor (α := α) (β := β) hv
  set x : ℚ := u / v
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  -- Divisibility by `q` bounds the distances of `(x.num, x.den)` to the lines by `|m| / q`.
  have hmY : (q : ℝ) * ∏ p ∈ P, ‖(x.num : ℤ_[p]) * β p - x.den * α p‖ ≤ |(m : ℝ)| := by
    refine natCast_mul_prod_norm_le hqP hm0 _ fun p hp ↦ ?_
    rw [← hline p]
    exact (hx p hp).1
  -- The box bounds `|m| H(x)` by `q ^ c`, hence `|m| H(x) ^ (1 / c)` by `q`.
  have hmH : |(m : ℝ)| * mulHeight₁ x ≤ (q : ℝ) ^ c := by
    rw [Rat.mulHeight₁_eq_max, Nat.cast_max, mul_max_of_nonneg _ _ (abs_nonneg _)]
    refine max_le ?_ ?_
    · rw [hum] at hu
      push_cast at hu
      simpa only [abs_mul, Nat.cast_natAbs, Int.cast_abs] using hu
    · rw [hvm] at hv'
      push_cast at hv'
      simpa only [abs_mul, Nat.abs_cast] using hv'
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
        rw [Real.rpow_neg (by positivity), ← one_div]
        exact (div_le_div_iff₀ hq0 (by positivity)).mpr (by simpa using hmq)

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
  · obtain ⟨m, -, -, -, hmv, hline⟩ := exists_slope_factor (α := α) (β := β) hv0
    set x : ℚ := u / v
    have hx : x ∈ hE.toFinset := hE.mem_toFinset.mpr
      (prod_onePointApprox_le_of_mem_rohrlichSet hne hq hqP hc₀ (by linarith) hv0 huv)
    refine (hBq.trans_le (rpow_one_sub_le_inv_prod_norm hq hqP ⟨p₀, hp₀⟩ huv m
      (fun p ↦ (x.num : ℤ_[p]) * β p - x.den * α p) (fun p _ ↦ hline p)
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
    exact ⟨0, fun q _ _ ↦ rohrlichCount_eq_zero_of_eq_zero hp hαp hβp⟩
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

/-! ### Rohrlich's second bound -/

section SecondBound

/-- **The determinant of two pairs satisfying the congruences.** If `x` and `y` satisfy
`u β_p - v α_p ∈ q ℤ_[p]` at every `p ∈ P` and `q` is supported on `P`, then their determinant,
when nonzero, is at least `q ∏_{p ∈ P} max ‖α_p‖ ‖β_p‖` in absolute value. -/
private theorem natCast_mul_prod_max_norm_le_abs_det
    (hqP : ∀ r : ℕ, r.Prime → r ∣ q → ∃ p ∈ P, (p : ℕ) = r) {x y : ℤ × ℤ}
    (hx : ∀ p ∈ P, (x.1 : ℤ_[p]) * β p - x.2 * α p ∈ Ideal.span {(q : ℤ_[p])})
    (hy : ∀ p ∈ P, (y.1 : ℤ_[p]) * β p - y.2 * α p ∈ Ideal.span {(q : ℤ_[p])})
    (hdet : x.1 * y.2 - x.2 * y.1 ≠ 0) :
    (q : ℝ) * ∏ p ∈ P, max ‖α p‖ ‖β p‖ ≤ |((x.1 * y.2 - x.2 * y.1 : ℤ) : ℝ)| := by
  classical
  refine le_of_eq_of_le ?_ (natCast_mul_prod_norm_le hqP hdet
    (fun p ↦ if ‖β p‖ ≤ ‖α p‖ then α p else β p) fun p hp ↦ ?_)
  · refine congrArg _ (prod_congr rfl fun p _ ↦ ?_)
    split_ifs with h
    · exact max_eq_left h
    · exact max_eq_right (le_of_not_ge h)
  · -- The determinant times `α_p` or `β_p` is a combination of the two linear forms.
    have hxy (a b : ℤ_[p]) :
        a * (x.1 * β p - x.2 * α p) - b * (y.1 * β p - y.2 * α p) ∈ Ideal.span {(q : ℤ_[p])} :=
      sub_mem (Ideal.mul_mem_left _ _ (hx p hp)) (Ideal.mul_mem_left _ _ (hy p hp))
    split_ifs
    · convert hxy y.1 x.1 using 1
      push_cast
      ring
    · convert hxy y.2 x.2 using 1
      push_cast
      ring

/-- If a nonzero pair `w` lies on the line `u b = v a` of `ℤ_[p]²` and `x` is parallel to `w`,
then `x` lies on that line too. -/
private theorem linearForm_eq_zero_of_det_eq_zero {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]}
    {w x : ℤ × ℤ} (hw : w ≠ 0) (hwl : (w.1 : ℤ_[p]) * b - w.2 * a = 0)
    (hdet : w.1 * x.2 - w.2 * x.1 = 0) : (x.1 : ℤ_[p]) * b - x.2 * a = 0 := by
  have hdet' : (w.1 : ℤ_[p]) * x.2 - w.2 * x.1 = 0 := by exact_mod_cast hdet
  have h₁ : (w.1 : ℤ_[p]) * (x.1 * b - x.2 * a) = 0 := by
    linear_combination (x.1 : ℤ_[p]) * hwl - a * hdet'
  have h₂ : (w.2 : ℤ_[p]) * (x.1 * b - x.2 * a) = 0 := by
    linear_combination (x.2 : ℤ_[p]) * hwl - b * hdet'
  by_cases h : w.1 = 0
  · have h2 : w.2 ≠ 0 := fun h2 ↦ hw (Prod.ext h h2)
    exact (mul_eq_zero.mp h₂).resolve_left (Int.cast_ne_zero.mpr h2)
  · exact (mul_eq_zero.mp h₁).resolve_left (Int.cast_ne_zero.mpr h)

/-- Two integer pairs counted by `M(q, t)` whose difference has both coordinates of absolute value
at most `h` coincide, provided `M(q, h)` vanishes and `2 h t < q ∏_{p ∈ P} max ‖α_p‖ ‖β_p‖`. -/
private theorem eq_of_mem_rohrlichSet_of_abs_sub_le
    (hqP : ∀ r : ℕ, r.Prime → r ∣ q → ∃ p ∈ P, (p : ℕ) = r) {h : ℝ}
    (hempty : rohrlichSet P α β q h = ∅)
    (hdet : 2 * h * t < q * ∏ p ∈ P, max ‖α p‖ ‖β p‖) {x y : ℤ × ℤ}
    (hx : x ∈ rohrlichSet P α β q t) (hy : y ∈ rohrlichSet P α β q t)
    (h₁ : |((x.1 - y.1 : ℤ) : ℝ)| ≤ h) (h₂ : |((x.2 - y.2 : ℤ) : ℝ)| ≤ h) : x = y := by
  by_contra hxy
  set w := x - y with hw_def
  have hw : w ≠ 0 := sub_ne_zero.mpr hxy
  have hwl (p : Nat.Primes) : (w.1 : ℤ_[p]) * β p - w.2 * α p =
      ((x.1 : ℤ_[p]) * β p - x.2 * α p) - ((y.1 : ℤ_[p]) * β p - y.2 * α p) := by
    simp only [hw_def, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    ring
  have hwq : ∀ p ∈ P, (w.1 : ℤ_[p]) * β p - w.2 * α p ∈ Ideal.span {(q : ℤ_[p])} :=
    fun p hp ↦ hwl p ▸ sub_mem (hx.2.2 p hp).1 (hy.2.2 p hp).1
  by_cases hgood : ∀ p ∈ P, (w.1 : ℤ_[p]) * β p - w.2 * α p ≠ 0
  · -- A difference off every line is counted by `M(q, h)`, which vanishes.
    have hmem : w ∈ rohrlichSet P α β q h := ⟨h₁, h₂, fun p hp ↦ ⟨hwq p hp, hgood p hp⟩⟩
    rw [hempty] at hmem
    exact hmem
  · -- A difference on the line of some `p` is parallel to `x`, so `x` is on that line.
    push Not at hgood
    obtain ⟨p, hp, hwp⟩ := hgood
    have hdet0 : w.1 * x.2 - w.2 * x.1 = 0 := by
      by_contra hne
      have hle := natCast_mul_prod_max_norm_le_abs_det hqP hwq (fun p hp ↦ (hx.2.2 p hp).1) hne
      have hbound : |((w.1 * x.2 - w.2 * x.1 : ℤ) : ℝ)| ≤ 2 * h * t := by
        have hh : 0 ≤ h := (abs_nonneg _).trans h₁
        push_cast
        calc |(w.1 : ℝ) * x.2 - w.2 * x.1|
            ≤ |(w.1 : ℝ)| * |(x.2 : ℝ)| + |(w.2 : ℝ)| * |(x.1 : ℝ)| := by
              rw [← abs_mul, ← abs_mul]
              exact abs_sub _ _
          _ ≤ h * t + h * t := by
              gcongr
              · exact_mod_cast h₁
              · exact hx.2.1
              · exact_mod_cast h₂
              · exact hx.1
          _ = 2 * h * t := by ring
      exact (hle.trans hbound).not_gt hdet
    exact (hx.2.2 p hp).2 (linearForm_eq_zero_of_det_eq_zero hw hwp hdet0)

/-- **Pigeonhole bound for Rohrlich's count.** If two pairs of `rohrlichSet P α β q t` whose
coordinates differ by at most `h > 0` always coincide, there are at most `(2 t / h + 1) ^ 2` of
them. -/
private theorem rohrlichCount_le_of_injOn {h : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    (hsep : ∀ x ∈ rohrlichSet P α β q t, ∀ y ∈ rohrlichSet P α β q t,
      |((x.1 - y.1 : ℤ) : ℝ)| ≤ h → |((x.2 - y.2 : ℤ) : ℝ)| ≤ h → x = y) :
    (rohrlichCount P α β q t : ℝ) ≤ (2 * t / h + 1) ^ 2 := by
  -- Distinct counted pairs lie in distinct cells of side `h`; the index of the cell of a
  -- coordinate is `⌊(u + t) / h⌋ ∈ [0, ⌊2 t / h⌋]`.
  let cell (u : ℤ) : ℤ := ⌊(u + t) / h⌋
  let K : ℤ := ⌊2 * t / h⌋
  have hK : 0 ≤ K := Int.floor_nonneg.mpr (by positivity)
  have hmaps : Set.MapsTo (fun x : ℤ × ℤ ↦ (cell x.1, cell x.2)) (rohrlichSet P α β q t)
      (Finset.Icc 0 K ×ˢ Finset.Icc 0 K : Finset (ℤ × ℤ)) := by
    have hcell {u : ℤ} (hu : |(u : ℝ)| ≤ t) : cell u ∈ Finset.Icc 0 K := by
      obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
      refine Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) hh.le),
        Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hh.le)⟩
    intro x hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨hcell hx.1, hcell hx.2.1⟩
  have hinj : Set.InjOn (fun x : ℤ × ℤ ↦ (cell x.1, cell x.2)) (rohrlichSet P α β q t) := by
    have hclose {u u' : ℤ} (he : cell u = cell u') : |((u - u' : ℤ) : ℝ)| ≤ h := by
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor he
      rw [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh] at h1
      push_cast
      convert h1.le using 2
      ring
    intro x hx y hy he
    simp only [Prod.mk.injEq] at he
    exact hsep x hx y hy (hclose he.1) (hclose he.2)
  have hcard := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, sub_zero] at hcard
  rw [rohrlichCount]
  calc ((rohrlichSet P α β q t).ncard : ℝ) ≤ (((K + 1).toNat * (K + 1).toNat : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = ((K : ℝ) + 1) ^ 2 := by
        rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
    _ ≤ (2 * t / h + 1) ^ 2 := by
        gcongr
        exact Int.floor_le _

/-- **Rohrlich's count in a box of side `q ^ d`.** Let `α_p, β_p ∈ ℤ_[p]` be algebraic over `ℚ`.
For all real `c` and `d` with `c + d < 1`, `M(q, q ^ d) ≤ (2 q ^ (d - c) + 1) ^ 2` for all
sufficiently large `q` all of whose prime factors lie in `P`. -/
theorem rohrlichCount_le_sq (P : Finset Nat.Primes) (α β : (p : Nat.Primes) → ℤ_[p])
    (hα : ∀ p ∈ P, IsAlgebraic ℚ (α p : ℚ_[p])) (hβ : ∀ p ∈ P, IsAlgebraic ℚ (β p : ℚ_[p]))
    {c d : ℝ} (hcd : c + d < 1) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → (∀ r : ℕ, r.Prime → r ∣ q → ∃ p ∈ P, (p : ℕ) = r) →
      (rohrlichCount P α β q ((q : ℝ) ^ d) : ℝ) ≤ (2 * (q : ℝ) ^ (d - c) + 1) ^ 2 := by
  -- For `c ≥ 1 / 2` we have `d < 1 / 2`, and the first bound makes the count vanish.
  by_cases hc : c < 1 / 2
  swap
  · obtain ⟨Q, hQ⟩ := rohrlichCount_eq_zero P α β hα hβ (c := d) (by linarith [not_lt.mp hc])
    refine ⟨Q, fun q hq hqP ↦ ?_⟩
    rw [hQ q hq hqP, Nat.cast_zero]
    positivity
  -- If some `(α_p, β_p)` vanishes, no pair is counted.
  by_cases hzero : ∃ p ∈ P, α p = 0 ∧ β p = 0
  · obtain ⟨p, hp, hαp, hβp⟩ := hzero
    refine ⟨0, fun q _ _ ↦ ?_⟩
    rw [rohrlichCount_eq_zero_of_eq_zero hp hαp hβp, Nat.cast_zero]
    positivity
  have hκ : 0 < ∏ p ∈ P, max ‖α p‖ ‖β p‖ := prod_pos fun p hp ↦ by
    by_contra h
    exact hzero ⟨p, hp, norm_le_zero_iff.mp ((le_max_left _ _).trans (not_lt.mp h)),
      norm_le_zero_iff.mp ((le_max_right _ _).trans (not_lt.mp h))⟩
  set κ := ∏ p ∈ P, max ‖α p‖ ‖β p‖
  -- Rohrlich's first bound in the box of side `q ^ c`, and `2 / κ < q ^ (1 - c - d)`.
  obtain ⟨Q₁, hQ₁⟩ := rohrlichCount_eq_zero P α β hα hβ hc
  obtain ⟨Q₂, hQ₂⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - c - d)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (2 / κ))
  refine ⟨max (max Q₁ Q₂) 1, fun q hq hqP ↦ ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (le_of_max_le_right hq)
  have hempty : rohrlichSet P α β q ((q : ℝ) ^ c) = ∅ :=
    (Set.ncard_eq_zero finite_rohrlichSet).mp
      (hQ₁ q (le_of_max_le_left (le_of_max_le_left hq)) hqP)
  have hdet : 2 * (q : ℝ) ^ c * (q : ℝ) ^ d < q * κ := by
    have h2 : 2 / κ < (q : ℝ) ^ (1 - c - d) := hQ₂ q (le_of_max_le_right (le_of_max_le_left hq))
    rw [div_lt_iff₀ hκ] at h2
    calc 2 * (q : ℝ) ^ c * (q : ℝ) ^ d = 2 * (q : ℝ) ^ (c + d) := by
          rw [mul_assoc, Real.rpow_add hq0]
      _ < (q : ℝ) ^ (1 - c - d) * κ * (q : ℝ) ^ (c + d) :=
          mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hq0 _)
      _ = q * κ := by
          rw [mul_right_comm, ← Real.rpow_add hq0, show 1 - c - d + (c + d) = 1 by ring,
            Real.rpow_one]
  have hcount := rohrlichCount_le_of_injOn (P := P) (α := α) (β := β) (q := q)
    (Real.rpow_pos_of_pos hq0 c) (Real.rpow_pos_of_pos hq0 d).le
    fun x hx y hy h₁ h₂ ↦ eq_of_mem_rohrlichSet_of_abs_sub_le hqP hempty hdet hx hy h₁ h₂
  rwa [mul_div_assoc, ← Real.rpow_sub hq0] at hcount

/-- **Rohrlich's second bound** (Rohrlich 1984, §3, Proposition 2). Let `P` be a finite set of
primes and, for `p ∈ P`, let `α_p, β_p ∈ ℤ_[p]` be algebraic over `ℚ`. For all real `d` and `s`
with `4 d - 2 < s`, Rohrlich's count satisfies `M(q, q ^ d) < q ^ s` for all sufficiently large
`q` all of whose prime factors lie in `P`.

This contains Rohrlich's range `1 / 2 < d < 3 / 5`, `5 d / 2 - 1 < s < 1 / 2`, since
`4 d - 2 < 5 d / 2 - 1` for `d < 2 / 3`. For `d < 1 / 2` the count even vanishes eventually, by
Rohrlich's first bound `TauCeti.rohrlichCount_eq_zero`. -/
theorem rohrlichCount_lt (P : Finset Nat.Primes) (α β : (p : Nat.Primes) → ℤ_[p])
    (hα : ∀ p ∈ P, IsAlgebraic ℚ (α p : ℚ_[p])) (hβ : ∀ p ∈ P, IsAlgebraic ℚ (β p : ℚ_[p]))
    {d s : ℝ} (hs : 4 * d - 2 < s) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → (∀ r : ℕ, r.Prime → r ∣ q → ∃ p ∈ P, (p : ℕ) = r) →
      (rohrlichCount P α β q ((q : ℝ) ^ d) : ℝ) < (q : ℝ) ^ s := by
  by_cases hd : d < 1 / 2
  · -- Below `1 / 2` the first bound applies directly.
    obtain ⟨Q, hQ⟩ := rohrlichCount_eq_zero P α β hα hβ hd
    refine ⟨max Q 1, fun q hq hqP ↦ ?_⟩
    rw [hQ q (le_of_max_le_left hq) hqP, Nat.cast_zero]
    exact Real.rpow_pos_of_pos (by exact_mod_cast le_of_max_le_right hq) s
  -- Otherwise use the bound `(2 q ^ (d - c) + 1) ^ 2 ≤ 9 q ^ (2 (d - c))` with `c = 1 / 2 - s / 4`.
  replace hd := not_lt.mp hd
  obtain ⟨Q₁, hQ₁⟩ := rohrlichCount_le_sq P α β hα hβ (c := 1 / 2 - s / 4) (d := d)
    (by linarith)
  obtain ⟨Q₂, hQ₂⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < s - 2 * (d - (1 / 2 - s / 4)))).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 9)
  refine ⟨max (max Q₁ Q₂) 1, fun q hq hqP ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast le_of_max_le_right hq
  have hq0 : (0 : ℝ) < q := by linarith
  set e := d - (1 / 2 - s / 4) with he_def
  have he : 1 ≤ (q : ℝ) ^ e := Real.one_le_rpow hq1 (by linarith)
  calc (rohrlichCount P α β q ((q : ℝ) ^ d) : ℝ)
      ≤ (2 * (q : ℝ) ^ e + 1) ^ 2 := hQ₁ q (le_of_max_le_left (le_of_max_le_left hq)) hqP
    _ ≤ 9 * (q : ℝ) ^ (2 * e) := by
        rw [mul_comm 2 e, Real.rpow_mul hq0.le, Real.rpow_two]
        nlinarith
    _ < (q : ℝ) ^ (s - 2 * e) * (q : ℝ) ^ (2 * e) :=
        mul_lt_mul_of_pos_right (hQ₂ q (le_of_max_le_right (le_of_max_le_left hq)))
          (Real.rpow_pos_of_pos hq0 _)
    _ = (q : ℝ) ^ s := by rw [← Real.rpow_add hq0, sub_add_cancel]

end SecondBound

end TauCeti
