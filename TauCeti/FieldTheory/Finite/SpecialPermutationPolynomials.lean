/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson
public import TauCeti.Algebra.Polynomial.PermutationPolynomial
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.RootsOfUnity
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Special classes of permutation polynomials of a finite field

Let `K` be a finite field with `q` elements. This file decides, for four classes of polynomials,
when they permute `K`.

* **Monomials.** For `k ≥ 1`, `X ^ k` permutes `K` exactly when `gcd(k, q - 1) = 1`, since the
  unit group of `K` is cyclic of order `q - 1`.
* **A family through `X ^ s`.** If `r ≥ 1` is coprime to `q - 1`, `s ∣ q - 1` and `g(X ^ s)` has
  no nonzero root in `K`, then `X ^ r g(X ^ s) ^ ((q - 1) / s)` permutes `K`. For `x ≠ 0` the
  factor `g(x ^ s) ^ ((q - 1) / s)` is an `s`-th root of unity that depends only on `x ^ s`, while
  the `s`-th power of the value is `(x ^ s) ^ r`.
* **A binomial family.** For odd `q`, `X ^ ((q + 1) / 2) + a X` permutes `K` exactly when
  `a ^ 2 - 1` is a nonzero square. The value at `x` is `x (χ(x) + a)` for the quadratic character
  `χ`, by Euler's criterion.
* **Dickson polynomials.** For `a ≠ 0` and every `k`, the Dickson polynomial `D_k(X, a)`
  (Mathlib's `dickson 1 a k`) permutes `K` exactly when `gcd(k, q ^ 2 - 1) = 1`. Every `x ∈ K` is
  `u + a / u` for some nonzero `u` in the quadratic extension `L` of `K`, and
  `D_k(u + a / u, a) = u ^ k + (a / u) ^ k`. If `gcd(k, q ^ 2 - 1) = 1`, the `k`-th power map is
  injective on `L`, which gives injectivity. Otherwise a prime `r` divides `k` and `q ^ 2 - 1`:
  for `r = 2` the values at `±1` agree, and for odd `r` an `r`-th root of unity `β ≠ 1` in `K` or
  in `L`, with `u + a / u` and `β u + a / (β u)` in `K`, gives two distinct points with the same
  value.

The monomial and Dickson criteria are adapted from B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), file `POLY/FiniteField/PermutationPolynomial.lean`.

## Main results

* `Polynomial.isPermutationPolynomial_X_pow_iff`: `X ^ k`, `k ≥ 1`, permutes `𝔽_q` iff
  `gcd(k, q - 1) = 1`.
* `Polynomial.isPermutationPolynomial_X_pow_mul_comp_pow`: `X ^ r g(X ^ s) ^ ((q - 1) / s)`
  permutes `𝔽_q`.
* `Polynomial.isPermutationPolynomial_X_pow_add_C_mul_X_iff`: for odd `q`,
  `X ^ ((q + 1) / 2) + a X` permutes `𝔽_q` iff `a ^ 2 - 1` is a nonzero square.
* `Polynomial.isPermutationPolynomial_dickson_iff`: for `a ≠ 0`, `D_k(X, a)` permutes `𝔽_q` iff
  `gcd(k, q ^ 2 - 1) = 1`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997: Theorem 7.8, p. 351; Theorem 7.10, p. 351;
  Theorem 7.11, p. 352; Theorem 7.16, p. 356.
-/

public section

namespace Polynomial

section Finite

variable {K : Type*} [Field K] [Finite K]

/-- **Monomial permutation polynomials.** For `k ≥ 1`, the monomial `X ^ k` is a permutation
polynomial of a finite field with `q` elements exactly when `gcd(k, q - 1) = 1`. -/
theorem isPermutationPolynomial_X_pow_iff {k : ℕ} (hk : 1 ≤ k) :
    IsPermutationPolynomial (X ^ k : K[X]) ↔ Nat.Coprime k (Nat.card K - 1) := by
  have hcard : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  rw [isPermutationPolynomial_iff, ← Finite.injective_iff_bijective]
  simp only [eval_pow, eval_X]
  constructor
  · -- Injectivity on `K` restricts to the units, so the `k`-th power map of `Kˣ` is onto.
    intro h
    have hinj : Function.Injective (powMonoidHom k : Kˣ →* Kˣ) := fun u v huv ↦ by
      refine Units.val_injective (h ?_)
      simpa only [powMonoidHom_apply, Units.val_pow_eq_pow_val] using congrArg Units.val huv
    rw [← hcard]
    exact ((TauCeti.powMonoidHom_range_eq_top_iff_coprime (G := Kˣ)).1
      (MonoidHom.range_eq_top.2 (Finite.injective_iff_surjective.1 hinj))).symm
  · intro hc
    exact (TauCeti.pow_left_bijective_of_coprime (Nat.ne_of_gt hk) hc.symm).injective

omit [Finite K] in
/-- **A family of permutation polynomials through `X ^ s`.** If `r ≥ 1` is coprime to `q - 1`,
`s` divides `q - 1` and `g(X ^ s)` has no nonzero root in `𝔽_q`, then
`X ^ r g(X ^ s) ^ ((q - 1) / s)` is a permutation polynomial of `𝔽_q`. For an infinite field,
where `Nat.card K = 0`, the hypotheses force `r = 1` and the polynomial is `X`. -/
theorem isPermutationPolynomial_X_pow_mul_comp_pow {r s : ℕ} (hr : 0 < r)
    (hrq : Nat.Coprime r (Nat.card K - 1)) (hs : s ∣ Nat.card K - 1) {g : K[X]}
    (hg : ∀ c : K, c ≠ 0 → (g.comp (X ^ s)).eval c ≠ 0) :
    IsPermutationPolynomial (X ^ r * (g.comp (X ^ s)) ^ ((Nat.card K - 1) / s)) := by
  cases finite_or_infinite K
  swap
  · rw [Nat.card_eq_zero_of_infinite, zero_tsub, Nat.coprime_zero_right] at hrq
    rw [Nat.card_eq_zero_of_infinite, zero_tsub, Nat.zero_div, pow_zero, mul_one, hrq, pow_one]
    exact isPermutationPolynomial_X
  have := Fintype.ofFinite K
  have hpow := (TauCeti.pow_left_bijective_of_coprime hr.ne' hrq.symm).injective
  set m := (Nat.card K - 1) / s
  -- For `x ≠ 0` the factor `g(x ^ s) ^ m` is an `s`-th root of unity.
  have hu : ∀ x : K, x ≠ 0 → ((g.comp (X ^ s)).eval x ^ m) ^ s = 1 := fun x hx ↦ by
    rw [← pow_mul, Nat.div_mul_cancel hs, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ (hg x hx)
  have hzero : ∀ x : K, x ≠ 0 → x ^ r * (g.comp (X ^ s)).eval x ^ m ≠ 0 := fun x hx ↦
    mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (hg x hx))
  rw [isPermutationPolynomial_iff, ← Finite.injective_iff_bijective]
  intro x y hxy
  simp only [eval_mul, eval_pow, eval_X] at hxy
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow hr.ne', zero_mul] at hxy
    by_contra hy
    exact hzero y (Ne.symm hy) hxy.symm
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow hr.ne', zero_mul] at hxy
    exact absurd hxy (hzero x hx)
  -- Taking `s`-th powers gives `(x ^ s) ^ r = (y ^ s) ^ r`, hence `x ^ s = y ^ s`.
  have hs' : (x ^ s) ^ r = (y ^ s) ^ r := by
    have h := congrArg (· ^ s) hxy
    simp only [mul_pow, hu x hx, hu y hy, mul_one] at h
    rwa [← pow_mul, ← pow_mul, mul_comm r s, pow_mul, pow_mul] at h
  have hgxy : (g.comp (X ^ s)).eval x = (g.comp (X ^ s)).eval y := by
    simp only [eval_comp, eval_pow, eval_X, hpow hs']
  rw [hgxy] at hxy
  exact hpow (mul_right_cancel₀ (pow_ne_zero _ (hg y hy)) hxy)

end Finite

section Fintype

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- For odd `q`, the value of `X ^ ((q + 1) / 2) + a X` at `x` is `x (χ(x) + a)`, with `χ` the
quadratic character, by Euler's criterion `x ^ ((q - 1) / 2) = χ(x)`. -/
private theorem eval_X_pow_add_C_mul_X (hK : ringChar K ≠ 2) (a x : K) :
    (X ^ ((Nat.card K + 1) / 2) + C a * X).eval x = x * ((quadraticChar K x : K) + a) := by
  have hodd := FiniteField.odd_card_of_char_ne_two hK
  have h : (Nat.card K + 1) / 2 = Fintype.card K / 2 + 1 := by
    rw [Nat.card_eq_fintype_card]
    omega
  rw [quadraticChar_eq_pow_of_char_ne_two' hK, eval_add, eval_pow, eval_X, eval_mul, eval_C,
    eval_X, h, pow_succ]
  ring

/-- If `x` is a nonzero square, `y` a nonsquare and `x (1 + a) = y (-1 + a)`, then `a ^ 2 - 1` is
not a nonzero square. -/
private theorem quadraticChar_sq_sub_one_ne_one {a x y : K} (hx : quadraticChar K x = 1)
    (hy : quadraticChar K y = -1) (h : x * (1 + a) = y * (-1 + a)) :
    quadraticChar K (a ^ 2 - 1) ≠ 1 := by
  have hχ := congrArg (quadraticChar K) h
  rw [map_mul, map_mul, hx, hy, one_mul, neg_one_mul] at hχ
  rw [show a ^ 2 - 1 = (1 + a) * (-1 + a) by ring, map_mul, hχ, neg_mul, ← sq]
  rcases eq_or_ne (-1 + a) 0 with h0 | h0
  · rw [h0, quadraticChar_zero]
    norm_num
  · rw [quadraticChar_sq_one h0]
    norm_num

/-- If `a ^ 2 - 1` is a nonzero square, then `x ↦ x (χ(x) + a)` is injective. -/
private theorem injective_mul_quadraticChar_add_of_quadraticChar_eq_one {a : K}
    (h : quadraticChar K (a ^ 2 - 1) = 1) :
    Function.Injective fun x : K ↦ x * ((quadraticChar K x : K) + a) := by
  intro x y hxy
  dsimp only at hxy
  have hne : a ^ 2 - 1 ≠ 0 := fun h0 ↦ by simp [h0] at h
  -- A nonzero point has a nonzero value.
  have hval : ∀ z : K, z ≠ 0 → z * ((quadraticChar K z : K) + a) ≠ 0 := fun z hz ↦ by
    refine mul_ne_zero hz fun h0 ↦ hne ?_
    rcases quadraticChar_dichotomy hz with hz' | hz' <;> rw [hz'] at h0 <;> push_cast at h0
    · linear_combination (a - 1) * h0
    · linear_combination (a + 1) * h0
  rcases eq_or_ne x 0 with rfl | hx
  · by_contra hy
    exact hval y (Ne.symm hy) (by rw [← hxy]; simp)
  rcases eq_or_ne y 0 with rfl | hy
  · exact absurd (hxy.trans (by simp)) (hval x hx)
  rcases quadraticChar_dichotomy hx with hx' | hx' <;>
    rcases quadraticChar_dichotomy hy with hy' | hy' <;>
    rw [hx', hy'] at hxy <;> push_cast at hxy
  · exact mul_right_cancel₀ (fun h0 ↦ hval x hx (by rw [hx']; push_cast; rw [h0, mul_zero]))
      hxy
  · exact absurd h (quadraticChar_sq_sub_one_ne_one hx' hy' hxy)
  · exact absurd h (quadraticChar_sq_sub_one_ne_one hy' hx' hxy.symm)
  · exact mul_right_cancel₀ (fun h0 ↦ hval x hx (by rw [hx']; push_cast; rw [h0, mul_zero]))
      hxy

end Fintype

variable {K : Type*} [Field K] [Finite K]

/-- **A binomial family of permutation polynomials.** For a finite field `𝔽_q` of odd
characteristic, `X ^ ((q + 1) / 2) + a X` is a permutation polynomial exactly when `a ^ 2 - 1` is
a nonzero square, that is, its quadratic character is `1`. -/
theorem isPermutationPolynomial_X_pow_add_C_mul_X_iff (hK : ringChar K ≠ 2) (a : K) :
    IsPermutationPolynomial (X ^ ((Nat.card K + 1) / 2) + C a * X) ↔
      IsSquare (a ^ 2 - 1) ∧ a ^ 2 - 1 ≠ 0 := by
  classical
  have := Fintype.ofFinite K
  rw [isPermutationPolynomial_iff, ← Finite.injective_iff_bijective]
  simp only [eval_X_pow_add_C_mul_X hK]
  have h1 : quadraticChar K 1 = 1 := map_one _
  obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one hK
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  constructor
  · intro hinj
    -- `a = -1` makes the value at `1` vanish, `a = 1` the value at a nonsquare.
    have ha1 : 1 + a ≠ 0 := fun h ↦ one_ne_zero (hinj (a₁ := 1) (a₂ := 0) (by simp [h1, h]))
    have ha2 : -1 + a ≠ 0 := fun h ↦ hn0 (hinj (a₂ := 0) (by simp [hn, h]))
    have hne : a ^ 2 - 1 ≠ 0 := by
      rw [show a ^ 2 - 1 = (1 + a) * (-1 + a) by ring]
      exact mul_ne_zero ha1 ha2
    refine ⟨(quadraticChar_one_iff_isSquare hne).mp ?_, hne⟩
    rcases quadraticChar_dichotomy hne with h | h
    · exact h
    -- Otherwise `z = (1 + a) / (-1 + a)` is a nonsquare with the same value as `1`.
    exfalso
    have hz : quadraticChar K ((1 + a) / (-1 + a)) = -1 := by
      have hz' : (1 + a) / (-1 + a) * (-1 + a) ^ 2 = a ^ 2 - 1 := by
        field_simp
        ring
      rw [← h, ← hz', map_mul, quadraticChar_sq_one' ha2, mul_one]
    have hz1 : (1 + a) / (-1 + a) ≠ 1 := by
      intro hz1
      rw [hz1, h1] at hz
      norm_num at hz
    refine hz1 (hinj ?_)
    simp only [hz, h1, Int.cast_neg, Int.cast_one]
    field_simp
  · rintro ⟨hsq, hne⟩
    exact injective_mul_quadraticChar_add_of_quadraticChar_eq_one
      ((quadraticChar_one_iff_isSquare hne).mpr hsq)

section Dickson

omit [Finite K] in
/-- Over a degree-two extension `L` of a field `K`, every `b ∈ K` has the form `u + a / u` with
`u ∈ L` nonzero, for a fixed nonzero `a ∈ K`: take `u` a root of `X ^ 2 - b X + a`. -/
private theorem exists_add_div_eq {L : Type*} [Field L] [Algebra K L] [Finite L]
    (hL : Module.finrank K L = 2) {a : K} (ha : a ≠ 0) (b : K) :
    ∃ u : L, u ≠ 0 ∧ u + algebraMap K L a / u = algebraMap K L b := by
  set g : K[X] := X ^ 2 - C b * X + C a with hg
  have hgdeg : g.natDegree = 2 := by rw [hg]; compute_degree!
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hgdeg
  have hgu : ¬IsUnit g := fun h ↦ by
    rw [natDegree_eq_zero_of_isUnit h] at hgdeg
    exact absurd hgdeg (by norm_num)
  obtain ⟨h, hirr, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
  have := Fact.mk hirr
  have hfin : Module.finrank K (AdjoinRoot h) = h.natDegree := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hle : h.natDegree ≤ 2 := hgdeg ▸ natDegree_le_of_dvd hdvd hg0
  have hpos := hirr.natDegree_pos
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := K) (K := AdjoinRoot h)
    (L := L) (by rw [hfin, hL]; interval_cases h.natDegree <;> norm_num)
  set u := φ (AdjoinRoot.root h)
  have hu : aeval u g = 0 := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, map_mul, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero,
      zero_mul]
  simp only [hg, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C] at hu
  have hu0 : u ≠ 0 := by
    rintro h0
    rw [h0] at hu
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
      zero_add, FaithfulSMul.algebraMap_eq_zero_iff] at hu
    exact ha hu
  refine ⟨u, hu0, ?_⟩
  field_simp
  linear_combination hu

/-- If `β ^ k = 1`, `β ≠ 1` and `β u ^ 2 ≠ A`, then `u + A / u` and `β u + A / (β u)` are distinct
points with the same value of `D_k(X, A)`. -/
private theorem dickson_eval_add_div_mul {F : Type*} [Field F] {A u β : F} {k : ℕ} (hu : u ≠ 0)
    (hβ : β ≠ 0) (hβk : β ^ k = 1) (hβ1 : β ≠ 1) (hβA : β * u ^ 2 ≠ A) :
    (dickson 1 A k).eval (u + A / u) = (dickson 1 A k).eval (β * u + A / (β * u)) ∧
      u + A / u ≠ β * u + A / (β * u) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [dickson_one_eval_add (mul_div_cancel₀ A hu),
      dickson_one_eval_add (mul_div_cancel₀ A (mul_ne_zero hβ hu)), mul_pow, hβk,
      div_pow, div_pow, mul_pow, hβk, one_mul]
  · have : (β - 1) * (β * u ^ 2 - A) = 0 := by
      field_simp at h
      linear_combination -h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hβ1 (sub_eq_zero.mp h1)
    · exact hβA (sub_eq_zero.mp h1)

/-- A primitive `r`-th root of unity, `r ≥ 3`, yields an `r`-th root of unity different from `1`
and from any prescribed `v`. -/
private theorem exists_pow_eq_one_ne {F : Type*} [Field F] {r : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ r) (hr : 3 ≤ r) (v : F) : ∃ β : F, β ^ r = 1 ∧ β ≠ 1 ∧ β ≠ v := by
  have h1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have h2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  by_cases hv : ζ = v
  · refine ⟨ζ ^ 2, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], h2, ?_⟩
    rw [← hv]
    intro h
    refine h1 (mul_left_cancel₀ (hζ.ne_zero (by omega)) ?_)
    rw [mul_one, ← sq, h]
  · exact ⟨ζ, hζ.pow_eq_one, h1, hv⟩

omit [Finite K] in
/-- If `u ^ (q + 1) = a` in an extension `L` of `K = 𝔽_q`, then `u + a / u` lies in `K`. -/
private theorem exists_algebraMap_eq_add_div {L : Type*} [Field L] [Algebra K L]
    {a : K} {u : L} (hua : u ^ (Nat.card K + 1) = algebraMap K L a) :
    ∃ b : K, algebraMap K L b = u + algebraMap K L a / u := by
  cases finite_or_infinite K
  swap
  · -- For infinite `K`, `Nat.card K = 0` and the hypothesis says `u = a`.
    rw [Nat.card_eq_zero_of_infinite, zero_add, pow_one] at hua
    exact ⟨a + a / a, by rw [map_add, map_div₀, hua]⟩
  rcases eq_or_ne u 0 with rfl | hu
  · exact ⟨0, by simp⟩
  have := Fintype.ofFinite K
  have hq : u ^ Fintype.card K = algebraMap K L a / u := by
    rw [eq_div_iff hu, ← pow_succ, ← hua, Nat.card_eq_fintype_card]
  have hf := FiniteField.coe_frobeniusAlgHom K L
  have key : (u + algebraMap K L a / u) ^ Fintype.card K = u + algebraMap K L a / u := by
    have h1 := congrFun hf (u + algebraMap K L a / u)
    rw [map_add, map_div₀, AlgHom.commutes, congrFun hf u, hq] at h1
    have ha0 : algebraMap K L a ≠ 0 := by rw [← hua]; exact pow_ne_zero _ hu
    rw [← h1, div_div_cancel₀ ha0, add_comm]
  exact (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp key

omit [Field K] [Finite K] in
/-- `q ^ 2 - 1 = (q + 1) (q - 1)` for the cardinality `q` of `K`, by Mathlib's `Nat.sq_sub_sq`. -/
private theorem natCard_sq_sub_one :
    Nat.card K ^ 2 - 1 = (Nat.card K + 1) * (Nat.card K - 1) := by
  simpa using Nat.sq_sub_sq (Nat.card K) 1

/-- The `⇐` direction of the Dickson criterion. It holds for `a = 0` as well, where the
Dickson polynomial is `X ^ k`. -/
private theorem injective_dickson_of_coprime {k : ℕ} {a : K}
    (hc : Nat.Coprime k (Nat.card K ^ 2 - 1)) :
    Function.Injective fun c : K ↦ (dickson 1 a k).eval c := by
  have := Fact.mk (CharP.char_is_prime K (ringChar K))
  let L := FiniteField.Extension K (ringChar K) 2
  have hL : Module.finrank K L = 2 := FiniteField.finrank_extension K _ 2
  have hcL : Nat.card L = Nat.card K ^ 2 := FiniteField.natCard_extension K _ 2
  have hk : 1 ≤ k := by
    by_contra hk0
    rw [show k = 0 by omega, Nat.coprime_zero_left, natCard_sq_sub_one] at hc
    have : 1 < Nat.card K := Finite.one_lt_card
    have : 1 < (Nat.card K + 1) * (Nat.card K - 1) :=
      lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ (by omega : 2 ≤ Nat.card K + 1))
    omega
  rcases eq_or_ne a 0 with rfl | ha
  · -- For `a = 0` the values are `k`-th powers, and `k` is prime to `q - 1`.
    intro b c hbc
    have hc' := hc.coprime_dvd_right (natCard_sq_sub_one (K := K) ▸ dvd_mul_left _ _)
    have h := hbc
    dsimp only at h
    rw [← add_zero b, ← add_zero c, dickson_one_eval_add (mul_zero b),
      dickson_one_eval_add (mul_zero c), zero_pow (Nat.ne_of_gt hk), add_zero, add_zero] at h
    exact (TauCeti.pow_left_bijective_of_coprime (Nat.ne_of_gt hk) hc'.symm).injective h
  have hpow := (TauCeti.pow_left_bijective_of_coprime (G₀ := L) (Nat.ne_of_gt hk)
    (hcL ▸ hc.symm)).injective
  intro b c hbc
  obtain ⟨u, hu0, hu⟩ := exists_add_div_eq hL ha b
  obtain ⟨v, hv0, hv⟩ := exists_add_div_eq hL ha c
  set A := algebraMap K L a
  have h := congrArg (algebraMap K L) hbc
  dsimp only at h
  rw [map_eval_dickson, map_eval_dickson, ← hu, ← hv,
    dickson_one_eval_add (mul_div_cancel₀ A hu0),
    dickson_one_eval_add (mul_div_cancel₀ A hv0)] at h
  have hprod : (u ^ k - v ^ k) * (u ^ k - (A / v) ^ k) = 0 := by
    have h1 : u ^ k * (A / u) ^ k = A ^ k := by rw [← mul_pow, mul_div_cancel₀ A hu0]
    have h2 : v ^ k * (A / v) ^ k = A ^ k := by rw [← mul_pow, mul_div_cancel₀ A hv0]
    linear_combination u ^ k * h - h1 + h2
  refine (algebraMap K L).injective ?_
  rw [← hu, ← hv]
  rcases mul_eq_zero.mp hprod with h3 | h3
  · rw [hpow (sub_eq_zero.mp h3)]
  · rw [hpow (sub_eq_zero.mp h3), div_div_cancel₀ (by simpa [A] using ha), add_comm]

/-- The `⇒` direction of the Dickson criterion, for an odd prime `r` dividing `k` and `q + 1`. -/
private theorem not_injective_dickson_of_dvd_card_add_one {k r : ℕ} (hr3 : 3 ≤ r) (hrk : r ∣ k)
    (hrq : r ∣ Nat.card K + 1) {a : K} (ha : a ≠ 0) :
    ¬Function.Injective fun c : K ↦ (dickson 1 a k).eval c := by
  intro hinj
  have := Fact.mk (CharP.char_is_prime K (ringChar K))
  let L := FiniteField.Extension K (ringChar K) 2
  have hcL : Nat.card L = Nat.card K ^ 2 := FiniteField.natCard_extension K _ 2
  have hq : 1 < Nat.card K := Finite.one_lt_card
  set A := algebraMap K L a
  obtain ⟨γ, hγ⟩ := FiniteField.norm_surjective K L a
  have hγA : γ ^ (Nat.card K + 1) = A := by
    rw [show A = algebraMap K L (Algebra.norm K γ) by rw [hγ], FiniteField.algebraMap_norm_eq_pow,
      hcL, natCard_sq_sub_one, Nat.mul_div_cancel _ (by omega)]
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    exact ha (by simpa [A] using hγA.symm)
  obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := L)
    (d := r) (by rw [hcL, natCard_sq_sub_one]; exact dvd_mul_of_dvd_left hrq _)
  obtain ⟨β, hβr, hβ1, hβv⟩ := exists_pow_eq_one_ne hζ hr3 (A / γ ^ 2)
  have hβ0 : β ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by omega)] at hβr
    exact zero_ne_one hβr
  have hβA : β * γ ^ 2 ≠ A := fun h ↦ hβv (by rw [← h, mul_div_cancel_right₀ _ (by simpa)])
  have hβk : β ^ k = 1 := by obtain ⟨m, rfl⟩ := hrk; rw [pow_mul, hβr, one_pow]
  have hβq : β ^ (Nat.card K + 1) = 1 := by
    obtain ⟨m, hm⟩ := hrq
    rw [hm, pow_mul, hβr, one_pow]
  obtain ⟨b, hb⟩ := exists_algebraMap_eq_add_div hγA
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_add_div (u := β * γ)
    (by rw [mul_pow, hβq, one_mul, hγA])
  obtain ⟨h1, h2⟩ := dickson_eval_add_div_mul hγ0 hβ0 hβk hβ1 hβA
  refine h2 (hb ▸ hc ▸ congrArg (algebraMap K L) (hinj ?_))
  apply (algebraMap K L).injective
  simp only [map_eval_dickson, hb, hc]
  exact h1

/-- The `⇒` direction of the Dickson criterion, for an odd prime `r` dividing `k` and `q - 1`. -/
private theorem not_injective_dickson_of_dvd_card_sub_one {k r : ℕ} (hr3 : 3 ≤ r) (hrk : r ∣ k)
    (hrq : r ∣ Nat.card K - 1) (a : K) :
    ¬Function.Injective fun c : K ↦ (dickson 1 a k).eval c := by
  intro hinj
  obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := K) (d := r) hrq
  obtain ⟨β, hβr, hβ1, hβv⟩ := exists_pow_eq_one_ne hζ hr3 a
  have hβ0 : β ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by omega)] at hβr
    exact zero_ne_one hβr
  have hβk : β ^ k = 1 := by obtain ⟨m, rfl⟩ := hrk; rw [pow_mul, hβr, one_pow]
  obtain ⟨h1, h2⟩ := dickson_eval_add_div_mul (A := a) one_ne_zero hβ0 hβk hβ1
    (by rwa [one_pow, mul_one])
  exact h2 (hinj h1)

/-- **Dickson permutation polynomials.** For `a ≠ 0`, the Dickson polynomial `D_k(X, a)`
(`dickson 1 a k`) is a permutation polynomial of a finite field with `q` elements exactly when
`gcd(k, q ^ 2 - 1) = 1`. -/
theorem isPermutationPolynomial_dickson_iff (k : ℕ) {a : K} (ha : a ≠ 0) :
    IsPermutationPolynomial (dickson 1 a k) ↔ Nat.Coprime k (Nat.card K ^ 2 - 1) := by
  rw [isPermutationPolynomial_iff, ← Finite.injective_iff_bijective]
  refine ⟨fun hinj ↦ ?_, injective_dickson_of_coprime⟩
  by_contra hc
  obtain ⟨r, hr, hrk, hrq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hq : 1 < Nat.card K := Finite.one_lt_card
  rw [natCard_sq_sub_one] at hrq
  rcases hr.eq_two_or_odd' with rfl | hodd
  · -- For `r = 2`, `q` is odd and the values at `-1` and `1` agree.
    have hoddq : Odd (Nat.card K) := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨m, hm⟩
      rw [hm] at hrq
      have := (Nat.Prime.dvd_mul Nat.prime_two).mp hrq
      omega
    have h := @hinj (-1) 1 (by
      dsimp only
      rw [dickson_eval_neg, (even_iff_two_dvd.mpr hrk).neg_one_pow, one_mul])
    exact Ring.neg_one_ne_one_of_char_ne_two
      (TauCeti.FiniteField.ringChar_ne_two_of_odd_card hoddq) h
  have hr3 : 3 ≤ r := by obtain ⟨m, hm⟩ := hodd; have := hr.two_le; omega
  rcases (Nat.Prime.dvd_mul hr).mp hrq with h | h
  · exact not_injective_dickson_of_dvd_card_add_one hr3 hrk h ha hinj
  · exact not_injective_dickson_of_dvd_card_sub_one hr3 hrk h a hinj

end Dickson

end Polynomial
