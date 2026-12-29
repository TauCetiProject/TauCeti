/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Hermitian.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Action
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.FunctionField.Hermitian.WeierstrassGaps
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism

/-!
# The automorphisms of a Hermitian function field fixing the place at infinity

Let `x, y` be Hermitian coordinates on `F / K`: `F = K(x, y)` with `x` transcendental and
`y ^ q + y = x ^ (q + 1)`, where `q = p ^ n > 1` is a power of the characteristic `p` of `K`. Then
`x` has a single pole `P_∞`, a rational place
(`TauCeti.IsHermitianCoordinates.existsUnique_ord_x_neg`).
This file shows that every `K`-automorphism `σ` of `F` fixing `P_∞` is affine:

`σ x = a x + b`, `σ y = a ^ (q + 1) y + a b ^ q x + c`

with `a ≠ 0`, `a ^ (q ^ 2) = a`, `b ^ (q ^ 2) = b` and `c ^ q + c = b ^ (q + 1)`
(`TauCeti.IsHermitianCoordinates.exists_apply_eq_of_smul_eq_self`). Over any field `K` there are at
most `q² - 1` such `a`, `q²` such `b` and, for each `b`, `q` such `c`, so the stabilizer of `P_∞` is
finite with at most `q³ (q² - 1)` elements
(`TauCeti.IsHermitianCoordinates.natCard_stabilizer_le`); for `y ^ 3 + y = x ^ 4` over an algebraic
closure of `𝔽₃` this is `216`.

The proof reads off the Riemann–Roch spaces at `P_∞`. Its Weierstrass semigroup is `⟨q, q + 1⟩`
(`TauCeti.IsHermitianCoordinates.isPoleNumber_iff_mem_closure_of_ord_x_neg`), so `1, …, q - 1` are
gaps, `L(q P_∞)` is spanned by `1, x` and `L((q + 1) P_∞)` by `1, x, y`. An automorphism fixing
`P_∞` preserves these spaces, so `σ x = a x + b` and `σ y = e y + d x + c`. Substituting into the
Hermitian equation and using `y ^ q = x ^ (q + 1) - y` gives a relation between
`1, x, x ^ q, x ^ (q + 1), y`. These have the pairwise distinct orders `0, -q, -q², -q (q + 1),
-(q + 1)` at `P_∞`, so every coefficient vanishes, which determines `d` and `e` and gives the
conditions on `a`, `b` and `c`.

## Main results

* `TauCeti.IsHermitianCoordinates.exists_eq_of_mem_riemannRochSpace` and
  `TauCeti.IsHermitianCoordinates.exists_eq_of_mem_riemannRochSpace_succ`: `L(q P_∞)` consists of
  the `a x + b`, and `L((q + 1) P_∞)` of the `e y + d x + c`.
* `TauCeti.IsHermitianCoordinates.exists_apply_eq_of_smul_eq_self`: the automorphisms fixing `P_∞`
  are affine, with the parameters above.
* `TauCeti.IsHermitianCoordinates.finite_stabilizer` and
  `TauCeti.IsHermitianCoordinates.natCard_stabilizer_le`: the stabilizer of `P_∞` is finite, of
  order at most `q³ (q² - 1)`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.4 and Exercise 6.10.
* H.-W. Leopoldt, *Über die Automorphismengruppe des Fermatkörpers*, J. Number Theory 56 (1996),
  256–282, for the automorphism group of the Hermitian function field.
-/

public section

open Polynomial TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace TauCeti.IsHermitianCoordinates

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {x y : F}

/-! ### Counting the parameters -/

section Count

variable [DecidableEq K]

/-- `X ^ m - X` has at most `m` roots. -/
private theorem card_roots_X_pow_sub_X_le {m : ℕ} (hm : 1 < m) :
    (X ^ m - X : K[X]).roots.toFinset.card ≤ m :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_X_pow_sub_X hm).le)

/-- The roots of `X ^ m - X` are the `a` with `a ^ m = a`. -/
private theorem mem_roots_X_pow_sub_X {m : ℕ} (hm : 1 < m) {a : K} :
    a ∈ (X ^ m - X : K[X]).roots.toFinset ↔ a ^ m = a := by
  simp [mem_roots (X_pow_sub_X_ne_zero hm), sub_eq_zero]

omit [DecidableEq K] in
private theorem monic_X_pow_add_X_sub_C {m : ℕ} (hm : 1 < m) (t : K) :
    (X ^ m + X - C t : K[X]).Monic := by
  monicity!
  simp [hm.le, hm.not_ge]

/-- `X ^ m + X - t` has at most `m` roots. -/
private theorem card_roots_X_pow_add_X_sub_C_le {m : ℕ} (hm : 1 < m) (t : K) :
    (X ^ m + X - C t : K[X]).roots.toFinset.card ≤ m := by
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  compute_degree
  exact max_le le_rfl hm.le

/-- The roots of `X ^ m + X - t` are the `c` with `c ^ m + c = t`. -/
private theorem mem_roots_X_pow_add_X_sub_C {m : ℕ} (hm : 1 < m) {t c : K} :
    c ∈ (X ^ m + X - C t : K[X]).roots.toFinset ↔ c ^ m + c = t := by
  simp [mem_roots (monic_X_pow_add_X_sub_C hm t).ne_zero, sub_eq_zero]

omit [DecidableEq K] in
/-- The parameters `(a, b, c)` with `a ≠ 0`, `a ^ (q ^ 2) = a`, `b ^ (q ^ 2) = b` and
`c ^ q + c = b ^ (q + 1)` lie in a finset of at most `q³ (q² - 1)` elements. -/
private theorem exists_finset_params {q : ℕ} (hq : 1 < q) :
    ∃ s : Finset (K × K × K), s.card ≤ q ^ 3 * (q ^ 2 - 1) ∧ ∀ a b c : K, a ≠ 0 →
      a ^ q ^ 2 = a → b ^ q ^ 2 = b → c ^ q + c = b ^ (q + 1) → (a, b, c) ∈ s := by
  classical
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  set R := (X ^ q ^ 2 - X : K[X]).roots.toFinset
  set S : K → Finset K := fun b ↦ (X ^ q + X - C (b ^ (q + 1)) : K[X]).roots.toFinset
  refine ⟨(R.erase 0) ×ˢ R.biUnion fun b ↦ {b} ×ˢ S b, ?_, fun a b c ha0 ha hb hc ↦ ?_⟩
  · have hR := card_roots_X_pow_sub_X_le (K := K) hq2
    have hR0 : (R.erase 0).card ≤ q ^ 2 - 1 := by
      rw [Finset.card_erase_of_mem ((mem_roots_X_pow_sub_X hq2).mpr (zero_pow (by omega)))]
      omega
    have hRS : (R.biUnion fun b ↦ {b} ×ˢ S b).card ≤ q ^ 3 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ b ∈ R, ({b} ×ˢ S b).card ≤ ∑ _b ∈ R, q :=
            Finset.sum_le_sum fun b _ ↦ by
              rw [Finset.card_product, Finset.card_singleton, one_mul]
              exact card_roots_X_pow_add_X_sub_C_le hq _
        _ = R.card * q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ q ^ 2 * q := Nat.mul_le_mul_right _ hR
        _ = q ^ 3 := by ring
    rw [Finset.card_product, mul_comm]
    exact Nat.mul_le_mul hRS hR0
  · simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨⟨ha0, (mem_roots_X_pow_sub_X hq2).mpr ha⟩, b, (mem_roots_X_pow_sub_X hq2).mpr hb,
      rfl, (mem_roots_X_pow_add_X_sub_C hq).mpr hc⟩

end Count

/-! ### Riemann–Roch spaces at infinity -/

section RiemannRoch

variable {q : ℕ} (h : IsHermitianCoordinates K q x y) (hq : 1 < q) (hchar : (q : K) = 0)
  {P : Place K F} (hP : P.ord x < 0)
include h hq hchar hP

omit h hchar hP in
/-- The elements `1 ≤ m ≤ q + 1` of `⟨q, q + 1⟩` are `q` and `q + 1`. -/
private theorem mem_closure_iff_of_le {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ q + 1) :
    m ∈ AddSubmonoid.closure ({q, q + 1} : Set ℕ) ↔ m = q ∨ m = q + 1 := by
  simp only [AddSubmonoid.mem_closure_pair, smul_eq_mul]
  refine ⟨fun ⟨i, j, hij⟩ ↦ ?_, ?_⟩
  · rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> first | omega | nlinarith
  · rintro (rfl | rfl)
    exacts [⟨1, 0, by ring⟩, ⟨0, 1, by ring⟩]

/-- `ℓ(m P_∞) = m - q + 2` for `q ≤ m ≤ q + 1`: the gaps up to `m` are `1, …, q - 1`. -/
private theorem dim_zsmul_ofPoint_eq {m : ℕ} (hm₁ : q ≤ m) (hm₂ : m ≤ q + 1) :
    Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P) = m - q + 2 := by
  classical
  have hgaps : P.gapNumbersUpTo m = Finset.Icc 1 (q - 1) := by
    ext i
    rw [Place.mem_gapNumbersUpTo_iff, Finset.mem_Icc, Place.isGap_iff_not_isPoleNumber,
      h.isPoleNumber_iff_mem_closure_of_ord_x_neg hq hchar hP]
    constructor
    · rintro ⟨h1, him, hi⟩
      rw [mem_closure_iff_of_le hq h1 (him.trans hm₂)] at hi
      omega
    · rintro ⟨h1, hi⟩
      refine ⟨h1, by omega, ?_⟩
      rw [mem_closure_iff_of_le hq h1 (by omega)]
      omega
  have := P.card_gapNumbersUpTo_add_dim h.isFunctionField (h.isIntegrallyClosedIn hq)
    (h.degree_eq_one_of_ord_x_neg hq hP) m
  rw [hgaps, Nat.card_Icc] at this
  omega

omit hchar in
/-- The functions `x` and `y` are regular away from `P_∞`. -/
private theorem ord_nonneg_of_ne {Q : Place K F} (hQ : Q ≠ P) : 0 ≤ Q.ord x ∧ 0 ≤ Q.ord y := by
  have hx : 0 ≤ Q.ord x := not_lt.mp fun hlt ↦ hQ ((h.existsUnique_ord_x_neg hq).unique hlt hP)
  exact ⟨hx, h.ord_y_nonneg_of_ord_x_nonneg hq hx⟩

/-- **`L(q P_∞)` is spanned by `1` and `x`**: every function whose only pole is `P_∞`, of order at
most `q`, is `a x + b` for constants `a` and `b`. -/
theorem exists_eq_of_mem_riemannRochSpace {f : F}
    (hf : f ∈ riemannRochSpace ((q : ℤ) • WeilDivisor.ofPoint P)) :
    ∃ a b : K, f = algebraMap K F a * x + algebraMap K F b := by
  have hx0 := h.transcendental_x.ne_zero
  have hxP := h.ord_x_eq_of_ord_x_neg hq hP
  have hv0 : ∀ i, ![1, x] i ≠ 0 := fun i ↦ by fin_cases i <;> simp [hx0]
  have hvP : ∀ i, P.ord (![1, x] i) = ![0, -(q : ℤ)] i := fun i ↦ by
    fin_cases i <;> simp [hxP]
  obtain ⟨c, hc⟩ := exists_sum_smul_eq_of_mem_riemannRochSpace (P := P) h.isFunctionField hv0
    (fun i j hij ↦ by
      simp only [hvP] at hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega)
    (fun i ↦ (mem_riemannRochSpace_zsmul_ofPoint_iff (hv0 i)).mpr
      ⟨by rw [hvP]; fin_cases i <;> simp, fun Q hQ ↦ by
        have := h.ord_nonneg_of_ne hq hP hQ
        fin_cases i <;> simp [this.1]⟩)
    (by rw [h.dim_zsmul_ofPoint_eq hq hchar hP le_rfl (by omega)]; simp) hf
  exact ⟨c 1, c 0, by simp [← hc, Fin.sum_univ_two, Algebra.smul_def, add_comm]⟩

/-- **`L((q + 1) P_∞)` is spanned by `1`, `x` and `y`**: every function whose only pole is `P_∞`,
of order at most `q + 1`, is `e y + d x + c` for constants `c`, `d` and `e`. -/
theorem exists_eq_of_mem_riemannRochSpace_succ {f : F}
    (hf : f ∈ riemannRochSpace (((q + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P)) :
    ∃ e d c : K, f = algebraMap K F e * y + algebraMap K F d * x + algebraMap K F c := by
  have hx0 := h.transcendental_x.ne_zero
  have hy0 := h.transcendental_y.ne_zero
  have hxP := h.ord_x_eq_of_ord_x_neg hq hP
  have hyP := h.ord_y_eq_of_ord_x_neg hq hP
  have hv0 : ∀ i, ![1, x, y] i ≠ 0 := fun i ↦ by fin_cases i <;> simp [hx0, hy0]
  have hvP : ∀ i, P.ord (![1, x, y] i) = ![0, -(q : ℤ), -((q : ℤ) + 1)] i := fun i ↦ by
    fin_cases i <;> simp [hxP, hyP]
  obtain ⟨c, hc⟩ := exists_sum_smul_eq_of_mem_riemannRochSpace (P := P) h.isFunctionField hv0
    (fun i j hij ↦ by
      simp only [hvP] at hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega)
    (fun i ↦ (mem_riemannRochSpace_zsmul_ofPoint_iff (hv0 i)).mpr
      ⟨by rw [hvP]; fin_cases i <;> simp, fun Q hQ ↦ by
        have := h.ord_nonneg_of_ne hq hP hQ
        fin_cases i <;> simp [this.1, this.2]⟩)
    (by rw [h.dim_zsmul_ofPoint_eq hq hchar hP (by omega) le_rfl]; simp) hf
  exact ⟨c 2, c 1, c 0, by simp [← hc, Fin.sum_univ_three, Algebra.smul_def]; ring⟩

end RiemannRoch

/-! ### The stabilizer of the place at infinity -/

section Stabilizer

variable {p n : ℕ} [ExpChar K p] (h : IsHermitianCoordinates K (p ^ n) x y) (hq : 1 < p ^ n)

omit [Algebra K F] in
/-- `q = p ^ n > 1` vanishes in a field of exponential characteristic `p`. -/
private theorem natCast_pow_eq_zero (hq : 1 < p ^ n) : ((p ^ n : ℕ) : K) = 0 := by
  rcases expChar_is_prime_or_one K p with hp | rfl
  · have : CharP K p := (expChar_prime_iff K hp).mp ‹_›
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow]
    rintro rfl
    simp at hq
  · simp at hq

include h hq

variable {P : Place K F} (hP : P.ord x < 0)
include hP

/-- An automorphism fixing `P_∞` sends `x` and `y` to `a x + b` and `e y + d x + c`, by
preserving `L(q P_∞)` and `L((q + 1) P_∞)`. -/
private theorem exists_apply_eq_add_of_smul_eq {σ : F ≃ₐ[K] F} (hσ : σ • P = P) :
    ∃ a b e d c : K, σ x = algebraMap K F a * x + algebraMap K F b ∧
      σ y = algebraMap K F e * y + algebraMap K F d * x + algebraMap K F c := by
  have hchar := natCast_pow_eq_zero (K := K) hq
  have hmem {m : ℤ} {f : F} (hf : f ∈ riemannRochSpace (m • WeilDivisor.ofPoint P)) :
      σ f ∈ riemannRochSpace (m • WeilDivisor.ofPoint P) := by
    have hD : σ • (m • WeilDivisor.ofPoint P) = m • WeilDivisor.ofPoint P := by
      rw [smul_comm, WeilDivisor.smul_ofPoint, hσ]
    exact hD ▸ (mem_riemannRochSpace_smul_iff σ _).mpr hf
  have hreg := fun Q (hQ : Q ≠ P) ↦ h.ord_nonneg_of_ne hq hP hQ
  have hx : x ∈ riemannRochSpace (((p ^ n : ℕ) : ℤ) • WeilDivisor.ofPoint P) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_x.ne_zero).mpr
      ⟨(h.ord_x_eq_of_ord_x_neg hq hP).ge, fun Q hQ ↦ (hreg Q hQ).1⟩
  have hy : y ∈ riemannRochSpace (((p ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_y.ne_zero).mpr
      ⟨by rw [h.ord_y_eq_of_ord_x_neg hq hP]; push_cast; rfl, fun Q hQ ↦ (hreg Q hQ).2⟩
  obtain ⟨a, b, hσx⟩ := h.exists_eq_of_mem_riemannRochSpace hq hchar hP (hmem hx)
  obtain ⟨e, d, c, hσy⟩ := h.exists_eq_of_mem_riemannRochSpace_succ hq hchar hP (hmem hy)
  exact ⟨a, b, e, d, c, hσx, hσy⟩

omit h hq hP in
/-- For `1 < Q` and `Q + 1 < R` the integers `0, -Q, -R, -(R + Q), -(Q + 1)` are pairwise distinct.
With `Q = q` and `R = q²` these are the orders of `1, x, x ^ q, x ^ (q + 1), y` at `P_∞`. -/
private theorem injective_ords {Q R : ℤ} (hQ : 1 < Q) (hR : Q + 1 < R) :
    Function.Injective ![0, -Q, -R, -(R + Q), -(Q + 1)] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

/-- The relation between `1, x, x ^ q, x ^ (q + 1), y` obtained by substituting `σ x = a x + b` and
`σ y = e y + d x + c` into the Hermitian equation has vanishing coefficients. -/
private theorem coeffs_eq_zero {σ : F ≃ₐ[K] F} {a b e d c : K}
    (hσx : σ x = algebraMap K F a * x + algebraMap K F b)
    (hσy : σ y = algebraMap K F e * y + algebraMap K F d * x + algebraMap K F c) :
    c ^ p ^ n + c - b ^ (p ^ n + 1) = 0 ∧ d - b ^ p ^ n * a = 0 ∧
      d ^ p ^ n - b * a ^ p ^ n = 0 ∧ e ^ p ^ n - a ^ (p ^ n + 1) = 0 ∧ e - e ^ p ^ n = 0 := by
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
  have hx0 := h.transcendental_x.ne_zero
  have hy0 := h.transcendental_y.ne_zero
  have hxP := h.ord_x_eq_of_ord_x_neg hq hP
  have hyP := h.ord_y_eq_of_ord_x_neg hq hP
  -- The five functions have pairwise distinct orders at `P_∞`, so they are independent.
  let v : Fin 5 → F := ![1, x, x ^ p ^ n, x ^ (p ^ n + 1), y]
  have hv0 : ∀ i, v i ≠ 0 := fun i ↦ by fin_cases i <;> simp [v, hx0, hy0]
  have hvP : ∀ i, P.ord (v i) =
      ![0, -((p ^ n : ℕ) : ℤ), -(((p ^ n : ℕ) : ℤ) * (p ^ n : ℕ)),
        -(((p ^ n : ℕ) : ℤ) * (p ^ n : ℕ) + (p ^ n : ℕ)), -(((p ^ n : ℕ) : ℤ) + 1)] i := fun i ↦ by
    fin_cases i <;> simp [v, P.ord_pow, hxP, hyP]
    ring
  have hli : LinearIndependent K v := P.linearIndependent_of_injective_ord hv0 fun i j hij ↦
    have hq' : (1 : ℤ) < (p ^ n : ℕ) := by exact_mod_cast hq
    injective_ords (R := ((p ^ n : ℕ) : ℤ) * (p ^ n : ℕ)) hq' (by nlinarith)
      (by simpa only [hvP] using hij)
  -- Substituting `σ x` and `σ y` into `σ y ^ q + σ y = σ x ^ (q + 1)`.
  have hσeq : σ y ^ p ^ n + σ y = σ x ^ (p ^ n + 1) := by
    rw [← map_pow, ← map_add, h.equation, map_pow]
  rw [hσx, hσy] at hσeq
  simp only [add_pow_expChar_pow, mul_pow, pow_succ] at hσeq
  have hsum := Fintype.linearIndependent_iff.mp hli
    ![c ^ p ^ n + c - b ^ (p ^ n + 1), d - b ^ p ^ n * a, d ^ p ^ n - b * a ^ p ^ n,
      e ^ p ^ n - a ^ (p ^ n + 1), e - e ^ p ^ n]
    (by
      simp only [Fin.sum_univ_five, v, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons, map_sub, map_add, map_mul, map_pow, mul_one]
      linear_combination hσeq - algebraMap K F e ^ p ^ n * h.equation)
  exact ⟨hsum 0, hsum 1, hsum 2, hsum 3, hsum 4⟩

/-- **The automorphisms of a Hermitian function field fixing the place at infinity are affine**:
for `q = p ^ n > 1`, a `K`-automorphism `σ` fixing the pole `P_∞` of `x` has
`σ x = a x + b` and `σ y = a ^ (q + 1) y + a b ^ q x + c` with `a ≠ 0`, `a ^ (q ^ 2) = a`,
`b ^ (q ^ 2) = b` and `c ^ q + c = b ^ (q + 1)`. -/
theorem exists_apply_eq_of_smul_eq_self {σ : F ≃ₐ[K] F} (hσ : σ • P = P) :
    ∃ a b c : K, a ≠ 0 ∧ a ^ (p ^ n) ^ 2 = a ∧ b ^ (p ^ n) ^ 2 = b ∧
      c ^ p ^ n + c = b ^ (p ^ n + 1) ∧ σ x = algebraMap K F a * x + algebraMap K F b ∧
      σ y = algebraMap K F (a ^ (p ^ n + 1)) * y + algebraMap K F (a * b ^ p ^ n) * x +
        algebraMap K F c := by
  obtain ⟨a, b, e, d, c, hσx, hσy⟩ := h.exists_apply_eq_add_of_smul_eq hq hP hσ
  obtain ⟨hc, hd, hd', he', he⟩ := h.coeffs_eq_zero hq hP hσx hσy
  rw [sub_eq_zero] at hc hd hd' he' he
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply (transcendental_algHom_iff σ σ.injective).mpr h.transcendental_x
    rw [hσx, map_zero, zero_mul, zero_add]
    exact isAlgebraic_algebraMap b
  have hq0 : a ^ p ^ n ≠ 0 := pow_ne_zero _ ha0
  -- `e = e ^ q = a ^ (q + 1)` gives `a ^ (q ^ 2) a ^ q = a a ^ q`, and `d = b ^ q a` with
  -- `d ^ q = b a ^ q` gives `b ^ (q ^ 2) a ^ q = b a ^ q`.
  have hea : e = a ^ (p ^ n + 1) := he.trans he'
  have ha : a ^ (p ^ n) ^ 2 = a := by
    refine mul_right_cancel₀ hq0 ?_
    rw [← pow_add, ← pow_succ', show (p ^ n) ^ 2 + p ^ n = (p ^ n + 1) * p ^ n by ring, pow_mul,
      ← hea, ← he]
  have hb : b ^ (p ^ n) ^ 2 = b := by
    refine mul_right_cancel₀ hq0 ?_
    rw [sq, pow_mul, ← mul_pow, ← hd, hd']
  exact ⟨a, b, c, ha0, ha, hb, hc, hσx, by rw [hσy, hea, hd, mul_comm a]⟩

/-- The stabilizer of `P_∞` embeds into a finset of at most `q³ (q² - 1)` elements, by
`σ ↦ (σ x, σ y)`. -/
private theorem exists_injective_finset :
    ∃ (t : Finset (F × F)) (f : MulAction.stabilizer (F ≃ₐ[K] F) P → t),
      Function.Injective f ∧ t.card ≤ (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1) := by
  classical
  obtain ⟨s, hs, hmem⟩ := exists_finset_params (K := K) hq
  let g : K × K × K → F × F := fun abc ↦ (algebraMap K F abc.1 * x + algebraMap K F abc.2.1,
    algebraMap K F (abc.1 ^ (p ^ n + 1)) * y + algebraMap K F (abc.1 * abc.2.1 ^ p ^ n) * x +
      algebraMap K F abc.2.2)
  refine ⟨s.image g, fun σ ↦ ⟨(σ.val x, σ.val y), ?_⟩, fun σ τ hστ ↦ ?_,
    Finset.card_image_le.trans hs⟩
  · obtain ⟨a, b, c, ha0, ha, hb, hc, hσx, hσy⟩ :=
      h.exists_apply_eq_of_smul_eq_self hq hP σ.property
    exact Finset.mem_image.mpr ⟨(a, b, c), hmem a b c ha0 ha hb hc, by simp [g, hσx, hσy]⟩
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at hστ
    refine Subtype.ext (IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_)
    rintro z (rfl | rfl)
    exacts [hστ.1, hστ.2]

/-- **The stabilizer of the place at infinity is finite**: for `q = p ^ n > 1`, over any field `K`
of exponential characteristic `p`, only finitely many `K`-automorphisms of the Hermitian function
field fix the pole of `x`. -/
theorem finite_stabilizer : Finite (MulAction.stabilizer (F ≃ₐ[K] F) P) :=
  have ⟨_, _, hf, _⟩ := h.exists_injective_finset hq hP
  .of_injective _ hf

/-- **The order of the stabilizer of the place at infinity**: for `q = p ^ n > 1`, over any field
`K` of exponential characteristic `p`, at most `q³ (q² - 1)` of the `K`-automorphisms of the
Hermitian function field fix the pole of `x`: `216` for `y ^ 3 + y = x ^ 4`. -/
theorem natCard_stabilizer_le :
    Nat.card (MulAction.stabilizer (F ≃ₐ[K] F) P) ≤ (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1) := by
  obtain ⟨t, f, hf, ht⟩ := h.exists_injective_finset hq hP
  exact (Nat.card_le_card_of_injective f hf).trans ((Nat.card_eq_finsetCard t).trans_le ht)

end Stabilizer

end TauCeti.IsHermitianCoordinates
