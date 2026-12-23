/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.NumberTheory.Padics.Exp.Disc
public import TauCeti.NumberTheory.Transcendental.Baker.Delta
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import TauCeti.FieldTheory.Kummer.Monomial
import TauCeti.NumberTheory.Padics.Basic

/-!
# Yu's refinement of the support classes

In the main inductive argument of Yu's `p`-adic method for linear forms in logarithms, the
auxiliary function of stage `J` is a sum over exponent vectors `λ = (λ₁, …, λ_n)` of terms

`c_λ ∏ j < n, Δ(b_n λ_j - b_j λ_n; τ_j) exp (y ∑ j, λ_j log α_j)`,

where `Δ(X; k) = (X + 1) ⋯ (X + k) / k!` is Baker's binomial polynomial, the `α_j` lie in the
exponential disc about `1` and the coefficients `c_λ` (which carry the factor in the remaining
variable `λ₋₁, λ₀` and the order `τ₀`) lie in a coefficient field `F`. Yu's Lemma 2.4 shows that
this function vanishes at the points `y = s / q`, where `q` is an auxiliary integer prime to `p`.
His Lemma 2.5 then passes to stage `J + 1`: each `λ` is written `λ = q λ' + λ*` with
`0 ≤ λ*_j < q`, and the vanishing at `s / q` splits into the vanishing at the integer `s`, for
each residue class `λ*`, of the function with exponents `λ'` (Yu 1990, (2.101)–(2.111)). This
file proves that step.

* **Kummer separation.** At `y = s / q` the exponential factor of `λ` is a `q`-th-root monomial
  `∏ j, γ_j ^ λ*_j` times an element of `F` and a common factor `θ`. When the reduced monomials in
  the `γ_j` are linearly independent over `F` (Yu's (2.110), a consequence of the Kummer
  condition), the part of the sum on each residue class vanishes separately
  (`TauCeti.sum_filter_algebraMap_mul_eq_zero_of_forall_eq_mul_prod_pow_emod`).
* **Splitting the exponential.** The factor `exp ((s / q) ∑ j, λ_j log α_j)` is the product of
  `exp ((s / q) ∑ j, λ*_j log α_j)`, which is constant and nonzero on the class, and
  `exp (s ∑ j, λ'_j log α_j)`, the exponential factor of stage `J + 1` at `s`.
* **Changing the Baker polynomials.** On the class `λ*`, the arguments `b_n λ_j - b_j λ_n` are
  `q (b_n λ'_j - b_j λ'_n) + (b_n λ*_j - b_j λ*_n)`, and the vanishing for all orders
  `∑ j, τ_j ≤ N` passes to the arguments `b_n λ'_j - b_j λ'_n`
  (`TauCeti.sum_algebraMap_prod_aeval_multichoose_mul_eq_zero_of_mul_add`). This is the use of
  Lemma 2.6 of Yu's earlier paper in the proof of Lemma 2.5.

When the `α_j` themselves lie in `F`, the factorisation of the exponential factors holds with
`θ = 1` and `γ_j = exp (s log α_j / q)`, and the hypothesis reduces to the Kummer independence of
the `q`-th roots `exp (log α_j / q)` over `F`, for `s` prime to `q`
(`TauCeti.linearIndependent_prod_pow_pow_of_coprime`). In Yu's own setting the `α_j` carry roots
of unity outside the coefficient field `K(ζ^{G₁})`, which is why the general statement allows a
common factor `θ`.

## Main results

* `TauCeti.Yu.sum_filter_mul_prod_aeval_multichoose_mul_exp_ediv_eq_zero`: Yu's passage from the
  vanishing at `s / q` to the vanishing at `s` of the refined functions, for each residue class.
* `TauCeti.Yu.sum_filter_mul_prod_aeval_multichoose_mul_exp_ediv_eq_zero_of_algebraMap`: its form
  when the `α_j` lie in the coefficient field.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2.4,
  (2.92)–(2.111), Lemmas 2.4 and 2.5.
* K. Yu, *Linear forms in p-adic logarithms*, Acta Arith. 53 (1989), 107–186, Lemma 2.6.
-/

public section

open Finset NormedSpace Polynomial

namespace TauCeti.Yu

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  {ι κ : Type*} [Fintype ι]

/-- A `p`-adic integer multiple of an integer combination of logarithms of the `α_j` lies in the
exponential disc. -/
private theorem norm_mul_sum_intCast_mul_log_lt [CompleteSpace K] {x : K} (hx : ‖x‖ ≤ 1)
    {α : Option ι → K} (hα : ∀ j, ‖α j - 1‖ < amiceRadius p 0) (n : Option ι → ℤ) :
    ‖x * ∑ j, (n j : K) * log (α j)‖ < amiceRadius p 0 := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt
    (norm_sum_intCast_mul_log_lt (amiceRadius_pos 0) le_rfl (fun j _ ↦ hα j) n))

/-- At `y = s / q` with `p ∤ q`, the exponential factor of the exponents `l` is the
factor of the residues `l % q` at `s / q` times the factor of the quotients `l / q` at `s`. -/
private theorem exp_div_mul_sum_eq_mul [CompleteSpace K] {q : ℕ} (hq : ¬ p ∣ q)
    {α : Option ι → K} (hα : ∀ j, ‖α j - 1‖ < amiceRadius p 0) (s : ℕ) (l : Option ι → ℤ) :
    exp ((s / q : K) * ∑ j, (l j : K) * log (α j)) =
      exp ((s / q : K) * ∑ j, ((l j % q : ℤ) : K) * log (α j)) *
        exp ((s : K) * ∑ j, ((l j / q : ℤ) : K) * log (α j)) := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.2 fun h ↦ hq (h ▸ dvd_zero p)
  rw [← exp_add_of_norm_lt (norm_mul_sum_intCast_mul_log_lt
    (norm_natCast_div_natCast_le_one_of_not_dvd hq s) hα _)
    (norm_mul_sum_intCast_mul_log_lt (IsUltrametricDist.norm_natCast_le_one K s) hα _)]
  congr 1
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hl : (l j : K) = q * ((l j / q : ℤ) : K) + ((l j % q : ℤ) : K) := by
    simpa using congrArg (Int.cast : ℤ → K) (Int.mul_ediv_add_emod (l j) q).symm
  rw [hl]
  field_simp
  ring

/-- The values `∏ j, Δ(z_j; τ_j)` at integers are rational, so they lie in every coefficient field
`F` of `K`. -/
private theorem algebraMap_prod_aeval_intCast_eq {F : Type*} [Field F] [Algebra F K]
    (z : ι → ℤ) (τ : ι → ℕ) :
    algebraMap ℚ_[p] K (∏ j, aeval ((z j : ℤ) : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) =
      algebraMap F K (∏ j, (((Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval (z j : ℚ) : ℚ) : F)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero F := (algebraMap F K).charZero
  simp only [map_prod, map_ratCast]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [show ((z j : ℤ) : ℚ_[p]) = algebraMap ℚ ℚ_[p] (z j : ℚ) by simp, aeval_algebraMap_apply,
    aeval_def, eval₂_at_intCast]
  simp

omit [Fintype ι] in
/-- On a residue class `l ≡ r (mod q)`, the arguments `b_n l_j - b_j l_n` of Baker's polynomials
are `q (b_n l'_j - b_j l'_n) + (b_n r_j - b_j r_n)` for the quotients `l' = l / q`. -/
private theorem intCast_sub_eq_mul_add {R : Type*} [CommRing R] {q : ℕ} {l r : Option ι → ℤ}
    (hl : ∀ j, l j % q = r j) (b : Option ι → ℤ) (j : ι) :
    ((b none * l (some j) - b (some j) * l none : ℤ) : R) =
      (q : R) * ((b none * (l (some j) / q) - b (some j) * (l none / q) : ℤ) : R) +
        ((b none * r (some j) - b (some j) * r none : ℤ) : R) := by
  have h₁ := Int.mul_ediv_add_emod (l (some j)) q
  have h₂ := Int.mul_ediv_add_emod (l none) q
  rw [hl] at h₁ h₂
  have hz : b none * l (some j) - b (some j) * l none =
      q * (b none * (l (some j) / q) - b (some j) * (l none / q)) +
        (b none * r (some j) - b (some j) * r none) := by
    linear_combination (-b none) * h₁ + b (some j) * h₂
  rw [hz]
  push_cast
  ring

/-- **Yu's refinement of the support classes** (the vanishing step of Yu's Lemma 2.5,
(2.101)–(2.111)). Let `q` be prime to `p`, let the `α_j` lie in the exponential disc about `1`,
and let `F` be a field of coefficients of `K`. Suppose that at the point `s / q` the exponential
factor of each exponent vector `l_i` is a common factor `θ` times an element of `F` times the
reduced monomial `∏ j, γ_j ^ (l_{i j} mod q)`, and that the reduced monomials in the `γ_j` are
linearly independent over `F`. If the function

`∑ i ∈ t, c_i ∏ j < n, Δ(b_n l_{i j} - b_j l_{i n}; τ_j) exp ((s / q) ∑ j, l_{i j} log α_j)`

with coefficients `c_i ∈ F` vanishes for all orders `∑ j, τ_j ≤ N`, then for every residue class
`r` modulo `q`, the refined function with the exponents `l' = l / q`,

`∑_{l_i ≡ r} c_i ∏ j < n, Δ(b_n l'_{i j} - b_j l'_{i n}; τ_j) exp (s ∑ j, l'_{i j} log α_j)`,

vanishes for all orders `∑ j, τ_j ≤ N`. Here `none` is the index `n`; in Yu's notation the
coefficients `c_i` also carry the factor `p(λ) ξ Δ(q⁻ᴶ⁻¹ s + λ₋₁; L₋₁ + 1, λ₀ + 1, τ₀)` in the
variables `λ₋₁, λ₀`, for a fixed order `τ₀`. -/
theorem sum_filter_mul_prod_aeval_multichoose_mul_exp_ediv_eq_zero [CompleteSpace K]
    {F : Type*} [Field F] [Algebra F K] {q : ℕ} (hq : p.Coprime q) {α : Option ι → K}
    (hα : ∀ j, ‖α j - 1‖ < amiceRadius p 0) {γ : Option ι → K}
    (hli : LinearIndependent F fun r : Option ι → Fin q ↦ ∏ j, γ j ^ (r j : ℕ))
    {t : Finset κ} {l : κ → Option ι → ℤ} {s : ℕ} {θ : K} {f : κ → F}
    (hE : ∀ i ∈ t, exp ((s / q : K) * ∑ j, (l i j : K) * log (α j)) =
      θ * algebraMap F K (f i) * ∏ j, γ j ^ (l i j % q).toNat)
    (b : Option ι → ℤ) (c : κ → F) {N : ℕ}
    (hzero : ∀ τ : ι → ℕ, ∑ j, τ j ≤ N → ∑ i ∈ t, algebraMap F K (c i) *
      algebraMap ℚ_[p] K (∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
        (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
      exp ((s / q : K) * ∑ j, (l i j : K) * log (α j)) = 0)
    (r : Option ι → ℤ) {τ : ι → ℕ} (hτ : ∑ j, τ j ≤ N) :
    ∑ i ∈ t with ∀ j, l i j % q = r j, algebraMap F K (c i) *
      algebraMap ℚ_[p] K (∏ j, aeval
        ((b none * (l i (some j) / q) - b (some j) * (l i none / q) : ℤ) : ℚ_[p])
          (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
      exp ((s : K) * ∑ j, ((l i j / q : ℤ) : K) * log (α j)) = 0 := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hq' : ¬ p ∣ q := (Fact.out : p.Prime).coprime_iff_not_dvd.1 hq
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h ↦ hq' (h ▸ dvd_zero p)
  -- the exponential factor of the residues `r`, common to the class and nonzero
  set M := exp ((s / q : K) * ∑ j, ((r j : ℤ) : K) * log (α j))
  have hM : M ≠ 0 := by
    refine norm_ne_zero_iff.1 ?_
    rw [norm_exp_of_norm_lt (norm_mul_sum_intCast_mul_log_lt
      (norm_natCast_div_natCast_le_one_of_not_dvd hq' s) hα r)]
    exact one_ne_zero
  -- the vanishing of each class of the function at `s / q`, after the factor `M` is removed
  have hclass (τ : ι → ℕ) (hτ : ∑ j, τ j ≤ N) :
      ∑ i ∈ t with ∀ j, l i j % q = r j, algebraMap ℚ_[p] K (∏ j, aeval ((q : ℚ_[p]) *
        ((b none * (l i (some j) / q) - b (some j) * (l i none / q) : ℤ) : ℚ_[p]) +
          ((b none * r (some j) - b (some j) * r none : ℤ) : ℚ_[p]))
            (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        (algebraMap F K (c i) * exp ((s : K) * ∑ j, ((l i j / q : ℤ) : K) * log (α j))) = 0 := by
    have h := sum_filter_algebraMap_mul_eq_zero_of_forall_eq_mul_prod_pow_emod hq0.ne' hli hE
      (g := fun i ↦ c i * ∏ j, (((Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
        ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) : ℚ) : F))
      (by
        rw [← hzero τ hτ]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, ← algebraMap_prod_aeval_intCast_eq (p := p)]) r
    refine (mul_eq_zero.1 ?_).resolve_left hM
    rw [← h, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hl := (mem_filter.1 hi).2
    rw [map_mul, ← algebraMap_prod_aeval_intCast_eq (p := p), exp_div_mul_sum_eq_mul hq' hα s (l i)]
    simp only [hl, intCast_sub_eq_mul_add hl b]
    ring
  have h := sum_algebraMap_prod_aeval_multichoose_mul_eq_zero_of_mul_add
    (Nat.cast_ne_zero.2 hq0.ne' : (q : ℚ_[p]) ≠ 0) _ hclass hτ
  rw [← h]
  exact sum_congr rfl fun i _ ↦ by ring

/-- When the `α_j = β_j` lie in the coefficient field `F`, the exponential factor of the
exponents `l` at `s / q` is the element `∏ j, (β_j ^ s) ^ (l_j / q)` of `F` times the reduced
monomial in the `s`-th powers of the `q`-th roots `exp (log β_j / q)`. -/
private theorem exp_div_mul_sum_eq_algebraMap_mul_prod [CompleteSpace K] {F : Type*} [Field F]
    [Algebra F K] {q : ℕ} (hq : ¬ p ∣ q) {β : Option ι → F}
    (hβ : ∀ j, ‖algebraMap F K (β j) - 1‖ < amiceRadius p 0) (s : ℕ) (l : Option ι → ℤ) :
    exp ((s / q : K) * ∑ j, (l j : K) * log (algebraMap F K (β j))) =
      1 * algebraMap F K (∏ j, (β j ^ s) ^ (l j / q)) *
        ∏ j, (exp (log (algebraMap F K (β j)) / q) ^ s) ^ (l j % q).toNat := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hx (j : Option ι) := norm_log_div_natCast_lt hq (hβ j)
  have hsum : (s / q : K) * ∑ j, (l j : K) * log (algebraMap F K (β j)) =
      ∑ j, ((s : ℤ) * l j) • (log (algebraMap F K (β j)) / q) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [hsum, exp_sum_of_norm_lt univ fun j _ ↦
    (IsUltrametricDist.norm_zsmul_le _ _).trans_lt (hx j), one_mul, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  obtain ⟨γ, hγ, hγq, hγ0⟩ : ∃ γ, exp (log (algebraMap F K (β j)) / q) = γ ∧
      γ ^ q = algebraMap F K (β j) ∧ γ ^ s ≠ 0 :=
    ⟨_, rfl, exp_log_div_natCast_pow hq (hβ j), pow_ne_zero _ <|
      norm_ne_zero_iff.1 (by rw [norm_exp_of_norm_lt (hx j)]; exact one_ne_zero)⟩
  have hr : 0 ≤ l j % q := Int.emod_nonneg _ (Nat.cast_ne_zero.2 fun h ↦ hq (h ▸ dvd_zero p))
  rw [exp_zsmul_of_norm_lt _ (hx j), hγ, map_zpow₀, map_pow, ← hγq, ← pow_mul, mul_comm q s,
    pow_mul, zpow_mul, zpow_natCast]
  conv_lhs => rw [← Int.mul_ediv_add_emod (l j) q]
  rw [zpow_add₀ hγ0, zpow_mul, zpow_natCast, ← zpow_natCast _ (l j % q).toNat,
    Int.toNat_of_nonneg hr]

/-- **Yu's refinement of the support classes** when the `α_j = β_j` lie in the coefficient field
`F`. Let `q` and `s` be prime to `p` and to `q` respectively, and suppose that the reduced
monomials in the `q`-th roots `exp (log β_j / q)` are linearly independent over `F` (the Kummer
condition). If the function

`∑ i ∈ t, c_i ∏ j < n, Δ(b_n l_{i j} - b_j l_{i n}; τ_j) exp ((s / q) ∑ j, l_{i j} log β_j)`

with coefficients `c_i ∈ F` vanishes for all orders `∑ j, τ_j ≤ N`, then for every residue class
`r` modulo `q` the refined function with the exponents `l' = l / q` vanishes at `s` for all these
orders. -/
theorem sum_filter_mul_prod_aeval_multichoose_mul_exp_ediv_eq_zero_of_algebraMap [CompleteSpace K]
    {F : Type*} [Field F] [Algebra F K] {q : ℕ} (hq : p.Coprime q) {β : Option ι → F}
    (hβ : ∀ j, ‖algebraMap F K (β j) - 1‖ < amiceRadius p 0)
    (hli : LinearIndependent F fun r : Option ι → Fin q ↦
      ∏ j, exp (log (algebraMap F K (β j)) / q) ^ (r j : ℕ))
    {s : ℕ} (hs : s.Coprime q) {t : Finset κ} {l : κ → Option ι → ℤ}
    (b : Option ι → ℤ) (c : κ → F) {N : ℕ}
    (hzero : ∀ τ : ι → ℕ, ∑ j, τ j ≤ N → ∑ i ∈ t, algebraMap F K (c i) *
      algebraMap ℚ_[p] K (∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
        (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
      exp ((s / q : K) * ∑ j, (l i j : K) * log (algebraMap F K (β j))) = 0)
    (r : Option ι → ℤ) {τ : ι → ℕ} (hτ : ∑ j, τ j ≤ N) :
    ∑ i ∈ t with ∀ j, l i j % q = r j, algebraMap F K (c i) *
      algebraMap ℚ_[p] K (∏ j, aeval
        ((b none * (l i (some j) / q) - b (some j) * (l i none / q) : ℤ) : ℚ_[p])
          (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
      exp ((s : K) * ∑ j, ((l i j / q : ℤ) : K) * log (algebraMap F K (β j))) = 0 := by
  have hq' : ¬ p ∣ q := (Fact.out : p.Prime).coprime_iff_not_dvd.1 hq
  exact sum_filter_mul_prod_aeval_multichoose_mul_exp_ediv_eq_zero hq hβ
    (linearIndependent_prod_pow_pow_of_coprime
      (fun j ↦ ⟨β j, (exp_log_div_natCast_pow hq' (hβ j)).symm⟩) hli hs)
    (fun i _ ↦ exp_div_mul_sum_eq_algebraMap_mul_prod hq' hβ s (l i)) b c hzero r hτ

end TauCeti.Yu
