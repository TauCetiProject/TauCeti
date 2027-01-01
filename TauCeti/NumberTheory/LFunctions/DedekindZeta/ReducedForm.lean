/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.ModulusOne
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.ReducedForm.Epstein
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.QuadraticOrder.Maximal

/-!
# The reduced-form decomposition of `ζ_K(s) / ζ(2s)`

For a negative fundamental discriminant `-d` and a primitive positive definite integral binary
quadratic form `f = a x² + b x y + c y²` of discriminant `-d`, let `I_f = a ℤ + ((-b + √(-d))/2) ℤ`
be the attached ideal of the maximal order of `K = ℚ(√(-d))`. It has norm `a`, and for
`(m, n) ∈ ℤ × ℤ` the element `α = m a - n ((-b + √(-d))/2)` of `I_f` has norm
`N(α) = a f(m, n)`, so the integral ideal `(α) I_f⁻¹` in the inverse ideal class `[I_f]⁻¹` has
norm `f(m, n)`. (The conjugate ideal `a ℤ + ((b + √(-d))/2) ℤ`, attached to `⟨a, -b, c⟩`, gives
the same Epstein sum and the conjugate class.) Sending `α ∈ I_f \ {0}` to `(α) I_f⁻¹` maps onto the
nonzero integral ideals of `[I_f]⁻¹`, and each fibre is a unit orbit of cardinality
`w(d) = #(𝓞 K)ˣ`. Hence, on `Re s > 1`, the partial zeta function of `[I_f]⁻¹` is

`ζ(s, [I_f]⁻¹) = w(d)⁻¹ ∑_{(m, n) ≠ (0, 0)} f(m, n) ^ (-s)`.

For a fundamental discriminant `-d`, every reduced form of discriminant `-d` is primitive
(`reducedForms_eq_primitiveReducedForms_of_isFundamentalDiscr`), and the reduced forms represent
each ideal class of `K` exactly once. For `d > 4` the only units of `𝓞 K` are `±1`, so `w(d) = 2`
is absorbed by the sign symmetry `(m, n) ↦ (-m, -n)`. Splitting each Epstein sum into the axial
terms `(m, 0)` and the nonaxial terms with `n ≥ 1`, and then factoring out `gcd(m, n)²` from the
nonaxial terms, yields, for every imaginary quadratic field `K` with `d = |disc K| > 4` and
`Re s > 1`,

```text
ζ_K(s) = ∑_{f reduced} ( a(f)^(-s) ζ(2s) + ∑_{m ∈ ℤ, n ≥ 1} f(m, n)^(-s) ),
ζ_K(s) / ζ(2s) = ∏_p (1 + p^(-s)) / (1 - χ(p) p^(-s))
               = ∑_{f reduced} ( a(f)^(-s) + ∑_{m ∈ ℤ, n ≥ 1, gcd(m, n) = 1} f(m, n)^(-s) ).
```

Here `χ` is the quadratic character of `disc K`; at a ramified prime `p ∣ d`, `χ(p) = 0`, so the
Euler factor is `1 + p^(-s)`. The right-hand side is the Dirichlet series `L(ν, s)` of the
nonnegative integer sequence `ν_n = reducedFormCoeff d n`, counting the axial contributions
`a(f) = n` together with the primitive nonaxial representations `f(m, k + 1) = n` across the
reduced forms of discriminant `-d`. For `d > 4` and fundamental `-d`, `ν₁ = 1` and
`∑_{n ≤ √d / 2} ν_n ≤ h(K)`: every primitive nonaxial value is at least `c > √d / 2`.

## Main definitions

* `TauCeti.reducedFormCoeff d n`: the coefficient `ν_n ∈ ℕ` of `n^(-s)` in the reduced-form
  expansion of `ζ_K(s) / ζ(2s)`.
* `TauCeti.LFunctions.formIdealUnits`: the invertible fractional ideal `I_f` of the maximal order
  of `ℚ(√(-d))` attached to a primitive form `f` of fundamental discriminant `-d`.
* `TauCeti.LFunctions.formIdeal`: the corresponding nonzero integral ideal of `𝓞 (ℚ(√(-d)))`.

## Main results

* `TauCeti.reducedForms_eq_primitiveReducedForms_of_isFundamentalDiscr`: for a fundamental
  discriminant `-d`, every reduced form of discriminant `-d` is primitive.
* `TauCeti.LFunctions.absNorm_formIdeal`: `N(I_f) = f.a.natAbs`.
* `TauCeti.LFunctions.norm_formIdeal_gen_div_absNorm`: `N(m a - n ((-b + √(-d))/2)) / N(I_f) =
  f(m, n)`.
* `TauCeti.LFunctions.partialZeta_eq_inv_card_units_mul_tsum_eval`: the partial zeta function of
  `[I_f]⁻¹` is `w(d)⁻¹ ∑_{(m, n) ≠ (0, 0)} f(m, n)^(-s)` on `Re s > 1`.
* `TauCeti.LFunctions.dedekindZeta_eq_sum_reducedForms`: the axial/nonaxial reduced-form
  decomposition of `ζ_K(s)` for `d > 4` and `Re s > 1`.
* `TauCeti.LFunctions.dedekindZeta_div_riemannZeta_two_mul_eq_LSeries_reducedFormCoeff`: the
  identity `ζ_K(s) / ζ(2s) = L(reducedFormCoeff d, s)` for `d > 4` and `Re s > 1`.
* `TauCeti.LFunctions.dedekindZeta_div_riemannZeta_two_mul_eulerProduct_hasProd` and
  `TauCeti.LFunctions.dedekindZeta_div_riemannZeta_two_mul_eulerProduct_tprod`: the Euler product
  `∏_p (1 + p^(-s)) / (1 - χ(p) p^(-s))` for `ζ_K(s) / ζ(2s)`.
* `TauCeti.reducedFormCoeff_zero`, `TauCeti.reducedFormCoeff_one`,
  `TauCeti.sum_reducedFormCoeff_le_card_reducedForms`, and
  `TauCeti.LFunctions.sum_reducedFormCoeff_le_classNumber`: the coefficient bounds `ν₀ = 0`,
  `ν₁ = 1`, and `∑_{n ≤ √d / 2} ν_n ≤ h(K)`.

## References

* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1983–84), Astérisque 121–122 (1985), 309–323, §1.2–§1.4, pp. 311–312.
-/

public section

open Complex Filter Finset Module NumberField
open scoped nonZeroDivisors NumberField Topology

namespace TauCeti

/-! ### Fundamental discriminants and primitive reduced forms -/

/-- For a negative fundamental discriminant `-d`, every reduced form of discriminant `-d` is
primitive: if `f = g • f₀`, then `f₀.discrim ≡ 0, 1 (mod 4)` forces `g = 1`. -/
theorem reducedForms_eq_primitiveReducedForms_of_isFundamentalDiscr {d : ℕ}
    (hfund : Int.IsFundamentalDiscr (-d : ℤ)) :
    reducedForms d = primitiveReducedForms d := by
  refine Subset.antisymm (fun f hf ↦ ?_) (primitiveReducedForms_subset_reducedForms d)
  have hd : d ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨hdisc, hred⟩ := (mem_reducedForms hd).mp hf
  refine (mem_primitiveReducedForms hd).mpr ⟨hdisc, hred, ?_⟩
  have h1 : f.content = 1 := hfund.eq_one_of_eq_sq_mul
    (by rw [← hdisc, BinaryQuadraticForm.discrim_eq_content_sq_mul])
    f.primPart.discrim_emod_four_eq_zero_or_one
  exact (BinaryQuadraticForm.isPrimitive_iff f).mpr h1

/-! ### The coefficient sequence `ν_n` of the reduced-form expansion -/

/-- The nonnegative integer coefficient `ν_n` of `n^(-s)` in the reduced-form expansion of
`ζ_K(s) / ζ(2s)`: across the reduced forms `f` of discriminant `-d`, it adds the axial
contribution `1` when `f.a = n` and the number of primitive nonaxial pairs `(m, k + 1)` with
`m ∈ ℤ`, `k ∈ ℕ`, `gcd(m, k + 1) = 1`, and `f(m, k + 1) = n`.

The nonaxial count is computed over an explicit finite box; `reducedFormCoeff_eq_sum_ncard`
shows this box loses nothing. -/
@[expose] def reducedFormCoeff (d n : ℕ) : ℕ :=
  ∑ f ∈ reducedForms d,
    let B := (4 * f.a.toNat * n).sqrt
    ((if f.a = n then 1 else 0) +
      #{p ∈ Icc (-(B : ℤ)) (B : ℤ) ×ˢ range B |
        Int.gcd p.1 (p.2 + 1) = 1 ∧
          f.a * p.1 ^ 2 + f.b * p.1 * (p.2 + 1) + f.c * (p.2 + 1) ^ 2 = n})

/-- Any nonaxial representation `f(m, k + 1) = n` by a reduced form of discriminant `-d` lies
inside the search box of `reducedFormCoeff`. -/
private theorem mem_nonaxialBox_of_eval_eq {d n : ℕ} {f : BinaryQuadraticForm ℤ}
    (hf : f ∈ reducedForms d) {m : ℤ} {k : ℕ} (heval : f.eval m (k + 1) = n) :
    (m, k) ∈ Icc (-((4 * f.a.toNat * n).sqrt : ℤ)) ((4 * f.a.toNat * n).sqrt : ℤ) ×ˢ
      range (4 * f.a.toNat * n).sqrt := by
  have hd : d ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨hdisc, hred⟩ := (mem_reducedForms hd).mp hf
  have ha : 0 < f.a := a_pos_of_mem_reducedForms hf
  have hba : |f.b| ≤ f.a := hred.1
  have hsq : (2 * f.a * m + f.b * (k + 1 : ℤ)) ^ 2 + (d : ℤ) * (k + 1 : ℤ) ^ 2 =
      4 * f.a * (n : ℤ) := by
    rw [← heval, BinaryQuadraticForm.eval_def]
    rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc
    nlinarith
  have hd_pos : (1 : ℤ) ≤ d := by omega
  have h4an : 4 * f.a * (n : ℤ) = (4 * f.a.toNat * n : ℕ) := by
    push_cast; rw [Int.toNat_of_nonneg ha.le]
  set B : ℕ := (4 * f.a.toNat * n).sqrt
  have hBB : (4 * f.a.toNat * n : ℤ) < ((B + 1 : ℤ)) ^ 2 := by
    have hlt : (4 * f.a.toNat * n : ℤ) < ((B + 1 : ℕ) : ℤ) * ((B + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.lt_succ_sqrt (4 * f.a.toNat * n)
    push_cast at hlt
    nlinarith
  have hy_le : k + 1 ≤ B := by
    have h1 : (k + 1 : ℤ) ^ 2 ≤ (4 * f.a.toNat * n : ℤ) := by
      push_cast at h4an; rw [← h4an]; nlinarith [sq_nonneg (2 * f.a * m + f.b * (k + 1))]
    have h2 : (k + 1) * (k + 1) ≤ 4 * f.a.toNat * n := by
      exact_mod_cast (by nlinarith : ((k + 1 : ℤ) * (k + 1 : ℤ)) ≤ (4 * f.a.toNat * n : ℤ))
    exact Nat.le_sqrt.mpr h2
  have hlin_abs : |2 * f.a * m + f.b * (k + 1 : ℤ)| ≤ B := by
    have h1 : (2 * f.a * m + f.b * (k + 1 : ℤ)) ^ 2 ≤ (4 * f.a.toNat * n : ℤ) := by
      push_cast at h4an; rw [← h4an]; nlinarith [sq_nonneg (k + 1 : ℤ)]
    have h2 : |2 * f.a * m + f.b * (k + 1 : ℤ)| ^ 2 < (B + 1 : ℤ) ^ 2 := by
      rw [sq_abs]; linarith
    have h3 : |2 * f.a * m + f.b * (k + 1 : ℤ)| < B + 1 :=
      lt_of_pow_lt_pow_left₀ 2 (by omega) h2
    omega
  have hm_abs : |m| ≤ B := by
    have hb_mul : |f.b * (k + 1 : ℤ)| ≤ f.a * B := by
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ k + 1)]; nlinarith
    have htri : |2 * f.a * m| ≤ |2 * f.a * m + f.b * (k + 1 : ℤ)| + |f.b * (k + 1 : ℤ)| := by
      simpa [sub_eq_add_neg] using
        abs_sub (2 * f.a * m + f.b * (k + 1 : ℤ)) (f.b * (k + 1 : ℤ))
    rw [abs_mul, abs_of_pos (by omega : 0 < 2 * f.a)] at htri
    nlinarith
  exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hm_abs), mem_range.mpr (by omega)⟩

/-- **Characteristic formula for `reducedFormCoeff`.** For every `d` and `n`, `reducedFormCoeff d n`
counts the reduced forms `f` of discriminant `-d` with `f.a = n` together with all primitive
nonaxial pairs `(m, k + 1) ∈ ℤ × ℕ₊` with `f(m, k + 1) = n`. -/
theorem reducedFormCoeff_eq_sum_ncard (d n : ℕ) :
    reducedFormCoeff d n =
      ∑ f ∈ reducedForms d,
        ((if f.a = n then 1 else 0) +
          {p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = n}.ncard) := by
  unfold reducedFormCoeff
  refine sum_congr rfl fun f hf ↦ ?_
  dsimp only
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨m, k⟩
  simp only [mem_coe, mem_filter, Set.mem_ofPred_eq, BinaryQuadraticForm.eval_def,
    and_iff_right_iff_imp]
  exact fun h ↦ mem_nonaxialBox_of_eval_eq hf (by rw [BinaryQuadraticForm.eval_def]; exact h.2)

/-- The zeroth coefficient of the reduced-form expansion vanishes. -/
@[simp]
theorem reducedFormCoeff_zero (d : ℕ) : reducedFormCoeff d 0 = 0 := by
  rw [reducedFormCoeff_eq_sum_ncard]
  refine sum_eq_zero fun f hf ↦ ?_
  have hd : d ≠ 0 := by rintro rfl; simp at hf
  have hred := ((mem_reducedForms hd).mp hf).2
  have ha : 0 < f.a := a_pos_of_mem_reducedForms hf
  have hc : 0 < f.c := ha.trans_le hred.2.1
  have h0 : ¬ f.a = 0 := ha.ne'
  have hemp : {p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = 0} = ∅ := by
    ext ⟨m, k⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hev
    have := hred.c_le_eval m (by omega : (k + 1 : ℤ) ≠ 0)
    omega
  simp [h0, hemp]

/-- Helper: for a fundamental discriminant `-d` with `d > 4`, no primitive nonaxial value of a
reduced form is `≤ √d / 2`. -/
private theorem nonaxial_ncard_eq_zero_of_le_half_sqrt {d n : ℕ}
    (hfund : Int.IsFundamentalDiscr (-d : ℤ)) (hd : 4 < d)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ reducedForms d) (hn : (n : ℝ) ≤ √(d : ℝ) / 2) :
    {p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = n}.ncard = 0 := by
  have hd0 : d ≠ 0 := by omega
  have hp : f.IsPrimitive := by
    have hmem : f ∈ primitiveReducedForms d :=
      reducedForms_eq_primitiveReducedForms_of_isFundamentalDiscr hfund ▸ hf
    exact ((mem_primitiveReducedForms hd0).mp hmem).2.2
  obtain ⟨hdisc, hred⟩ := (mem_reducedForms hd0).mp hf
  have hlt : (d : ℝ) < (2 * f.c : ℝ) ^ 2 := by
    have h := hred.neg_discrim_lt_four_mul_c_sq hp (by omega)
    rw [hdisc, neg_neg] at h
    exact_mod_cast (by linarith : (d : ℤ) < (2 * f.c) ^ 2)
  have hsqrt : √(d : ℝ) / 2 < (f.c : ℝ) := by
    have hc : (0 : ℝ) ≤ f.c := by exact_mod_cast hred.c_nonneg
    have := Real.sqrt_lt_sqrt (Nat.cast_nonneg d) hlt
    rw [Real.sqrt_sq (by linarith)] at this; linarith
  have hemp : {p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = n} = ∅ := by
    ext ⟨m, k⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hev
    have h1 : (f.c : ℝ) ≤ f.eval m (k + 1) := by
      exact_mod_cast hred.c_le_eval m (by omega : (k + 1 : ℤ) ≠ 0)
    have h2 : (f.eval m (k + 1) : ℝ) = n := by exact_mod_cast hev
    linarith
  simp [hemp]

/-- For a fundamental discriminant `-d` with `d > 4`, no primitive nonaxial value of a reduced form
is `≤ √d / 2`, so the sum of `ν_n` for `n ≤ √d / 2` is at most the number of reduced forms. -/
theorem sum_reducedFormCoeff_le_card_reducedForms {d : ℕ}
    (hfund : Int.IsFundamentalDiscr (-d : ℤ)) (hd : 4 < d) :
    ∑ n ∈ range (⌊√(d : ℝ) / 2⌋₊ + 1), reducedFormCoeff d n ≤ #(reducedForms d) := by
  simp_rw [reducedFormCoeff_eq_sum_ncard]; rw [sum_comm]
  calc ∑ f ∈ reducedForms d, ∑ n ∈ range (⌊√(d : ℝ) / 2⌋₊ + 1),
        ((if f.a = n then 1 else 0) +
          {p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = n}.ncard)
      = ∑ f ∈ reducedForms d, ∑ n ∈ range (⌊√(d : ℝ) / 2⌋₊ + 1),
          (if f.a = n then 1 else 0) :=
        sum_congr rfl fun f hf ↦ sum_congr rfl fun n hn ↦ by
          have hn_le : (n : ℝ) ≤ √(d : ℝ) / 2 :=
            (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hn))).trans
              (Nat.floor_le (by positivity))
          rw [nonaxial_ncard_eq_zero_of_le_half_sqrt hfund hd hf hn_le, add_zero]
    _ ≤ ∑ _f ∈ reducedForms d, 1 := by
        refine sum_le_sum fun f hf ↦ ?_
        have ha : 0 ≤ f.a := (a_pos_of_mem_reducedForms hf).le
        by_cases hmem : f.a.toNat ∈ range (⌊√(d : ℝ) / 2⌋₊ + 1)
        · rw [sum_eq_single f.a.toNat]
          · simp [Int.toNat_of_nonneg ha]
          · intro b _ hb; exact ite_eq_right fun hab ↦ hb (by omega)
          · intro hb; exact absurd hmem hb
        · refine (sum_eq_zero fun b hb ↦ ite_eq_right fun hab ↦ hmem ?_).le.trans (by decide)
          rwa [show f.a.toNat = b by omega]
    _ = #(reducedForms d) := by simp

/-- For a fundamental discriminant `-d` with `d > 4`, the first coefficient is `ν₁ = 1`: only the
principal reduced form has leading coefficient `1`, and no nonaxial value equals `1`. -/
theorem reducedFormCoeff_one {d : ℕ} (hfund : Int.IsFundamentalDiscr (-d : ℤ)) (hd : 4 < d) :
    reducedFormCoeff d 1 = 1 := by
  have hd0 : d ≠ 0 := by omega
  have h1_le : ((1 : ℕ) : ℝ) ≤ √(d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ √(d : ℝ) := by
      rw [show (2 : ℝ) = √(2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ d))
    push_cast; linarith
  rw [reducedFormCoeff_eq_sum_ncard,
    sum_congr rfl fun f hf ↦ by
      rw [nonaxial_ncard_eq_zero_of_le_half_sqrt hfund hd hf h1_le, add_zero],
    show (∑ f ∈ reducedForms d, if f.a = ((1 : ℕ) : ℤ) then 1 else 0) =
      #{f ∈ reducedForms d | f.a = 1} by rw [card_filter]; simp]
  set f₀ : BinaryQuadraticForm ℤ := BinaryQuadraticForm.principalForm (-d : ℤ)
  have hf₀_mem : f₀ ∈ reducedForms d := by
    rw [mem_reducedForms hd0]
    refine ⟨BinaryQuadraticForm.discrim_principalForm hfund.emod_four_eq_zero_or_one, ?_⟩
    rw [isReducedForm_iff]
    simp only [f₀, BinaryQuadraticForm.principalForm_a, BinaryQuadraticForm.principalForm_b,
      BinaryQuadraticForm.principalForm_c]
    rcases Int.emod_two_eq_zero_or_one (-d : ℤ) with h2 | h2 <;> rw [h2] <;> norm_num <;> omega
  have hf₀_eq : {f ∈ reducedForms d | f.a = 1} = {f₀} := by
    ext f; simp only [mem_filter, mem_singleton]
    refine ⟨fun ⟨hf, ha⟩ ↦ ?_, fun h ↦ h ▸ ⟨hf₀_mem, BinaryQuadraticForm.principalForm_a (-d : ℤ)⟩⟩
    obtain ⟨hdisc, hba, hac, hbd⟩ := (mem_reducedForms hd0).mp hf
    rw [ha] at hba hac hbd
    have hb_cases : f.b = 0 ∨ f.b = 1 := by
      have := abs_le.mp hba
      by_cases h : f.b = -1
      · exact absurd (hbd (Or.inl (by simp [h]))) (by omega)
      · omega
    rw [BinaryQuadraticForm.discrim_def, discrim, ha] at hdisc
    have hdisc' : f.b * f.b - 4 * f.c = -(d : ℤ) := by nlinarith [hdisc]
    ext <;> simp only [f₀, BinaryQuadraticForm.principalForm_a, BinaryQuadraticForm.principalForm_b,
      BinaryQuadraticForm.principalForm_c]
    · exact ha
    · rcases hb_cases with hb | hb <;> rw [hb] at hdisc' <;> omega
    · rcases hb_cases with hb | hb <;> rw [hb] at hdisc' <;> omega
  rw [hf₀_eq, card_singleton]

end TauCeti

namespace TauCeti.LFunctions

open GlobalNumberFields

section Helpers

/-- For a positive definite form `f` (`a > 0`, `disc f < 0`), `f(m, n) ≥ 0` everywhere. -/
private theorem eval_nonneg_of_posDef {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) (m n : ℤ) : 0 ≤ f.eval m n := by
  rw [BinaryQuadraticForm.eval_def]
  rw [BinaryQuadraticForm.discrim_def, discrim] at hD
  nlinarith [sq_nonneg (2 * f.a * m + f.b * n), sq_nonneg n]

/-- Sign-symmetry folding bijection `Bool × (ℕ ⊕ (ℤ × ℕ)) ≃ (ℤ × ℤ \ {0})`. -/
private def nonzeroPairsSignEquiv : Bool × (ℕ ⊕ (ℤ × ℕ)) ≃ {v : ℤ × ℤ // v ≠ 0} where
  toFun
    | (false, Sum.inl k) => ⟨((k + 1 : ℕ), 0), fun h ↦ by cases congrArg Prod.fst h⟩
    | (true, Sum.inl k) => ⟨(-(k + 1 : ℤ), 0), fun h ↦ by
        have := congrArg Prod.fst h; dsimp at this; omega⟩
    | (false, Sum.inr (m, k)) => ⟨(m, (k + 1 : ℕ)), fun h ↦ by cases congrArg Prod.snd h⟩
    | (true, Sum.inr (m, k)) => ⟨(-m, -(k + 1 : ℤ)), fun h ↦ by
        have := congrArg Prod.snd h; dsimp at this; omega⟩
  invFun := fun ⟨⟨m, n⟩, _⟩ ↦
    if 0 < n then (false, Sum.inr (m, (n - 1).toNat))
    else if n < 0 then (true, Sum.inr (-m, (-n - 1).toNat))
    else if 0 < m then (false, Sum.inl (m - 1).toNat)
    else (true, Sum.inl (-m - 1).toNat)
  left_inv := by
    rintro ⟨b, k | ⟨m, k⟩⟩ <;> cases b <;> dsimp only <;> split_ifs <;> (try omega)
    · congr 2; omega
    · congr 2; omega
    · congr 2; exact Prod.ext rfl (by omega)
    · congr 2; exact Prod.ext (by omega) (by omega)
  right_inv := by
    rintro ⟨⟨m, n⟩, hmn⟩
    dsimp only
    have hm0 : n = 0 → m ≠ 0 := fun hn hm ↦ hmn (Prod.ext hm hn)
    split_ifs with h1 h2 h3
    · exact Subtype.ext (Prod.ext rfl (by dsimp only; omega))
    · exact Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · exact Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · have hn0 : n = 0 := by omega
      have hm_neg : m < 0 := lt_of_le_of_ne (not_lt.mp h3) (hm0 hn0)
      exact Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

/-- Factoring out `gcd(m, k + 1)` gives `ℕ × {q ∈ ℤ × ℕ | gcd = 1} ≃ ℤ × ℕ`. -/
private def nonaxialGcdEquiv :
    ℕ × {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1} ≃ ℤ × ℕ where
  toFun := fun ⟨k, q⟩ ↦ ((k + 1 : ℕ) * q.val.1, (k + 1) * (q.val.2 + 1) - 1)
  invFun := fun ⟨m, r⟩ ↦
    let g := Int.gcd m (r + 1)
    have hg : 0 < g := Int.gcd_pos_of_ne_zero_right m (by omega)
    have hdv1 : (g : ℤ) ∣ m := Int.gcd_dvd_left m (r + 1)
    have hdv2 : (g : ℤ) ∣ (r + 1 : ℤ) := Int.gcd_dvd_right m (r + 1)
    ⟨g - 1, ⟨(m / g, (r + 1) / g - 1), by
      have hdv2n : g ∣ r + 1 := Int.natCast_dvd_natCast.mp (by simpa using hdv2)
      have hr_eq : ((r + 1) / g - 1) + 1 = (r + 1) / g :=
        Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (by omega) hdv2n) hg)
      have hr_eqZ : ((((r + 1) / g - 1 : ℕ) : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) / (g : ℤ) := by
        exact_mod_cast hr_eq
      rw [hr_eqZ]
      have h := Int.gcd_mul_left (g : ℤ) (m / g) (((r + 1 : ℕ) : ℤ) / g)
      rw [Int.mul_ediv_cancel' hdv1, Int.mul_ediv_cancel' (by simpa using hdv2),
        Int.natAbs_natCast] at h
      exact Nat.eq_of_mul_eq_mul_left hg (by simpa using h.symm)⟩⟩
  left_inv := by
    rintro ⟨k, ⟨⟨u, j⟩, hgcd⟩⟩
    have h1 : (k + 1) * (j + 1) - 1 + 1 = (k + 1) * (j + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos j))
    have hgcd' : Int.gcd ((k + 1 : ℕ) * u) (((k + 1) * (j + 1) - 1 : ℕ) + 1) = k + 1 := by
      have h1Z : ((((k + 1) * (j + 1) - 1 : ℕ) : ℤ) + 1) =
          ((k + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ) := by exact_mod_cast h1
      have hgcd'' : Int.gcd u ((j + 1 : ℕ) : ℤ) = 1 := by simpa using hgcd
      rw [h1Z, Int.gcd_mul_left, Int.natAbs_natCast, hgcd'', mul_one]
    have hdiv_fst : ((k + 1 : ℕ) * u) / ((Int.gcd ((k + 1 : ℕ) * u)
        (((k + 1) * (j + 1) - 1 : ℕ) + 1) : ℕ) : ℤ) = u := by
      rw [hgcd', Int.mul_ediv_cancel_left _ (by omega)]
    have hdiv_snd : ((k + 1) * (j + 1) - 1 + 1) / Int.gcd ((k + 1 : ℕ) * u)
        (((k + 1) * (j + 1) - 1 : ℕ) + 1) - 1 = j := by
      rw [hgcd', h1, Nat.mul_div_cancel_left _ (by omega)]; omega
    exact Prod.ext (by dsimp only; rw [hgcd']; omega)
      (Subtype.ext (Prod.ext hdiv_fst hdiv_snd))
  right_inv := by
    rintro ⟨m, r⟩
    dsimp only
    set g := Int.gcd m (r + 1)
    have hg : 0 < g := Int.gcd_pos_of_ne_zero_right m (by omega)
    have hdv1 : (g : ℤ) ∣ m := Int.gcd_dvd_left m (r + 1)
    have hdv2 : g ∣ r + 1 :=
      Int.natCast_dvd_natCast.mp (by simpa using Int.gcd_dvd_right m (r + 1))
    have h1 : g - 1 + 1 = g := Nat.sub_add_cancel hg
    have h2 : (r + 1) / g - 1 + 1 = (r + 1) / g :=
      Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (by omega) hdv2) hg)
    exact Prod.ext (by rw [h1, Int.mul_ediv_cancel' hdv1])
      (by rw [h1, h2, Nat.mul_div_cancel' hdv2]; omega)

private theorem cpow_sq_nat_add_one (k : ℕ) (s : ℂ) :
    ((((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) = 1 / ((k : ℂ) + 1) ^ (2 * s) := by
  have hx : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [sq, Complex.ofReal_mul, Complex.ofReal_mul_cpow hx.le,
    show (((k + 1 : ℕ) : ℝ) : ℂ) = (k : ℂ) + 1 by push_cast; rfl,
    ← Complex.cpow_add _ _ hne, one_div, ← Complex.cpow_neg]
  congr 1; ring

/-- **Axial/nonaxial split of a normalized Epstein sum.** Using the sign symmetry
`f(-m, -n) = f(m, n)`, half the full Epstein sum equals `a^(-s) ζ(2s)` plus the sum over the
upper half-plane `n ≥ 1`. -/
private theorem half_tsum_eval_eq_axial_add_nonaxial {f : BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) {s : ℂ} (hs : 1 < s.re)
    (hsum : Summable fun v : {v : ℤ × ℤ // v ≠ 0} ↦ (f.eval v.val.1 v.val.2 : ℂ) ^ (-s)) :
    (2 : ℂ)⁻¹ * ∑' v : {v : ℤ × ℤ // v ≠ 0}, (f.eval v.val.1 v.val.2 : ℂ) ^ (-s) =
      (f.a : ℂ) ^ (-s) * riemannZeta (2 * s) +
        ∑' p : ℤ × ℕ, (f.eval p.1 (p.2 + 1) : ℂ) ^ (-s) := by
  let g (v : {v : ℤ × ℤ // v ≠ 0}) : ℂ := (f.eval v.val.1 v.val.2 : ℂ) ^ (-s)
  let h : ℕ ⊕ (ℤ × ℕ) → ℂ
    | Sum.inl k => (f.eval (k + 1) 0 : ℂ) ^ (-s)
    | Sum.inr (m, k) => (f.eval m (k + 1) : ℂ) ^ (-s)
  have hsym (m n : ℤ) : f.eval (-m) (-n) = f.eval m n := by
    simp only [BinaryQuadraticForm.eval_def]; ring
  have hax : ∑' k : ℕ, (f.eval (k + 1) 0 : ℂ) ^ (-s) = (f.a : ℂ) ^ (-s) * riemannZeta (2 * s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith), ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hval : f.eval (k + 1) 0 = f.a * ((k + 1 : ℕ) : ℤ) ^ 2 := by
      simp only [BinaryQuadraticForm.eval_def]; push_cast; ring
    have haR : (0 : ℝ) ≤ (f.a : ℝ) := by exact_mod_cast ha.le
    rw [hval, show ((f.a * ((k + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) =
        (((f.a : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_mul, Complex.ofReal_mul_cpow haR, cpow_sq_nat_add_one]
    push_cast; rfl
  have hcomp_eq : ∀ p : Bool × (ℕ ⊕ (ℤ × ℕ)), g (nonzeroPairsSignEquiv p) = h p.2 := by
    rintro ⟨b, k | ⟨m, k⟩⟩ <;> cases b
    · change (f.eval ((k + 1 : ℕ) : ℤ) 0 : ℂ) ^ (-s) = (f.eval ((k : ℤ) + 1) 0 : ℂ) ^ (-s)
      push_cast; rfl
    · change (f.eval (-(k + 1 : ℤ)) 0 : ℂ) ^ (-s) = (f.eval ((k : ℤ) + 1) 0 : ℂ) ^ (-s)
      rw [show f.eval (-(k + 1 : ℤ)) 0 = f.eval (k + 1 : ℤ) 0 by simpa using hsym (k + 1) 0]
    · change (f.eval m ((k + 1 : ℕ) : ℤ) : ℂ) ^ (-s) = (f.eval m ((k : ℤ) + 1) : ℂ) ^ (-s)
      push_cast; rfl
    · change (f.eval (-m) (-(k + 1 : ℤ)) : ℂ) ^ (-s) = (f.eval m ((k : ℤ) + 1) : ℂ) ^ (-s)
      rw [hsym m (k + 1)]
  have hprod_sum : Summable fun p : Bool × (ℕ ⊕ (ℤ × ℕ)) ↦ h p.2 :=
    (nonzeroPairsSignEquiv.summable_iff.mpr hsum).congr hcomp_eq
  have hsum_half : Summable h :=
    Summable.comp_injective hprod_sum (i := fun x ↦ (false, x)) fun _ _ heq ↦ by simpa using heq
  have hsum_ax : Summable fun k : ℕ ↦ (f.eval (k + 1) 0 : ℂ) ^ (-s) :=
    hsum_half.comp_injective Sum.inl_injective
  have hsum_na : Summable fun p : ℤ × ℕ ↦ (f.eval p.1 (p.2 + 1) : ℂ) ^ (-s) :=
    hsum_half.comp_injective Sum.inr_injective
  rw [show (∑' v : {v : ℤ × ℤ // v ≠ 0}, (f.eval v.val.1 v.val.2 : ℂ) ^ (-s)) = ∑' v, g v from rfl,
    ← nonzeroPairsSignEquiv.tsum_eq,
    show (fun p ↦ g (nonzeroPairsSignEquiv p)) = fun p ↦ h p.2 from funext hcomp_eq,
    hprod_sum.tsum_prod' (fun _ ↦ hsum_half)]
  simp only [tsum_fintype, Fintype.univ_bool, sum_pair (by decide : (true : Bool) ≠ false)]
  rw [hsum_ax.tsum_sum hsum_na, hax]; ring

/-- For a positive definite form `f` and `Re s > 1`, the positive nonaxial terms factor as
`ζ(2s)` times the sum over primitive positive nonaxial pairs. -/
private theorem tsum_nonaxial_eq_riemannZeta_two_mul {f : BinaryQuadraticForm ℤ} {s : ℂ}
    (hs : 1 < s.re) (hsum : Summable fun p : ℤ × ℕ ↦ ‖(f.eval p.1 (p.2 + 1) : ℂ) ^ (-s)‖) :
    ∑' p : ℤ × ℕ, (f.eval p.1 (p.2 + 1) : ℂ) ^ (-s) = riemannZeta (2 * s) *
        ∑' q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1},
          (f.eval q.val.1 (q.val.2 + 1) : ℂ) ^ (-s) := by
  have hterm (x : ℕ × {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1}) :
      (f.eval (nonaxialGcdEquiv x).1 ((nonaxialGcdEquiv x).2 + 1) : ℂ) ^ (-s) =
        (1 / ((x.1 : ℂ) + 1) ^ (2 * s)) * (f.eval x.2.val.1 (x.2.val.2 + 1) : ℂ) ^ (-s) := by
    rcases x with ⟨k, ⟨⟨u, j⟩, hgcd⟩⟩
    have h1 : (((k + 1) * (j + 1) - 1 : ℕ) : ℤ) + 1 = (k + 1 : ℤ) * (j + 1 : ℤ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos j))
    have hev : f.eval ((k + 1 : ℕ) * u) (((k + 1) * (j + 1) - 1 : ℕ) + 1) =
        ((k + 1 : ℕ) : ℤ) ^ 2 * f.eval u (j + 1) := by
      rw [h1, BinaryQuadraticForm.eval_def, BinaryQuadraticForm.eval_def]; push_cast; ring
    change (f.eval ((k + 1 : ℕ) * u) (((k + 1) * (j + 1) - 1 : ℕ) + 1) : ℂ) ^ (-s) = _
    rw [hev, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      show (((k + 1 : ℕ) : ℂ) ^ 2) = ((((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_mul_cpow (by positivity), cpow_sq_nat_add_one]
  have hζ_norm : Summable fun k : ℕ ↦ ‖1 / ((k : ℂ) + 1) ^ (2 * s)‖ := by
    refine ((Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 2 * s.re)).comp_injective
      Nat.succ_injective).congr fun k ↦ ?_
    simp only [Function.comp_apply, norm_div, norm_one,
      show ((k : ℂ) + 1) = ((k.succ : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k)]; simp
  have hprim_norm : Summable fun q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1} ↦
      ‖(f.eval q.val.1 (q.val.2 + 1) : ℂ) ^ (-s)‖ := hsum.comp_injective Subtype.val_injective
  rw [← nonaxialGcdEquiv.tsum_eq,
    show (fun x ↦ (f.eval (nonaxialGcdEquiv x).1 ((nonaxialGcdEquiv x).2 + 1) : ℂ) ^ (-s)) =
      fun x ↦ (1 / ((x.1 : ℂ) + 1) ^ (2 * s)) * (f.eval x.2.val.1 (x.2.val.2 + 1) : ℂ) ^ (-s)
      from funext hterm,
    ← tsum_mul_tsum_of_summable_norm hζ_norm hprim_norm,
    zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith)]

end Helpers

section Epstein

variable (d : ℕ) [NeZero d]

private local instance : Fact (¬ IsSquare (-d : ℤ)) :=
  ⟨fun h ↦ by
    obtain ⟨r, hr⟩ := h
    have : 0 < (d : ℤ) := by exact_mod_cast NeZero.pos d
    nlinarith⟩

private local instance : IsTotallyComplex (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) :=
  QuadraticAlgebra.isTotallyComplex_iff.mpr (by simpa using NeZero.pos d)

/-- Fiber sum of primitive nonaxial pairs with value `n` equals the `n`-th Dirichlet term. -/
private theorem fiber_tsum_nonaxial_eq_term {f : BinaryQuadraticForm ℤ}
    (hf : f ∈ reducedForms d) (s : ℂ) (n : ℕ) :
    ∑' b : ↑((fun q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1} ↦
        (f.eval q.val.1 (q.val.2 + 1)).toNat) ⁻¹' {n}),
        (f.eval b.val.val.1 (b.val.val.2 + 1) : ℂ) ^ (-s) =
      LSeries.term
        (fun n ↦ ({p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = n}.ncard : ℂ))
        s n := by
  have hdisc := ((mem_reducedForms (NeZero.ne d)).mp hf).1
  have hred := ((mem_reducedForms (NeZero.ne d)).mp hf).2
  have ha : 0 < f.a := a_pos_of_mem_reducedForms hf
  have hd_pos : 0 < (d : ℤ) := by exact_mod_cast NeZero.pos d
  have hnn (q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1}) : 0 ≤ f.eval q.val.1 (q.val.2 + 1) :=
    eval_nonneg_of_posDef ha (by linarith) q.val.1 q.val.2.succ
  have hbox : ({p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = n}).Finite :=
    (Finset.finite_toSet _).subset fun ⟨m, k⟩ h ↦ mem_nonaxialBox_of_eval_eq hf h.2
  have hfin : ((fun q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1} ↦
      (f.eval q.val.1 (q.val.2 + 1)).toNat) ⁻¹' {n}).Finite :=
    (hbox.preimage Subtype.val_injective.injOn).subset fun q hq ↦ by
      refine ⟨q.property, ?_⟩
      change (f.eval q.val.1 (q.val.2 + 1)).toNat = n at hq; have := hnn q; omega
  have : Fintype ↑((fun q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1} ↦
      (f.eval q.val.1 (q.val.2 + 1)).toNat) ⁻¹' {n}) := hfin.fintype
  have : Fintype ↑{p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = n} := hbox.fintype
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [LSeries.term_zero]
    exact (tsum_congr fun ⟨q, hq⟩ ↦ False.elim (by
      have := hred.c_le_eval q.val.1 (by omega : (q.val.2 + 1 : ℤ) ≠ 0)
      have := ha.trans_le hred.2.1
      change (f.eval q.val.1 (q.val.2 + 1)).toNat = 0 at hq
      omega)).trans
      tsum_zero
  · have hcard : Nat.card ↑((fun q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1} ↦
        (f.eval q.val.1 (q.val.2 + 1)).toNat) ⁻¹' {n}) =
        {p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = n}.ncard := by
      rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card']
      exact Finset.card_bij (fun q _ ↦ q.val.val) (fun q _ ↦ by
          simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
          have hq : (f.eval q.val.val.1 (q.val.val.2 + 1)).toNat = n := q.property
          exact ⟨q.val.property, by have := hnn q.val; omega⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        (fun p hp ↦ by
          simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hp
          exact ⟨⟨⟨p, hp.1⟩, by change (f.eval p.1 (p.2 + 1)).toNat = n; omega⟩, mem_univ _, rfl⟩)
    rw [LSeries.term_of_ne_zero hn0, ← hcard,
      tsum_congr fun q ↦ by
        have hq : (f.eval q.val.val.1 (q.val.val.2 + 1)).toNat = n := q.property
        have hev : f.eval q.val.val.1 (q.val.val.2 + 1) = n := by have := hnn q.val; omega
        rw [hev, Int.cast_natCast],
      tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Complex.cpow_neg, div_eq_mul_inv]

section WithFundamental

variable (hfund : Int.IsFundamentalDiscr (-d : ℤ))
include hfund

/-! ### The reduced-form decomposition of `ζ_K(s)` and `ζ_K(s) / ζ(2s)` -/

private theorem isPrimitive_of_mem_reducedForms {f : BinaryQuadraticForm ℤ}
    (hf : f ∈ reducedForms d) : f.IsPrimitive := by
  have hmem : f ∈ primitiveReducedForms d :=
    reducedForms_eq_primitiveReducedForms_of_isFundamentalDiscr hfund ▸ hf
  exact ((mem_primitiveReducedForms (NeZero.ne d)).mp hmem).2.2

/-- The reduced forms of a fundamental discriminant `-d` index the ray classes of `Modulus.one`
for `ℚ(√(-d))` via `f ↦ [I_f]⁻¹`. -/
private theorem reducedForms_to_rayClass_bijective :
    let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
    Function.Bijective fun f : reducedForms d ↦
      oneEquivClassGroup.symm (ClassGroup.mk K (formIdealUnits d hfund f.val
        ((mem_reducedForms (NeZero.ne d)).mp f.property).1
        (isPrimitive_of_mem_reducedForms d hfund f.property)))⁻¹ := by
  intro K
  have hO := (QuadraticOrder.numberFieldOrder_eq_maximal_iff (-d : ℤ)
    hfund.emod_four_eq_zero_or_one).mpr hfund
  let g : primitiveReducedForms d → RayClassGroup (Modulus.one K) := fun f ↦
    oneEquivClassGroup.symm ((maximalOrderPicEquiv K)
      (hO ▸ BinaryQuadraticForm.picClass (-d : ℤ) hfund.emod_four_eq_zero_or_one
        ⟨f.val, inf_le_right (a := BinaryQuadraticForm.posDef d)
          (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
            f.property)⟩))⁻¹
  have htr : ∀ (O : NumberFieldOrder K) (e : O = maximalNumberFieldOrder K),
      Function.Bijective fun c : Pic O ↦ (e ▸ c : Pic (maximalNumberFieldOrder K)) := by
    rintro O rfl; exact Function.bijective_id
  have hg_bij : Function.Bijective g :=
    (oneEquivClassGroup.symm.bijective.comp (Equiv.inv _).bijective).comp
      ((maximalOrderPicEquiv K).bijective.comp ((htr _ hO).comp
        (BinaryQuadraticForm.picClass_primitiveReducedForms_bijective d
          hfund.emod_four_eq_zero_or_one)))
  let e_red : reducedForms d ≃ primitiveReducedForms d := Equiv.subtypeEquivRight fun f ↦ by
    rw [reducedForms_eq_primitiveReducedForms_of_isFundamentalDiscr hfund]
  have htr_mk (O : NumberFieldOrder K) (e : O = maximalNumberFieldOrder K)
      (I : O.invertibleProperFractionalIdeals) :
      maximalOrderPicEquiv K (e ▸ O.mkPic I) = ClassGroup.mk K
        ((e.symm ▸ maximalOrderUnitsEquiv K :
          O.invertibleProperFractionalIdeals ≃* (FractionalIdeal (𝓞 K)⁰ K)ˣ) I) := by
    subst O; exact maximalOrderPicEquiv_mkPic I
  have hmem_tr (O : NumberFieldOrder K) (e : O = maximalNumberFieldOrder K)
      (I : O.invertibleProperFractionalIdeals) (x : K) :
      x ∈ ((e.symm ▸ maximalOrderUnitsEquiv K :
          O.invertibleProperFractionalIdeals ≃* (FractionalIdeal (𝓞 K)⁰ K)ˣ) I :
            FractionalIdeal (𝓞 K)⁰ K) ↔ x ∈ I.val := by
    subst O; rw [coe_maximalOrderUnitsEquiv]; exact mem_maximalOrderFractionalIdealEquiv (K := K)
  rw [show (fun f : reducedForms d ↦
      oneEquivClassGroup.symm (ClassGroup.mk K (formIdealUnits d hfund f.val
        ((mem_reducedForms (NeZero.ne d)).mp f.property).1
        (isPrimitive_of_mem_reducedForms d hfund f.property)))⁻¹) = g ∘ e_red from
    funext fun f ↦ by
      dsimp only [Function.comp_apply, g, e_red]
      rw [BinaryQuadraticForm.picClass_def, htr_mk _ hO _]; congr 3; apply Units.ext; ext x
      rw [mem_formIdealUnits_iff, hmem_tr _ hO _,
        BinaryQuadraticForm.coe_invertibleFractionalIdeal]; exact Iff.rfl]
  exact hg_bij.comp e_red.bijective

/-- **Reduced-form decomposition of `ζ_K(s)`** for `K = ℚ(√(-d))`, `-d` fundamental, `d > 4`, and
`Re s > 1`. -/
theorem dedekindZeta_eq_sum_reducedForms (hd : 4 < d) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) s =
      ∑ f ∈ reducedForms d,
        ((f.a : ℂ) ^ (-s) * riemannZeta (2 * s) +
          ∑' p : ℤ × ℕ, (f.eval p.1 (p.2 + 1) : ℂ) ^ (-s)) := by
  let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
  have : Fintype (RayClassGroup (Modulus.one K)) :=
    Fintype.ofEquiv _ (oneEquivClassGroup (K := K)).symm.toEquiv
  rw [← sum_LSeries_rayClassCoeff_one (K := K) hs,
    ← Fintype.sum_bijective _ (reducedForms_to_rayClass_bijective d hfund) _ _ (fun _ ↦ rfl),
    ← Finset.sum_coe_sort (reducedForms d)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have ⟨hdisc, _⟩ := (mem_reducedForms (NeZero.ne d)).mp f.property
  have ha : 0 < f.val.a := a_pos_of_mem_reducedForms f.property
  have hp : f.val.IsPrimitive := isPrimitive_of_mem_reducedForms d hfund f.property
  rw [LSeries_rayClassCoeff_eq_inv_card_units_mul_tsum_eval d hfund f.val hdisc hp ha hs]
  have hw : Nat.card (𝓞 K)ˣ = 2 := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr
      (QuadraticAlgebra.finrank_eq_two _ _),
      QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hfund]
    split_ifs <;> omega
  rw [hw, Nat.cast_ofNat]
  exact half_tsum_eval_eq_axial_add_nonaxial ha hs
    (summable_norm_eval_cpow_neg d hfund f.val hdisc hp ha hs).of_norm

/-- Summability of the primitive nonaxial Epstein series of a reduced form. -/
private theorem summable_norm_nonaxial_cpow_neg (f : BinaryQuadraticForm ℤ)
    (hf : f ∈ reducedForms d) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : ℤ × ℕ ↦ ‖(f.eval p.1 (p.2 + 1) : ℂ) ^ (-s)‖ := by
  have hdisc := ((mem_reducedForms (NeZero.ne d)).mp hf).1
  have ha := a_pos_of_mem_reducedForms hf
  have hp := isPrimitive_of_mem_reducedForms d hfund hf
  have h := summable_norm_eval_cpow_neg d hfund f hdisc hp ha hs
  exact Summable.comp_injective h
    (i := fun p : ℤ × ℕ ↦
      (⟨(p.1, (p.2 + 1 : ℤ)), fun h0 ↦ by
        have := congrArg Prod.snd h0; dsimp at this; omega⟩ : {v : ℤ × ℤ // v ≠ 0}))
    fun p₁ p₂ heq ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val heq)
      exact Prod.ext h1 (Int.ofNat.inj (add_right_cancel h2))

/-- The Dirichlet series of the primitive nonaxial counts of a reduced form sums to its primitive
nonaxial Epstein series. -/
private theorem LSeriesHasSum_nonaxial_ncard (f : BinaryQuadraticForm ℤ)
    (hf : f ∈ reducedForms d) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum
      (fun n ↦ ({p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = n}.ncard : ℂ)) s
      (∑' q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1},
        (f.eval q.val.1 (q.val.2 + 1) : ℂ) ^ (-s)) := by
  have hsum_q : Summable fun q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1} ↦
      (f.eval q.val.1 (q.val.2 + 1) : ℂ) ^ (-s) :=
    ((summable_norm_nonaxial_cpow_neg d hfund f hf hs).comp_injective Subtype.val_injective).of_norm
  exact (hsum_q.hasSum.tsum_fiberwise
    (fun q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1} ↦
      (f.eval q.val.1 (q.val.2 + 1)).toNat)).congr_fun
    fun n ↦ (fiber_tsum_nonaxial_eq_term d hf s n).symm

/-- The Dirichlet series of the single-form coefficient sequence sums to its axial plus primitive
nonaxial terms. -/
private theorem LSeriesHasSum_formCoeff (f : BinaryQuadraticForm ℤ)
    (hf : f ∈ reducedForms d) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum
      (fun n ↦ (((if f.a = n then 1 else 0) +
        {p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = n}.ncard : ℕ) : ℂ)) s
      ((f.a : ℂ) ^ (-s) +
        ∑' q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1},
          (f.eval q.val.1 (q.val.2 + 1) : ℂ) ^ (-s)) := by
  have ha : 0 < f.a := a_pos_of_mem_reducedForms hf
  have hax_has : LSeriesHasSum (fun n ↦ (if f.a = n then (1 : ℂ) else 0)) s ((f.a : ℂ) ^ (-s)) := by
    rw [LSeriesHasSum]
    have hsingle : LSeries.term (fun n ↦ if f.a = n then (1 : ℂ) else 0) s =
        Pi.single f.a.toNat ((f.a : ℂ) ^ (-s)) := by
      funext n
      by_cases hn : n = f.a.toNat
      · subst hn
        have hna : f.a.toNat ≠ 0 := by omega
        have hcast : ((f.a.toNat : ℕ) : ℂ) = (f.a : ℂ) := by
          exact_mod_cast Int.toNat_of_nonneg ha.le
        simp [Pi.single_eq_same, LSeries.term_of_ne_zero hna, Int.toNat_of_nonneg ha.le,
          Complex.cpow_neg, hcast]
      · have hne : ¬ f.a = n := fun h ↦ hn (by omega)
        simp [Pi.single_eq_of_ne hn, LSeries.term_def, hne]
    rw [hsingle]
    exact hasSum_pi_single _ _
  have hadd := hax_has.add (LSeriesHasSum_nonaxial_ncard d hfund f hf hs)
  refine hadd.congr_fun fun n ↦ ?_
  simp only [LSeries.term_def, Pi.add_apply]
  split_ifs <;> simp [add_div]

/-- The Dirichlet series of `reducedFormCoeff d` equals the reduced-form sum of axial and
primitive nonaxial terms on `Re s > 1`. -/
theorem LSeries_reducedFormCoeff_eq_sum_reducedForms {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (reducedFormCoeff d n : ℂ)) s =
      ∑ f ∈ reducedForms d,
        ((f.a : ℂ) ^ (-s) +
          ∑' q : {q : ℤ × ℕ // Int.gcd q.1 (q.2 + 1) = 1},
            (f.eval q.val.1 (q.val.2 + 1) : ℂ) ^ (-s)) := by
  have hfun : (fun n : ℕ ↦ (reducedFormCoeff d n : ℂ)) =
      ∑ f ∈ reducedForms d, fun n : ℕ ↦ (((if f.a = n then 1 else 0) +
        {p : ℤ × ℕ | Int.gcd p.1 (p.2 + 1) = 1 ∧ f.eval p.1 (p.2 + 1) = n}.ncard : ℕ) : ℂ) := by
    funext n
    rw [reducedFormCoeff_eq_sum_ncard, Nat.cast_sum, Finset.sum_apply]
  rw [hfun, LSeries_sum fun f hf ↦ (LSeriesHasSum_formCoeff d hfund f hf hs).LSeriesSummable]
  exact Finset.sum_congr rfl fun f hf ↦ (LSeriesHasSum_formCoeff d hfund f hf hs).LSeries_eq

/-- **Reduced-form factorization of `ζ_K(s)`** for `K = ℚ(√(-d))`, `-d` fundamental, `d > 4`,
and `Re s > 1`: `ζ_K(s) = ζ(2s) · L(reducedFormCoeff d, s)`. -/
theorem dedekindZeta_eq_riemannZeta_two_mul_LSeries_reducedFormCoeff (hd : 4 < d)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) s =
      riemannZeta (2 * s) * LSeries (fun n ↦ (reducedFormCoeff d n : ℂ)) s := by
  rw [dedekindZeta_eq_sum_reducedForms d hfund hd hs,
    LSeries_reducedFormCoeff_eq_sum_reducedForms d hfund hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [tsum_nonaxial_eq_riemannZeta_two_mul hs (summable_norm_nonaxial_cpow_neg d hfund f hf hs)]
  ring

/-- **Reduced-form decomposition of `ζ_K(s) / ζ(2s)`** for `K = ℚ(√(-d))`, `-d` fundamental,
`d > 4`, and `Re s > 1`. -/
theorem dedekindZeta_div_riemannZeta_two_mul_eq_LSeries_reducedFormCoeff (hd : 4 < d)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) s / riemannZeta (2 * s) =
      LSeries (fun n ↦ (reducedFormCoeff d n : ℂ)) s := by
  have hζ : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  rw [dedekindZeta_eq_riemannZeta_two_mul_LSeries_reducedFormCoeff d hfund hd hs,
    mul_div_cancel_left₀ _ hζ]

end WithFundamental

end Epstein

/-! ### Arbitrary imaginary quadratic fields and the Euler product -/

section ArbitraryField

variable {K : Type*} [Field K] [NumberField K]

/-- Transport `dedekindZeta` across equal rational parameters of `QuadraticAlgebra`. -/
private theorem dedekindZeta_quadraticAlgebra_congr {a b : ℚ} (h : a = b)
    [Fact (¬ IsSquare a)] [Fact (¬ IsSquare b)] (s : ℂ) :
    dedekindZeta (QuadraticAlgebra ℚ a 0) s = dedekindZeta (QuadraticAlgebra ℚ b 0) s := by
  subst h; rfl

/-- Transport from an arbitrary imaginary quadratic field `K` to `ℚ(√(-|disc K|))`. -/
private theorem dedekindZeta_eq_quadModel (hK : finrank ℚ K = 2) (hD : discr K < 0) (s : ℂ) :
    let d := (discr K).natAbs
    dedekindZeta K s = dedekindZeta (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) s := by
  intro d
  have hdiscr : (-d : ℤ) = discr K := by
    rw [Int.natCast_natAbs, abs_of_neg hD, neg_neg]
  have hdiscrQ : ((discr K : ℤ) : ℚ) = ((-d : ℤ) : ℚ) := by exact_mod_cast hdiscr.symm
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have _ : Fact (¬ IsSquare (discr K)) := ⟨NumberField.QuadraticField.not_isSquare_discr K⟩
  have hnsQ : Fact (¬ IsSquare ((discr K : ℤ) : ℚ)) := by
    refine ⟨fun ⟨r, hr⟩ ↦ ?_⟩
    have : ((discr K : ℤ) : ℚ) < 0 := by exact_mod_cast hD
    nlinarith
  have hnsd : Fact (¬ IsSquare ((-d : ℤ) : ℚ)) := hdiscrQ ▸ hnsQ
  obtain ⟨e⟩ := NumberField.QuadraticField.nonempty_algEquiv_quadraticAlgebra_discr K
  exact (congrFun e.toRingEquiv.dedekindZeta_eq s).trans
    (dedekindZeta_quadraticAlgebra_congr hdiscrQ s)

/-- **Reduced-form decomposition of `ζ_K(s)` for any imaginary quadratic field with
`|disc K| > 4`.** -/
theorem dedekindZeta_eq_sum_reducedForms_of_finrank_eq_two (hK : finrank ℚ K = 2)
    (hD : discr K < 0) (hd : 4 < (discr K).natAbs) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      ∑ f ∈ reducedForms (discr K).natAbs,
        ((f.a : ℂ) ^ (-s) * riemannZeta (2 * s) +
          ∑' p : ℤ × ℕ, (f.eval p.1 (p.2 + 1) : ℂ) ^ (-s)) := by
  set d := (discr K).natAbs
  have : NeZero d := ⟨by omega⟩
  have hdiscr : (-d : ℤ) = discr K := by rw [Int.natCast_natAbs, abs_of_neg hD, neg_neg]
  have hfund : Int.IsFundamentalDiscr (-d : ℤ) :=
    hdiscr ▸ @NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩
  rw [dedekindZeta_eq_quadModel hK hD s]
  exact dedekindZeta_eq_sum_reducedForms d hfund hd hs

/-- **Reduced-form decomposition of `ζ_K(s) / ζ(2s)` for any imaginary quadratic field with
`|disc K| > 4`.** -/
theorem dedekindZeta_div_riemannZeta_two_mul_eq_LSeries_of_finrank_eq_two (hK : finrank ℚ K = 2)
    (hD : discr K < 0) (hd : 4 < (discr K).natAbs) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s / riemannZeta (2 * s) =
      LSeries (fun n ↦ (reducedFormCoeff (discr K).natAbs n : ℂ)) s := by
  set d := (discr K).natAbs
  have : NeZero d := ⟨by omega⟩
  have hdiscr : (-d : ℤ) = discr K := by rw [Int.natCast_natAbs, abs_of_neg hD, neg_neg]
  have hfund : Int.IsFundamentalDiscr (-d : ℤ) :=
    hdiscr ▸ @NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩
  rw [dedekindZeta_eq_quadModel hK hD s]
  exact dedekindZeta_div_riemannZeta_two_mul_eq_LSeries_reducedFormCoeff d hfund hd hs

/-- Helper: Euler product of `ζ(s) L(s, χ) / ζ(2s)` for any Dirichlet character `χ` on
`Re s > 1`. -/
private theorem eulerProduct_riemannZeta_mul_LFunction_div {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
      (1 + (p : ℂ) ^ (-s)) / (1 - χ p * (p : ℂ) ^ (-s)))
      (riemannZeta s * DirichletCharacter.LFunction χ s / riemannZeta (2 * s)) := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hζ2_ne : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs2.le
  have hL := DirichletCharacter.LSeries_eulerProduct_hasProd χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at hL
  have hprod := ((riemannZeta_eulerProduct_hasProd hs).mul hL).div₀
    (riemannZeta_eulerProduct_hasProd hs2) hζ2_ne
  refine hprod.congr_fun fun p ↦ ?_
  have hp_pos : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hp_ne : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hp_norm : ‖(p.val : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_pos (by simp; linarith)
  have hne : 1 - (p.val : ℂ) ^ (-s) ≠ 0 := fun h ↦ by
    have : ‖(p.val : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
    linarith
  have hsq : (p.val : ℂ) ^ (-(2 * s)) = ((p.val : ℂ) ^ (-s)) ^ 2 := by
    rw [sq, ← Complex.cpow_add _ _ hp_ne]; congr 1; ring
  rw [hsq, show 1 - ((p.val : ℂ) ^ (-s)) ^ 2 =
      (1 - (p.val : ℂ) ^ (-s)) * (1 + (p.val : ℂ) ^ (-s)) by ring, div_inv_eq_mul]
  field_simp [hne]

/-- **Euler product of `ζ_K(s) / ζ(2s)`** for any quadratic field `K` and `Re s > 1`:
`∏_p (1 + p^(-s)) / (1 - χ(p) p^(-s)) = ζ_K(s) / ζ(2s)`. At ramified primes `p ∣ disc K`,
`χ(p) = 0` and the factor is `1 + p^(-s)`. -/
theorem dedekindZeta_div_riemannZeta_two_mul_eulerProduct_hasProd (hK : finrank ℚ K = 2)
    {s : ℂ} (hs : 1 < s.re) :
    let χ : DirichletCharacter ℂ (discr K).natAbs :=
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (discr K)
        (@NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)
    HasProd (fun p : Nat.Primes ↦
      (1 + (p : ℂ) ^ (-s)) / (1 - χ p * (p : ℂ) ^ (-s)))
      (dedekindZeta K s / riemannZeta (2 * s)) := by
  have : NeZero (discr K).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr
      (@NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩).ne_zero⟩
  rw [TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction hK hs]
  exact eulerProduct_riemannZeta_mul_LFunction_div _ hs

/-- `tprod` form of `dedekindZeta_div_riemannZeta_two_mul_eulerProduct_hasProd`. -/
theorem dedekindZeta_div_riemannZeta_two_mul_eulerProduct_tprod (hK : finrank ℚ K = 2)
    {s : ℂ} (hs : 1 < s.re) :
    let χ : DirichletCharacter ℂ (discr K).natAbs :=
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (discr K)
        (@NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)
    ∏' p : Nat.Primes, (1 + (p : ℂ) ^ (-s)) / (1 - χ p * (p : ℂ) ^ (-s)) =
      dedekindZeta K s / riemannZeta (2 * s) :=
  (dedekindZeta_div_riemannZeta_two_mul_eulerProduct_hasProd hK hs).tprod_eq

/-- **Small-coefficient sum bound.** For any imaginary quadratic field `K` with `d = |disc K| > 4`,
`∑_{n ≤ √d / 2} ν_n ≤ h(K)`. -/
theorem sum_reducedFormCoeff_le_classNumber (hK : finrank ℚ K = 2) (hD : discr K < 0)
    (hd : 4 < (discr K).natAbs) :
    ∑ n ∈ range (⌊√((discr K).natAbs : ℝ) / 2⌋₊ + 1),
      reducedFormCoeff (discr K).natAbs n ≤ classNumber K := by
  set d := (discr K).natAbs
  have : NeZero d := ⟨by omega⟩
  have hdiscr : (-d : ℤ) = discr K := by rw [Int.natCast_natAbs, abs_of_neg hD, neg_neg]
  have hfund : Int.IsFundamentalDiscr (-d : ℤ) :=
    hdiscr ▸ @NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩
  rw [BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdiscr.symm,
    ← reducedForms_eq_primitiveReducedForms_of_isFundamentalDiscr hfund]
  exact sum_reducedFormCoeff_le_card_reducedForms hfund hd

end ArbitraryField

end TauCeti.LFunctions

/-! ### Checks at `d = 23`

The reduced forms of discriminant `-23` are `(1, 1, 6)`, `(2, 1, 3)` and `(2, -1, 3)`, giving
`ν₁ = 1`, `ν₂ = 2`, and `∑_{n ≤ √23 / 2} ν_n = ν₁ + ν₂ = 3 = h(ℚ(√(-23)))`.
-/

section Checks

example : TauCeti.reducedFormCoeff 23 1 = 1 := by decide +kernel
example : TauCeti.reducedFormCoeff 23 2 = 2 := by decide +kernel

example : ∑ n ∈ Finset.range (⌊√(23 : ℝ) / 2⌋₊ + 1), TauCeti.reducedFormCoeff 23 n = 3 := by
  have hf : ⌊√(23 : ℝ) / 2⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · have : (4 : ℝ) ≤ √(23 : ℝ) := by
        rw [show (4 : ℝ) = √(4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    · have : √(23 : ℝ) < 6 := by
        rw [show (6 : ℝ) = √(6 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
  rw [hf]
  decide +kernel

end Checks
