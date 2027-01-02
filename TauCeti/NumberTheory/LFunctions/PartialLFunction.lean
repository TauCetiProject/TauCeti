/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.PolynomialRoots
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting

/-!
# Partial L-functions of pure Frobenius-polynomial data

Let `F` be a number field, `S` a set of finite places of `F`, and `Q_v ∈ ℂ[X]` a monic polynomial
of degree `n` for every finite place `v ∉ S`. For a compatible system `ℛ` of `n`-dimensional
`λ`-adic representations of the absolute Galois group of `F`, with coefficients in a number field
`M` and an embedding `ι : M → ℂ`, these are the images under `ι` of the characteristic polynomials
of Frobenius at the places `v ∉ S` of good reduction. Following Barnet-Lamb, Gee, Geraghty and
Taylor, the **partial L-function** is the Euler product

`L^S(s) = ∏_{v ∉ S} q_v ^ (n s) / Q_v(q_v ^ s)`, `q_v = N(v)`

(`TauCeti.LFunctions.partialLFunction`). If `Q_v = ∏_i (X - α_{v,i})`, the factor at `v` is
`∏_i (1 - α_{v,i} q_v ^ (-s))⁻¹`; for `n = 1` this is the Euler factor of
`TauCeti.primeEulerProduct` (`TauCeti.LFunctions.partialLFunction_one_X_sub_C`).

The system is *pure of weight `w`* when every root of every `Q_v` has absolute value `q_v ^ (w/2)`.
Only the upper bound `|α_{v,i}| ≤ q_v ^ (w/2)` is used here. Under it, for `Re s > 1 + w/2` each
ratio `α_{v,i} q_v ^ (-s)` has modulus at most `q_v ^ (-(Re s - w/2)) ≤ 1/2`, and these moduli are
summable over `v` because `∑_v q_v ^ (-σ)` converges for `σ > 1`. Consequently on the half-plane
`Re s > 1 + w/2`:

* the Euler product converges unconditionally (`TauCeti.LFunctions.hasProd_partialLFunction`), to
  the exponential of the convergent sum `∑_v ∑_i -log (1 - α_{v,i} q_v ^ (-s))` of principal
  logarithms (`TauCeti.LFunctions.partialLFunction_eq_exp`);
* in particular it does not vanish (`TauCeti.LFunctions.partialLFunction_ne_zero`);
* it is holomorphic (`TauCeti.LFunctions.differentiableOn_partialLFunction`), hence analytic
  (`TauCeti.LFunctions.analyticOnNhd_partialLFunction`), since the sum of the logarithms
  converges uniformly on every smaller half-plane `Re s > σ` with `σ > 1 + w/2`.

The weight `w` is any real number; pure data of integral weight are the case of interest. The
bound `1 + w/2` cannot be lowered in general: for `F = ℚ`, `n = 1`, `S = ∅` and `Q_p = X - 1`,
which is pure of weight `0`, the partial L-function is the Riemann zeta function, whose Euler
product diverges at `s = 1`.

The definition takes the polynomials as a family of complex polynomials indexed by all finite
places; only their values off `S` enter (`TauCeti.LFunctions.partialLFunction_congr`). A compatible
system supplies this family after applying `ι` to its Frobenius polynomials.

## Main definitions

* `TauCeti.LFunctions.partialLFunction n Q S s`: the Euler product `∏_{v ∉ S} q_v^{ns}/Q_v(q_v^s)`.

## Main results

* `TauCeti.LFunctions.hasProd_partialLFunction`: unconditional convergence on `Re s > 1 + w/2`.
* `TauCeti.LFunctions.partialLFunction_eq_exp`: the product is the exponential of the sum of the
  logarithms of its factors.
* `TauCeti.LFunctions.partialLFunction_ne_zero`: nonvanishing on `Re s > 1 + w/2`.
* `TauCeti.LFunctions.differentiableOn_partialLFunction` and
  `TauCeti.LFunctions.analyticOnNhd_partialLFunction`: holomorphy on `Re s > 1 + w/2`.
* `TauCeti.LFunctions.partialLFunction_congr`: the partial L-function depends only on the
  polynomials `Q_v` with `v ∉ S`.
* `TauCeti.LFunctions.partialLFunction_C_mul_comp_C_mul_X`: dividing the roots of every `Q_v`
  by `q_v ^ k` shifts the partial L-function by `k`.
* `TauCeti.LFunctions.partialLFunction_prod_X_sub_C`: for `Q_v = ∏_j (X - α v j)` the partial
  L-function is `∏_{v ∉ S} ∏_j (1 - α v j q_v ^ (-s))⁻¹`.
* `TauCeti.LFunctions.partialLFunction_one_X_sub_C`: in rank one, `Q_v = X - a_v` gives
  `TauCeti.primeEulerProduct` of the coefficients `a_v`, set to zero on `S`; for a completely
  multiplicative `χ` with `|χ| ≤ 1` and `a_v = χ(v)`, `S = ∅`, this is the Dirichlet series
  `∑_I χ(I) N(I) ^ (-s)` (`TauCeti.LFunctions.hasSum_partialLFunction_one_X_sub_C`).

## Provenance

The convergence argument (the bounds for the local factors, the exponential form and the
nonvanishing) is adapted from the rank-one case `TauCeti.primeEulerProduct` in
`TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients`, which is itself
adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), file `src/Lib/ClassField/HeckeL/EulerProduct.lean`.

## References

* T. Barnet-Lamb, T. Gee, D. Geraghty and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. 179 (2014), §5.1 (arXiv:1010.2561v4, pp. 63–64).
-/

public section

open Complex Polynomial IsDedekindDomain NumberField Topology
open scoped nonZeroDivisors

namespace TauCeti.LFunctions

variable {F : Type*} [Field F] [NumberField F]

/-- The **partial L-function** `L^S(s) = ∏_{v ∉ S} q_v ^ (n s) / Q_v(q_v ^ s)` of a family `Q` of
complex polynomials indexed by the finite places of a number field, with `q_v = N(v)` the absolute
norm of `v`. The factor at `v` is written `(q_v ^ s) ^ n / Q_v(q_v ^ s)`.

For monic `Q_v` of degree `n` whose roots have absolute value at most `q_v ^ (w/2)`, the product
converges on `Re s > 1 + w/2` (`TauCeti.LFunctions.hasProd_partialLFunction`); elsewhere `tprod`
may take its junk value `1`. -/
noncomputable def partialLFunction (n : ℕ) (Q : HeightOneSpectrum (𝓞 F) → ℂ[X])
    (S : Set (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  ∏' v : ↥Sᶜ, ((Ideal.absNorm v.val.asIdeal : ℂ) ^ s) ^ n /
    (Q v).eval ((Ideal.absNorm v.val.asIdeal : ℂ) ^ s)

/-- The defining formula of `TauCeti.LFunctions.partialLFunction`. -/
theorem partialLFunction_def (n : ℕ) (Q : HeightOneSpectrum (𝓞 F) → ℂ[X])
    (S : Set (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    partialLFunction n Q S s = ∏' v : ↥Sᶜ, ((Ideal.absNorm v.val.asIdeal : ℂ) ^ s) ^ n /
      (Q v).eval ((Ideal.absNorm v.val.asIdeal : ℂ) ^ s) := by
  rw [partialLFunction]

/-- **Only the polynomials off `S` matter**: two families that agree at every `v ∉ S` have the same
partial L-function. -/
theorem partialLFunction_congr (n : ℕ) {Q Q' : HeightOneSpectrum (𝓞 F) → ℂ[X]}
    {S : Set (HeightOneSpectrum (𝓞 F))} (h : ∀ v ∉ S, Q v = Q' v) :
    partialLFunction n Q S = partialLFunction n Q' S := by
  funext s
  rw [partialLFunction_def, partialLFunction_def]
  exact tprod_congr fun v ↦ by rw [h v v.property]

/-! ### Twisting by powers of the norm -/

/-- **Shifting the variable.** Dividing every root of `Q_v` by `q_v ^ k`, that is replacing `Q_v`
by `q_v ^ (-n k) Q_v(q_v ^ k X)`, shifts the partial L-function by `k`:
`L^S(Q', s) = L^S(Q, s + k)`. This holds for every `s`, with no convergence hypothesis. For
`Q_v = X - 1` and `k = 1` it gives `Q'_v = X - q_v⁻¹`, the polynomial of the cyclotomic character
in the geometric normalization, whose partial L-function is `ζ^S(s + 1)`. -/
theorem partialLFunction_C_mul_comp_C_mul_X (n : ℕ) (Q : HeightOneSpectrum (𝓞 F) → ℂ[X])
    (S : Set (HeightOneSpectrum (𝓞 F))) (k s : ℂ) :
    partialLFunction n (fun v ↦ C (((Ideal.absNorm v.asIdeal : ℂ) ^ k) ^ n)⁻¹ *
        (Q v).comp (C ((Ideal.absNorm v.asIdeal : ℂ) ^ k) * X)) S s =
      partialLFunction n Q S (s + k) := by
  rw [partialLFunction_def, partialLFunction_def, add_comm s k]
  refine tprod_congr fun v ↦ ?_
  simp only [eval_mul, eval_C, eval_comp, eval_X, cpow_add _ _ v.val.natCast_absNorm_ne_zero,
    div_mul_eq_div_div_swap, div_inv_eq_mul]
  ring

/-! ### Polynomials with given roots -/

/-- For the monic polynomials `Q_v = ∏_j (X - α v j)` with roots `α v j`, the partial L-function is
the Euler product `∏_{v ∉ S} ∏_j (1 - α v j q_v ^ (-s))⁻¹`. This holds for every `s`, with no
convergence hypothesis. -/
theorem partialLFunction_prod_X_sub_C {ι : Type*} [Fintype ι]
    (α : HeightOneSpectrum (𝓞 F) → ι → ℂ) (S : Set (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    partialLFunction (Fintype.card ι) (fun v ↦ ∏ j, (X - C (α v j))) S s =
      ∏' v : ↥Sᶜ, (∏ j, (1 - α v j * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)))⁻¹ := by
  rw [partialLFunction_def]
  refine tprod_congr fun v ↦ ?_
  have hq := v.val.natCast_absNorm_cpow_ne_zero s
  rw [eval_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [eval_sub, eval_X, eval_C, cpow_neg, ← div_eq_mul_inv, one_sub_div hq, inv_div]

/-! ### Rank one -/

/-- **Rank one.** For the linear polynomials `Q_v = X - a_v`, the partial L-function is the Euler
product `TauCeti.primeEulerProduct` of the coefficients `a_v`, set to zero at the places of `S`:
both are `∏_{v ∉ S} (1 - a_v q_v ^ (-s))⁻¹`. This holds for every `s`, with no convergence
hypothesis. -/
theorem partialLFunction_one_X_sub_C (a : HeightOneSpectrum (𝓞 F) → ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    partialLFunction 1 (fun v ↦ X - C (a v)) S s = primeEulerProduct (Sᶜ.indicator a) s := by
  rw [partialLFunction_def, primeEulerProduct_def]
  refine (tprod_subtype Sᶜ fun v ↦ ((Ideal.absNorm v.asIdeal : ℂ) ^ s) ^ 1 /
    (X - C (a v)).eval ((Ideal.absNorm v.asIdeal : ℂ) ^ s)).trans (tprod_congr fun v ↦ ?_)
  by_cases hv : v ∈ Sᶜ
  · rw [Set.mulIndicator_of_mem hv, Set.indicator_of_mem hv, pow_one, eval_sub, eval_X, eval_C,
      one_sub_div (v.natCast_absNorm_cpow_ne_zero s), inv_div]
  · rw [Set.mulIndicator_of_notMem hv, Set.indicator_of_notMem hv, zero_div, sub_zero, inv_one]

/-- **Rank one, as a Dirichlet series.** For a completely multiplicative `χ` on the ideals of
`𝓞 F` with `|χ| ≤ 1`, the linear polynomials `Q_v = X - χ(v)` have partial L-function, with `S`
empty, equal to `∑_I χ(I) N(I) ^ (-s)` over the nonzero ideals `I`, for `Re s > 1`. For `χ = 1`
on the nonzero ideals this is the Dedekind zeta function of `F`. -/
theorem hasSum_partialLFunction_one_X_sub_C (χ : Ideal (𝓞 F) →*₀ ℂ) (hχ : ∀ I, ‖χ I‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : (Ideal (𝓞 F))⁰ ↦ χ I / (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ s)
      (partialLFunction 1 (fun v ↦ X - C (χ v.asIdeal)) ∅ s) := by
  rw [partialLFunction_one_X_sub_C, Set.compl_empty, Set.indicator_univ]
  exact hasSum_primeEulerProduct χ hχ hs

/-! ### Convergence -/

section Convergence

variable {n : ℕ} {Q : HeightOneSpectrum (𝓞 F) → ℂ[X]} {S : Set (HeightOneSpectrum (𝓞 F))}
  {w σ : ℝ} {s : ℂ}

/-- The logarithm of the factor at `v ∉ S`, a sum over the `n` roots of `Q_v`, has modulus at most
`n · 3/2 q_v ^ (-(σ - w/2))` for `1 + w/2 ≤ σ ≤ Re s`. -/
private theorem norm_sum_neg_log_le (hn : ∀ v ∉ S, (Q v).natDegree = n)
    (hroots : ∀ v ∉ S, ∀ α ∈ (Q v).roots, ‖α‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (w / 2))
    (hwσ : 1 + w / 2 ≤ σ) (hσ : σ ≤ s.re) (v : ↥Sᶜ) :
    ‖((Q v).roots.map fun α ↦ -log (1 - α / (Ideal.absNorm v.val.asIdeal : ℂ) ^ s)).sum‖ ≤
      n * (3 / 2 * (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-(σ - w / 2))) := by
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _
    (3 / 2 * (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-(σ - w / 2))) fun x hx ↦ ?_).trans_eq ?_
  · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_neg_log_one_sub_div_absNorm_cpow_le (hroots v v.property α hα) (hwσ.trans hσ)
      (by linarith)
  · rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hn v v.property, nsmul_eq_mul]

/-- The bounds `n · 3/2 q_v ^ (-(σ - w/2))` are summable over `v ∉ S` for `σ > 1 + w/2`. -/
private theorem summable_bound (n : ℕ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (hσ : 1 + w / 2 < σ) :
    Summable fun v : ↥Sᶜ ↦ n * (3 / 2 * (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-(σ - w / 2))) :=
  (((summable_absNorm_rpow_primes_of_one_lt (K := F) (s := σ - w / 2) (by linarith)).subtype
    (· ∈ Sᶜ)).mul_left (3 / 2)).mul_left (n : ℝ)

/-- On `Re s > σ ≥ 1 + w/2` the logarithm of the factor at `v ∉ S` is holomorphic in `s`. -/
private theorem differentiableOn_sum_neg_log
    (hroots : ∀ v ∉ S, ∀ α ∈ (Q v).roots, ‖α‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (w / 2))
    (hwσ : 1 + w / 2 ≤ σ) (v : ↥Sᶜ) :
    DifferentiableOn ℂ (fun s : ℂ ↦
      ((Q v).roots.map fun α ↦ -log (1 - α / (Ideal.absNorm v.val.asIdeal : ℂ) ^ s)).sum)
      {s | σ < s.re} := by
  have hq : (Ideal.absNorm v.val.asIdeal : ℂ) ≠ 0 := v.val.natCast_absNorm_ne_zero
  have key : ∀ α ∈ (Q v).roots, DifferentiableOn ℂ
      (fun s : ℂ ↦ -log (1 - α / (Ideal.absNorm v.val.asIdeal : ℂ) ^ s)) {s | σ < s.re} :=
    fun α hα s hs ↦ (((differentiableAt_const _).sub ((differentiableAt_const _).div
      (differentiableAt_id.const_cpow (Or.inl hq)) (v.val.natCast_absNorm_cpow_ne_zero s))).clog
      (one_sub_div_absNorm_cpow_mem_slitPlane (hroots v v.property α hα)
        (hwσ.trans (le_of_lt hs)))).neg.differentiableWithinAt
  generalize (Q v).roots = m at key
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (key a (Multiset.mem_cons_self _ _)).add
      (ih fun α hα ↦ key α (Multiset.mem_cons_of_mem hα))

variable (hQ : ∀ v ∉ S, (Q v).Monic) (hn : ∀ v ∉ S, (Q v).natDegree = n)
  (hroots : ∀ v ∉ S, ∀ α ∈ (Q v).roots, ‖α‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (w / 2))
include hQ hn hroots

/-- **Convergence in exponential form.** Let `Q_v` be monic of degree `n` with roots of absolute
value at most `q_v ^ (w/2)` for every `v ∉ S`. For `Re s > 1 + w/2` the Euler product
`∏_{v ∉ S} q_v ^ (n s) / Q_v(q_v ^ s)` converges unconditionally to the exponential of the
convergent sum `∑_{v ∉ S} ∑_α -log (1 - α q_v ^ (-s))`, the inner sum running over the roots of
`Q_v` with multiplicity. -/
theorem hasProd_exp_tsum_sum_neg_log (hs : 1 + w / 2 < s.re) :
    HasProd (fun v : ↥Sᶜ ↦ ((Ideal.absNorm v.val.asIdeal : ℂ) ^ s) ^ n /
        (Q v).eval ((Ideal.absNorm v.val.asIdeal : ℂ) ^ s))
      (exp (∑' v : ↥Sᶜ,
        ((Q v).roots.map fun α ↦ -log (1 - α / (Ideal.absNorm v.val.asIdeal : ℂ) ^ s)).sum)) := by
  have hsum := (summable_bound n S hs).of_norm_bounded
    (norm_sum_neg_log_le hn hroots hs.le le_rfl)
  convert hsum.hasSum.cexp using 1
  funext v
  rw [Function.comp_apply, ← hn v v.property]
  exact (hQ v v.property).pow_natDegree_div_eval_eq_exp (v.val.natCast_absNorm_cpow_ne_zero s)
    fun α hα ↦ slitPlane_ne_zero
      (one_sub_div_absNorm_cpow_mem_slitPlane (hroots v v.property α hα) hs.le)

/-- **The partial L-function converges** on `Re s > 1 + w/2`, when every `Q_v` with `v ∉ S` is
monic of degree `n` with roots of absolute value at most `q_v ^ (w/2)`: the Euler product
`∏_{v ∉ S} q_v ^ (n s) / Q_v(q_v ^ s)` converges unconditionally to `L^S(s)`. -/
theorem hasProd_partialLFunction (hs : 1 + w / 2 < s.re) :
    HasProd (fun v : ↥Sᶜ ↦ ((Ideal.absNorm v.val.asIdeal : ℂ) ^ s) ^ n /
        (Q v).eval ((Ideal.absNorm v.val.asIdeal : ℂ) ^ s))
      (partialLFunction n Q S s) := by
  have h := hasProd_exp_tsum_sum_neg_log hQ hn hroots hs
  rwa [partialLFunction_def, h.tprod_eq]

/-- **The partial L-function as an exponential.** On `Re s > 1 + w/2`, under the hypotheses of
`TauCeti.LFunctions.hasProd_partialLFunction`,
`L^S(s) = exp (∑_{v ∉ S} ∑_α -log (1 - α q_v ^ (-s)))`, the inner sum running over the roots `α`
of `Q_v` with multiplicity. -/
theorem partialLFunction_eq_exp (hs : 1 + w / 2 < s.re) :
    partialLFunction n Q S s = exp (∑' v : ↥Sᶜ,
      ((Q v).roots.map fun α ↦ -log (1 - α / (Ideal.absNorm v.val.asIdeal : ℂ) ^ s)).sum) :=
  (hasProd_exp_tsum_sum_neg_log hQ hn hroots hs).tprod_eq

/-- **The partial L-function does not vanish** on `Re s > 1 + w/2`, under the hypotheses of
`TauCeti.LFunctions.hasProd_partialLFunction`. -/
theorem partialLFunction_ne_zero (hs : 1 + w / 2 < s.re) : partialLFunction n Q S s ≠ 0 := by
  rw [partialLFunction_eq_exp hQ hn hroots hs]
  exact exp_ne_zero _

/-- **The partial L-function is holomorphic** on the half-plane `Re s > 1 + w/2`, when every
`Q_v` with `v ∉ S` is monic of degree `n` with roots of absolute value at most `q_v ^ (w/2)`. -/
theorem differentiableOn_partialLFunction :
    DifferentiableOn ℂ (partialLFunction n Q S) {s | 1 + w / 2 < s.re} := by
  intro s₀ hs₀
  obtain ⟨σ, hσ, hσs₀⟩ := exists_between (show 1 + w / 2 < s₀.re from hs₀)
  have hV : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const continuous_re
  -- On `Re s > σ` the sum of the logarithms converges uniformly, so it is holomorphic there.
  have hG := differentiableOn_tsum_of_summable_norm (summable_bound n S hσ)
    (differentiableOn_sum_neg_log hroots hσ.le) hV
    fun v s hs ↦ norm_sum_neg_log_le hn hroots hσ.le (le_of_lt hs) v
  refine ((hG.differentiableAt (hV.mem_nhds hσs₀)).cexp.congr_of_eventuallyEq
    ?_).differentiableWithinAt
  exact Filter.eventually_of_mem (hV.mem_nhds hσs₀) fun s hs ↦
    partialLFunction_eq_exp hQ hn hroots (hσ.trans hs)

/-- **The partial L-function is analytic** on the half-plane `Re s > 1 + w/2`, under the
hypotheses of `TauCeti.LFunctions.differentiableOn_partialLFunction`. -/
theorem analyticOnNhd_partialLFunction :
    AnalyticOnNhd ℂ (partialLFunction n Q S) {s | 1 + w / 2 < s.re} :=
  (differentiableOn_partialLFunction hQ hn hroots).analyticOnNhd
    (isOpen_lt continuous_const continuous_re)

end Convergence

end TauCeti.LFunctions
