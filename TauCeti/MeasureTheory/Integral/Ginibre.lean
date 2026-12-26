/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Ginibre's inequality

Let `u : ι → Ω → ℝ` be finitely many functions on a measure space whose monomials
`∏ᵢ uᵢ ^ mᵢ` are integrable with nonnegative integrals. Then every polynomial with nonnegative
coefficients in the `uᵢ`, that is every element of `Algebra.adjoin ℝ≥0 (Set.range u)`, has a
nonnegative integral, and so does `f exp g` for two such polynomials `f` and `g`, as soon as
`f exp |g|` is integrable, by expanding the exponential into its power series. Correlation
inequalities of lattice spin systems are of this form: for Griffiths' first inequality the `uᵢ`
are the spins, and for the second the sums and differences of the spins of two independent copies
of the system (Ginibre's duplication).

For a measure `ρ` on `ℝ` invariant under `t ↦ -t`, the monomials needed in the second case have
nonnegative integrals by **Ginibre's lemma**: `∫∫ (s + t) ^ m (s - t) ^ n dρ(s) dρ(t) ≥ 0`, and,
over products, `∫∫ ∏ₓ (φₓ + φ'ₓ) ^ aₓ (φₓ - φ'ₓ) ^ bₓ dρ^{⊗V}(φ) dρ^{⊗V}(φ') ≥ 0`.

## Main declarations

* `MeasureTheory.integral_nonneg_of_mem_adjoin`: a polynomial with nonnegative coefficients in
  functions with integrable monomials of nonnegative integral has a nonnegative integral.
* `MeasureTheory.integral_mul_exp_nonneg_of_mem_adjoin`: the same for `f exp g`.
* `MeasureTheory.integral_add_pow_mul_sub_pow_nonneg`: Ginibre's lemma for one pair of variables,
  and `MeasureTheory.integral_prod_add_pow_mul_sub_pow_nonneg` its form for products over a finite
  set of sites.

## References

* J. Ginibre, *General formulation of Griffiths' inequalities*, Comm. Math. Phys. 16 (1970),
  310–328.
* R. Peled, Y. Spinka, *Lectures on the spin and loop O(n) models*, Lemma 2.4.
-/

public section

noncomputable section

open Filter Finset
open scoped NNReal Nat Topology

namespace MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {u : ι → Ω → ℝ}
  {f g : Ω → ℝ}

/-- An element of `Algebra.adjoin ℝ≥0 (Set.range u)` is integrable when every monomial in the `uᵢ`
is, and its integral is nonnegative when the integral of every monomial is. -/
private theorem integrable_and_integral_nonneg_of_mem_adjoin
    (hint : ∀ m : ι → ℕ, Integrable (fun ω ↦ ∏ i, u i ω ^ m i) μ)
    (hf : f ∈ Algebra.adjoin ℝ≥0 (Set.range u)) :
    Integrable f μ ∧ ((∀ m : ι → ℕ, 0 ≤ ∫ ω, ∏ i, u i ω ^ m i ∂μ) → 0 ≤ ∫ ω, f ω ∂μ) := by
  have hf' : f ∈ Submodule.span ℝ≥0 (Submonoid.closure (Set.range u) : Set (Ω → ℝ)) := by
    rw [← Algebra.adjoin_eq_span]
    exact hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.mp hg
    have h : (∏ i, u i ^ m i : Ω → ℝ) = fun ω ↦ ∏ i, u i ω ^ m i := by
      ext ω
      simp [Finset.prod_apply]
    rw [h]
    exact ⟨hint m, fun hpos ↦ hpos m⟩
  | zero => simp
  | add g h _ _ hg hh =>
    refine ⟨hg.1.add hh.1, fun hpos ↦ ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add hg.1 hh.1]
    exact add_nonneg (hg.2 hpos) (hh.2 hpos)
  | smul c g _ hg =>
    simp only [Pi.smul_apply, NNReal.smul_def, smul_eq_mul]
    refine ⟨hg.1.const_mul _, fun hpos ↦ ?_⟩
    rw [integral_const_mul]
    exact mul_nonneg c.coe_nonneg (hg.2 hpos)

/-- A polynomial with nonnegative coefficients in functions `uᵢ` whose monomials are integrable is
integrable. -/
theorem integrable_of_mem_adjoin (hint : ∀ m : ι → ℕ, Integrable (fun ω ↦ ∏ i, u i ω ^ m i) μ)
    (hf : f ∈ Algebra.adjoin ℝ≥0 (Set.range u)) : Integrable f μ :=
  (integrable_and_integral_nonneg_of_mem_adjoin hint hf).1

/-- If every monomial `∏ᵢ uᵢ ^ mᵢ` is integrable with a nonnegative integral, then every
polynomial with nonnegative coefficients in the `uᵢ` has a nonnegative integral (see
`integrable_of_mem_adjoin` for integrability). -/
theorem integral_nonneg_of_mem_adjoin
    (hint : ∀ m : ι → ℕ, Integrable (fun ω ↦ ∏ i, u i ω ^ m i) μ)
    (hpos : ∀ m : ι → ℕ, 0 ≤ ∫ ω, ∏ i, u i ω ^ m i ∂μ)
    (hf : f ∈ Algebra.adjoin ℝ≥0 (Set.range u)) : 0 ≤ ∫ ω, f ω ∂μ :=
  (integrable_and_integral_nonneg_of_mem_adjoin hint hf).2 hpos

/-- **Ginibre's inequality.** If every monomial `∏ᵢ uᵢ ^ mᵢ` is integrable with a nonnegative
integral, `f` and `g` are polynomials with nonnegative coefficients in the `uᵢ` and `f exp |g|` is
integrable, then `∫ f exp g ≥ 0`. -/
theorem integral_mul_exp_nonneg_of_mem_adjoin
    (hint : ∀ m : ι → ℕ, Integrable (fun ω ↦ ∏ i, u i ω ^ m i) μ)
    (hpos : ∀ m : ι → ℕ, 0 ≤ ∫ ω, ∏ i, u i ω ^ m i ∂μ)
    (hf : f ∈ Algebra.adjoin ℝ≥0 (Set.range u)) (hg : g ∈ Algebra.adjoin ℝ≥0 (Set.range u))
    (hdom : Integrable (fun ω ↦ f ω * Real.exp |g ω|) μ) :
    0 ≤ ∫ ω, f ω * Real.exp (g ω) ∂μ := by
  -- The partial sums `f ∑_{n < N} gⁿ / n!` are polynomials with nonnegative coefficients,
  -- dominated by `|f| exp |g|`.
  let F : ℕ → Ω → ℝ := fun N ↦ f * ∑ n ∈ range N, (n ! : ℝ≥0)⁻¹ • g ^ n
  have hFmem (N : ℕ) : F N ∈ Algebra.adjoin ℝ≥0 (Set.range u) :=
    mul_mem hf (sum_mem fun n _ ↦ Subalgebra.smul_mem _ (pow_mem hg n) _)
  have hF (N : ℕ) (ω : Ω) : F N ω = f ω * ∑ n ∈ range N, g ω ^ n / n ! := by
    simp [F, Finset.sum_apply, NNReal.smul_def, div_eq_inv_mul]
  have hlim (ω : Ω) : Tendsto (fun N ↦ F N ω) atTop (𝓝 (f ω * Real.exp (g ω))) := by
    simp_rw [hF]
    refine Tendsto.const_mul _ ?_
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (g ω)).tendsto_sum_nat
  have hbound (N : ℕ) (ω : Ω) : ‖F N ω‖ ≤ ‖f ω * Real.exp |g ω|‖ := by
    rw [hF, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ ↦ ?_).trans
      (Real.sum_le_exp_of_nonneg (abs_nonneg (g ω)) N))
    rw [norm_div, norm_pow, Real.norm_eq_abs, RCLike.norm_natCast]
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence _
    (fun N ↦ (integrable_of_mem_adjoin hint (hFmem N)).aestronglyMeasurable) hdom.norm
    (fun N ↦ ae_of_all _ (hbound N)) (ae_of_all _ hlim)) fun N ↦ ?_
  exact integral_nonneg_of_mem_adjoin hint hpos (hFmem N)

/-! ### Ginibre's lemma -/

/-- **Ginibre's lemma.** For a measure `ρ` on `ℝ` invariant under negation,
`∫∫ (s + t) ^ m (s - t) ^ n dρ(s) dρ(t) ≥ 0`. For `n` odd the integrand is odd under the
exchange of `s` and `t`; for `m + n` odd it is odd under `(s, t) ↦ (-s, -t)`; otherwise it is
nonnegative. -/
theorem integral_add_pow_mul_sub_pow_nonneg (ρ : Measure ℝ) [ρ.IsNegInvariant] (m n : ℕ) :
    0 ≤ ∫ p : ℝ × ℝ, (p.1 + p.2) ^ m * (p.1 - p.2) ^ n ∂ρ.prod ρ := by
  by_cases hρ : SFinite ρ
  swap
  · simp [Measure.prod_eq_zero_of_not_sfinite hρ]
  rcases n.even_or_odd with hn | hn
  · rcases m.even_or_odd with hm | hm
    · exact integral_nonneg fun p ↦ mul_nonneg (hm.pow_nonneg _) (hn.pow_nonneg _)
    · refine (integral_eq_zero_of_odd (ae_of_all _ fun p ↦ ?_)).ge
      simp only [Prod.fst_neg, Prod.snd_neg]
      rw [show -p.1 + -p.2 = -(p.1 + p.2) by ring, show -p.1 - -p.2 = -(p.1 - p.2) by ring,
        hm.neg_pow, hn.neg_pow, neg_mul]
  · have h : ∫ p : ℝ × ℝ, (p.1 + p.2) ^ m * (p.1 - p.2) ^ n ∂ρ.prod ρ =
        -∫ p : ℝ × ℝ, (p.1 + p.2) ^ m * (p.1 - p.2) ^ n ∂ρ.prod ρ := by
      rw [← integral_neg, ← integral_prod_swap]
      congr 1 with p
      rw [Prod.fst_swap, Prod.snd_swap, add_comm, ← neg_sub, hn.neg_pow, mul_neg]
    linarith

/-- **Ginibre's lemma over a finite set of sites.** For a σ-finite measure `ρ` on `ℝ` invariant
under negation and two independent configurations `φ, φ'` with law `ρ^{⊗V}`,
`∫∫ ∏ₓ (φₓ + φ'ₓ) ^ aₓ (φₓ - φ'ₓ) ^ bₓ ≥ 0`. The integral factorises over the sites. -/
theorem integral_prod_add_pow_mul_sub_pow_nonneg {V : Type*} [Fintype V] (ρ : Measure ℝ)
    [SigmaFinite ρ] [ρ.IsNegInvariant] (a b : V → ℕ) :
    0 ≤ ∫ p : (V → ℝ) × (V → ℝ), ∏ x, (p.1 x + p.2 x) ^ a x * (p.1 x - p.2 x) ^ b x
      ∂(Measure.pi fun _ ↦ ρ).prod (Measure.pi fun _ ↦ ρ) := by
  rw [← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ V (fun _ ↦ ρ) (fun _ ↦ ρ)).integral_comp']
  have h := integral_fintype_prod_eq_prod
    (fun x (q : ℝ × ℝ) ↦ (q.1 + q.2) ^ a x * (q.1 - q.2) ^ b x) (μ := fun _ : V ↦ ρ.prod ρ)
  -- `arrowProdEquivProdArrow` splits `ω : V → ℝ × ℝ` into its two coordinate configurations.
  have he (ω : V → ℝ × ℝ) : MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ V ω =
      (fun x ↦ (ω x).1, fun x ↦ (ω x).2) := rfl
  simp only [he]
  rw [h]
  exact prod_nonneg fun x _ ↦ integral_add_pow_mul_sub_pow_nonneg ρ _ _

end MeasureTheory
