/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.MultiIndex.TaylorCoeff
public import TauCeti.NumberTheory.Transcendental.Baker.Schwarz
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Mixed partial derivatives, Taylor coefficients and Schwarz's lemma for Cartesian products

For an entire function `f : ℂⁿ → ℂ`, the mixed partial derivative `D^σ f` of multi-order `σ`
(`TauCeti.Baker.mDeriv`) and the multi-index Taylor coefficient of `f` at `x` of index `σ`
(`TauCeti.mvTaylorCoeff`) differ by the factor `σ! = ∏ᵢ σᵢ!`:

  `D^σ f (x) = σ! · mvTaylorCoeff f x σ`

(`TauCeti.Baker.mDeriv_apply_eq_prod_factorial_mul_mvTaylorCoeff`). This comes from the formula
`D^σ f (x) = D^{‖σ‖} f (x) (e_{v₁}, …, e_{v_{‖σ‖}})` for any tuple `v` of coordinates in which each
`i` appears `σᵢ` times (`TauCeti.Baker.mDeriv_apply_eq_iteratedFDeriv`), together with the
corresponding formula for Taylor coefficients (`AnalyticAt.prod_factorial_smul_mvTaylorCoeff`).
In particular `D^σ f (x)` and `mvTaylorCoeff f x σ` vanish together, and Cauchy's inequality
gives `‖D^σ f (x)‖ ≤ σ! M ρ ^ (-‖σ‖)` when `‖f‖ ≤ M` on the polydisc of radius `ρ` about `x`
(`TauCeti.Baker.norm_mDeriv_le`).

This lets the vanishing conditions of the transcendence method of Schneider, Lang and Baker be
stated in Taylor coefficients, where linear changes of variables and Cauchy's inequalities are
available, and still be fed to Schwarz's lemma for Cartesian products, which is proved for mixed
partial derivatives (`TauCeti.Baker.norm_le_pow_mul_of_mDeriv_eq_zero`). The results are:

* Schwarz's lemma for Cartesian products with its vanishing hypothesis on Taylor coefficients
  (`TauCeti.Baker.norm_le_pow_mul_of_mvTaylorCoeff_eq_zero`);
* the extrapolation step of the method after a linear change of variables `A`: if the Taylor
  coefficients of an entire `G` of total degree `< m` vanish at the points `A ξ`, `ξ` in a grid
  `E₁ × ⋯ × Eₙ` of sets with at least `S₁` points, then `G ∘ A` vanishes on the grid to order
  `⌊m / n⌋` in each coordinate, and so `‖G (A z)‖ ≤ (18ⁿ r / R) ^ (⌊m / n⌋ S₁) M`
  (`TauCeti.Baker.norm_comp_le_pow_mul_of_mvTaylorCoeff_eq_zero`). Vanishing is measured in total
  degree because a linear change of variables preserves it in each total degree but not in each
  coordinate;
* with Cauchy's inequality, the resulting upper bound for every Taylor coefficient of `G` at a
  point `x` around which a polydisc of radius `ρ` lies in `A` of the polydisc of radius `r`
  (`TauCeti.Baker.norm_mvTaylorCoeff_le_of_mvTaylorCoeff_eq_zero`). In the method this bounds the
  first Taylor coefficient of the auxiliary function that does not vanish on the grid, to be
  compared with Liouville's inequality.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, §4.3, Proposition 4.7 (p. 122), and §4.6,
  step 5 (pp. 139–140).
-/

public section

open Finset Function Metric

namespace TauCeti.Baker

variable {n : ℕ}

/-! ### Mixed partial derivatives and Taylor coefficients -/

/-- The mixed partial derivative `D^σ f (x)` of an entire function is its iterated Fréchet
derivative of order `k = ‖σ‖` at `x`, applied to the basis vectors `e_{v j}`, for any tuple
`v : Fin k → Fin n` in which each coordinate `i` appears `σ i` times. -/
theorem mDeriv_apply_eq_iteratedFDeriv {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) {k : ℕ}
    (v : Fin k → Fin n) {σ : Fin n → ℕ} (hv : ∀ i, #{j | v j = i} = σ i) (x : Fin n → ℂ) :
    mDeriv σ f x = iteratedFDeriv ℂ k f x fun j ↦ Pi.single (v j) 1 := by
  induction k generalizing σ x with
  | zero =>
    obtain rfl : σ = 0 := funext fun i ↦ by simp [← hv i]
    simp
  | succ k ih =>
    -- `σ` is `e_{v 0}` plus the multi-order of the tail of `v`.
    have hσ : σ = (fun i ↦ #{j | v (Fin.succ j) = i}) + Pi.single (v 0) 1 := funext fun i ↦ by
      rw [← hv i, Fin.card_filter_univ_succ, Pi.add_apply]
      rcases eq_or_ne (v 0) i with rfl | h
      · simp
      · simp [h]
    have hd : Differentiable ℂ (iteratedFDeriv ℂ k f) :=
      (hf.contDiff_of_finiteDimensional (n := (k + 1 : ℕ))).differentiable_iteratedFDeriv
        (by exact_mod_cast k.lt_succ_self)
    have htail : mDeriv (fun i ↦ #{j | v (Fin.succ j) = i}) f =
        fun y ↦ iteratedFDeriv ℂ k f y fun j ↦ Pi.single (v j.succ) 1 :=
      funext fun y ↦ ih (fun j ↦ v j.succ) (fun _ ↦ rfl) y
    rw [hσ, mDeriv_add_single hf, htail, (hd x).iteratedFDeriv_succ_apply_left', partialDeriv_def,
      Fin.tail_def]

/-- For an entire function, the mixed partial derivative `D^σ f (x)` is `σ! = ∏ i, (σ i)!` times
the Taylor coefficient of `f` at `x` of index `σ`. -/
theorem mDeriv_apply_eq_prod_factorial_mul_mvTaylorCoeff {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (σ : Fin n → ℕ) (x : Fin n → ℂ) :
    mDeriv σ f x = (∏ i, ((σ i).factorial : ℂ)) * mvTaylorCoeff f x σ := by
  obtain ⟨v, hv⟩ :=
    TauCeti.exists_forall_card_filter_eq (α := Fin (∑ i, σ i)) (Fintype.card_fin _).symm
  have hfx : AnalyticAt ℂ f x := hf.differentiableOn.analyticAt_of_finiteDimensional Filter.univ_mem
  rw [mDeriv_apply_eq_iteratedFDeriv hf v hv, ← hfx.prod_factorial_smul_mvTaylorCoeff σ v hv,
    nsmul_eq_mul, Nat.cast_prod]

/-- For an entire function, the mixed partial derivative `D^σ f (x)` vanishes if and only if the
Taylor coefficient of `f` at `x` of index `σ` does. -/
theorem mDeriv_apply_eq_zero_iff {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (σ : Fin n → ℕ) (x : Fin n → ℂ) : mDeriv σ f x = 0 ↔ mvTaylorCoeff f x σ = 0 := by
  rw [mDeriv_apply_eq_prod_factorial_mul_mvTaylorCoeff hf, mul_eq_zero,
    or_iff_right (prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]

/-- **Cauchy's inequality for mixed partial derivatives.** If `f : ℂⁿ → ℂ` is entire and
`‖f‖ ≤ M` on the open polydisc of radius `ρ > 0` about `x`, then
`‖D^σ f (x)‖ ≤ σ! M ρ ^ (-‖σ‖)`, where `σ! = ∏ i, (σ i)!` and `‖σ‖ = ∑ i, σ i`. -/
theorem norm_mDeriv_le {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) {x : Fin n → ℂ}
    {ρ M : ℝ} (hρ : 0 < ρ) (hM : ∀ w ∈ ball x ρ, ‖f w‖ ≤ M) (σ : Fin n → ℕ) :
    ‖mDeriv σ f x‖ ≤ (∏ i, ((σ i).factorial : ℝ)) * (M * ρ⁻¹ ^ (∑ i, σ i)) := by
  rw [mDeriv_apply_eq_prod_factorial_mul_mvTaylorCoeff hf, norm_mul, norm_prod]
  simp only [Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hf.differentiableOn.norm_mvTaylorCoeff_le hρ hM σ)
    (by positivity)

/-! ### Schwarz's lemma for Cartesian products in Taylor coefficients -/

variable {r R : ℝ}

/-- **Schwarz's lemma for Cartesian products**, with the vanishing on the grid stated for Taylor
coefficients. Let `E₁, …, Eₙ ⊆ ℂ` be finite sets with at least `S₁` elements each, all in the
closed disc of radius `r`, and let `R > 0` with `18ⁿ r ≤ R`. Let `f : ℂⁿ → ℂ` be entire with
`‖f‖ ≤ M` on the closed polydisc of radius `R`, and suppose that the Taylor coefficients of `f` at
every `ξ ∈ E₁ × ⋯ × Eₙ` of every index `κ` with `κᵢ < S₀` for all `i` vanish. Then
`‖f z‖ ≤ (18ⁿ r / R) ^ (S₀ S₁) M` for every `z` in the closed polydisc of radius `r`. -/
theorem norm_le_pow_mul_of_mvTaylorCoeff_eq_zero {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f)
    {E : Fin n → Finset ℂ} {S₀ S₁ : ℕ} (hE : ∀ i, S₁ ≤ #(E i)) (hEr : ∀ i, ∀ ζ ∈ E i, ‖ζ‖ ≤ r)
    (hR : 0 < R) (hrR : 18 ^ n * r ≤ R) {M : ℝ} (hM : ∀ w : Fin n → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M)
    (hvan : ∀ ξ : Fin n → ℂ, (∀ i, ξ i ∈ E i) → ∀ κ : Fin n → ℕ, (∀ i, κ i < S₀) →
      mvTaylorCoeff f ξ κ = 0)
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ (18 ^ n * r / R) ^ (S₀ * S₁) * M :=
  norm_le_pow_mul_of_mDeriv_eq_zero hf hE hEr hR hrR hM
    (fun ξ hξ σ hσ ↦ (mDeriv_apply_eq_zero_iff hf σ ξ).2 (hvan ξ hξ σ hσ)) hz

/-- **Extrapolation through a linear change of variables.** Let `A : ℂⁿ → ℂⁿ` be continuous
linear, `G : ℂⁿ → ℂ` entire, and `E₁, …, Eₙ ⊆ ℂ` finite sets with at least `S₁` elements each,
all in the closed disc of radius `r`, with `0 < R` and `18ⁿ r ≤ R`. Suppose `‖G (A w)‖ ≤ M` for
`‖w‖ ≤ R`, and that for every `ξ ∈ E₁ × ⋯ × Eₙ` every Taylor coefficient of `G` at `A ξ` of total
degree `< m` vanishes. Then `‖G (A z)‖ ≤ (18ⁿ r / R) ^ (⌊m / n⌋ S₁) M` for `‖z‖ ≤ r`: the
function `G ∘ A` vanishes on the grid to order `⌊m / n⌋` in each coordinate. -/
theorem norm_comp_le_pow_mul_of_mvTaylorCoeff_eq_zero {G : (Fin n → ℂ) → ℂ}
    (hG : Differentiable ℂ G) (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) {E : Fin n → Finset ℂ}
    {S₁ m : ℕ} (hE : ∀ i, S₁ ≤ #(E i)) (hEr : ∀ i, ∀ ζ ∈ E i, ‖ζ‖ ≤ r) (hR : 0 < R)
    (hrR : 18 ^ n * r ≤ R) {M : ℝ} (hM : ∀ w : Fin n → ℂ, ‖w‖ ≤ R → ‖G (A w)‖ ≤ M)
    (hvan : ∀ ξ : Fin n → ℂ, (∀ i, ξ i ∈ E i) → ∀ α : Fin n → ℕ, ∑ i, α i < m →
      mvTaylorCoeff G (A ξ) α = 0)
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ r) :
    ‖G (A z)‖ ≤ (18 ^ n * r / R) ^ (m / n * S₁) * M := by
  rcases n.eq_zero_or_pos with rfl | hn
  · -- On `ℂ⁰` the exponent is `0`, and the bound is the hypothesis at `z`.
    simpa using hM z (hz.trans (by simpa using hrR))
  refine norm_le_pow_mul_of_mvTaylorCoeff_eq_zero (f := G ∘ A) (hG.comp A.differentiable) hE hEr
    hR hrR hM (fun ξ hξ κ hκ ↦ ?_) hz
  -- An index of order `< ⌊m / n⌋` in each coordinate has total degree `< m`.
  have hκm : ∑ i, κ i < m := by
    have h1 : ∑ i, (κ i + 1) ≤ ∑ _i : Fin n, m / n := sum_le_sum fun i _ ↦ hκ i
    rw [sum_add_distrib] at h1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have := Nat.mul_div_le m n
    omega
  exact A.mvTaylorCoeff_comp_eq_zero
    (hG.differentiableOn.analyticAt_of_finiteDimensional Filter.univ_mem)
    (fun α hα ↦ hvan ξ hξ α (hα ▸ hκm)) κ rfl

/-- **The extrapolated bound for Taylor coefficients.** Under the hypotheses of
`TauCeti.Baker.norm_comp_le_pow_mul_of_mvTaylorCoeff_eq_zero`, let `x : ℂⁿ` and `ρ > 0` be such that
the open polydisc of radius `ρ` about `x` lies in the image under `A` of the closed polydisc of
radius `r`. Then every Taylor coefficient of `G` at `x` satisfies
`‖mvTaylorCoeff G x α‖ ≤ (18ⁿ r / R) ^ (⌊m / n⌋ S₁) M ρ ^ (-‖α‖)`. -/
theorem norm_mvTaylorCoeff_le_of_mvTaylorCoeff_eq_zero {G : (Fin n → ℂ) → ℂ}
    (hG : Differentiable ℂ G) (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) {E : Fin n → Finset ℂ}
    {S₁ m : ℕ} (hE : ∀ i, S₁ ≤ #(E i)) (hEr : ∀ i, ∀ ζ ∈ E i, ‖ζ‖ ≤ r) (hR : 0 < R)
    (hrR : 18 ^ n * r ≤ R) {M : ℝ} (hM : ∀ w : Fin n → ℂ, ‖w‖ ≤ R → ‖G (A w)‖ ≤ M)
    (hvan : ∀ ξ : Fin n → ℂ, (∀ i, ξ i ∈ E i) → ∀ α : Fin n → ℕ, ∑ i, α i < m →
      mvTaylorCoeff G (A ξ) α = 0)
    {x : Fin n → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hxρ : ball x ρ ⊆ A '' closedBall 0 r)
    (α : Fin n → ℕ) :
    ‖mvTaylorCoeff G x α‖ ≤ (18 ^ n * r / R) ^ (m / n * S₁) * M * ρ⁻¹ ^ (∑ i, α i) := by
  refine hG.differentiableOn.norm_mvTaylorCoeff_le hρ (fun w hw ↦ ?_) α
  obtain ⟨z, hz, rfl⟩ := hxρ hw
  exact norm_comp_le_pow_mul_of_mvTaylorCoeff_eq_zero hG A hE hEr hR hrR hM hvan
    (mem_closedBall_zero_iff.1 hz)

end TauCeti.Baker
