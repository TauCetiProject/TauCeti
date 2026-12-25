/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm
public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage.Amice
public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage.LocallyAnalytic
public import TauCeti.NumberTheory.Padics.MahlerBasis.BinomialAnalytic
import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv

/-!
# Analytic stages of `ℤ_pᶥ` in Mahler coordinates and Lazard's criterion

Let `E` be a complete ultrametric normed `ℤ_p`-module with contractive action, and for
`α : ι → ℕ` put `m_h(α) = ∏ᵢ ⌊αᵢ / pʰ⌋!`. By Amice's theorem in several variables
(`TauCeti.MvAnalyticStage.amiceEquiv`) every coefficient vector `c` of the analytic stage
`LA_h(ℤ_pᶥ, E)` is `∑_α e_{h,α} • d_α` for a unique null family `d` with `‖c‖ = sup_α ‖d_α‖`.
Evaluating, the function defined by `c` has the multivariable Mahler coefficients

`a_α = m_h(α) • d_α`   (`TauCeti.MvAnalyticStage.mvMahlerCoeff_eval`).

When `E` is moreover a `ℚ_p`-module the factorials can be inverted: a continuous function
`f : ℤ_pᶥ → E` with Mahler coefficients `a_α` is analytic on the polydiscs of level `h` exactly when
`m_h(α)⁻¹ • a_α → 0`. This algebraic criterion needs no compatibility of the `ℚ_p`-action with the
norm. When `‖q • e‖ = ‖q‖ ‖e‖` for `q ∈ ℚ_p` (`NormSMulClass ℚ_[p] E`), the criterion reads
`‖a_α‖ / ‖m_h(α)‖ → 0`, and the vector representing `f` has norm `sup_α ‖a_α‖ / ‖m_h(α)‖`.

When the `ℚ_p`-action is bounded (`IsBoundedSMul ℚ_[p] E`), comparing the weights `‖m_h(α)‖` with
the powers `r_h ^ |α|`, `|α| = ∑ᵢ αᵢ`, of Amice's radii `r_h = p ^ (-1 / ((p - 1) pʰ))`, which
increase to `1`, gives **Lazard's criterion** for `ℤ_pᶥ`:
`f` is locally analytic exactly when its Mahler coefficients decay exponentially in `|α|`, that is,
when `‖a_α‖ r ^ |α| → 0` for some `r > 1`
(`TauCeti.MvLocallyAnalytic.mem_range_eval_iff_exists_tendsto`).
For functions with values in a complete ultrametric normed commutative ring `Λ`, this says that
`f` is locally analytic exactly when it lies in the `Λ`-algebra
`TauCeti.PadicInt.binomialAnalyticSubalgebra` of some constant radius `r > 1`. These algebras
decrease as `r` grows, so their union is closed under products: a product of locally analytic
functions is locally analytic.

## Main results

* `TauCeti.MvAnalyticStage.mvMahlerCoeff_eval`: the Mahler coefficients of an evaluated coefficient
  vector are `∏ᵢ ⌊αᵢ / pʰ⌋!` times its Amice coordinates.
* `TauCeti.MvAnalyticStage.norm_mvMahlerCoeff_eval_le`: at level `h` they are bounded by
  `p ^ #ι ‖c‖ r_{h+1} ^ |α|`.
* `TauCeti.MvAnalyticStage.mem_range_eval_iff`,
  `TauCeti.MvAnalyticStage.mem_range_eval_iff_tendsto_norm_div`: a continuous function is analytic
  on the polydiscs of level `h` exactly when its Mahler coefficients divided by `∏ᵢ ⌊αᵢ / pʰ⌋!`
  tend to zero.
* `TauCeti.MvAnalyticStage.norm_eq_iSup_norm_mvMahlerCoeff_div`: the norm of a coefficient vector
  in Mahler coordinates.
* `TauCeti.MvAnalyticStage.exists_mem_range_eval_iff`: a continuous function is analytic at some
  level exactly when `‖a_α‖ ≤ C ρ ^ |α|` for some `C` and `0 ≤ ρ < 1`.
* `TauCeti.MvLocallyAnalytic.mem_range_eval_iff_exists_tendsto`: **Lazard's criterion**, a
  continuous function on `ℤ_pᶥ` is locally analytic exactly when `‖a_α‖ r ^ |α| → 0` for some
  `r > 1`.
* `TauCeti.MvLocallyAnalytic.mem_range_eval_iff_exists_mem_binomialAnalyticSubalgebra`: for
  ring-valued functions, the same criterion says that the locally analytic functions are the union
  of the algebras `TauCeti.PadicInt.binomialAnalyticSubalgebra` of constant radius `r > 1`.
* `TauCeti.MvLocallyAnalytic.mul_mem_range_eval`: hence a product of locally analytic functions
  is locally analytic.

## Implementation notes

This file adapts the one-variable formalization
`TauCeti.NumberTheory.Padics.Distribution.Amice.Mahler` to several variables: its stage criterion
`TauCeti.AnalyticStage.mem_range_eval_iff` and its exponential-decay characterisation
`TauCeti.AnalyticStage.exists_mem_range_eval_iff` are the models of the results here.

## References

* M. Lazard, *Groupes analytiques p-adiques*, Publ. Math. IHÉS 26 (1965), Ch. III, (1.3.8) and
  (1.3.9).
* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964), 117–180.
-/

public section

open Filter Topology Nat PadicInt TauCeti.PadicInt
open scoped ZeroAtInfty

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E]
  [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

namespace MvAnalyticStage

/-! ### Mahler coefficients of evaluated coefficient vectors -/

section Diagonal

variable {h : ℕ}

/-- **Evaluation is diagonal in Amice and Mahler coordinates.** The `α`-th Mahler coefficient of
the function defined by `c ∈ LA_h(ℤ_pᶥ, E)` is `∏ᵢ ⌊αᵢ / pʰ⌋!` times the `α`-th Amice coordinate
of `c`. -/
theorem mvMahlerCoeff_eval (c : MvAnalyticStage p ι h E) (α : ι → ℕ) :
    mvMahlerCoeff (eval S c) α = (∏ i, (α i / p ^ h)!) • (amiceEquiv p h S).symm c α := by
  conv_lhs => rw [← amiceMap_amiceEquiv_symm S c]
  exact mvMahlerCoeff_eval_amiceMap S _ α

/-- At level `h`, the Mahler coefficients of the function defined by `c ∈ LA_h(ℤ_pᶥ, E)` are
bounded by `p ^ #ι ‖c‖ r_{h+1} ^ |α|`. -/
theorem norm_mvMahlerCoeff_eval_le (c : MvAnalyticStage p ι h E) (α : ι → ℕ) :
    ‖mvMahlerCoeff (eval S c) α‖ ≤
      p ^ Fintype.card ι * ‖c‖ * amiceRadius p (h + 1) ^ ∑ i, α i := by
  have hm : ‖((∏ i, (α i / p ^ h)! : ℕ) : ℤ_[p])‖ ≤
      p ^ Fintype.card ι * amiceRadius p (h + 1) ^ ∑ i, α i := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ norm_nonneg _)
      fun i _ ↦ norm_factorial_le_mul_amiceRadius_succ_pow (p := p) h (α i)
    simpa [PadicInt.norm_def, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] using this
  rw [mvMahlerCoeff_eval, ← Nat.cast_smul_eq_nsmul ℤ_[p], mul_right_comm]
  refine (norm_smul_le _ _).trans (mul_le_mul hm ?_ (norm_nonneg _)
    (by have := (amiceRadius_pos (p := p) (h + 1)).le; positivity))
  exact (((amiceEquiv p h S).symm c).norm_coe_le_norm α).trans_eq
    ((amiceEquiv p h S).symm.norm_map c)

end Diagonal

/-! ### Coefficients in a `ℚ_p`-module -/

section Rational

variable {h : ℕ} [Module ℚ_[p] E]

/-- Over `ℚ_p`, the Amice coordinates of `c ∈ LA_h(ℤ_pᶥ, E)` are the Mahler coefficients of its
evaluation divided by `∏ᵢ ⌊αᵢ / pʰ⌋!`. -/
theorem amiceEquiv_symm_apply (c : MvAnalyticStage p ι h E) (α : ι → ℕ) :
    (amiceEquiv p h S).symm c α =
      (∏ i, ((α i / p ^ h)! : ℚ_[p]))⁻¹ • mvMahlerCoeff (eval S c) α := by
  rw [mvMahlerCoeff_eval, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, Nat.cast_prod,
    inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ ↦ by exact_mod_cast factorial_ne_zero _),
    one_smul]

/-- **The Mahler-coefficient criterion for analyticity.** A continuous function `f : ℤ_pᶥ → E`
with Mahler coefficients `a_α` is the evaluation of a coefficient vector in `LA_h(ℤ_pᶥ, E)` exactly
when `(∏ᵢ ⌊αᵢ / pʰ⌋!)⁻¹ • a_α → 0`. -/
theorem mem_range_eval_iff {f : C(ι → ℤ_[p], E)} :
    f ∈ Set.range (eval (p := p) (ι := ι) (h := h) S) ↔
      Tendsto (fun α ↦ (∏ i, ((α i / p ^ h)! : ℚ_[p]))⁻¹ • mvMahlerCoeff f α) cofinite (𝓝 0) := by
  constructor
  · rintro ⟨c, rfl⟩
    simpa [← amiceEquiv_symm_apply] using ((amiceEquiv p h S).symm c).tendsto_cofinite
  · intro hf
    let d : C₀(ι → ℕ, E) := ZeroAtInftyContinuousMap.mkOfDiscrete _ hf
    refine ⟨amiceMap p h S d, ?_⟩
    have hd : (fun α ↦ (∏ i, (α i / p ^ h)!) • d α) = mvMahlerCoeff f := funext fun α ↦ by
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul,
        Nat.cast_prod, mul_inv_cancel₀
          (Finset.prod_ne_zero_iff.2 fun i _ ↦ by exact_mod_cast factorial_ne_zero _), one_smul]
    rw [eval_amiceMap, hd]
    exact (hasSum_mvMahlerSeries (tendsto_mvMahlerCoeff f)).unique (hasSum_mvMahler f)

variable [NormSMulClass ℚ_[p] E]

/-- **The Mahler-coefficient criterion for analyticity**, with norms: a continuous function
`f : ℤ_pᶥ → E` with Mahler coefficients `a_α` is the evaluation of a coefficient vector in
`LA_h(ℤ_pᶥ, E)` exactly when `‖a_α‖ / ∏ᵢ ‖⌊αᵢ / pʰ⌋!‖ → 0`. -/
theorem mem_range_eval_iff_tendsto_norm_div {f : C(ι → ℤ_[p], E)} :
    f ∈ Set.range (eval (p := p) (ι := ι) (h := h) S) ↔
      Tendsto (fun α ↦ ‖mvMahlerCoeff f α‖ / ∏ i, ‖((α i / p ^ h)! : ℚ_[p])‖) cofinite (𝓝 0) := by
  rw [mem_range_eval_iff, tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_smul, norm_inv, norm_prod, div_eq_inv_mul]

/-- **The norm of an analytic stage in Mahler coordinates.** The norm of `c ∈ LA_h(ℤ_pᶥ, E)` is
`sup_α ‖a_α‖ / ∏ᵢ ‖⌊αᵢ / pʰ⌋!‖`, where `a_α` are the Mahler coefficients of the function it
defines. -/
theorem norm_eq_iSup_norm_mvMahlerCoeff_div (c : MvAnalyticStage p ι h E) :
    ‖c‖ = ⨆ α, ‖mvMahlerCoeff (eval S c) α‖ / ∏ i, ‖((α i / p ^ h)! : ℚ_[p])‖ := by
  rw [← (amiceEquiv p h S).symm.norm_map, ZeroAtInftyContinuousMap.norm_eq_iSup_norm]
  simp [amiceEquiv_symm_apply, norm_smul, div_eq_inv_mul]

end Rational

/-! ### Exponential decay of Mahler coefficients -/

section Decay

variable [Module ℚ_[p] E] [IsBoundedSMul ℚ_[p] E]

/-- **Amice's characterisation of analytic functions in several variables.** For a bounded
`ℚ_p`-action on `E`, a continuous function `f : ℤ_pᶥ → E` is analytic on the polydiscs of some
level `h` exactly when its Mahler coefficients decay exponentially in the total degree:
`‖a_α‖ ≤ C ρ ^ |α|` for some `C` and some `0 ≤ ρ < 1`. -/
theorem exists_mem_range_eval_iff {f : C(ι → ℤ_[p], E)} :
    (∃ h, f ∈ Set.range (eval (p := p) (ι := ι) (h := h) S)) ↔
      ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ α, ‖mvMahlerCoeff f α‖ ≤ C * ρ ^ ∑ i, α i := by
  constructor
  · rintro ⟨h, c, rfl⟩
    exact ⟨p ^ Fintype.card ι * ‖c‖, amiceRadius p (h + 1), (amiceRadius_pos _).le,
      amiceRadius_lt_one _, norm_mvMahlerCoeff_eval_le S c⟩
  · rintro ⟨C, ρ, hρ₀, hρ₁, hC⟩
    obtain ⟨h, hh⟩ := exists_lt_amiceRadius (p := p) hρ₁
    have hr := amiceRadius_pos (p := p) h
    refine ⟨h, (mem_range_eval_iff S).mpr <| squeeze_zero_norm (fun α ↦ ?_) <|
      by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ₀ hr.le)
        ((div_lt_one hr).mpr hh)).comp tendsto_sum_cofinite_atTop).const_mul C⟩
    have hm : amiceRadius p h ^ ∑ i, α i ≤ ∏ i, ‖((α i / p ^ h)! : ℚ_[p])‖ := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun i _ ↦ amiceRadius_pow_le_norm_factorial h (α i)
    rw [div_pow, mul_div_assoc', div_eq_inv_mul]
    refine (norm_smul_le _ _).trans (mul_le_mul ?_ (hC α) (norm_nonneg _) (by positivity))
    rw [norm_inv, norm_prod]
    exact inv_anti₀ (pow_pos hr _) hm

end Decay

end MvAnalyticStage

namespace MvLocallyAnalytic

variable [Module ℚ_[p] E] [IsBoundedSMul ℚ_[p] E]

/-- **Lazard's criterion for `ℤ_pᶥ`.** A continuous function `f : ℤ_pᶥ → E` into a complete
ultrametric `ℚ_p`-module with bounded `ℚ_p`-action, with multivariable Mahler expansion
`f(z) = ∑_α (∏ᵢ (zᵢ choose αᵢ)) • a_α`, is locally analytic exactly when `‖a_α‖ r ^ |α| → 0` for
some `r > 1`, where `|α| = ∑ᵢ αᵢ`. -/
theorem mem_range_eval_iff_exists_tendsto {f : C(ι → ℤ_[p], E)} :
    f ∈ Set.range (eval (p := p) (ι := ι) (E := E) S) ↔
      ∃ r : ℝ, 1 < r ∧
        Tendsto (fun α ↦ ‖mvMahlerCoeff f α‖ * r ^ ∑ i, α i) cofinite (𝓝 0) := by
  rw [range_eval, Set.mem_iUnion, MvAnalyticStage.exists_mem_range_eval_iff]
  constructor
  · rintro ⟨C, ρ, hρ₀, hρ₁, hC⟩
    -- Take `r = 2 / (1 + ρ)`, so that `1 < r` and `ρ r < 1`.
    have h1ρ : 0 < 1 + ρ := by positivity
    refine ⟨2 / (1 + ρ), (one_lt_div h1ρ).2 (by linarith), squeeze_zero (fun α ↦ by positivity)
      (fun α ↦ ?_) (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one h1ρ).2 (by linarith : ρ * 2 < 1 + ρ))).comp
          tendsto_sum_cofinite_atTop).const_mul C)⟩
    rw [mul_div_assoc, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC α) (by positivity)
  · rintro ⟨r, hr, hf⟩
    obtain ⟨C, hC⟩ := hf.bddAbove_range_of_cofinite
    have hr₀ : 0 < r := one_pos.trans hr
    refine ⟨C, r⁻¹, inv_nonneg.2 hr₀.le, inv_lt_one_of_one_lt₀ hr, fun α ↦ ?_⟩
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr₀ _)]
    exact hC ⟨α, rfl⟩

section Ring

variable (T : Type*) [Semiring T]

/-- **Lazard's criterion** in terms of binomial-analytic functions: a continuous function on
`ℤ_pᶥ` with values in a complete ultrametric normed commutative ring with bounded `ℚ_p`-action is
locally analytic exactly when it is binomial-analytic of some constant radius `r > 1`. -/
theorem mem_range_eval_iff_exists_mem_binomialAnalyticSubalgebra {Λ : Type*} [NormedCommRing Λ]
    [Module ℤ_[p] Λ] [IsBoundedSMul ℤ_[p] Λ] [IsUltrametricDist Λ] [CompleteSpace Λ]
    [Module ℚ_[p] Λ] [IsBoundedSMul ℚ_[p] Λ] [Module T Λ] [ContinuousConstSMul T Λ]
    [SMulCommClass ℤ_[p] T Λ] {f : C(ι → ℤ_[p], Λ)} :
    f ∈ Set.range (eval (p := p) (ι := ι) (E := Λ) T) ↔
      ∃ (r : ℝ) (hr : 1 < r), f ∈ binomialAnalyticSubalgebra p Λ (fun _ ↦ r) fun _ ↦ hr.le := by
  simp only [mem_range_eval_iff_exists_tendsto, mem_binomialAnalyticSubalgebra,
    Finset.prod_pow_eq_pow_sum, exists_prop]

omit [DecidableEq ι] in
/-- A product of locally analytic functions on `ℤ_pᶥ` with values in a complete ultrametric normed
ring with bounded `ℚ_p`-action is locally analytic. -/
theorem mul_mem_range_eval {Λ : Type*} [NormedRing Λ] [Module ℤ_[p] Λ] [IsBoundedSMul ℤ_[p] Λ]
    [IsUltrametricDist Λ] [CompleteSpace Λ] [Module ℚ_[p] Λ] [IsBoundedSMul ℚ_[p] Λ]
    [Module T Λ] [ContinuousConstSMul T Λ] [SMulCommClass ℤ_[p] T Λ] {f g : C(ι → ℤ_[p], Λ)}
    (hf : f ∈ Set.range (eval (p := p) (ι := ι) (E := Λ) T))
    (hg : g ∈ Set.range (eval (p := p) (ι := ι) (E := Λ) T)) :
    f * g ∈ Set.range (eval (p := p) (ι := ι) (E := Λ) T) := by
  classical
  rw [mem_range_eval_iff_exists_tendsto] at hf hg ⊢
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  -- Both functions satisfy the decay condition for the smaller radius `min r s`, and this
  -- condition passes to products.
  have hdecay {u : ℝ} (hu : min r s ≤ u) {F : C(ι → ℤ_[p], Λ)}
      (hF : Tendsto (fun α ↦ ‖mvMahlerCoeff F α‖ * u ^ ∑ i, α i) cofinite (𝓝 0)) :
      Tendsto (fun α ↦ ‖mvMahlerCoeff F α‖ * ∏ i, min r s ^ α i) cofinite (𝓝 0) := by
    simp only [Finset.prod_pow_eq_pow_sum]
    exact squeeze_zero (fun α ↦ by positivity) (fun α ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu _) (norm_nonneg _)) hF
  have hmul := tendsto_norm_mvMahlerCoeff_mul_mul_prod_pow (fun _ ↦ (lt_min hr hs).le)
    (hdecay (min_le_left r s) hf) (hdecay (min_le_right r s) hg)
  simp only [Finset.prod_pow_eq_pow_sum] at hmul
  exact ⟨min r s, lt_min hr hs, hmul⟩

end Ring

end MvLocallyAnalytic

end TauCeti
