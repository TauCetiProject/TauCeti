/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EisensteinKronecker.FibreIntegral
public import TauCeti.NumberTheory.EisensteinKronecker.UnitOrbit
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Critical
public import TauCeti.NumberTheory.NumberField.Units.Log.FundamentalDomain
import TauCeti.Algebra.Module.Torsion.Free.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.MeasureTheory.Group.FundamentalDomain.OrbitSum
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Units.Basic

/-!
# Fibre integration of Eisenstein–Kronecker series over the unit torus

Let `K` be a totally complex number field of degree `2d`, `Φ` a CM type of `K`, `Γ` a group of units
of finite index, `Λ ⊆ K` a fractional `𝓞 K`-module and `t ∈ K`. The Eisenstein series over unit
orbits `E^μ(t, s; Λ, Γ)` of an infinity type `μ` trivial on `Γ` sums over the `Γ`-orbits in
`Λ + Γ t`, which for `d > 1` are infinite, so it is not a lattice sum. This file writes it as an
integral of lattice sums over the torus `Γ \ {r ∈ (0, ∞)^Φ : ∏_σ r_σ = 1}`, on which a unit `γ`
acts by multiplying `r_σ` by `|σ(γ)|²`. For `μ = β - α` critical for `Φ`, `Γ` without roots of
unity except `1`, and `Re s` in the half-plane of absolute convergence,

```text
∏_σ Γ(α_σ + s) · E^{(β, α)}(t, s; Λ, Γ)
  = d ∑_{t'} ∫_{Γ \ {∏ r = 1}} Γ(|α| + ds) K^{β + α}(H_r; t', 0, |α| + ds; Λ)
      ∏_σ r_σ^(α_σ + s) ∏ dr_σ / r_σ,
```

where `t'` runs over the finitely many classes of `Γ t` modulo `Λ`, the product of the `dr_σ / r_σ`
omits one coordinate, and `K^ν(H_r; z, w, s; Λ)` is the Eisenstein–Kronecker series of the diagonal
Hermitian form `H_r(u, v) = ∑_σ r_σ u_σ conj v_σ` on `ℂ^Φ`. This is Lemma 3.26 of Kings and Sprang;
the powers of `π` that they carry on the right cancel. Since the Eisenstein–Kronecker series
continue to all `s`, it is the source of the continuation of `E^μ` to its critical value at `s = 0`;
the continuation is not treated here.

The torus is parametrized by the logarithmic space of Dirichlet's unit theorem, `logSpace K`: the
point `y` gives the `r` with `r_σ = exp(y_w)` for `σ` above a place `w ≠ w₀`, and `Γ` acts by
translation by its logarithms. Integrals over the quotient are integrals over a fundamental domain
`F` for the logarithms of `Γ`, which exists by
`TauCeti.NumberField.Units.exists_isAddFundamentalDomain_map_logEmbedding`.

## Main definitions

* `TauCeti.EisensteinKronecker.productOnePoint Φ y`: the point `r` of the torus `∏_σ r_σ = 1` with
  logarithmic coordinates `y`.
* `TauCeti.EisensteinKronecker.numeratorIndex Φ μ`: the multi-index `μ(conj σ) - μ(σ)`, which is
  `β + α` for `μ = β - α` critical for `Φ`.
* `TauCeti.EisensteinKronecker.evaluationLattice Φ Λ`: the image of `Λ` in `ℂ^Φ`.

## Main results

* `TauCeti.EisensteinKronecker.productOnePoint_logEmbedding_add`: the action of units on the torus.
* `TauCeti.EisensteinKronecker.unitOrbitTerm_eq_prod_mul_prod`: the summand of the orbit series in
  the coordinates of `ℂ^Φ`.
* `TauCeti.EisensteinKronecker.card_mul_prod_Gamma_mul_unitOrbitSeries_eq`: the fibre integration
  formula for every `Γ` of finite index, with the number of roots of unity in `Γ` as a factor, and
  every infinity type trivial on `Γ` with constant conjugate sum and `μ(σ) ≤ μ(conj σ)` on `Φ`.
* `TauCeti.EisensteinKronecker.prod_Gamma_mul_unitOrbitSeries_eq_of_isCriticalFor`: the formula
  displayed above.

## Implementation notes

The integral over `F` of the sum over the nonzero vectors of `Λ + Γ t` unfolds to a sum over
`Γ`-orbits of integrals over the whole torus
(`MeasureTheory.IsAddFundamentalDomain.hasSum_setIntegral_of_smul`). Each of those is the Gamma
integral `TauCeti.EisensteinKronecker.integral_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc`. The
absolute integral of one vector is a constant multiple of the absolute value of its summand in
`E^μ`, so the interchanges of sum and integral follow from the absolute convergence of `E^μ`.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, arXiv:1912.03657v4, §3.2 and Lemma 3.26.
-/

public section

noncomputable section

open Complex ComplexConjugate Finset MeasureTheory NumberField NumberField.Units
  NumberField.Units.dirichletUnitTheorem TauCeti.GlobalNumberFields TauCeti.NumberField.Units
open scoped nonZeroDivisors

namespace TauCeti.EisensteinKronecker

variable {K : Type*} [Field K] [NumberField K] (Φ : CMType K)

/-! ### The product-one torus -/

/-- The point `r` of the torus `∏_{σ ∈ Φ} r_σ = 1` in `(0, ∞)^Φ` with logarithmic coordinates
`y ∈ logSpace K`: `r_σ = exp(y_w)` for `σ` above an infinite place `w ≠ w₀`, and the coordinate
above `w₀` is determined by the product condition. It gives the coefficients of the diagonal
Hermitian form `H_r(u, v) = ∑_σ r_σ u_σ conj v_σ` on `ℂ^Φ`. -/
def productOnePoint (y : logSpace K) (σ : Φ) : ℝ :=
  Real.exp (logSpaceExtend K y (InfinitePlace.mk σ.val))

theorem productOnePoint_apply (y : logSpace K) (σ : Φ) :
    productOnePoint Φ y σ = Real.exp (logSpaceExtend K y (InfinitePlace.mk σ.val)) :=
  (rfl)

theorem productOnePoint_pos (y : logSpace K) (σ : Φ) : 0 < productOnePoint Φ y σ :=
  Real.exp_pos _

@[simp]
theorem prod_productOnePoint [Fintype Φ] (y : logSpace K) : ∏ σ, productOnePoint Φ y σ = 1 := by
  simp only [productOnePoint_apply, ← Real.exp_sum, ← Φ.equivInfinitePlace_apply]
  rw [Φ.equivInfinitePlace.sum_comp, sum_logSpaceExtend, Real.exp_zero]

/-- **The action of units on the product-one torus.** Translating the logarithmic coordinates by
the logarithmic embedding of a unit `u` multiplies the coordinate `r_σ` by `|σ(u)|²`. -/
theorem productOnePoint_logEmbedding_add (u : (𝓞 K)ˣ) (y : logSpace K) :
    productOnePoint Φ (logEmbedding K (.ofMul u) + y) =
      fun σ : Φ ↦ ‖σ.val (u : K)‖ ^ 2 * productOnePoint Φ y σ := by
  have := CMType.nonempty_iff_isTotallyComplex.mp ⟨Φ⟩
  funext σ
  have h0 : 0 < ‖σ.val (u : K)‖ := norm_pos_iff.2 (by simp)
  simp only [productOnePoint_apply, map_add, Pi.add_apply, logSpaceExtend_logEmbedding,
    Real.exp_add, IsTotallyComplex.mult_eq, InfinitePlace.apply]
  rw [Nat.cast_ofNat, two_mul, Real.exp_add, Real.exp_log h0, sq]

/-! ### The numerator index and the summand of the orbit series -/

/-- The multi-index `ν_σ = μ(conj σ) - μ(σ)` on `Φ`, truncated at zero. For `μ = β - α` critical for
`Φ` it is `β + α` (`TauCeti.EisensteinKronecker.numeratorIndex_eq_of_isCriticalFor`). -/
def numeratorIndex (μ : AlgebraicInfinityType K) (σ : Φ) : ℕ :=
  (μ (star σ.val) - μ σ.val).toNat

omit [NumberField K] in
theorem numeratorIndex_def (μ : AlgebraicInfinityType K) (σ : Φ) :
    numeratorIndex Φ μ σ = (μ (star σ.val) - μ σ.val).toNat :=
  (rfl)

variable {Φ} {μ : AlgebraicInfinityType K}

omit [NumberField K] in
/-- For `μ = β - α` critical for `Φ`, the numerator index is `β + α`. -/
theorem numeratorIndex_eq_of_isCriticalFor (h : μ.IsCriticalFor Φ) (σ : Φ) :
    numeratorIndex Φ μ σ =
      μ.dualIndex Φ ⟨star σ.val, by simp⟩ + μ.valueIndex Φ σ := by
  rw [numeratorIndex_def, h.apply_eq_neg_valueIndex σ,
    h.apply_eq_dualIndex ⟨star σ.val, by simp⟩]
  omega

variable [Fintype Φ]

/-- **The summand of the orbit series in the coordinates of `ℂ^Φ`.** If `μ(σ) ≤ μ(conj σ)` for
`σ ∈ Φ`, then `x^μ |N(x)|^(-s) = conj(x)^ν ∏_σ |σ(x)|^(-2 (s - μ(σ)))`, with
`ν = numeratorIndex Φ μ`. -/
theorem unitOrbitTerm_eq_prod_mul_prod (hμ : ∀ σ ∈ Φ, μ σ ≤ μ (star σ)) (s : ℂ) (x : Kˣ) :
    unitOrbitTerm μ s x = (∏ σ : Φ, conj (σ.val (x : K)) ^ numeratorIndex Φ μ σ) *
      ∏ σ : Φ, ((‖σ.val (x : K)‖ ^ 2 : ℝ) : ℂ) ^ (-(s - μ σ.val)) := by
  have hprod (f : (K →+* ℂ) → ℂ) : ∏ σ, f σ = ∏ σ : Φ, f σ.val * f (star σ.val) := by
    rw [Φ.prod_ringHom_eq_prod_infinitePlace, ← Φ.equivInfinitePlace.prod_comp]
    simp
  have hnorm : ((|(Algebra.norm ℚ (x : K) : ℝ)| : ℝ) : ℂ) ^ (-s) =
      ∏ σ : Φ, ((‖σ.val (x : K)‖ ^ 2 : ℝ) : ℂ) ^ (-s) := by
    have := CMType.nonempty_iff_isTotallyComplex.mp ⟨Φ⟩
    rw [← ofReal_prod_cpow _ fun _ _ ↦ by positivity, ← Rat.cast_abs,
      ← InfinitePlace.prod_eq_abs_norm, ← Φ.equivInfinitePlace.prod_comp]
    simp [IsTotallyComplex.mult_eq]
  rw [unitOrbitTerm_def, AlgebraicInfinityType.coe_embeddingCharacter_apply, hprod, hnorm,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun σ _ ↦ ?_
  have h0 : σ.val (x : K) ≠ 0 := by simp
  have hc : conj (σ.val (x : K)) ≠ 0 := by simp
  have hN : ((‖σ.val (x : K)‖ ^ 2 : ℝ) : ℂ) = σ.val x * conj (σ.val x) := by
    rw [mul_conj', ofReal_pow]
  have hN0 : ((‖σ.val (x : K)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by rw [hN]; exact mul_ne_zero h0 hc
  have hstar : star σ.val (x : K) = conj (σ.val (x : K)) := rfl
  have hν : conj (σ.val (x : K)) ^ numeratorIndex Φ μ σ =
      conj (σ.val (x : K)) ^ μ (star σ.val) / conj (σ.val (x : K)) ^ μ σ.val := by
    rw [← zpow_natCast, numeratorIndex_def,
      Int.toNat_of_nonneg (sub_nonneg.2 (hμ _ σ.property)), zpow_sub₀ hc]
  rw [neg_sub, sub_eq_add_neg, cpow_add _ _ hN0, cpow_intCast, hstar, hν, hN, mul_zpow]
  field_simp

/-! ### The fibre integrand of one lattice vector -/

section FibreIntegrand

variable [DecidableEq Φ]

variable (Φ μ) in
/-- The contribution of `k ∈ K` to the fibre integrand of the unfolding formula, at the point `r` of
the product-one torus with logarithmic coordinates `y`: with `a_σ = s - μ(σ)` it is
`Γ(∑_σ a_σ) conj(k)^ν / H_r(k, k)^(∑_σ a_σ) ∏_σ r_σ^a_σ`, and `0` for `k = 0`. -/
private def fibreIntegrand (s : ℂ) (k : K) (y : logSpace K) : ℂ :=
  Gamma (∑ σ : Φ, (s - μ σ.val)) *
    kroneckerTerm (productOnePoint Φ y) (numeratorIndex Φ μ) 0 0 (∑ σ : Φ, (s - μ σ.val))
      (Φ.evaluation k) *
    ∏ σ : Φ, (productOnePoint Φ y σ : ℂ) ^ (s - μ σ.val)

private theorem fibreIntegrand_zero (s : ℂ) (y : logSpace K) :
    fibreIntegrand Φ μ s 0 y = 0 := by
  have : kroneckerTerm (productOnePoint Φ y) (numeratorIndex Φ μ) 0 0 (∑ σ : Φ, (s - μ σ.val))
      (Φ.evaluation (0 : K)) = 0 := by
    simpa using kroneckerTerm_neg_self (productOnePoint Φ y) (numeratorIndex Φ μ) 0 0
      (∑ σ : Φ, (s - μ σ.val))
  rw [fibreIntegrand, this, mul_zero, zero_mul]

/-- **Units move the point of the torus.** Translating the logarithmic coordinates by a unit `u`
with `u^μ = 1` replaces the lattice vector `k` by `u k`. -/
private theorem fibreIntegrand_smul (hμ : ∀ σ ∈ Φ, μ σ ≤ μ (star σ)) (s : ℂ) {u : (𝓞 K)ˣ}
    (hu : μ.embeddingCharacter (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) = 1) (x : Kˣ)
    (y : logSpace K) :
    fibreIntegrand Φ μ s ((u • x : Kˣ) : K) y =
      fibreIntegrand Φ μ s (x : K) (logEmbedding K (.ofMul u) + y) := by
  set c : Φ → ℂ := fun σ ↦ σ.val (u : K)
  have hc (σ : Φ) : c σ ≠ 0 := by simp [c]
  have hux : Φ.evaluation ((u • x : Kˣ) : K) = c * Φ.evaluation (x : K) := by
    ext σ
    simp [c, Units.smul_def, Algebra.smul_def]
  have hkr (S : ℂ) := kroneckerTerm_mul (productOnePoint Φ y) (numeratorIndex Φ μ) 0 0 S hc
    (Φ.evaluation (x : K))
  -- The factors `conj(u)^ν` and `|u|^(-2 a)` cancel, because their product is `u^μ |N(u)|^(-s)`.
  have hone : (∏ σ, conj (c σ) ^ numeratorIndex Φ μ σ) *
      ∏ σ, ((‖c σ‖ ^ 2 : ℝ) : ℂ) ^ (-(s - μ σ.val)) = 1 := by
    have h₁ := unitOrbitTerm_smul μ s u 1
    rw [hu, Units.val_one, one_mul, unitOrbitTerm_eq_prod_mul_prod hμ] at h₁
    simpa [c, unitOrbitTerm_def, Units.smul_def, Algebra.smul_def] using h₁
  have hpow (σ : Φ) : ((‖c σ‖ ^ 2 * productOnePoint Φ y σ : ℝ) : ℂ) ^ (s - μ σ.val) =
      (((‖c σ‖ ^ 2 : ℝ) : ℂ) ^ (-(s - μ σ.val)))⁻¹ *
        (productOnePoint Φ y σ : ℂ) ^ (s - μ σ.val) := by
    rw [ofReal_mul, ofReal_mul_cpow (by positivity),
      cpow_neg, inv_inv]
  simp only [mul_zero] at hkr
  rw [fibreIntegrand, fibreIntegrand, hux, hkr, productOnePoint_logEmbedding_add]
  simp only [hpow, prod_mul_distrib, prod_inv_distrib, c]
  rw [← eq_inv_of_mul_eq_one_left hone]
  ring

open scoped Classical in
variable (Φ) in
omit [Fintype Φ] [DecidableEq Φ] in
/-- Listing `Φ` with the embedding above `w₀` last identifies `logSpace K` with `ℝⁿ`, and the
product-one point of `Φ` with that of `Fin (n + 1)` used in the fibre integral of one summand. -/
private theorem exists_measurePreserving_productOnePoint_eq :
    ∃ (n : ℕ) (e : Fin (n + 1) ≃ Φ) (φ : (Fin n → ℝ) ≃ᵐ logSpace K),
      MeasurePreserving φ volume volume ∧ ∀ y, productOnePoint Φ (φ y) ∘ e =
        fun i ↦ Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := InfinitePlace K))
  let e₀ : Fin (n + 1) ≃ InfinitePlace K := (Fintype.equivFinOfCardEq hn).symm
  let e := (Equiv.swap (Fin.last n) (e₀.symm w₀)).trans e₀
  obtain ⟨φ, hφ, hφe⟩ := exists_measurePreserving_logSpaceExtend_eq_snoc e (by simp [e])
  refine ⟨n, e.trans Φ.equivInfinitePlace.symm, φ, hφ, fun y ↦ funext fun i ↦ ?_⟩
  rw [Function.comp_apply, productOnePoint_apply, ← Φ.equivInfinitePlace_apply, ← hφe,
    Equiv.trans_apply, Equiv.apply_symm_apply]

/-- In the coordinates of `exists_measurePreserving_productOnePoint_eq`, the fibre integrand is that
of `integral_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc`. -/
private theorem fibreIntegrand_eq (s : ℂ) (k : K) {n : ℕ} (e : Fin (n + 1) ≃ Φ) {y : logSpace K}
    {r : Fin (n + 1) → ℝ} (hr : productOnePoint Φ y ∘ e = r) :
    fibreIntegrand Φ μ s k y = Gamma (∑ i, (s - μ (e i).val)) *
      kroneckerTerm r (numeratorIndex Φ μ ∘ e) 0 0 (∑ i, (s - μ (e i).val))
        (Φ.evaluation k ∘ e) * ∏ i, (r i : ℂ) ^ (s - μ (e i).val) := by
  have h := kroneckerTerm_comp_equiv (productOnePoint Φ y) (numeratorIndex Φ μ) 0 0
    (∑ σ : Φ, (s - μ σ.val)) e (Φ.evaluation k)
  rw [hr] at h
  rw [fibreIntegrand, e.sum_comp fun σ ↦ s - μ σ.val, ← h, ← hr]
  congr 1
  exact (e.prod_comp fun σ ↦ (productOnePoint Φ y σ : ℂ) ^ (s - μ σ.val)).symm

open scoped Classical in
/-- **The fibre integral of one lattice vector.** The fibre integrand of `x ≠ 0` is integrable, and
`|Φ|` times its integral over the whole product-one torus is `∏_σ Γ(s - μ(σ))` times the summand of
the orbit series at `x`. -/
private theorem integrable_fibreIntegrand_and_integral_eq (hμ : ∀ σ ∈ Φ, μ σ ≤ μ (star σ)) {s : ℂ}
    (hs : ∀ σ ∈ Φ, (μ σ : ℝ) < s.re) (x : Kˣ) :
    Integrable (fibreIntegrand Φ μ s (x : K)) ∧
      (Fintype.card Φ : ℂ) * ∫ y, fibreIntegrand Φ μ s (x : K) y =
        (∏ σ : Φ, Gamma (s - μ σ.val)) * unitOrbitTerm μ s x := by
  obtain ⟨n, e, φ, hφ, hr⟩ := exists_measurePreserving_productOnePoint_eq Φ
  have hx (i) : (0 : Fin (n + 1) → ℂ) i + (Φ.evaluation (x : K) ∘ e) i ≠ 0 := by simp
  have ha (i) : 0 < (s - μ (e i).val).re := by simpa using hs _ (e i).property
  have hcard : (Fintype.card Φ : ℂ) = n + 1 := by simp [← Fintype.card_congr e]
  constructor
  · rw [← hφ.integrable_comp_emb φ.measurableEmbedding]
    refine (integrable_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc (numeratorIndex Φ μ ∘ e)
      hx ha).congr (.of_forall fun y ↦ ?_)
    exact (fibreIntegrand_eq s _ e (hr y)).symm
  · rw [← hφ.integral_comp' , hcard]
    simp_rw [fun y ↦ fibreIntegrand_eq (μ := μ) s (x : K) e (hr y)]
    refine (integral_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc (numeratorIndex Φ μ ∘ e)
      hx ha).trans ?_
    rw [unitOrbitTerm_eq_prod_mul_prod hμ, prod_mul_distrib, mul_left_comm]
    simp only [Pi.zero_apply, zero_add, Function.comp_apply, CMType.evaluation_apply]
    rw [e.prod_comp fun σ ↦ conj (σ.val (x : K)) ^ numeratorIndex Φ μ σ,
      e.prod_comp fun σ ↦ Gamma (s - μ σ.val),
      e.prod_comp fun σ ↦ ((‖σ.val (x : K)‖ ^ 2 : ℝ) : ℂ) ^ (-(s - μ σ.val))]

open scoped Classical in
/-- The absolute integral of the fibre integrand of `x ≠ 0` is a constant multiple of the absolute
value of the summand of the orbit series at `x`. -/
private theorem exists_integral_norm_fibreIntegrand_eq (hμ : ∀ σ ∈ Φ, μ σ ≤ μ (star σ)) {s : ℂ}
    (hs : ∀ σ ∈ Φ, (μ σ : ℝ) < s.re) :
    ∃ C : ℝ, ∀ x : Kˣ, ∫ y, ‖fibreIntegrand Φ μ s (x : K) y‖ = C * ‖unitOrbitTerm μ s x‖ := by
  obtain ⟨n, e, φ, hφ, hr⟩ := exists_measurePreserving_productOnePoint_eq Φ
  have ha (i) : 0 < (s - μ (e i).val).re := by simpa using hs _ (e i).property
  refine ⟨((n : ℝ) + 1)⁻¹ * (‖Gamma (∑ i, (s - μ (e i).val))‖ /
    Real.Gamma (∑ i, (s - μ (e i).val).re) * ∏ i, Real.Gamma (s - μ (e i).val).re), fun x ↦ ?_⟩
  have hx (i) : (0 : Fin (n + 1) → ℂ) i + (Φ.evaluation (x : K) ∘ e) i ≠ 0 := by simp
  have h := integral_norm_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc (numeratorIndex Φ μ ∘ e)
    hx ha
  rw [← hφ.integral_comp']
  simp_rw [fun y ↦ fibreIntegrand_eq (μ := μ) s (x : K) e (hr y)]
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ (by positivity)]
  refine h.trans ?_
  rw [unitOrbitTerm_eq_prod_mul_prod hμ, norm_mul, norm_prod, norm_prod, prod_mul_distrib,
    mul_assoc]
  simp only [Pi.zero_apply, zero_add, Function.comp_apply, CMType.evaluation_apply, norm_pow,
    Complex.norm_conj]
  rw [e.prod_comp fun σ ↦ ‖σ.val (x : K)‖ ^ numeratorIndex Φ μ σ, mul_left_comm (∏ σ : Φ, _),
    ← e.prod_comp fun σ ↦ ‖((‖σ.val (x : K)‖ ^ 2 : ℝ) : ℂ) ^ (-(s - μ σ.val))‖]
  congr 4
  have h0 (i) : (e i).val (x : K) ≠ 0 := by simp
  exact funext fun i ↦ by
    rw [norm_cpow_eq_rpow_re_of_pos (pow_pos (norm_pos_iff.2 (h0 i)) 2), neg_re]

end FibreIntegrand

/-! ### Unfolding -/

section Unfolding

omit [NumberField K] [Fintype Φ]

variable (Φ) in
/-- The image `{(σ(k))_{σ ∈ Φ} : k ∈ Λ}` in `ℂ^Φ` of an `𝓞 K`-submodule `Λ ⊆ K`, as a
`ℤ`-submodule. -/
def evaluationLattice (Λ : Submodule (𝓞 K) K) : Submodule ℤ (Φ → ℂ) :=
  (Λ.restrictScalars ℤ).map (Φ.evaluation : K →+ (Φ → ℂ)).toIntLinearMap

@[simp]
theorem mem_evaluationLattice {Λ : Submodule (𝓞 K) K} {v : Φ → ℂ} :
    v ∈ evaluationLattice Φ Λ ↔ ∃ k ∈ Λ, Φ.evaluation k = v :=
  Iff.rfl

/-- The Eisenstein–Kronecker series of the image of `Λ` in `ℂ^Φ` with `w = 0`, as a sum over
`Λ`. -/
theorem kroneckerSeries_evaluationLattice_eq_tsum [Fintype Φ] [DecidableEq Φ]
    [Nonempty (K →+* ℂ)] (h : Φ → ℝ) (Λ : Submodule (𝓞 K) K) (ν : Φ → ℕ) (z : Φ → ℂ) (s : ℂ) :
    kroneckerSeries h (evaluationLattice Φ Λ) ν z 0 s =
      ∑' l : Λ, kroneckerTerm h ν 0 0 s (z + Φ.evaluation (l : K)) := by
  have : Nonempty Φ := (Set.ne_empty_iff_nonempty.1 Φ.coe_ne_empty).to_subtype
  have hinj : Function.Injective (Φ.evaluation : K →+ (Φ → ℂ)).toIntLinearMap :=
    Φ.evaluation.injective
  rw [kroneckerSeries_eq_tsum]
  refine ((Submodule.equivMapOfInjective _ hinj (Λ.restrictScalars ℤ)).toEquiv.tsum_eq _).symm.trans
    (tsum_congr fun l ↦ kroneckerTerm_zero_right h ν z s _)

variable {Γ : Subgroup (𝓞 K)ˣ} {Λ : Submodule (𝓞 K) K} {t : K} {ι : Type*} {t' : ι → K}

/-- **Splitting the support into cosets.** If the `t'_i` represent the classes of `Γ t` modulo `Λ`,
the nonzero points of `Λ + Γ t` are the nonzero points of the disjoint cosets `t'_i + Λ`. So for
`φ` vanishing at `0`, summing `φ` over the support of the orbit series is summing `φ(t'_i + l)` over
all `i` and `l ∈ Λ`. -/
private theorem hasSum_indicator_unitOrbitSupport_iff {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] {φ : K → E} (hφ : φ 0 = 0) (h₁ : ∀ i, ∃ γ ∈ Γ, t' i - γ • t ∈ Λ)
    (h₂ : ∀ γ ∈ Γ, ∃ i, γ • t - t' i ∈ Λ) (h₃ : ∀ i j, t' i - t' j ∈ Λ → i = j) {S : E} :
    HasSum (fun x : Kˣ ↦ (unitOrbitSupport Γ Λ t).indicator (fun x ↦ φ x) x) S ↔
      HasSum (fun p : ι × Λ ↦ φ (t' p.1 + p.2)) S := by
  classical
  let g : K → E := {k | ∃ γ ∈ Γ, k - γ • t ∈ Λ}.indicator φ
  have hinj : Function.Injective fun p : ι × Λ ↦ t' p.1 + p.2 := fun p q hpq ↦ by
    have hpq : t' p.1 + p.2 = t' q.1 + q.2 := hpq
    have h : p.1 = q.1 := h₃ _ _ <| by
      rw [show t' p.1 - t' q.1 = q.2 - p.2 by linear_combination hpq]
      exact Λ.sub_mem q.2.property p.2.property
    exact Prod.ext h (Subtype.ext (add_left_cancel (h ▸ hpq)))
  have hval : (fun x : Kˣ ↦ (unitOrbitSupport Γ Λ t).indicator (fun x ↦ φ x) x) =
      g ∘ ((↑) : Kˣ → K) := by
    funext x
    simp only [g, Set.indicator_apply, mem_unitOrbitSupport, Function.comp_apply,
      Set.mem_ofPred_eq]
  have hpair : (fun p : ι × Λ ↦ φ (t' p.1 + p.2)) = g ∘ fun p : ι × Λ ↦ t' p.1 + p.2 := by
    funext p
    obtain ⟨γ, hγ, hi⟩ := h₁ p.1
    refine (Set.indicator_of_mem (?_ : t' p.1 + p.2 ∈ _) φ).symm
    exact ⟨γ, hγ, by simpa [add_sub_right_comm] using Λ.add_mem hi p.2.property⟩
  rw [hval, hpair, Units.val_injective.hasSum_iff fun k hk ↦ ?_, hinj.hasSum_iff fun k hk ↦ ?_]
  · refine Set.indicator_of_notMem (?_ : k ∉ {k | ∃ γ ∈ Γ, k - γ • t ∈ Λ}) φ
    rintro ⟨γ, hγ, h⟩
    obtain ⟨i, hi⟩ := h₂ γ hγ
    exact hk ⟨(i, ⟨k - t' i, by simpa using Λ.add_mem h hi⟩), add_sub_cancel _ _⟩
  · have hk0 : k = 0 := by_contra fun h ↦ hk ⟨Units.mk0 k h, rfl⟩
    simp [g, hk0, hφ]

end Unfolding

section Main

variable [DecidableEq Φ] {Γ : Subgroup (𝓞 K)ˣ} {Λ : Submodule (𝓞 K) K} {t : K}
  {ι : Type*} [Fintype ι] {t' : ι → K}

omit [NumberField K] [Fintype Φ] [DecidableEq Φ] in
/-- In the half-plane `Re s > 1 + w / 2`, every exponent `s - μ(σ)`, `σ ∈ Φ`, has positive real
part. -/
private theorem lt_re_of_one_add_div_two_lt {w : ℤ}
    (hw : ∀ σ : K →+* ℂ, μ σ + μ (ComplexEmbedding.conjugate σ) = w)
    (hμ : ∀ σ ∈ Φ, μ σ ≤ μ (star σ)) {s : ℂ} (hs : 1 + (w : ℝ) / 2 < s.re) :
    ∀ σ ∈ Φ, (μ σ : ℝ) < s.re := fun σ hσ ↦ by
  have h₁ : (μ σ : ℝ) ≤ μ (star σ) := by exact_mod_cast hμ σ hσ
  have h₂ : (μ σ : ℝ) + μ (star σ) = w := by exact_mod_cast hw σ
  linarith

omit [Fintype Φ] [DecidableEq Φ] in
/-- The logarithmic embedding restricts to a homomorphism on a group `Γ` of units with countable
image `log Γ` and finite kernel, with as many elements as there are roots of unity in `Γ`. -/
private theorem exists_logEmbedding_restrict (Γ : Subgroup (𝓞 K)ˣ) :
    ∃ ℓ : Additive Γ →+ logSpace K, (∀ γ : Γ, ℓ (.ofMul γ) = logEmbedding K (.ofMul γ.val)) ∧
      ℓ.range = Γ.toAddSubgroup.map (logEmbedding K) ∧
      Nat.card ℓ.ker = Nat.card ↥(Γ ⊓ torsion K) ∧ Finite ℓ.ker ∧ Countable ℓ.range := by
  let ℓ : Additive Γ →+ logSpace K := (logEmbedding K).comp Γ.subtype.toAdditive
  let e : ℓ.ker ≃ ↥(Γ ⊓ torsion K) :=
    { toFun u := ⟨u.val.toMul.val, u.val.toMul.property, logEmbedding_eq_zero_iff.1 u.property⟩
      invFun v := ⟨.ofMul ⟨v.val, v.property.1⟩, logEmbedding_eq_zero_iff.2 v.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have : Finite ↥(Γ ⊓ torsion K) :=
    .of_injective _ (Subgroup.inclusion_injective (inf_le_right : Γ ⊓ torsion K ≤ torsion K))
  have : Countable (𝓞 K)ˣ := Units.val_injective.countable
  have : Countable (Additive Γ) := inferInstanceAs (Countable Γ)
  refine ⟨ℓ, fun _ ↦ rfl, ?_, Nat.card_congr e, .of_equiv _ e.symm,
    ℓ.rangeRestrict_surjective.countable⟩
  ext y
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨.ofMul u.toMul.val, u.toMul.property, hu⟩,
    fun ⟨u, hu, hy⟩ ↦ ⟨.ofMul ⟨u.toMul, hu⟩, hy⟩⟩

omit [Fintype Φ] [DecidableEq Φ] in
/-- Integrating in `y` commutes with restricting the parameter `x` to a set. -/
private theorem integral_indicator_apply {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (logSpace K)] (ρ : Measure (logSpace K)) (S : Set X)
    (g : X → logSpace K → E) (x : X) :
    ∫ y, S.indicator (fun x ↦ g x y) x ∂ρ = S.indicator (fun x ↦ ∫ y, g x y ∂ρ) x := by
  by_cases hx : x ∈ S <;> simp [hx]

open scoped Classical in
/-- The fibre integrals over `F` of the vectors of the support of the orbit series: they are
absolutely summable, and `|Φ|` times their sum is
`|Γ_tors| ∏_σ Γ(s - μ(σ)) E^μ(t, s; Λ, Γ)`. -/
private theorem summable_and_hasSum_setIntegral_fibreIntegrand [Γ.FiniteIndex]
    (hμΓ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (hμ : ∀ σ ∈ Φ, μ σ ≤ μ (star σ)) (hΛ : IsFractional (𝓞 K)⁰ Λ) {w : ℤ}
    (hw : ∀ σ : K →+* ℂ, μ σ + μ (ComplexEmbedding.conjugate σ) = w) {s : ℂ}
    (hs : 1 + (w : ℝ) / 2 < s.re) {F : Set (logSpace K)}
    (hF : IsAddFundamentalDomain (Γ.toAddSubgroup.map (logEmbedding K)) F volume) :
    Summable (fun x : Kˣ ↦ (unitOrbitSupport Γ Λ t).indicator
      (fun x ↦ ∫ y in F, ‖fibreIntegrand Φ μ s (x : K) y‖) x) ∧
    HasSum (fun x : Kˣ ↦ (unitOrbitSupport Γ Λ t).indicator
      (fun x ↦ ∫ y in F, fibreIntegrand Φ μ s (x : K) y) x)
      ((Fintype.card Φ : ℂ)⁻¹ * (Nat.card ↥(Γ ⊓ torsion K) *
        ((∏ σ : Φ, Gamma (s - μ σ.val)) * unitOrbitSeries μ Γ Λ t s))) := by
  have hs' := lt_re_of_one_add_div_two_lt hw hμ hs
  have hcard : (Fintype.card Φ : ℂ) ≠ 0 := by
    have : Nonempty Φ := Φ.equivInfinitePlace.nonempty
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨ℓ, hℓ, hrange, hker, _, _⟩ := exists_logEmbedding_restrict Γ
  rw [← hrange] at hF
  let f : Kˣ → logSpace K → ℂ := fun x y ↦
    (unitOrbitSupport Γ Λ t).indicator (fun x ↦ fibreIntegrand Φ μ s (x : K) y) x
  have hf_mem {x : Kˣ} (hx : x ∈ unitOrbitSupport Γ Λ t) : f x = fibreIntegrand Φ μ s (x : K) :=
    funext fun _ ↦ Set.indicator_of_mem hx _
  have hf_notMem {x : Kˣ} (hx : x ∉ unitOrbitSupport Γ Λ t) : f x = 0 :=
    funext fun _ ↦ Set.indicator_of_notMem hx _
  have hf (γ : Γ) (x : Kˣ) (y : logSpace K) : f (γ • x) y = f x (ℓ (.ofMul γ) +ᵥ y) := by
    rw [Subgroup.smul_def]
    by_cases hx : x ∈ unitOrbitSupport Γ Λ t
    · rw [hf_mem hx, hf_mem ((smul_mem_unitOrbitSupport_iff γ.property).2 hx), hℓ]
      exact fibreIntegrand_smul hμ s (hμΓ γ.property) x y
    · rw [hf_notMem hx, hf_notMem ((smul_mem_unitOrbitSupport_iff γ.property).not.2 hx)]
      rfl
  have hint (x : Kˣ) : Integrable (f x) := by
    by_cases hx : x ∈ unitOrbitSupport Γ Λ t
    · exact hf_mem hx ▸ (integrable_fibreIntegrand_and_integral_eq hμ hs' x).1
    · exact hf_notMem hx ▸ integrable_zero _ _ _
  have hval (x : Kˣ) : ∫ y, f x y = (Fintype.card Φ : ℂ)⁻¹ * ((∏ σ : Φ, Gamma (s - μ σ.val)) *
      (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) x) := by
    by_cases hx : x ∈ unitOrbitSupport Γ Λ t
    · rw [hf_mem hx, Set.indicator_of_mem hx,
        ← (integrable_fibreIntegrand_and_integral_eq hμ hs' x).2, inv_mul_cancel_left₀ hcard]
    · simp [hf_notMem hx, Set.indicator_of_notMem hx]
  have hsum : Summable fun q : MulAction.orbitRel.Quotient Γ Kˣ ↦ ∫ y, ‖f q.out y‖ := by
    obtain ⟨C, hC⟩ := exists_integral_norm_fibreIntegrand_eq hμ hs'
    refine ((summable_norm_indicator_unitOrbitTerm (t := t) hΛ hw hs).mul_left C).congr fun q ↦ ?_
    by_cases hq : q.out ∈ unitOrbitSupport Γ Λ t
    · rw [hf_mem hq, Set.indicator_of_mem hq, hC]
    · simp [hf_notMem hq, Set.indicator_of_notMem hq]
  have : IsCancelSMul Γ Kˣ := .of_smul_eq Γ.subtype Subtype.val_injective rfl
  have h := hF.hasSum_setIntegral_of_smul hf (fun q ↦ hint q.out) hsum
  simp only [hval, tsum_mul_left, ← unitOrbitSeries_def, hker, nsmul_eq_mul] at h
  rw [mul_left_comm] at h
  refine ⟨(hF.summable_setIntegral_norm_of_smul hf (fun q ↦ hint q.out) hsum).congr fun x ↦ ?_,
    h.congr_fun fun x ↦ (integral_indicator_apply _ _ _ x).symm⟩
  simp only [f, norm_indicator_eq_indicator_norm]
  exact integral_indicator_apply _ _ _ x

open scoped Classical in
/-- **Fibre integration of Eisenstein–Kronecker series.** Let `Γ` be a unit group of finite index,
`Λ ⊆ K` a fractional `𝓞 K`-module, and `μ` an infinity type trivial on `Γ` with constant conjugate
sum `w` and `μ(σ) ≤ μ(conj σ)` for `σ` in the CM type `Φ`. Let the `t'_i` represent the classes of
`Γ t` modulo `Λ`, and let `F` be a fundamental domain for the logarithms of `Γ`. Then for
`Re s > 1 + w / 2`, with `a_σ = s - μ(σ)`, `ν_σ = μ(conj σ) - μ(σ)` and `r = r(y)` the point of the
torus `∏_σ r_σ = 1` with logarithmic coordinates `y`,

`|Γ_tors| ∏_σ Γ(a_σ) · E^μ(t, s; Λ, Γ)
  = |Φ| ∑_i ∫_F Γ(∑_σ a_σ) K^ν(H_r; t'_i, 0, ∑_σ a_σ; Λ) ∏_σ r_σ^a_σ dy`. -/
theorem card_mul_prod_Gamma_mul_unitOrbitSeries_eq [Γ.FiniteIndex]
    (hμΓ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (hμ : ∀ σ ∈ Φ, μ σ ≤ μ (star σ)) (hΛ : IsFractional (𝓞 K)⁰ Λ) {w : ℤ}
    (hw : ∀ σ : K →+* ℂ, μ σ + μ (ComplexEmbedding.conjugate σ) = w) {s : ℂ}
    (hs : 1 + (w : ℝ) / 2 < s.re) (h₁ : ∀ i, ∃ γ ∈ Γ, t' i - γ • t ∈ Λ)
    (h₂ : ∀ γ ∈ Γ, ∃ i, γ • t - t' i ∈ Λ) (h₃ : ∀ i j, t' i - t' j ∈ Λ → i = j)
    {F : Set (logSpace K)}
    (hF : IsAddFundamentalDomain (Γ.toAddSubgroup.map (logEmbedding K)) F volume) :
    (Nat.card ↥(Γ ⊓ torsion K) : ℂ) *
        ((∏ σ : Φ, Gamma (s - μ σ.val)) * unitOrbitSeries μ Γ Λ t s) =
      Fintype.card Φ * ∑ i, ∫ y in F, Gamma (∑ σ : Φ, (s - μ σ.val)) *
        kroneckerSeries (productOnePoint Φ y) (evaluationLattice Φ Λ) (numeratorIndex Φ μ)
          (Φ.evaluation (t' i)) 0 (∑ σ : Φ, (s - μ σ.val)) *
        ∏ σ : Φ, (productOnePoint Φ y σ : ℂ) ^ (s - μ σ.val) := by
  have hs' := lt_re_of_one_add_div_two_lt hw hμ hs
  have hcard : (Fintype.card Φ : ℂ) ≠ 0 := by
    have : Nonempty Φ := Φ.equivInfinitePlace.nonempty
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨hsum, hhas⟩ := summable_and_hasSum_setIntegral_fibreIntegrand (t := t) hμΓ hμ hΛ hw hs hF
  rw [hasSum_indicator_unitOrbitSupport_iff (φ := fun k ↦ ∫ y in F, fibreIntegrand Φ μ s k y)
    (by simp [fibreIntegrand_zero]) h₁ h₂ h₃] at hhas
  have hsum' := ((hasSum_indicator_unitOrbitSupport_iff
    (φ := fun k ↦ ∫ y in F, ‖fibreIntegrand Φ μ s k y‖)
    (by simp [fibreIntegrand_zero]) h₁ h₂ h₃).1 hsum.hasSum).summable
  -- Each coset contributes the integral of its Eisenstein–Kronecker series.
  have hcoset (i : ι) : ∑' l : Λ, ∫ y in F, fibreIntegrand Φ μ s (t' i + l) y =
      ∫ y in F, Gamma (∑ σ : Φ, (s - μ σ.val)) *
        kroneckerSeries (productOnePoint Φ y) (evaluationLattice Φ Λ) (numeratorIndex Φ μ)
          (Φ.evaluation (t' i)) 0 (∑ σ : Φ, (s - μ σ.val)) *
        ∏ σ : Φ, (productOnePoint Φ y σ : ℂ) ^ (s - μ σ.val) := by
    have hint (l : Λ) : IntegrableOn (fibreIntegrand Φ μ s (t' i + l)) F := by
      rcases eq_or_ne (t' i + l) 0 with h0 | h0
      · simp [h0, funext (fibreIntegrand_zero (Φ := Φ) (μ := μ) s), IntegrableOn]
      · exact (integrable_fibreIntegrand_and_integral_eq hμ hs' (Units.mk0 _ h0)).1.integrableOn
    have hi : Summable fun l : Λ ↦ ∫ y in F, ‖fibreIntegrand Φ μ s (t' i + l) y‖ :=
      hsum'.prod_factor i
    rw [(hasSum_integral_of_summable_integral_norm hint hi).tsum_eq]
    refine setIntegral_congr_fun₀ ?_ fun y _ ↦ ?_
    · exact hF.nullMeasurableSet
    · simp only [fibreIntegrand, tsum_mul_left, tsum_mul_right, map_add,
        ← kroneckerSeries_evaluationLattice_eq_tsum]
  rw [← tsum_fintype (L := .unconditional ι), ← tsum_congr hcoset,
    ← hhas.summable.tsum_prod, hhas.tsum_eq, mul_inv_cancel_left₀ hcard]

open scoped Classical in
/-- **Fibre integration for a critical type** (Kings–Sprang, Lemma 3.26). Let `μ = β - α` be
critical for `Φ`, let `Γ` contain no root of unity except `1`, and let the remaining data be as in
`TauCeti.EisensteinKronecker.card_mul_prod_Gamma_mul_unitOrbitSeries_eq`. With `d = |Φ|` and
`|α| = ∑_σ α_σ`, for `Re s > 1 + w / 2`,

`∏_σ Γ(α_σ + s) · E^(β, α)(t, s; Λ, Γ)
  = d ∑_i ∫_F Γ(|α| + d s) K^(β + α)(H_r; t'_i, 0, |α| + d s; Λ) ∏_σ r_σ^(α_σ + s) dy`. -/
theorem prod_Gamma_mul_unitOrbitSeries_eq_of_isCriticalFor [Γ.FiniteIndex]
    (hΓ : Γ ⊓ torsion K = ⊥)
    (hμΓ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (hμ : μ.IsCriticalFor Φ) (hΛ : IsFractional (𝓞 K)⁰ Λ) {w : ℤ}
    (hw : ∀ σ : K →+* ℂ, μ σ + μ (ComplexEmbedding.conjugate σ) = w) {s : ℂ}
    (hs : 1 + (w : ℝ) / 2 < s.re) (h₁ : ∀ i, ∃ γ ∈ Γ, t' i - γ • t ∈ Λ)
    (h₂ : ∀ γ ∈ Γ, ∃ i, γ • t - t' i ∈ Λ) (h₃ : ∀ i j, t' i - t' j ∈ Λ → i = j)
    {F : Set (logSpace K)}
    (hF : IsAddFundamentalDomain (Γ.toAddSubgroup.map (logEmbedding K)) F volume) :
    (∏ σ : Φ, Gamma (μ.valueIndex Φ σ + s)) * unitOrbitSeries μ Γ Λ t s =
      Fintype.card Φ * ∑ i, ∫ y in F, Gamma (∑ σ : Φ, μ.valueIndex Φ σ + Fintype.card Φ * s) *
        kroneckerSeries (productOnePoint Φ y) (evaluationLattice Φ Λ)
          (fun σ ↦ μ.dualIndex Φ ⟨star σ.val, by simp⟩ + μ.valueIndex Φ σ)
          (Φ.evaluation (t' i)) 0 (∑ σ : Φ, μ.valueIndex Φ σ + Fintype.card Φ * s) *
        ∏ σ : Φ, (productOnePoint Φ y σ : ℂ) ^ (μ.valueIndex Φ σ + s) := by
  have hle (σ) (hσ : σ ∈ Φ) : μ σ ≤ μ (star σ) :=
    (hμ.apply_neg hσ).le.trans (hμ.apply_nonneg (by simpa using hσ))
  have h := card_mul_prod_Gamma_mul_unitOrbitSeries_eq hμΓ hle hΛ hw hs h₁ h₂ h₃ hF
  have ha (σ : Φ) : s - (μ σ.val : ℂ) = μ.valueIndex Φ σ + s := by
    rw [hμ.apply_eq_neg_valueIndex σ]
    push_cast
    ring
  have hν : numeratorIndex Φ μ = fun σ ↦
      μ.dualIndex Φ ⟨star σ.val, by simp⟩ + μ.valueIndex Φ σ :=
    funext fun σ ↦ numeratorIndex_eq_of_isCriticalFor hμ σ
  have hS : ∑ σ : Φ, (μ.valueIndex Φ σ + s) =
      ((∑ σ : Φ, μ.valueIndex Φ σ : ℕ) : ℂ) + Fintype.card Φ * s := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_sum]
  simpa only [ha, hν, hS, hΓ, Subgroup.card_bot, Nat.cast_one, one_mul] using h

end Main

end TauCeti.EisensteinKronecker
