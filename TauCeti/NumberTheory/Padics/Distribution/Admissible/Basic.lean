/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Psi
import TauCeti.NumberTheory.Padics.Distribution.Amice.Derivative

/-!
# Admissible distributions: growth of finite order

A locally analytic distribution `μ` on `ℤ_p` is *`r`-admissible*, or has growth of order `r`,
when its stage seminorms grow at most like `p ^ (r h)`:

`‖μ‖_{LA_h} = O(p ^ (r h))`,

where `‖μ‖_{LA_h}` is the norm of `μ` on the functions analytic on the discs of radius `p⁻ʰ`. This
is the growth condition of Pollack–Stevens' `h`-admissible distributions (with `h = r` and
`s = p⁻ʰ` in their notation), and condition (d) of Colmez's description of the distributions of
order `r`. The `r`-admissible distributions form the `K`-subspace
`TauCeti.LocallyAnalyticDistribution.admissible p K r`.

The order is read off the moments `bₙ = μ (x ↦ (x choose n))`, the coefficients of the Amice
transform `A_μ = ∑ bₙ Tⁿ`. Write `ℓ(n)` for the number of base-`p` digits of `n`. For `r ≥ 0`,

* `μ` is `r`-admissible exactly when `‖bₙ‖ = O(p ^ (r ℓ(n)))`, that is, `v_p(bₙ) + r ℓ(n)` is
  bounded below (`mem_admissible_iff_norm_coeff_amiceTransform_le`);
* `μ` is `r`-admissible exactly when the Gauss norms of `A_μ` at the radii
  `r_h = p ^ (-1 / ((p - 1) pʰ))` are `O(p ^ (r h))`
  (`mem_admissible_iff_gaussNorm_amiceTransform_le`, which holds for every real `r`);
* `μ` is `r`-admissible exactly when its values on the coordinate functions of the analytic stages,
  the functions equal to `((x - a) / pʰ)ᵏ` on a disc `a + pʰℤ_p` and to `0` elsewhere, are
  `O(p ^ (r h))` uniformly in the disc and the exponent
  (`mem_admissible_iff_norm_apply_ofStage_single_le`). These values are the integrals
  `∫_{a + pʰℤ_p} ((x - a) / pʰ)ᵏ μ`, for `a` the natural representative of its class.

The first criterion rests on Legendre's formula: a polynomial weight `p ^ (r ℓ(n))` loses against
the factorial weights `‖⌊n / pʰ⌋!‖` of Amice's bases, which decay geometrically in `n`
(`TauCeti.exists_rpow_length_digits_mul_norm_factorial_le`).

Orders add under convolution, bounded measures and point masses have order `0`, and only the zero
distribution has negative order. Multiplication by `x`, dilations, `φ`, `ψ` and restriction to
residue classes preserve the order, since they change each stage seminorm only up to a bounded shift
of the level.

When `K` is a normed `ℚ_p`-algebra, hence of characteristic zero, the transpose derivative `d`
shifts the order by exactly one: `d μ` is `(r + 1)`-admissible if and only if `μ` is `r`-admissible.
On Amice transforms `d` is multiplication by `log (1 + T)`, whose Gauss norm at the radius `r_h` is
at least a constant multiple of `pʰ`. In particular the `n`-th derivative of a nonzero bounded
measure has order exactly `n`; the simplest example is the `n`-th derivative at zero
`dⁿδ₀ : f ↦ f⁽ⁿ⁾(0)`, whose Amice transform is `log (1 + T) ^ n`.

Colmez defines the distributions of order `r` as those extending continuously to the Banach space
`C^r(ℤ_p, K)` of functions of class `C^r`, and proves that this is equivalent to the conditions
above. That identification is in `TauCeti.NumberTheory.Padics.Distribution.Admissible.ClassC`.

## Main definitions

* `TauCeti.LocallyAnalyticDistribution.admissible p K r`: the `r`-admissible distributions, with
  `TauCeti.LocallyAnalyticDistribution.mem_admissible_iff_isBigO` restating the definition in
  Landau notation.

## Main results

* `TauCeti.LocallyAnalyticDistribution.mem_admissible_iff_norm_coeff_amiceTransform_le`,
  `TauCeti.LocallyAnalyticDistribution.mem_admissible_iff_gaussNorm_amiceTransform_le` and
  `TauCeti.LocallyAnalyticDistribution.mem_admissible_iff_norm_apply_ofStage_single_le`: the
  moment, disc-norm and Riemann-sum criteria.
* `TauCeti.LocallyAnalyticDistribution.mul_mem_admissible`: orders add under convolution.
* `TauCeti.LocallyAnalyticDistribution.derivative_mem_admissible_iff`,
  `TauCeti.LocallyAnalyticDistribution.iterate_derivative_mem_admissible_iff`: `d` shifts the order
  by exactly one and `dⁿ` by exactly `n`.
* `TauCeti.LocallyAnalyticDistribution.iterate_derivative_mem_admissible_iff_le`: the `n`-th
  derivative of a nonzero bounded measure has order exactly `n`.
* `TauCeti.LocallyAnalyticDistribution.mulCoord_mem_admissible`,
  `TauCeti.LocallyAnalyticDistribution.mapMulLeft_mem_admissible`,
  `TauCeti.LocallyAnalyticDistribution.psi_mem_admissible` and
  `TauCeti.LocallyAnalyticDistribution.restrictResidue_mem_admissible`: multiplication by `x`,
  dilations (among them `φ`), `ψ` and restriction to residue classes preserve the order.
* `TauCeti.LocallyAnalyticDistribution.admissible_eq_bot_of_neg`: negative orders are trivial.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.1, Lemma II.1.1, and
  §II.3.1, Proposition II.3.1.
* R. Pollack and G. Stevens, *Overconvergent modular symbols and p-adic L-functions*, Ann. Sci.
  Éc. Norm. Supér. 44 (2011), Definition 6.1.
-/

public section

open Filter Topology Nat

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

variable (p K) in
/-- The **`r`-admissible distributions**, or distributions with growth of order `r`: those whose
stage seminorms satisfy `‖μ‖_{LA_h} = O(p ^ (r h))`, that is, `‖μ‖_{LA_h} ≤ C p ^ (r h)` for some
constant `C` and every level `h`. -/
def admissible (r : ℝ) : Submodule K (LocallyAnalyticDistribution p K) where
  carrier := {μ | ∃ C, ∀ h : ℕ, stageSeminorm h μ ≤ C * (p : ℝ) ^ (r * h)}
  add_mem' := by
    rintro μ ν ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun h ↦ ((map_add_le_add _ μ ν).trans (add_le_add (hC h) (hD h))).trans_eq
      (add_mul _ _ _).symm⟩
  zero_mem' := ⟨0, fun h ↦ by rw [map_zero, zero_mul]⟩
  smul_mem' := by
    rintro a μ ⟨C, hC⟩
    refine ⟨‖a‖ * C, fun h ↦ ?_⟩
    rw [map_smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC h) (norm_nonneg a)

variable {r s : ℝ} {μ ν : LocallyAnalyticDistribution p K}

/-- A distribution is `r`-admissible when its stage seminorms are bounded by `C p ^ (r h)`. -/
theorem mem_admissible_iff :
    μ ∈ admissible p K r ↔ ∃ C, ∀ h : ℕ, stageSeminorm h μ ≤ C * (p : ℝ) ^ (r * h) :=
  Iff.rfl

/-- In Landau notation, as in Pollack–Stevens' definition: a distribution is `r`-admissible
exactly when `‖μ‖_{LA_h} = O(p ^ (r h))` as `h → ∞`. -/
theorem mem_admissible_iff_isBigO :
    μ ∈ admissible p K r ↔
      (fun h : ℕ ↦ stageSeminorm h μ) =O[atTop] fun h : ℕ ↦ (p : ℝ) ^ (r * h) := by
  rw [mem_admissible_iff, ← Nat.cofinite_eq_atTop, Asymptotics.isBigO_cofinite_iff fun h hh ↦
    absurd hh (Real.rpow_pos_of_pos natCast_p_pos _).ne']
  simp only [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg _ _),
    abs_of_pos (Real.rpow_pos_of_pos natCast_p_pos _)]

/-- The constant in a bound `‖μ‖_{LA_h} ≤ C p ^ (r h)` is nonnegative. -/
private theorem nonneg_of_forall_stageSeminorm_le {C : ℝ}
    (hC : ∀ h : ℕ, stageSeminorm h μ ≤ C * (p : ℝ) ^ (r * h)) : 0 ≤ C := by
  simpa using (apply_nonneg _ _).trans (hC 0)

/-- Admissibility is monotone in the order. -/
theorem admissible_mono : Monotone (admissible p K) := by
  rintro r s hrs μ ⟨C, hC⟩
  refine ⟨C, fun h ↦ (hC h).trans (mul_le_mul_of_nonneg_left ?_
    (nonneg_of_forall_stageSeminorm_le hC))⟩
  exact Real.rpow_le_rpow_of_exponent_le one_lt_natCast_p.le
    (mul_le_mul_of_nonneg_right hrs (Nat.cast_nonneg h))

/-- **Negative orders are trivial.** The stage seminorms increase with the level, so a bound
`C p ^ (r h)` tending to zero forces them all to vanish. -/
theorem admissible_eq_bot_of_neg (hr : r < 0) : admissible p K r = ⊥ := by
  refine eq_bot_iff.mpr fun μ ⟨C, hC⟩ ↦ (Submodule.mem_bot K).mpr <|
    eq_zero_of_forall_stageSeminorm_eq_zero fun k ↦ le_antisymm ?_ (apply_nonneg _ _)
  have hp1 := one_lt_natCast_p (p := p)
  have hlim : Tendsto (fun h : ℕ ↦ C * (p : ℝ) ^ (r * h)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by positivity) r)
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 hr)).const_mul C
    simpa only [mul_zero, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ p)] using this
  exact ge_of_tendsto hlim
    (eventually_atTop.mpr ⟨k, fun h hkh ↦ (stageSeminorm_mono μ hkh).trans (hC h)⟩)

/-- **Orders add under convolution**: the convolution of an `r`-admissible and an `s`-admissible
distribution is `(r + s)`-admissible. -/
theorem mul_mem_admissible (hμ : μ ∈ admissible p K r) (hν : ν ∈ admissible p K s) :
    μ * ν ∈ admissible p K (r + s) := by
  obtain ⟨C, hC⟩ := hμ
  obtain ⟨D, hD⟩ := hν
  have hC0 := nonneg_of_forall_stageSeminorm_le hC
  refine ⟨C * D, fun h ↦ (stageSeminorm_mul_le h μ ν).trans ?_⟩
  calc stageSeminorm h μ * stageSeminorm h ν
      ≤ (C * (p : ℝ) ^ (r * h)) * (D * (p : ℝ) ^ (s * h)) :=
        mul_le_mul (hC h) (hD h) (apply_nonneg _ _) (mul_nonneg hC0 (by positivity))
    _ = C * D * (p : ℝ) ^ ((r + s) * h) := by
        rw [add_mul, Real.rpow_add natCast_p_pos]
        ring

/-- Every point mass is `0`-admissible: its stage seminorms all equal `1`. -/
theorem dirac_mem_admissible_zero (x : ℤ_[p]) : dirac x ∈ admissible p K 0 :=
  ⟨1, fun h ↦ by simp⟩

/-- The convolution unit `δ₀` is `0`-admissible. -/
theorem one_mem_admissible_zero : (1 : LocallyAnalyticDistribution p K) ∈ admissible p K 0 :=
  dirac_mem_admissible_zero 0

/-- Every bounded measure is `0`-admissible: its stage seminorms are bounded by its norm. -/
theorem ofMeasure_mem_admissible_zero (μ : AbstractMeasure ℤ_[p] K K) :
    ofMeasure μ ∈ admissible p K 0 :=
  ⟨‖AbstractMeasure.toCLMEquiv μ‖, fun h ↦ by simpa using stageSeminorm_ofMeasure_le μ h⟩

/-! ### Stability under the standard operators -/

/-- A distribution whose stage seminorms are bounded by those of an `r`-admissible distribution,
at levels shifted by a constant `c`, is again `r`-admissible. -/
theorem mem_admissible_of_stageSeminorm_le (hμ : μ ∈ admissible p K r) (c : ℕ)
    (hν : ∀ h, stageSeminorm h ν ≤ stageSeminorm (h + c) μ) : ν ∈ admissible p K r := by
  obtain ⟨C, hC⟩ := hμ
  refine ⟨C * (p : ℝ) ^ (r * c), fun h ↦ (hν h).trans ((hC (h + c)).trans_eq ?_)⟩
  rw [Nat.cast_add, mul_add, Real.rpow_add natCast_p_pos]
  ring

/-- Multiplication by the coordinate `x` preserves `r`-admissibility. -/
theorem mulCoord_mem_admissible (hμ : μ ∈ admissible p K r) : mulCoord μ ∈ admissible p K r :=
  mem_admissible_of_stageSeminorm_le hμ 0 fun h ↦ stageSeminorm_mulCoord_le h μ

/-- Pushforward along `x ↦ a x` preserves `r`-admissibility; for `a = p` this is `φ`. -/
theorem mapMulLeft_mem_admissible (a : ℤ_[p]) (hμ : μ ∈ admissible p K r) :
    mapMulLeft a μ ∈ admissible p K r :=
  mem_admissible_of_stageSeminorm_le hμ 0 fun h ↦ stageSeminorm_mapMulLeft_le a h μ

/-- The operator `ψ` preserves `r`-admissibility. -/
theorem psi_mem_admissible (hμ : μ ∈ admissible p K r) : psi p K μ ∈ admissible p K r :=
  mem_admissible_of_stageSeminorm_le hμ 1 fun h ↦ stageSeminorm_psi_le h μ

/-- Restriction to a residue class `a + pⁿℤ_p` preserves `r`-admissibility. -/
theorem restrictResidue_mem_admissible (n : ℕ) (a : ZMod (p ^ n)) (hμ : μ ∈ admissible p K r) :
    restrictResidue n a μ ∈ admissible p K r :=
  mem_admissible_of_stageSeminorm_le hμ n fun h ↦ (stageSeminorm_restrictResidue_le n a h μ).trans
    (stageSeminorm_mono μ (max_le (Nat.le_add_right h n) (Nat.le_add_left n h)))

/-! ### The moment criterion -/

/-- The `n`-th moment of a distribution is bounded by its stage seminorm at the level `ℓ(n)`,
the number of base-`p` digits of `n`: at that level `n` lies below `pʰ`, so Amice's basis vector
of index `n` is the binomial polynomial `x choose n` itself. -/
theorem norm_coeff_amiceTransform_le_stageSeminorm (μ : LocallyAnalyticDistribution p K) (n : ℕ) :
    ‖(amiceTransform μ).coeff n‖ ≤ stageSeminorm (p.digits n).length μ := by
  rw [stageSeminorm_eq_iSup]
  refine le_trans ?_ (le_ciSup (bddAbove_norm_coeff_amiceTransform_mul_norm_factorial μ _) n)
  rw [Nat.div_eq_of_lt (Nat.lt_base_pow_length_digits hp.out.one_lt), factorial_zero,
    Nat.cast_one, norm_one, mul_one]

/-- The moments of an `r`-admissible distribution satisfy `‖bₙ‖ ≤ C p ^ (r ℓ(n))`, where `ℓ(n)`
is the number of base-`p` digits of `n`. -/
theorem exists_norm_coeff_amiceTransform_le (hμ : μ ∈ admissible p K r) :
    ∃ C, ∀ n, ‖(amiceTransform μ).coeff n‖ ≤ C * (p : ℝ) ^ (r * (p.digits n).length) :=
  hμ.imp fun _ hC n ↦ (norm_coeff_amiceTransform_le_stageSeminorm μ n).trans (hC _)

/-- For `r ≥ 0`, a distribution whose moments satisfy `‖bₙ‖ ≤ C p ^ (r ℓ(n))` is
`r`-admissible, where `ℓ(n)` is the number of base-`p` digits of `n`. -/
theorem mem_admissible_of_norm_coeff_amiceTransform_le (hr : 0 ≤ r) {C : ℝ}
    (hC : ∀ n, ‖(amiceTransform μ).coeff n‖ ≤ C * (p : ℝ) ^ (r * (p.digits n).length)) :
    μ ∈ admissible p K r := by
  obtain ⟨B, hB⟩ := exists_rpow_length_digits_mul_norm_factorial_le p hr
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨C * B, fun h ↦ ?_⟩
  rw [stageSeminorm_eq_iSup]
  refine ciSup_le fun n ↦ ?_
  calc ‖(amiceTransform μ).coeff n‖ * ‖((n / p ^ h)! : K)‖
      ≤ (C * (p : ℝ) ^ (r * (p.digits n).length)) * ‖((n / p ^ h)! : ℚ_[p])‖ :=
        mul_le_mul (hC n) (norm_natCast_le_norm_natCast_padic _) (norm_nonneg _)
          (mul_nonneg hC0 (by positivity))
    _ = C * ((p : ℝ) ^ (r * (p.digits n).length) * ‖((n / p ^ h)! : ℚ_[p])‖) := by ring
    _ ≤ C * (B * (p : ℝ) ^ (r * h)) := mul_le_mul_of_nonneg_left (hB n h) hC0
    _ = C * B * (p : ℝ) ^ (r * h) := by ring

/-- **The moment criterion.** For `r ≥ 0`, a distribution is `r`-admissible exactly when its
moments satisfy `‖bₙ‖ = O(p ^ (r ℓ(n)))`, that is, `v_p(bₙ) + r ℓ(n)` is bounded below, where
`ℓ(n)` is the number of base-`p` digits of `n`. -/
theorem mem_admissible_iff_norm_coeff_amiceTransform_le (hr : 0 ≤ r) :
    μ ∈ admissible p K r ↔
      ∃ C, ∀ n, ‖(amiceTransform μ).coeff n‖ ≤ C * (p : ℝ) ^ (r * (p.digits n).length) :=
  ⟨exists_norm_coeff_amiceTransform_le, fun ⟨_, hC⟩ ↦
    mem_admissible_of_norm_coeff_amiceTransform_le hr hC⟩

/-! ### The Riemann-sum criterion -/

/-- **The Riemann-sum criterion.** A distribution is `r`-admissible exactly when its values on the
coordinate functions of the analytic stages are `O(p ^ (r h))`: the coefficient vector
`single (a, k) 1` of `LA_h` is the function equal to `((x - a) / pʰ)ᵏ` on the disc `a + pʰℤ_p` and
to `0` elsewhere (`TauCeti.AnalyticStage.eval_single`), so its value is the integral
`∫_{a + pʰℤ_p} ((x - a) / pʰ)ᵏ μ`. These vectors form an orthonormal basis of `LA_h`. -/
theorem mem_admissible_iff_norm_apply_ofStage_single_le :
    μ ∈ admissible p K r ↔ ∃ C, ∀ (h : ℕ) (a : ZMod (p ^ h)) (k : ℕ),
      ‖(μ : Module.Dual K (LocallyAnalytic p K K))
        (ofStage K h (ZeroAtInftyContinuousMap.single (a, k) 1))‖ ≤ C * (p : ℝ) ^ (r * h) := by
  classical
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun h a k ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun h ↦ ?_⟩⟩
  · rw [← stage_apply]
    refine ((stage h μ).le_opNorm _).trans ?_
    rw [ZeroAtInftyContinuousMap.norm_single, norm_one, mul_one]
    simpa using hC h
  · have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0 0)
    rw [stageSeminorm_apply, ← ZeroAtInftyContinuousMap.linearCombination_self (stage h μ),
      ZeroAtInftyContinuousMap.opNorm_linearCombination]
    exact lp.norm_le_of_forall_le (by positivity) fun ⟨a, k⟩ ↦ by simpa using hC h a k

/-! ### The disc-norm criterion and the derivative -/

section NormedAlgebra

variable [NormedAlgebra ℚ_[p] K]

/-- **The disc-norm criterion.** A distribution is `r`-admissible exactly when the Gauss norms of
its Amice transform at the radii `r_h = p ^ (-1 / ((p - 1) pʰ))` are `O(p ^ (r h))`. -/
theorem mem_admissible_iff_gaussNorm_amiceTransform_le :
    μ ∈ admissible p K r ↔
      ∃ C, ∀ h : ℕ,
        (amiceTransform μ).gaussNorm norm (amiceRadius p h) ≤ C * (p : ℝ) ^ (r * h) := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun h ↦ (gaussNorm_amiceRadius_le_stageSeminorm μ h).trans (hC h)⟩,
    fun ⟨C, hC⟩ ↦ ⟨p * C * (p : ℝ) ^ r, fun h ↦ ?_⟩⟩
  calc stageSeminorm h μ
      ≤ p * (amiceTransform μ).gaussNorm norm (amiceRadius p (h + 1)) :=
        stageSeminorm_le_mul_gaussNorm_amiceRadius_succ μ h
    _ ≤ p * (C * (p : ℝ) ^ (r * (h + 1 : ℕ))) := mul_le_mul_of_nonneg_left (hC _) natCast_p_pos.le
    _ = p * C * (p : ℝ) ^ r * (p : ℝ) ^ (r * h) := by
        rw [Nat.cast_add_one, mul_add, mul_one, Real.rpow_add natCast_p_pos]
        ring

-- In a normed `ℚ_p`-algebra `p ≠ 0`, so the transpose derivative is defined without assuming
-- characteristic zero separately.
attribute [local instance] neZero_natCast_p

/-- **The transpose derivative raises the order by one**: `d μ` is `(r + 1)`-admissible when `μ`
is `r`-admissible, since `d` multiplies the stage seminorm of level `h` by at most `pʰ`. -/
theorem derivative_mem_admissible (hμ : μ ∈ admissible p K r) :
    derivative μ ∈ admissible p K (r + 1) := by
  obtain ⟨C, hC⟩ := hμ
  refine ⟨C, fun h ↦ (stageSeminorm_derivative_le h μ).trans ?_⟩
  have hnorm : ‖((p : K) ^ h)⁻¹‖ = (p : ℝ) ^ (h : ℝ) := by
    rw [norm_inv, norm_pow, norm_natCast_p (p := p), inv_pow, inv_inv, Real.rpow_natCast]
  rw [hnorm, add_mul, one_mul, Real.rpow_add natCast_p_pos]
  calc (p : ℝ) ^ (h : ℝ) * stageSeminorm h μ ≤ (p : ℝ) ^ (h : ℝ) * (C * (p : ℝ) ^ (r * h)) :=
        mul_le_mul_of_nonneg_left (hC h) (by positivity)
    _ = C * ((p : ℝ) ^ (r * h) * (p : ℝ) ^ (h : ℝ)) := by ring

/-- **The transpose derivative shifts the order by exactly one**: `d μ` is `(r + 1)`-admissible if
and only if `μ` is `r`-admissible. -/
theorem derivative_mem_admissible_iff :
    derivative μ ∈ admissible p K (r + 1) ↔ μ ∈ admissible p K r := by
  refine ⟨fun hμ ↦ ?_, derivative_mem_admissible⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨C, hC⟩ := mem_admissible_iff_gaussNorm_amiceTransform_le.mp hμ
  have h0 := amiceRadius_pos (p := p) 0
  have hp0 := natCast_p_pos (p := p)
  refine mem_admissible_iff_gaussNorm_amiceTransform_le.mpr ⟨C / amiceRadius p 0, fun h ↦ ?_⟩
  -- The Gauss norm is multiplicative and `A_{d μ} = log (1 + T) A_μ`, so the lower bound `pʰ r_0`
  -- for the Gauss norm of `log (1 + T)` can be divided out.
  have hmul := PowerSeries.gaussNorm_mul_of_isRestricted (amiceRadius_pos (p := p) h)
    (onOpenDisc_iff_forall_isRestricted_amiceRadius.mp (PowerSeries.onOpenDisc_log (K := K)) h)
    (onOpenDisc_iff_forall_isRestricted_amiceRadius.mp (onOpenDisc_amiceTransform μ) h)
  rw [← amiceTransform_derivative] at hmul
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  refine le_of_mul_le_mul_left ?_ (pow_pos hp0 h)
  calc (p : ℝ) ^ h * ((amiceTransform μ).gaussNorm norm (amiceRadius p h) * amiceRadius p 0)
      = (p : ℝ) ^ h * amiceRadius p 0 * (amiceTransform μ).gaussNorm norm (amiceRadius p h) := by
        ring
    _ ≤ (amiceTransform (derivative μ)).gaussNorm norm (amiceRadius p h) :=
        (mul_le_mul_of_nonneg_right (pow_mul_amiceRadius_zero_le_gaussNorm_log K h)
          (PowerSeries.gaussNorm_nonneg _ _ _ norm_nonneg)).trans_eq hmul.symm
    _ ≤ C * (p : ℝ) ^ ((r + 1) * h) := hC h
    _ = (p : ℝ) ^ h * (C * (p : ℝ) ^ (r * h)) := by
        rw [add_mul, one_mul, Real.rpow_add hp0, Real.rpow_natCast]
        ring

/-- The `n`-th transpose derivative shifts the order by exactly `n`: `dⁿμ` is `(r + n)`-admissible
if and only if `μ` is `r`-admissible. -/
theorem iterate_derivative_mem_admissible_iff (n : ℕ) :
    derivative^[n] μ ∈ admissible p K (r + n) ↔ μ ∈ admissible p K r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc, derivative_mem_admissible_iff, ih]

/-- **The `n`-th derivative of a nonzero bounded measure has order exactly `n`.** If `μ ≠ 0` has
order `0`, then `dⁿμ : f ↦ μ(f⁽ⁿ⁾)` is `r`-admissible exactly when `n ≤ r`. The point mass
`μ = δ₀ = 1` (`one_mem_admissible_zero`) gives the `n`-th derivative at zero `f ↦ f⁽ⁿ⁾(0)`, whose
Amice transform is `log (1 + T) ^ n`. -/
theorem iterate_derivative_mem_admissible_iff_le (hμ0 : μ ≠ 0) (hμ : μ ∈ admissible p K 0) {n : ℕ} :
    derivative^[n] μ ∈ admissible p K r ↔ (n : ℝ) ≤ r := by
  rw [← sub_add_cancel r n, iterate_derivative_mem_admissible_iff, sub_add_cancel, ← sub_nonneg]
  refine ⟨fun hr ↦ ?_, fun hr ↦ admissible_mono hr hμ⟩
  by_contra! hrn
  exact hμ0 (by rwa [admissible_eq_bot_of_neg hrn, Submodule.mem_bot] at hr)

end NormedAlgebra

end LocallyAnalyticDistribution

end TauCeti
