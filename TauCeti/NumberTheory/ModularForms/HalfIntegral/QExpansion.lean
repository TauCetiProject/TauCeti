/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.Bounds
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankOne
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Fourier coefficients of modular forms of half-integral weight

For a form `f` of weight `k + 1/2` on `Γ` and `n ∈ ℤ`, the `n`-th Fourier coefficient is the
horizontal-line integral `a(n) = ∫₀¹ f(x + i) e(-n(x + i)) dx`, `e(w) = exp(2πiw)`
(`TauCeti.HalfIntegralForm.coeff`). It is linear in `f` for every `Γ`.

When `T = (1 1; 0 1) ∈ Γ`, the theta automorphy factor `j(T, z)` is `1`, so `f` has period `1`;
it is bounded at `i∞` by the cusp condition at `A = 1`. Mathlib's theory of `q`-expansions then
applies with `q = e(z)`, and

* the integral coefficients are the coefficients of Mathlib's `qExpansion 1 f`, so
  `f(z) = ∑_{n ≥ 0} a(n) qⁿ`;
* holomorphy at `i∞` excludes negative exponents: `a(n) = 0` for `n < 0`;
* a form is determined by its Fourier coefficients.

Both coefficient statements go through the Fourier coefficients of `x ↦ f(x + i)` on `[0, 1]`:
Mathlib's `UpperHalfPlane.qExpansion_coeff_eq_exp_mul_fourierCoeffOn` and
`UpperHalfPlane.fourierCoeffOn_neg_eq_zero`, for bounded holomorphic periodic functions on `ℍ`.

For `θ(z) = jacobiTheta (2 z) = 1 + 2q + 2q⁴ + 2q⁹ + ⋯` the coefficients are `1` at `n = 0`, `2`
at the positive squares and `0` elsewhere, for every `Γ`; this is the expansion of the theta series
of the lattice `ℤ` at `2z` (`ZLattice.hasSum_thetaSeries_span_one_qParam`).

## Main definitions

* `TauCeti.HalfIntegralForm.coeff f n`: the `n`-th Fourier coefficient of `f`.

## Main results

* `TauCeti.HalfIntegralForm.coeff_add`, `TauCeti.HalfIntegralForm.coeff_smul`: linearity.
* `TauCeti.HalfIntegralForm.periodic_comp_ofComplex`: forms on `Γ ∋ T` have period `1`.
* `TauCeti.HalfIntegralForm.coeff_natCast_eq_qExpansion_coeff`: for `T ∈ Γ`, `a(n)` is the `n`-th
  coefficient of `qExpansion 1 f`.
* `TauCeti.HalfIntegralForm.hasSum_coeff`: for `T ∈ Γ`, `f(z) = ∑_{n ≥ 0} a(n) qⁿ`.
* `TauCeti.HalfIntegralForm.coeff_eq_zero_of_neg`: for `T ∈ Γ`, `a(n) = 0` when `n < 0`.
* `TauCeti.HalfIntegralForm.coeff_injective`: for `T ∈ Γ`, a form is determined by its
  coefficients.
* `TauCeti.HalfIntegralForm.coeff_thetaPow_zero`: the coefficients of `θ`.
* `TauCeti.HalfIntegralForm.coeff_zero_thetaPow`: the constant coefficient of `θ^{2k+1}` is `1`.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. **97** (1973), §1.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §1.
-/

public section

open Complex Filter
open UpperHalfPlane hiding I
open scoped Real Topology Manifold MatrixGroups

namespace TauCeti

namespace HalfIntegralForm

variable {k : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-! ### The coefficients as integrals -/

/-- **The `n`-th Fourier coefficient** of a form of half-integral weight, the horizontal-line
integral `a(n) = ∫₀¹ f(x + i) e(-n(x + i)) dx` with `e(w) = exp(2πiw)`. When `T ∈ Γ` it is the
`n`-th coefficient of the expansion `f(z) = ∑_{n ≥ 0} a(n) e(n z)`
(`TauCeti.HalfIntegralForm.hasSum_coeff`). -/
noncomputable def coeff (f : HalfIntegralForm k Γ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, f ⟨x + I, by simp⟩ * cexp (-2 * π * I * n * (x + I))

/-- The defining integral of `TauCeti.HalfIntegralForm.coeff`. -/
theorem coeff_def (f : HalfIntegralForm k Γ) (n : ℤ) :
    coeff f n = ∫ x in (0 : ℝ)..1, f ⟨x + I, by simp⟩ * cexp (-2 * π * I * n * (x + I)) :=
  (rfl)

/-- The integrand of a coefficient is continuous in the real variable. -/
private theorem continuous_coeff_integrand (f : HalfIntegralForm k Γ) (n : ℤ) :
    Continuous fun x : ℝ ↦ f ⟨x + I, by simp⟩ * cexp (-2 * π * I * n * (x + I)) :=
  (f.holo.continuous.comp (by fun_prop : Continuous fun x : ℝ ↦ (⟨x + I, by simp⟩ : ℍ))).mul
    (by fun_prop)

/-- The coefficients of a sum are the sums of the coefficients. -/
@[simp]
theorem coeff_add (f g : HalfIntegralForm k Γ) (n : ℤ) :
    coeff (f + g) n = coeff f n + coeff g n := by
  simp only [coeff_def, add_apply, add_mul]
  exact intervalIntegral.integral_add ((continuous_coeff_integrand f n).intervalIntegrable _ _)
    ((continuous_coeff_integrand g n).intervalIntegrable _ _)

/-- The coefficients of a scalar multiple are the scalar multiples of the coefficients. -/
@[simp]
theorem coeff_smul (c : ℂ) (f : HalfIntegralForm k Γ) (n : ℤ) :
    coeff (c • f) n = c * coeff f n := by
  simp only [coeff_def, smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul]

/-- The coefficients of the zero form vanish. -/
@[simp]
theorem coeff_zero (n : ℤ) : coeff (0 : HalfIntegralForm k Γ) n = 0 := by
  simpa using coeff_smul 0 (0 : HalfIntegralForm k Γ) n

/-- The coefficients of `-f` are the negatives of those of `f`. -/
@[simp]
theorem coeff_neg (f : HalfIntegralForm k Γ) (n : ℤ) : coeff (-f) n = -coeff f n := by
  simpa using coeff_smul (-1) f n

/-- The coefficients of a difference are the differences of the coefficients. -/
@[simp]
theorem coeff_sub (f g : HalfIntegralForm k Γ) (n : ℤ) :
    coeff (f - g) n = coeff f n - coeff g n := by
  simp [sub_eq_add_neg]

/-- Restriction to a subgroup does not change the coefficients. -/
@[simp]
theorem coeff_restrict {Γ' : Subgroup SL(2, ℤ)} (h : Γ' ≤ Γ) (f : HalfIntegralForm k Γ) (n : ℤ) :
    coeff (restrict h f) n = coeff f n := by
  simp [coeff_def]

/-- Casting along an equality of weights does not change the coefficients. -/
@[simp]
theorem coeff_mcast {k' : ℕ} (h : k = k') (f : HalfIntegralForm k Γ) (n : ℤ) :
    coeff (mcast h f) n = coeff f n := by
  simp [coeff_def]

/-- The coefficient as a rescaled Fourier coefficient of the restriction of `f` to the line
`Im z = 1`: `a(n) = e^{2πn} c_n(x ↦ f(x + i))`. -/
theorem coeff_eq_exp_mul_fourierCoeffOn (f : HalfIntegralForm k Γ) (n : ℤ) :
    coeff f n = Real.exp (2 * π * n) *
      AddCircle.fourierCoeffOn one_pos
        (fun x : ℝ ↦ f ⟨x + (1 : ℝ) * I, by simp⟩) n := by
  rw [coeff_def, AddCircle.fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hz : (⟨x + (1 : ℝ) * I, by simp⟩ : ℍ) = ⟨x + I, by simp⟩ :=
    UpperHalfPlane.ext (by simp)
  simp only [hz, AddCircle.fourier_coe_apply, smul_eq_mul, ofReal_exp]
  rw [mul_comm, ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  linear_combination (-2 * π * n : ℂ) * I_sq

/-! ### Period one -/

/-- A form on a group containing `T` is invariant under `z ↦ z + 1`, since `j(T, z) = 1`. -/
theorem apply_one_vadd (f : HalfIntegralForm k Γ) (hT : ModularGroup.T ∈ Γ) (z : ℍ) :
    f ((1 : ℝ) +ᵥ z) = f z := by
  rw [← modular_T_smul, f.apply_smul hT, thetaAutomorphy_T, one_pow, one_mul]

/-- A form on a group containing `T` has period `1`, read on `ℂ` through `ofComplex`. -/
theorem periodic_comp_ofComplex (f : HalfIntegralForm k Γ) (hT : ModularGroup.T ∈ Γ) :
    Function.Periodic (f ∘ ofComplex) 1 :=
  UpperHalfPlane.periodic_comp_ofComplex (f.apply_one_vadd hT)

/-- A form of half-integral weight is bounded at `i∞`: this is the cusp condition at `A = 1`. -/
theorem isBoundedAtImInfty (f : HalfIntegralForm k Γ) : IsBoundedAtImInfty f := by
  obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp (boundedAtCusps_iff.mp f.bdd 1)
  exact isBoundedAtImInfty_iff.mpr ⟨M, A, fun z hz ↦ by simpa using hM z hz⟩

/-! ### The `q`-expansion -/

/-- The cusp function of a form on a group containing `T` is analytic at `q = 0`. -/
theorem analyticAt_cuspFunction_zero (f : HalfIntegralForm k Γ) (hT : ModularGroup.T ∈ Γ) :
    AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos (f.periodic_comp_ofComplex hT) f.holo
    f.isBoundedAtImInfty

/-- **The `q`-expansion of a form on a group containing `T`**: `f(z) = ∑_{n ≥ 0} b(n) qⁿ` with
`q = e(z)` and `b(n)` the coefficients of Mathlib's `qExpansion 1 f`. -/
theorem hasSum_qExpansion (f : HalfIntegralForm k Γ) (hT : ModularGroup.T ∈ Γ) (z : ℍ) :
    HasSum (fun n : ℕ ↦ (qExpansion 1 f).coeff n • Function.Periodic.qParam 1 z ^ n) (f z) :=
  UpperHalfPlane.hasSum_qExpansion one_pos (f.periodic_comp_ofComplex hT) f.holo
    f.isBoundedAtImInfty z

/-- **The integral coefficients are the `q`-expansion coefficients** when `T ∈ Γ`. -/
theorem coeff_natCast_eq_qExpansion_coeff (f : HalfIntegralForm k Γ) (hT : ModularGroup.T ∈ Γ)
    (n : ℕ) :
    coeff f n = (qExpansion 1 f).coeff n := by
  rw [qExpansion_coeff_eq_exp_mul_fourierCoeffOn one_pos (f.periodic_comp_ofComplex hT) f.holo
    f.isBoundedAtImInfty one_pos, coeff_eq_exp_mul_fourierCoeffOn]
  simp

/-- **Holomorphy at `i∞` excludes negative exponents**: when `T ∈ Γ`, the coefficients of
negative index vanish. -/
theorem coeff_eq_zero_of_neg (f : HalfIntegralForm k Γ) (hT : ModularGroup.T ∈ Γ) {n : ℤ}
    (hn : n < 0) : coeff f n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m + 1 : ℕ) := ⟨(-n - 1).toNat, by omega⟩
  rw [coeff_eq_exp_mul_fourierCoeffOn, fourierCoeffOn_neg_eq_zero one_pos
    (f.periodic_comp_ofComplex hT) f.holo f.isBoundedAtImInfty one_pos m, mul_zero]

/-- **The Fourier expansion** of a form on a group containing `T`:
`f(z) = ∑_{n ≥ 0} a(n) qⁿ` with `q = e(z)` and `a(n)` the integral coefficients. -/
theorem hasSum_coeff (f : HalfIntegralForm k Γ) (hT : ModularGroup.T ∈ Γ) (z : ℍ) :
    HasSum (fun n : ℕ ↦ coeff f n * Function.Periodic.qParam 1 z ^ n) (f z) := by
  simpa only [coeff_natCast_eq_qExpansion_coeff f hT, smul_eq_mul] using
    f.hasSum_qExpansion hT z

/-- A form on a group containing `T` tends to its constant coefficient at `i∞`. -/
theorem tendsto_atImInfty (f : HalfIntegralForm k Γ) (hT : ModularGroup.T ∈ Γ) :
    Tendsto f atImInfty (𝓝 (coeff f 0)) := by
  have h0 := coeff_natCast_eq_qExpansion_coeff f hT 0
  rw [Nat.cast_zero] at h0
  rw [h0]
  exact tendsto_atImInfty_of_hasSum_qExpansion one_pos (f.hasSum_qExpansion hT)

/-- Two forms on a group containing `T` are equal when their coefficients of nonnegative index
agree. -/
theorem ext_coeff {f g : HalfIntegralForm k Γ} (hT : ModularGroup.T ∈ Γ)
    (h : ∀ n : ℕ, coeff f n = coeff g n) : f = g :=
  ext fun z ↦ (f.hasSum_coeff hT z).unique (by simpa only [h] using g.hasSum_coeff hT z)

/-- **The Fourier coefficients determine a form** on a group containing `T`. -/
theorem coeff_injective (hT : ModularGroup.T ∈ Γ) :
    Function.Injective (coeff : HalfIntegralForm k Γ → ℤ → ℂ) :=
  fun _ _ hfg ↦ ext_coeff hT fun n ↦ congr_fun hfg n

/-! ### The coefficients of `θ` -/

/-- **The coefficients of `θ`**: `θ(z) = jacobiTheta (2 z) = ∑_{n ∈ ℤ} q^{n²}` has coefficient
`1` at `0`, `2` at every positive square and `0` elsewhere (in particular at every negative
index), on every group `Γ`. -/
theorem coeff_thetaPow_zero (n : ℤ) :
    coeff (thetaPow 0 : HalfIntegralForm 0 Γ) n =
      if n = 0 then 1 else if IsSquare n then 2 else 0 := by
  have hT : ModularGroup.T ∈ (⊤ : Subgroup SL(2, ℤ)) := Subgroup.mem_top _
  rw [← restrict_thetaPow (le_top : Γ ≤ ⊤), coeff_restrict]
  rcases lt_or_ge n 0 with hn | hn
  · have hsq : ¬IsSquare n := fun h ↦ (h.nonneg).not_gt hn
    rw [coeff_eq_zero_of_neg _ hT hn]
    simp [hn.ne, hsq]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hsum (τ : ℍ) : HasSum (fun m : ℕ ↦
      (if m = 0 then (1 : ℂ) else if IsSquare m then 2 else 0) • Function.Periodic.qParam 1 τ ^ m)
      ((thetaPow 0 : HalfIntegralForm 0 ⊤) τ) := by
    -- `θ(τ) = θ_ℤ(2τ)` and `e(2τ / 2) = e(τ)`.
    let τ₂ : ℍ := ⟨2 * τ, by simpa using τ.im_pos⟩
    have hq : Function.Periodic.qParam 2 τ₂ = Function.Periodic.qParam 1 τ := by
      simp only [Function.Periodic.qParam, τ₂]
      congr 1
      push_cast
      ring
    simpa [ZLattice.thetaSeries_span_one, hq, τ₂] using
      ZLattice.hasSum_thetaSeries_span_one_qParam τ₂
  rw [coeff_natCast_eq_qExpansion_coeff _ hT,
    ← UpperHalfPlane.qExpansion_coeff_unique one_pos
      ((thetaPow 0).analyticAt_cuspFunction_zero hT) hsum m]
  simp [Int.isSquare_natCast_iff]

/-- `θ^{2k+1}` tends to `1` at `i∞`, since `θ(z) = jacobiTheta (2 z)` does. -/
theorem tendsto_thetaPow_atImInfty (k : ℕ) :
    Tendsto (thetaPow k : HalfIntegralForm k Γ) atImInfty (𝓝 1) := by
  have him : Tendsto (fun z : ℍ ↦ 2 * (z : ℂ)) atImInfty (comap Complex.im atTop) :=
    tendsto_comap_iff.mpr <| ((tendsto_comap.const_mul_atTop two_pos).comp
      tendsto_coe_atImInfty).congr fun z ↦ by simp
  rw [show ⇑(thetaPow k : HalfIntegralForm k Γ) = _ from funext (thetaPow_apply k)]
  simpa using (tendsto_jacobiTheta_comap_im_atTop.comp him).pow (2 * k + 1)

/-- **The constant coefficient of `θ^{2k+1}` is `1`**, on every group `Γ`. -/
@[simp]
theorem coeff_zero_thetaPow (k : ℕ) : coeff (thetaPow k : HalfIntegralForm k Γ) 0 = 1 := by
  have hT : ModularGroup.T ∈ (⊤ : Subgroup SL(2, ℤ)) := Subgroup.mem_top _
  rw [← restrict_thetaPow (le_top : Γ ≤ ⊤), coeff_restrict]
  exact tendsto_nhds_unique ((thetaPow k).tendsto_atImInfty hT) (tendsto_thetaPow_atImInfty k)

end HalfIntegralForm

end TauCeti
