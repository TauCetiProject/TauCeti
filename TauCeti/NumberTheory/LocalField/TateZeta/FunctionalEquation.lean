/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.SelfDualMeasure
public import TauCeti.NumberTheory.LocalField.TateZeta.Nonarchimedean
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.Units.FormMeasure
import TauCeti.NumberTheory.LocalField.Units.Shell
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Tate's local functional equation over a nonarchimedean local field

Let `K` be a nonarchimedean local field (of either characteristic) with residue field of
cardinality `q` and normalized absolute value `|·|`, `μ` an additive Haar measure on `K`, `ν` a
Haar measure on `Kˣ`, `ψ` an additive character of `K` with values in the unit circle, and
`ω : Kˣ → ℂˣ` a quasi-character of exponent `r` (`‖ω(x)‖ = |x| ^ r`). The test
functions are the locally constant compactly supported `f : K → ℂ` (the Schwartz–Bruhat space
`S(K)`), and the Fourier transform is the one with Tate's positive kernel,

`𝓕f(y) = ∫ ψ(x y) f(x) dμ(x)`,

which is Mathlib's `Fourier.fourierIntegral ψ⁻¹ μ`: Mathlib's transform for `ψ` has the negative
kernel `ψ(-(x y))`, and `ψ⁻¹(-(x y)) = ψ(x y)`. By
`TauCeti.NumberTheory.LocalField.AddChar.SelfDualMeasure`, `𝓕` maps `S(K)` to itself when `ψ` is
continuous and nontrivial. Write
`z(s, ω; f) = ∫_{Kˣ} f(x) ω(x) |x| ^ s dν(x)` (`TauCeti.TateZeta.localZetaIntegral`), which
converges for `re s + r > 0`.

Tate's setting is a continuous nontrivial `ψ`, but the statements below hold for every `ψ`: if
`ψ` is discontinuous, `𝓕f` vanishes off `0`, and if `ψ = 1`, `𝓕f` is a constant, whose zeta
integral `z(1 - s, ω⁻¹; 𝓕f)` is `0` on `re s + r < 1` (the integral diverges unless the constant
is `0`). In both cases both sides of the functional equation are `0`, and so is `γ(s, ω, ψ)`
below on `re s + r < 1`.

**Tate's local functional equation.** For `f, g ∈ S(K)` and `0 < re s + r < 1`,

`z(s, ω; f) z(1 - s, ω⁻¹; 𝓕g) = z(s, ω; g) z(1 - s, ω⁻¹; 𝓕f)`.

The proof is Tate's. Since `ω(u) |u| ^ s · ω⁻¹(u) |u| ^ (1 - s) = |u|`, the substitution
`v = u t` turns the left side into `∫_t (∫_u f(u) 𝓕g(u t) |u| dν(u)) ω⁻¹(t) |t| ^ (1 - s) dν(t)`
(`TauCeti.integral_mul_integral_eq_integral_integral_mul`). The measure `|u| dν(u)` is a
positive multiple of `μ` on `Kˣ`
(`TauCeti.exists_pos_forall_integral_eq_smul_integral_units`), so the inner integral is
a multiple of `∫ f(x) 𝓕g(x t) dμ(x) = ∫∫ f(x) g(y) ψ(x y t) dμ(x) dμ(y)`, which is symmetric
in `f` and `g` (`AddChar.integral_mul_fourierIntegral_mul_comm`).

Evaluating at Tate's test vector `f₀ = 1_{U(K, c(ω))}`, the indicator of the unit subgroup on
which `ω` is trivial (`c(ω)` the conductor exponent), whose zeta integral is the constant
`ν(U(K, c(ω))) ≠ 0`, gives the **gamma factor** `γ(s, ω, ψ) = z(1 - s, ω⁻¹; 𝓕f₀) / z(s, ω; f₀)`
and the functional equation `z(1 - s, ω⁻¹; 𝓕f) = γ(s, ω, ψ) z(s, ω; f)` for all `f`. The factor
does not depend on `ν`, it is holomorphic on `re s + r < 1`, and it is the only constant with this
property. Rescaling `μ` by `c` rescales `𝓕`, hence `γ`, by `c`.

For unramified `ω`, continuous nontrivial `ψ` of conductor exponent `0` and `μ(𝒪[K]) = 1`, `1_𝒪`
is its own transform, so `γ(s, ω, ψ) = L(1 - s, ω⁻¹) / L(s, ω)` with
`L(s, ω) = (1 - ω(ϖ) q ^ (-s))⁻¹` on the strip, and then on the whole half-plane `re s + r < 1` by
the identity theorem: the `ε`-factor is `1`.

## Main definitions

* `TauCeti.TateZeta.gammaTestFunction ω`: Tate's test vector `1_{U(K, c(ω))}`.
* `TauCeti.TateZeta.gammaFactor ω μ ψ s`: the gamma factor `γ(s, ω, ψ)`.

## Main results

* `TauCeti.TateZeta.localZetaIntegral_mul_localZetaIntegral_fourierIntegral_comm`: Tate's
  symmetric identity on the strip `0 < re s + r < 1`.
* `TauCeti.TateZeta.localZetaIntegral_functional_equation`:
  `z(1 - s, ω⁻¹; 𝓕f) = γ(s, ω, ψ) z(s, ω; f)` on the strip, for every Haar measure `ν`.
* `TauCeti.TateZeta.eq_gammaFactor_of_forall`, `TauCeti.TateZeta.gammaFactor_eq`: uniqueness of
  `γ` and its independence of `ν`.
* `TauCeti.TateZeta.differentiableOn_gammaFactor`: `γ` is holomorphic on `re s + r < 1`.
* `TauCeti.TateZeta.gammaFactor_of_unramified`: the unramified computation on `re s + r < 1`,
  from `AddChar.fourierIntegral_indicator_integer`.

Entire functions agreeing with the zeta integrals and with `γ` on their half-planes, the input to
the meromorphic continuation, are in `TauCeti.NumberTheory.LocalField.TateZeta.Continuation`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory*, §2.4, Lemma 2.4.2 and Theorem 2.4.1.
* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, (3.23)–(3.26).
* The argument follows `localTate_existsUnique`, `localZeta_correlation`, `local_fourier_pair` and
  `local_integral_module` in `RiemannMasullo/Ch03_IdelicZeta/Sec3.lean` of the Riemann–Masullo
  formalization (https://github.com/mccorvie/riemann-masullo), which proves the equation at the
  completions of a number field for Bruhat's Schwartz–Bruhat space, with the kernel
  `conj ψ(x y)` and the measures of Tate's thesis. Here `K` is any nonarchimedean local field,
  the measures are arbitrary Haar measures and the kernel is `ψ(x y)`.
-/

public section
noncomputable section

open MeasureTheory Measure Complex ValuativeRel Set
open scoped NNReal ENNReal Topology

namespace TauCeti.TateZeta

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-! ### Tate's local functional equation -/

/-- The local zeta integral `z(s, ω; f)` for `ν` and the normalized absolute value. -/
local notation "𝔷[" ν "]" => localZetaIntegral ν (fun x ↦ (normalizedAbsoluteValue _ x : ℝ))

/-- The Fourier transform `f ↦ ∫ ψ(x y) f(x) dμ(x)` with Tate's kernel. -/
local notation "𝓕[" ψ ", " μ "]" => Fourier.fourierIntegral ψ⁻¹ μ

section FunctionalEquation

variable (μ : Measure K) [μ.IsAddHaarMeasure] (ν : Measure Kˣ) [ν.IsHaarMeasure]
  {ψ : AddChar K Circle}

/-- Tate's correlation: on the strip, `z(s, ω; f) z(1 - s, ω⁻¹; 𝓕g)` is the integral over `t` of
`c⁻¹ ∫ f(x) 𝓕g(x t) dμ(x)` against `ω⁻¹(t) |t| ^ (1 - s) dν(t)`, where `c` relates `μ` to
`|u| dν(u)`. -/
private theorem localZetaIntegral_mul_fourier_eq (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (ω : Kˣ →ₜ* ℂˣ) {c : ℝ} (hμν : ∀ h : K → ℂ,
      ∫ x, h x ∂μ = c • ∫ u : Kˣ, h u * ((normalizedAbsoluteValue K (u : K) : ℝ) : ℂ) ∂ν)
    {f g : K → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) {s : ℂ}
    (hs₀ : 0 < s.re + characterExponent K ω) (hs₁ : s.re + characterExponent K ω < 1) :
    𝔷[ν] ω f s * 𝔷[ν] ω⁻¹ (𝓕[ψ, μ] g) (1 - s) =
      ∫ t : Kˣ, ((c : ℂ)⁻¹ * ∫ x, f x * 𝓕[ψ, μ] g (x * t) ∂μ) *
        ((ω⁻¹ t : ℂ) * ((normalizedAbsoluteValue K (t : K) : ℝ) : ℂ) ^ (1 - s)) ∂ν := by
  -- `c ≠ 0`, since `μ(𝒪[K]) ≠ 0`.
  have hc : c ≠ 0 := by
    rintro rfl
    have hO : IsCompact (𝒪[K] : Set K) := IsNonarchimedeanLocalField.isCompact_closedBall K 1
    have h := hμν ((𝒪[K] : Set K).indicator fun _ ↦ 1)
    rw [integral_indicator_const _ Valuation.isOpen_integer.measurableSet, zero_smul,
      smul_eq_zero, or_iff_left one_ne_zero, measureReal_eq_zero_iff hO.measure_ne_top] at h
    exact Valuation.isOpen_integer.measure_ne_zero μ ⟨0, zero_mem _⟩ h
  have := (Units.isEmbedding_val₀ (G₀ := K)).secondCountableTopology
  have hψ' := AddChar.continuous_inv hψ
  have hgl := AddChar.isLocallyConstant_fourierIntegral hψ' μ hgc
  have hgcc := AddChar.hasCompactSupport_fourierIntegral hψ' (inv_ne_one.2 h1) μ hg hgc
  have hA := localZetaIntegral_convergent ν ω hf hfc hs₀
  have hB := localZetaIntegral_convergent ν ω⁻¹ hgl.continuous hgcc
    (one_sub_re_add_characterExponent_inv_pos hs₁)
  simp only [localZetaIntegral_def]
  rw [integral_mul_integral_eq_integral_integral_mul ν hA hB]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only
  rw [hμν, Complex.real_smul, inv_mul_cancel_left₀ (by exact_mod_cast hc),
    ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have hu : (0 : ℝ) < normalizedAbsoluteValue K (u : K) := by
    exact_mod_cast (normalizedAbsoluteValue K).pos u.ne_zero
  have hu' : ((normalizedAbsoluteValue K (u : K) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hω : (ω u : ℂ) ≠ 0 := (ω u).ne_zero
  simp only [Units.val_mul, map_mul, NNRat.cast_mul, Complex.ofReal_mul,
    ContinuousMonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  rw [Complex.ofReal_mul_cpow hu.le]
  have hpow : ((normalizedAbsoluteValue K (u : K) : ℝ) : ℂ) ^ s *
      ((normalizedAbsoluteValue K (u : K) : ℝ) : ℂ) ^ (1 - s) =
      ((normalizedAbsoluteValue K (u : K) : ℝ) : ℂ) := by
    rw [← cpow_add _ _ hu', add_sub_cancel, cpow_one]
  have hωu : (ω u : ℂ) * (ω u : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hω
  set U := ((normalizedAbsoluteValue K (u : K) : ℝ) : ℂ)
  set A := f u * 𝓕[ψ, μ] g (u * t) * (ω t : ℂ)⁻¹ *
    ((normalizedAbsoluteValue K (t : K) : ℝ) : ℂ) ^ (1 - s)
  linear_combination A * hpow + A * (U ^ s * U ^ (1 - s)) * hωu

omit [μ.IsAddHaarMeasure] in
/-- For a discontinuous `ψ`, the transform `𝓕f` of a locally constant compactly supported `f`
vanishes off `0`: a period `u` of `f` kills `𝓕f(y)` unless `ψ(u y) = 1`, and `ψ` is not trivial
on the neighbourhood `y P ^ m` of `0`, where `P ^ m` is a lattice of periods of `f`. -/
private theorem fourierIntegral_eq_zero_of_not_continuous [μ.IsAddRightInvariant]
    (hψ : ¬ Continuous ψ) {f : K → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f)
    {y : K} (hy : y ≠ 0) : 𝓕[ψ, μ] f y = 0 := by
  obtain ⟨m, hm⟩ := hf.exists_forall_periodic_leAddSubgroup_uniformizer_zpow hfc
  rw [Fourier.fourierIntegral_eq_vectorFourierIntegral]
  refine Function.notMem_support.1 fun hf0 ↦ hψ ?_
  have hya := AddSubgroup.mem_characterAnnihilator.1 <|
    VectorFourier.support_fourierIntegral_subset ψ⁻¹ μ (LinearMap.mul K K) hm hf0
  have h0 : {u | (ψ⁻¹).mulShift y u = 1} ∈ 𝓝 (0 : K) := by
    filter_upwards [(hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_of_mem
      (i := m) trivial] with u hu
    simpa [mul_comm] using hya u hu
  have h := AddChar.setOf_mulShift_eq_one_mem_nhds_zero h0 y⁻¹
  rw [AddChar.mulShift_mulShift, mul_inv_cancel₀ hy, AddChar.mulShift_one] at h
  simpa using AddChar.continuous_inv
    (AddChar.isLocallyConstant_of_setOf_eq_one_mem_nhds_zero h).continuous

omit [μ.IsAddHaarMeasure] [ν.IsHaarMeasure] in
/-- Outside Tate's setting, that is for `ψ` trivial or discontinuous, `z(1 - s, ω⁻¹; 𝓕f) = 0`
on the half-plane `re s + r < 1` for every locally constant compactly supported `f`. For
discontinuous `ψ`, `𝓕f` vanishes off `0`. For `ψ = 1`, `𝓕f` is a constant, invariant under a
uniformizer `ϖ`, while `ω⁻¹(ϖ) |ϖ| ^ (1 - s)` has norm `< 1`. -/
private theorem localZetaIntegral_fourierIntegral_eq_zero [μ.IsAddRightInvariant]
    [ν.IsMulLeftInvariant] (hψ : ¬ (Continuous ψ ∧ ψ ≠ 1)) (ω : Kˣ →ₜ* ℂˣ) {f : K → ℂ}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) {s : ℂ}
    (hs₁ : s.re + characterExponent K ω < 1) : 𝔷[ν] ω⁻¹ (𝓕[ψ, μ] f) (1 - s) = 0 := by
  rcases not_and_or.1 hψ with hψ | h1
  · simp [localZetaIntegral_def,
      fourierIntegral_eq_zero_of_not_continuous μ hψ hf hfc (Units.ne_zero _)]
  obtain rfl := not_ne_iff.1 h1
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  refine localZetaIntegral_eq_zero_of_comp_mul_left ν _ ω⁻¹
    (fun x ↦ coe_normalizedAbsoluteValue_pos x) (fun x y ↦ by simp) (b := ϖ) (c := 1)
    (fun x ↦ by simp [Fourier.fourierIntegral_def]) fun h ↦ ?_
  have hlt := norm_apply_mul_natCard_cpow_lt_one hϖ (one_sub_re_add_characterExponent_inv_pos hs₁)
  rw [one_mul, ← coe_normalizedAbsCpowCharacter_apply, coe_normalizedAbsCpowCharacter_apply_eq_zpow,
    (isUniformizer_def ϖ).1 hϖ, toAdd_ofAdd, zpow_one] at h
  simp only [h, norm_one, lt_self_iff_false] at hlt

variable (ψ) in
/-- **Tate's local functional equation, symmetric form.** For test functions `f`, `g` on `K` and
`s` in the strip `0 < re s + r < 1`, where `r` is the exponent of `ω`,
`z(s, ω; f) z(1 - s, ω⁻¹; 𝓕g) = z(s, ω; g) z(1 - s, ω⁻¹; 𝓕f)`, for every Haar measure `ν` on
`Kˣ`, every additive Haar measure `μ` and the Fourier transform `𝓕f(y) = ∫ ψ(x y) f(x) dμ(x)`.
Tate's setting is a continuous nontrivial `ψ`; for any other `ψ` both sides are `0`. -/
theorem localZetaIntegral_mul_localZetaIntegral_fourierIntegral_comm (ω : Kˣ →ₜ* ℂˣ)
    {f g : K → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f)
    (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) {s : ℂ}
    (hs₀ : 0 < s.re + characterExponent K ω) (hs₁ : s.re + characterExponent K ω < 1) :
    𝔷[ν] ω f s * 𝔷[ν] ω⁻¹ (𝓕[ψ, μ] g) (1 - s) = 𝔷[ν] ω g s * 𝔷[ν] ω⁻¹ (𝓕[ψ, μ] f) (1 - s) := by
  by_cases hψ : Continuous ψ ∧ ψ ≠ 1
  · obtain ⟨hψ, h1⟩ := hψ
    obtain ⟨c, -, hμν⟩ := exists_pos_forall_integral_eq_smul_integral_units μ ν
    rw [localZetaIntegral_mul_fourier_eq μ ν hψ h1 ω hμν hf.continuous hfc hg hgc hs₀ hs₁,
      localZetaIntegral_mul_fourier_eq μ ν hψ h1 ω hμν hg.continuous hgc hf hfc hs₀ hs₁]
    simp_rw [AddChar.integral_mul_fourierIntegral_mul_comm (AddChar.continuous_inv hψ) μ
      (hf.continuous.integrable_of_hasCompactSupport hfc)
      (hg.continuous.integrable_of_hasCompactSupport hgc)]
  · rw [localZetaIntegral_fourierIntegral_eq_zero μ ν hψ ω hf hfc hs₁,
      localZetaIntegral_fourierIntegral_eq_zero μ ν hψ ω hg hgc hs₁, mul_zero, mul_zero]

end FunctionalEquation

/-! ### The gamma factor -/

variable (ω : Kˣ →ₜ* ℂˣ)

/-- **Tate's test vector** for a quasi-character `ω`: the indicator of the unit subgroup
`U(K, c(ω))`, on which `ω` is trivial, `c(ω)` being the conductor exponent. -/
def gammaTestFunction : K → ℂ :=
  (Units.val '' (unitFiltration K (ClassFieldTheory.characterConductorExp K ω) : Set Kˣ)).indicator
    1

omit [MeasurableSpace K] [BorelSpace K] in
/-- Tate's test vector is the indicator of the image of `U(K, c(ω))` in `K`. -/
theorem gammaTestFunction_def :
    gammaTestFunction ω = (Units.val '' (unitFiltration K
      (ClassFieldTheory.characterConductorExp K ω) : Set Kˣ)).indicator 1 := by
  rw [gammaTestFunction]

omit [MeasurableSpace K] [BorelSpace K] in
/-- On units, Tate's test vector is the indicator of `U(K, c(ω))` in `Kˣ`. -/
@[simp]
theorem gammaTestFunction_apply_val (u : Kˣ) :
    gammaTestFunction ω u =
      (unitFiltration K (ClassFieldTheory.characterConductorExp K ω) : Set Kˣ).indicator 1 u := by
  rw [gammaTestFunction_def]
  by_cases hu : u ∈ unitFiltration K (ClassFieldTheory.characterConductorExp K ω)
  · rw [indicator_of_mem (mem_image_of_mem _ hu), indicator_of_mem hu, Pi.one_apply,
      Pi.one_apply]
  · rw [indicator_of_notMem (mt Units.val_injective.mem_set_image.1 hu), indicator_of_notMem hu]

omit [MeasurableSpace K] [BorelSpace K] in
theorem isLocallyConstant_gammaTestFunction : IsLocallyConstant (gammaTestFunction ω) := by
  rw [gammaTestFunction_def]
  exact ((LocallyConstant.const K (1 : ℂ)).indicator
    (isClopen_image_val_unitFiltration _)).isLocallyConstant

omit [MeasurableSpace K] [BorelSpace K] in
theorem hasCompactSupport_gammaTestFunction : HasCompactSupport (gammaTestFunction ω) := by
  rw [gammaTestFunction_def]
  exact HasCompactSupport.intro ((isCompact_unitFiltration _).image Units.continuous_val)
    fun _ hx ↦ indicator_of_notMem hx _

omit [BorelSpace K] in
/-- The Fourier transform `𝓕f₀` of Tate's test vector is locally constant. -/
theorem isLocallyConstant_fourierIntegral_gammaTestFunction {ψ : AddChar K Circle}
    (hψ : Continuous ψ) (μ : Measure K) : IsLocallyConstant (𝓕[ψ, μ] (gammaTestFunction ω)) :=
  AddChar.isLocallyConstant_fourierIntegral (AddChar.continuous_inv hψ) μ
    (hasCompactSupport_gammaTestFunction ω)

/-- The Fourier transform `𝓕f₀` of Tate's test vector has compact support, for every nontrivial
`ψ`: for a discontinuous one, it vanishes off `0`. -/
theorem hasCompactSupport_fourierIntegral_gammaTestFunction {ψ : AddChar K Circle}
    (h1 : ψ ≠ 1) (μ : Measure K) [μ.IsAddRightInvariant] :
    HasCompactSupport (𝓕[ψ, μ] (gammaTestFunction ω)) := by
  by_cases hψ : Continuous ψ
  · exact AddChar.hasCompactSupport_fourierIntegral (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
      μ (isLocallyConstant_gammaTestFunction ω) (hasCompactSupport_gammaTestFunction ω)
  · exact HasCompactSupport.intro isCompact_singleton fun y hy ↦
      fourierIntegral_eq_zero_of_not_continuous μ hψ (isLocallyConstant_gammaTestFunction ω)
        (hasCompactSupport_gammaTestFunction ω) hy

/-- The zeta integral of Tate's test vector is the volume of `U(K, c(ω))`, for every `s`. -/
@[simp]
theorem localZetaIntegral_gammaTestFunction (ν : Measure Kˣ) (s : ℂ) :
    𝔷[ν] ω (gammaTestFunction ω) s =
      ν.real (unitFiltration K (ClassFieldTheory.characterConductorExp K ω)) := by
  set U := unitFiltration K (ClassFieldTheory.characterConductorExp K ω)
  have hU : MeasurableSet (U : Set Kˣ) := (isOpen_unitFiltration _).measurableSet
  rw [localZetaIntegral_def, ← integral_indicator_one hU, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [gammaTestFunction_apply_val]
  by_cases hu : u ∈ U
  · have hk : ω u = 1 := ClassFieldTheory.unitFiltration_characterConductorExp_le_ker K ω hu
    have h0 : u ∈ unitFiltration K 0 := unitFiltration_antitone (Nat.zero_le _) hu
    rw [indicator_of_mem hu, indicator_of_mem hu, hk,
      normalizedAbsoluteValue_of_mem_unitFiltration_zero h0]
    simp
  · rw [indicator_of_notMem hu, indicator_of_notMem hu]
    simp

/-- **The local gamma factor** `γ(s, ω, ψ)` for the Fourier transform with kernel `ψ(x y)` and
additive measure `μ`: the ratio `z(1 - s, ω⁻¹; 𝓕f₀) / z(s, ω; f₀)` at Tate's test vector `f₀`,
computed with the Haar measure `TauCeti.unitsHaar K` (it does not depend on this choice, see
`TauCeti.TateZeta.gammaFactor_eq`).

The definition uses the Bochner integral `z(1 - s, ω⁻¹; 𝓕f₀)`, so it is the gamma factor only on
the half-plane `re s + r < 1` (`r` the exponent of `ω`) where that integral converges; outside it
the value is meaningless. The continuation beyond this half-plane is given by
`TauCeti.TateZeta.exists_differentiable_eqOn_gammaFactor_of_ramified` and
`TauCeti.TateZeta.exists_differentiable_eqOn_mul_gammaFactor_of_unramified`. -/
def gammaFactor (μ : Measure K) (ψ : AddChar K Circle) (s : ℂ) : ℂ :=
  𝔷[unitsHaar K] ω⁻¹ (𝓕[ψ, μ] (gammaTestFunction ω)) (1 - s) /
    (unitsHaar K).real (unitFiltration K (ClassFieldTheory.characterConductorExp K ω))

/-- The gamma factor may be computed with any Haar measure `ν` on `Kˣ`. -/
theorem gammaFactor_eq (μ : Measure K) (ψ : AddChar K Circle) (ν : Measure Kˣ)
    [ν.IsHaarMeasure] (s : ℂ) :
    gammaFactor ω μ ψ s = 𝔷[ν] ω⁻¹ (𝓕[ψ, μ] (gammaTestFunction ω)) (1 - s) /
      ν.real (unitFiltration K (ClassFieldTheory.characterConductorExp K ω)) := by
  have := (Units.isEmbedding_val₀ (G₀ := K)).secondCountableTopology
  have hρ := isMulLeftInvariant_eq_smul (unitsHaar K) ν
  set c := haarScalarFactor (unitsHaar K) ν
  have hc : (c : ℂ) ≠ 0 := by
    exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure (unitsHaar K) ν).ne'
  rw [gammaFactor, hρ, localZetaIntegral_def, localZetaIntegral_def, integral_smul_nnreal_measure,
    measureReal_nnreal_smul_apply, NNReal.smul_def, Complex.real_smul, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ hc

variable (μ : Measure K) [μ.IsAddHaarMeasure] (ν : Measure Kˣ) [ν.IsHaarMeasure]
  {ψ : AddChar K Circle}

variable (ψ) in
/-- **Tate's local functional equation.** For every locally constant compactly supported `f` on
`K` and `s` in the strip `0 < re s + r < 1`, where `r` is the exponent of `ω`,
`z(1 - s, ω⁻¹; 𝓕f) = γ(s, ω, ψ) z(s, ω; f)`, for every Haar measure `ν` on `Kˣ`. Tate's setting
is a continuous nontrivial `ψ`; for any other `ψ` both sides are `0`. -/
theorem localZetaIntegral_functional_equation {f : K → ℂ} (hf : IsLocallyConstant f)
    (hfc : HasCompactSupport f) {s : ℂ}
    (hs₀ : 0 < s.re + characterExponent K ω) (hs₁ : s.re + characterExponent K ω < 1) :
    𝔷[ν] ω⁻¹ (𝓕[ψ, μ] f) (1 - s) = gammaFactor ω μ ψ s * 𝔷[ν] ω f s := by
  have h := localZetaIntegral_mul_localZetaIntegral_fourierIntegral_comm μ ν ψ ω hf hfc
    (isLocallyConstant_gammaTestFunction ω) (hasCompactSupport_gammaTestFunction ω) hs₀ hs₁
  rw [localZetaIntegral_gammaTestFunction] at h
  rw [gammaFactor_eq ω μ ψ ν, div_mul_eq_mul_div,
    eq_div_iff (ofReal_ne_zero.2 (measureReal_unitFiltration_pos ν _).ne')]
  linear_combination -h

omit [μ.IsAddHaarMeasure] in
/-- **Uniqueness of the gamma factor.** A constant `γ` with `z(1 - s, ω⁻¹; 𝓕f) = γ z(s, ω; f)`
for all test functions `f` is `γ(s, ω, ψ)`. -/
theorem eq_gammaFactor_of_forall {s γ : ℂ} (hγ : ∀ f : K → ℂ, IsLocallyConstant f →
      HasCompactSupport f → 𝔷[ν] ω⁻¹ (𝓕[ψ, μ] f) (1 - s) = γ * 𝔷[ν] ω f s) :
    γ = gammaFactor ω μ ψ s := by
  have h := hγ _ (isLocallyConstant_gammaTestFunction ω) (hasCompactSupport_gammaTestFunction ω)
  rw [gammaFactor_eq ω μ ψ ν, h, localZetaIntegral_gammaTestFunction,
    mul_div_cancel_right₀ _ (ofReal_ne_zero.2 (measureReal_unitFiltration_pos ν _).ne')]

omit [μ.IsAddHaarMeasure] in
variable (ψ) in
/-- **Holomorphy of the gamma factor.** `s ↦ γ(s, ω, ψ)` is holomorphic on the half-plane
`re s + r < 1`, where `r` is the exponent of `ω`; on the strip `0 < re s + r < 1` it is the
ratio of the two sides of Tate's functional equation. For `ψ` trivial or discontinuous it is `0`
on the half-plane. -/
theorem differentiableOn_gammaFactor [μ.IsAddRightInvariant] :
    DifferentiableOn ℂ (gammaFactor ω μ ψ) {s | s.re + characterExponent K ω < 1} := by
  by_cases hψ : Continuous ψ ∧ ψ ≠ 1
  · have hd := differentiableOn_localZetaIntegral (unitsHaar K) ω⁻¹
      (isLocallyConstant_fourierIntegral_gammaTestFunction ω hψ.1 μ).continuous
      (hasCompactSupport_fourierIntegral_gammaTestFunction ω hψ.2 μ)
    exact (hd.comp (s := {s | s.re + characterExponent K ω < 1})
      ((differentiable_const 1).sub differentiable_id).differentiableOn
      fun s hs ↦ one_sub_re_add_characterExponent_inv_pos hs).div_const _
  · refine (differentiableOn_const 0).congr fun s hs ↦ ?_
    rw [gammaFactor, localZetaIntegral_fourierIntegral_eq_zero μ (unitsHaar K) hψ ω
      (isLocallyConstant_gammaTestFunction ω) (hasCompactSupport_gammaTestFunction ω) hs, zero_div]

/-! ### The unramified gamma factor -/

/-- **The unramified gamma factor.** If `ω` is unramified, `ψ` is continuous and nontrivial of
conductor exponent `0` and `μ(𝒪[K]) = 1`, then on the half-plane `re s + r < 1`,
`γ(s, ω, ψ) = (1 - ω(ϖ) q ^ (-s)) (1 - ω(ϖ)⁻¹ q ^ (-(1 - s)))⁻¹ = L(1 - s, ω⁻¹) / L(s, ω)`, so
that the epsilon factor is `1`. On the strip `0 < re s + r < 1` this is the local equation for
`1_𝒪`, which is its own Fourier transform; both sides are holomorphic on the half-plane, so they
agree there by the identity theorem. -/
theorem gammaFactor_of_unramified (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hψ0 : ψ.conductorExponent = 0) (hμ : μ 𝒪[K] = 1) (hω : unitFiltration K 0 ≤ ω.ker)
    {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) {s : ℂ} (hs₁ : s.re + characterExponent K ω < 1) :
    gammaFactor ω μ ψ s = (1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) *
      (1 - (ω ϖ : ℂ)⁻¹ * (Nat.card 𝓀[K] : ℂ) ^ (-(1 - s)))⁻¹ := by
  set r := characterExponent K ω
  have hω' : unitFiltration K 0 ≤ (ω⁻¹).ker := by rwa [ContinuousMonoidHom.ker_inv]
  -- The formula on the strip.
  have hstrip (s : ℂ) (hs₀ : 0 < s.re + r) (hs₁ : s.re + r < 1) :
      gammaFactor ω μ ψ s = (1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) *
        (1 - (ω ϖ : ℂ)⁻¹ * (Nat.card 𝓀[K] : ℂ) ^ (-(1 - s)))⁻¹ := by
    have hX := one_sub_apply_mul_natCard_cpow_ne_zero hϖ hs₀
    have hFE := localZetaIntegral_functional_equation ω μ (unitsHaar K) ψ
      (isLocallyConstant_indicator_integer K) (hasCompactSupport_indicator_integer K) hs₀ hs₁
    rw [AddChar.fourierIntegral_indicator_integer (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
        (by rw [AddChar.conductorExponent_inv, hψ0]) μ hμ,
      localZetaIntegral_unitsHaar_indicator_integer_of_unramified hω' hϖ
        (one_sub_re_add_characterExponent_inv_pos hs₁),
      localZetaIntegral_unitsHaar_indicator_integer_of_unramified hω hϖ hs₀,
      ContinuousMonoidHom.inv_apply, Units.val_inv_eq_inv_val] at hFE
    rw [hFE, mul_left_comm, mul_inv_cancel₀ hX, mul_one]
  -- Both sides are holomorphic on the connected half-plane `U` and agree near `1 / 2 - r`.
  set U := {s : ℂ | s.re + r < 1}
  have hc : Continuous fun s : ℂ ↦ s.re + r := continuous_re.add continuous_const
  have hU : IsOpen U := isOpen_lt hc continuous_const
  have hUc : IsPreconnected U := by
    convert (convex_halfSpace_re_lt (1 - r)).isPreconnected using 1
    ext s
    exact (lt_sub_iff_add_lt (b := r)).symm
  have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hG : DifferentiableOn ℂ (fun s : ℂ ↦ (1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) *
      (1 - (ω ϖ : ℂ)⁻¹ * (Nat.card 𝓀[K] : ℂ) ^ (-(1 - s)))⁻¹) U := by
    refine .mul (by fun_prop (disch := exact Or.inl hq))
      (.inv (by fun_prop (disch := exact Or.inl hq)) fun s hs ↦ ?_)
    simpa using one_sub_apply_mul_natCard_cpow_ne_zero (ω := ω⁻¹) hϖ
      (one_sub_re_add_characterExponent_inv_pos hs)
  have h₀ : 0 < ((1 / 2 - r : ℝ) : ℂ).re + r ∧ ((1 / 2 - r : ℝ) : ℂ).re + r < 1 := by
    simp only [ofReal_re]
    constructor <;> linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_gammaFactor ω μ ψ).analyticOnNhd hU) (hG.analyticOnNhd hU) hUc h₀.2 ?_ hs₁
  filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h₀.1,
    hc.continuousAt.eventually_lt continuousAt_const h₀.2] with s hs₀ hs₁
  exact hstrip s hs₀ hs₁

end TauCeti.TateZeta
