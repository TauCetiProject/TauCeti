/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.TateZeta.FunctionalEquation
public import TauCeti.NumberTheory.LocalField.Units.Shell
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Continuation of the local zeta integral and the meromorphic local functional equation

Let `K` be a nonarchimedean local field with residue field of cardinality `q`, `ν` a Haar measure
on `Kˣ` and `ω` a quasi-character of exponent `r`. For a locally constant compactly supported
`f : K → ℂ`, the function `g = f - f(0) 1_𝒪` vanishes near `0` and far out, hence on all but
finitely many valuation shells `{v_K(x) = n}`, so its zeta integral is the Laurent polynomial

`z(s, ω; g) = ∑_{a ≤ n < b} (∫_{v_K(x) = n} g ω dν) (q ^ (-s)) ^ n`,

an entire function of `s`. Hence `z(s, ω; f) = P(s) + f(0) z(s, ω; 1_𝒪)` on the half-plane of
convergence, with `P` entire, and the explicit values of `z(s, ω; 1_𝒪)`
(`TauCeti.NumberTheory.LocalField.TateZeta.Nonarchimedean`) give, on that half-plane:

* for `ω` ramified, `z(s, ω; 1_𝒪) = 0`, so `z(s, ω; f)` agrees with an entire function
  (`L(s, ω) = 1`);
* for `ω` unramified, `(1 - ω(ϖ) q ^ (-s)) z(s, ω; f) = L(s, ω)⁻¹ z(s, ω; f)` agrees with an
  entire function.

Applied to the gamma factor `γ(s, ω, ψ) = z(1 - s, ω⁻¹; 𝓕f₀) / ν(U(K, c(ω)))` of
`TauCeti.NumberTheory.LocalField.TateZeta.FunctionalEquation`, this shows that on
`re s + r < 1`, `γ` agrees with an entire function for ramified `ω`, and
`L(1 - s, ω⁻¹)⁻¹ γ(s, ω, ψ)` agrees with an entire function for unramified `ω`.

Consequently the zeta integrals and `γ` continue to meromorphic functions on `ℂ`. Both sides of the
local functional equation `z(1 - s, ω⁻¹; 𝓕f) = γ(s, ω, ψ) z(s, ω; f)` are then meromorphic and
agree on the strip `0 < re s + r < 1`, so by the identity theorem they agree as germs at every
point of `ℂ`, poles included. The Fourier transform is onto the locally constant compactly supported
functions, so some `𝓕f` is Tate's test vector for `ω⁻¹`, and the equation for this `f` shows that
`γ` does not vanish on the strip. This is Tate's local functional equation in its meromorphic form.

## Main results

* `TauCeti.TateZeta.integrable_of_forall_valuationShell`,
  `TauCeti.TateZeta.localZetaIntegral_eq_sum_of_forall_valuationShell`: absolute convergence for
  every `s` and the finite shell expansion.
* `TauCeti.TateZeta.exists_differentiable_localZetaIntegral_eq_add`:
  `z(s, ω; f) = P(s) + f(0) z(s, ω; 1_𝒪)` on `re s + r > 0` with `P` entire.
* `TauCeti.TateZeta.exists_differentiable_eqOn_localZetaIntegral_of_ramified`,
  `TauCeti.TateZeta.exists_differentiable_eqOn_mul_localZetaIntegral_of_unramified`: the
  ramified and unramified continuations.
* `TauCeti.TateZeta.exists_differentiable_eqOn_gammaFactor_of_ramified`,
  `TauCeti.TateZeta.exists_differentiable_eqOn_mul_gammaFactor_of_unramified`: the continuation
  of the gamma factor.
* `TauCeti.TateZeta.exists_meromorphic_eqOn_localZetaIntegral`,
  `TauCeti.TateZeta.exists_meromorphic_eqOn_gammaFactor`: meromorphic continuation of
  `z(s, ω; f)` and of `γ(s, ω, ψ)` to `ℂ`.
* `TauCeti.TateZeta.gammaFactor_ne_zero`: `γ(s, ω, ψ) ≠ 0` on the strip `0 < re s + r < 1`.
* `TauCeti.TateZeta.eventuallyEq_mul_of_eqOn_localZetaIntegral`: the continuations satisfy
  `Zhat(1 - s) = γ(s) Z(s)` as germs at every point.
* `TauCeti.TateZeta.exists_meromorphic_localZetaIntegral_functional_equation`: **Tate's local
  functional equation** as an identity of meromorphic germs, with one nonzero meromorphic `γ` for
  every test function, for any modulus `a` scaling the additive Haar measure.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory*, §2.4, Theorem 2.4.1, and §2.5.
* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, (3.11)–(3.17) and (3.23)–(3.25).
-/

public section
noncomputable section

open MeasureTheory Complex ValuativeRel Set Filter Topology

namespace TauCeti.TateZeta

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The local zeta integral `z(s, ω; f)` for `ν` and the normalized absolute value. -/
local notation "𝔷[" ν "]" => localZetaIntegral ν (fun x ↦ (normalizedAbsoluteValue _ x : ℝ))

/-- The Fourier transform `f ↦ ∫ ψ(x y) f(x) dμ(x)` with Tate's kernel. -/
local notation "𝓕[" ψ ", " μ "]" => Fourier.fourierIntegral ψ⁻¹ μ

omit [MeasurableSpace K] [BorelSpace K] in
/-- A function vanishing on the valuation shells outside `[a, b)` vanishes off their union. -/
private theorem apply_eq_zero_of_notMem_biUnion_valuationShell {g : K → ℂ} {a b : ℤ}
    (hgab : ∀ n, n < a ∨ b ≤ n → ∀ x ∈ valuationShell K n, g x = 0) {x : Kˣ}
    (hx : x ∉ ⋃ n ∈ Finset.Ico a b, valuationShell K n) : g x = 0 := by
  have hn : (normalizedValuation K x).toAdd < a ∨ b ≤ (normalizedValuation K x).toAdd := by
    by_contra! h
    exact hx (mem_biUnion (Finset.mem_Ico.2 h) (mem_valuationShell.2 rfl))
  exact hgab _ hn x (mem_valuationShell.2 rfl)

/-- **Absolute convergence away from `0`.** If a continuous `g` vanishes on the valuation shells
`v_K(x) = n` for `n < a` and for `n ≥ b`, the integrand `g(x) ω(x) |x| ^ s` of `z(s, ω; g)` is
integrable for every `s`. -/
theorem integrable_of_forall_valuationShell (ν : Measure Kˣ) [IsFiniteMeasureOnCompacts ν]
    (ω : Kˣ →ₜ* ℂˣ) {g : K → ℂ} (hg : Continuous g) {a b : ℤ}
    (hgab : ∀ n, n < a ∨ b ≤ n → ∀ x ∈ valuationShell K n, g x = 0) (s : ℂ) :
    Integrable (fun x : Kˣ ↦ g x * (ω x : ℂ) * ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ s) ν := by
  have hF : Continuous fun x : Kˣ ↦
      g x * (ω x : ℂ) * ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ s := by
    simp_rw [← coe_normalizedAbsCpowCharacter_apply]
    exact ((hg.comp Units.continuous_val).mul (Units.continuous_val.comp ω.continuous)).mul
      (Units.continuous_val.comp (normalizedAbsCpowCharacter K s).continuous)
  refine hF.integrable_of_hasCompactSupport (HasCompactSupport.intro
    ((Finset.Ico a b).isCompact_biUnion fun n _ ↦ isCompact_valuationShell n) fun x hx ↦ ?_)
  rw [apply_eq_zero_of_notMem_biUnion_valuationShell hgab hx, zero_mul, zero_mul]

/-- **Finite shell expansion.** If a continuous `g` vanishes on the valuation shells `v_K(x) = n`
for `n < a` and for `n ≥ b`, then for every `s`,
`z(s, ω; g) = ∑_{a ≤ n < b} (∫_{v_K(x) = n} g ω dν) (q ^ (-s)) ^ n`. -/
theorem localZetaIntegral_eq_sum_of_forall_valuationShell (ν : Measure Kˣ) [ν.IsHaarMeasure]
    (ω : Kˣ →ₜ* ℂˣ) {g : K → ℂ} (hg : Continuous g) {a b : ℤ}
    (hgab : ∀ n, n < a ∨ b ≤ n → ∀ x ∈ valuationShell K n, g x = 0) (s : ℂ) :
    𝔷[ν] ω g s = ∑ n ∈ Finset.Ico a b,
      (∫ x in valuationShell K n, g x * (ω x : ℂ) ∂ν) * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n := by
  set F : Kˣ → ℂ := fun x ↦ g x * (ω x : ℂ) * ((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) ^ s
  have hF : Integrable F ν := integrable_of_forall_valuationShell ν ω hg hgab s
  set S := ⋃ n ∈ Finset.Ico a b, valuationShell K n
  have hS : ∀ x ∉ S, F x = 0 := fun x hx ↦ by
    simp only [F]
    rw [apply_eq_zero_of_notMem_biUnion_valuationShell hgab hx, zero_mul, zero_mul]
  rw [localZetaIntegral_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero hS,
    integral_biUnion_finset _ (fun n _ ↦ measurableSet_valuationShell n)
      (fun m _ n _ hmn ↦ pairwise_disjoint_valuationShell hmn)
      (fun n _ ↦ hF.integrableOn)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← integral_mul_const]
  refine setIntegral_congr_fun (measurableSet_valuationShell n) fun x hx ↦ ?_
  simp only [F]
  rw [← coe_normalizedAbsCpowCharacter_apply, coe_normalizedAbsCpowCharacter_apply_eq_zpow,
    mem_valuationShell.1 hx]

/-- A function vanishing on the valuation shells outside `[a, b)` has an entire local zeta
integral. -/
theorem differentiable_localZetaIntegral_of_forall_valuationShell (ν : Measure Kˣ)
    [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) {g : K → ℂ} (hg : Continuous g) {a b : ℤ}
    (hgab : ∀ n, n < a ∨ b ≤ n → ∀ x ∈ valuationShell K n, g x = 0) :
    Differentiable ℂ (𝔷[ν] ω g) := by
  have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := natCard_residueField_ne_zero K
  rw [show 𝔷[ν] ω g = fun s ↦ _ from funext
    (localZetaIntegral_eq_sum_of_forall_valuationShell ν ω hg hgab)]
  refine Differentiable.fun_sum fun n _ ↦ (Differentiable.zpow ?_ (Or.inl fun s ↦ ?_)).const_mul _
  · exact differentiable_neg.const_cpow (Or.inl hq)
  · exact cpow_ne_zero_iff.2 (Or.inl hq)

omit [MeasurableSpace K] [BorelSpace K] in
/-- `f - f(0) 1_𝒪` vanishes on the valuation shells outside a finite interval, for a locally
constant compactly supported `f`. -/
theorem exists_forall_valuationShell_sub_indicator_eq_zero {f : K → ℂ}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    ∃ a b : ℤ, ∀ n, n < a ∨ b ≤ n → ∀ x ∈ valuationShell K n,
      f x - f 0 * (𝒪[K] : Set K).indicator 1 x = 0 := by
  have hgc : HasCompactSupport fun x ↦ f x - f 0 * (𝒪[K] : Set K).indicator 1 x :=
    hfc.sub ((hasCompactSupport_indicator_integer K).mul_left)
  obtain ⟨N, hN⟩ := exists_forall_valuationShell_eq_zero_of_hasCompactSupport hgc
  -- `f = f(0)` and `1_𝒪 = 1` on a neighbourhood `{v_K(x) ≥ m}` of `0`.
  have hV : {x | f x = f 0} ∩ (𝒪[K] : Set K) ∈ 𝓝 (0 : K) :=
    inter_mem ((hf.isOpen_fiber _).mem_nhds rfl)
      ((Valuation.isClopen_integer (v := valuation K)).isOpen.mem_nhds (zero_mem _))
  obtain ⟨m, -, hm⟩ := (hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_iff.1 hV
  refine ⟨-N, m, fun n hn x hx ↦ ?_⟩
  rcases hn with hn | hn
  · exact hN n hn x hx
  · have hxm : (x : K) ∈ {x | f x = f 0} ∩ (𝒪[K] : Set K) :=
      hm ((valuation_le_uniformizer_zpow_iff x m).2 (by rw [mem_valuationShell.1 hx]; exact hn))
    rw [hxm.1, indicator_of_mem hxm.2, Pi.one_apply, mul_one, sub_self]

/-- **Continuation of the local zeta integral.** For a locally constant compactly supported `f`
there is an entire `P` with `z(s, ω; f) = P(s) + f(0) z(s, ω; 1_𝒪)` on the half-plane of
convergence `re s + r > 0`: `P` is the zeta integral of `f - f(0) 1_𝒪`, which vanishes near `0`,
so that it is a Laurent polynomial in `q ^ (-s)`. -/
theorem exists_differentiable_localZetaIntegral_eq_add (ν : Measure Kˣ) [ν.IsHaarMeasure]
    (ω : Kˣ →ₜ* ℂˣ) {f : K → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ ∀ s : ℂ, 0 < s.re + characterExponent K ω →
      𝔷[ν] ω f s = P s + f 0 * 𝔷[ν] ω ((𝒪[K] : Set K).indicator 1) s := by
  set g := fun x ↦ f x - f 0 * (𝒪[K] : Set K).indicator 1 x
  have hg : Continuous g :=
    hf.continuous.sub (continuous_const.mul (continuous_indicator_integer K))
  obtain ⟨a, b, hab⟩ := exists_forall_valuationShell_sub_indicator_eq_zero hf hfc
  refine ⟨𝔷[ν] ω g, differentiable_localZetaIntegral_of_forall_valuationShell ν ω hg hab,
    fun s hs ↦ ?_⟩
  have hgc : HasCompactSupport g := hfc.sub ((hasCompactSupport_indicator_integer K).mul_left)
  have h1c : HasCompactSupport fun x ↦ f 0 * (𝒪[K] : Set K).indicator (1 : K → ℂ) x :=
    (hasCompactSupport_indicator_integer K).mul_left
  have hfg : f = g + fun x ↦ f 0 * (𝒪[K] : Set K).indicator 1 x := by
    ext x
    simp [g]
  conv_lhs => rw [hfg]
  rw [localZetaIntegral_add _ _ _ (localZetaIntegral_convergent ν ω hg hgc hs)
    (localZetaIntegral_convergent ν ω
      (continuous_const.mul (continuous_indicator_integer K)) h1c hs),
    localZetaIntegral_const_mul]

/-- **Ramified local theory: continuation of the zeta integral.** For `ω` nontrivial on
`𝒪[K]ˣ` and a locally constant compactly supported `f`, `s ↦ z(s, ω; f)` agrees on its
half-plane of convergence with an entire function: the local `L`-factor is `1`. -/
theorem exists_differentiable_eqOn_localZetaIntegral_of_ramified (ν : Measure Kˣ)
    [ν.IsHaarMeasure] {ω : Kˣ →ₜ* ℂˣ} (hω : ¬ unitFiltration K 0 ≤ ω.ker) {f : K → ℂ}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
      EqOn (𝔷[ν] ω f) P {s | 0 < s.re + characterExponent K ω} := by
  obtain ⟨P, hP, hfP⟩ := exists_differentiable_localZetaIntegral_eq_add ν ω hf hfc
  refine ⟨P, hP, fun s hs ↦ ?_⟩
  rw [hfP s hs, localZetaIntegral_indicator_integer_of_ramified ν hω, mul_zero, add_zero]

/-- **Unramified local theory: continuation of `L(s, ω)⁻¹ z(s, ω; f)`.** For `ω` trivial on
`𝒪[K]ˣ`, a uniformizer `ϖ` and a locally constant compactly supported `f`, the product
`(1 - ω(ϖ) q ^ (-s)) z(s, ω; f) = L(s, ω)⁻¹ z(s, ω; f)` agrees on the half-plane of convergence
with an entire function. -/
theorem exists_differentiable_eqOn_mul_localZetaIntegral_of_unramified (ν : Measure Kˣ)
    [ν.IsHaarMeasure] {ω : Kˣ →ₜ* ℂˣ} (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) {f : K → ℂ} (hf : IsLocallyConstant f)
    (hfc : HasCompactSupport f) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
      EqOn (fun s ↦ (1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) * 𝔷[ν] ω f s) P
        {s | 0 < s.re + characterExponent K ω} := by
  obtain ⟨P, hP, hfP⟩ := exists_differentiable_localZetaIntegral_eq_add ν ω hf hfc
  have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := natCard_residueField_ne_zero K
  refine ⟨fun s ↦ (1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) * P s +
      f 0 * ν.real (unitFiltration K 0 : Set Kˣ), ?_, fun s hs ↦ ?_⟩
  · exact ((differentiable_const _).sub ((differentiable_neg.const_cpow (Or.inl hq)).const_mul
      _)).mul hP |>.add_const _
  · simp only
    rw [hfP s hs, localZetaIntegral_indicator_integer_of_unramified ν hω hϖ hs]
    have hX := one_sub_apply_mul_natCard_cpow_ne_zero hϖ hs
    field_simp

/-! ### Continuation of the gamma factor -/

variable (μ : Measure K) [μ.IsAddHaarMeasure] {ψ : AddChar K Circle}

/-- **Continuation of the ramified gamma factor.** For `ω` nontrivial on `𝒪[K]ˣ`,
`s ↦ γ(s, ω, ψ)` agrees on the half-plane `re s + r < 1` with an entire function. -/
theorem exists_differentiable_eqOn_gammaFactor_of_ramified
    {ω : Kˣ →ₜ* ℂˣ} (hω : ¬ unitFiltration K 0 ≤ ω.ker) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      EqOn (gammaFactor ω μ ψ) G {s | s.re + characterExponent K ω < 1} := by
  by_cases hψ : ¬ Continuous ψ ∨ ψ = 1
  · exact ⟨0, differentiable_const 0, fun s hs ↦
      gammaFactor_eq_zero_of_not_continuous_or_eq_one ω μ ψ hψ hs⟩
  obtain ⟨hψ, h1⟩ := not_or.1 hψ
  replace hψ := not_not.1 hψ
  have hω' : ¬ unitFiltration K 0 ≤ (ω⁻¹).ker := by rwa [ContinuousMonoidHom.ker_inv]
  have hl := isLocallyConstant_fourierIntegral_gammaTestFunction ω hψ μ
  have hc := hasCompactSupport_fourierIntegral_gammaTestFunction ω h1 μ
  obtain ⟨P, hP, hzP⟩ := exists_differentiable_eqOn_localZetaIntegral_of_ramified (unitsHaar K)
    hω' hl hc
  refine ⟨fun s ↦ P (1 - s) / (unitsHaar K).real
    (unitFiltration K (ClassFieldTheory.characterConductorExp K ω)),
    ((hP.comp ((differentiable_const 1).sub differentiable_id)).div_const _), fun s hs ↦ ?_⟩
  dsimp only
  rw [gammaFactor_eq ω μ ψ (unitsHaar K), hzP (one_sub_re_add_characterExponent_inv_pos hs)]

/-- **Continuation of the unramified gamma factor.** For `ω` trivial on `𝒪[K]ˣ` and a
uniformizer `ϖ`, `L(1 - s, ω⁻¹)⁻¹ γ(s, ω, ψ) = (1 - ω(ϖ)⁻¹ q ^ (-(1 - s))) γ(s, ω, ψ)` agrees on
the half-plane `re s + r < 1` with an entire function. -/
theorem exists_differentiable_eqOn_mul_gammaFactor_of_unramified
    {ω : Kˣ →ₜ* ℂˣ} (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      EqOn (fun s ↦ (1 - (ω ϖ : ℂ)⁻¹ * (Nat.card 𝓀[K] : ℂ) ^ (-(1 - s))) * gammaFactor ω μ ψ s) G
        {s | s.re + characterExponent K ω < 1} := by
  by_cases hψ : ¬ Continuous ψ ∨ ψ = 1
  · exact ⟨0, differentiable_const 0, fun s hs ↦ by
      simp [gammaFactor_eq_zero_of_not_continuous_or_eq_one ω μ ψ hψ hs]⟩
  obtain ⟨hψ, h1⟩ := not_or.1 hψ
  replace hψ := not_not.1 hψ
  have hω' : unitFiltration K 0 ≤ (ω⁻¹).ker := by rwa [ContinuousMonoidHom.ker_inv]
  have hl := isLocallyConstant_fourierIntegral_gammaTestFunction ω hψ μ
  have hc := hasCompactSupport_fourierIntegral_gammaTestFunction ω h1 μ
  obtain ⟨P, hP, hzP⟩ := exists_differentiable_eqOn_mul_localZetaIntegral_of_unramified
    (unitsHaar K) hω' hϖ hl hc
  refine ⟨fun s ↦ P (1 - s) / (unitsHaar K).real
    (unitFiltration K (ClassFieldTheory.characterConductorExp K ω)),
    ((hP.comp ((differentiable_const 1).sub differentiable_id)).div_const _), fun s hs ↦ ?_⟩
  have h := hzP (one_sub_re_add_characterExponent_inv_pos hs)
  simp only [ContinuousMonoidHom.inv_apply, Units.val_inv_eq_inv_val] at h
  dsimp only
  rw [gammaFactor_eq ω μ ψ (unitsHaar K), mul_div_assoc', h]

/-! ### Meromorphic continuation and the local functional equation -/

/-- **Meromorphic continuation of the local zeta integral.** For a locally constant compactly
supported `f`, `s ↦ z(s, ω; f)` agrees on its half-plane of convergence `re s + r > 0` with a
meromorphic function on `ℂ`. -/
theorem exists_meromorphic_eqOn_localZetaIntegral (ν : Measure Kˣ) [ν.IsHaarMeasure]
    (ω : Kˣ →ₜ* ℂˣ) {f : K → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    ∃ Z : ℂ → ℂ, Meromorphic Z ∧
      EqOn (𝔷[ν] ω f) Z {s | 0 < s.re + characterExponent K ω} := by
  -- For unramified `ω` the continuation is an entire function plus a multiple of
  -- `L(s, ω) = (1 - ω(ϖ) q ^ (-s))⁻¹`; for ramified `ω` it is entire.
  by_cases hω : unitFiltration K 0 ≤ ω.ker
  · obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
    obtain ⟨P, hP, hfP⟩ := exists_differentiable_localZetaIntegral_eq_add ν ω hf hfc
    have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := natCard_residueField_ne_zero K
    have hL : Differentiable ℂ fun s : ℂ ↦ 1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s) :=
      (differentiable_const _).sub ((differentiable_neg.const_cpow (Or.inl hq)).const_mul _)
    refine ⟨fun s ↦ P s + f 0 * (ν.real (unitFiltration K 0 : Set Kˣ) *
      (1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹), fun s ↦ ?_, fun s hs ↦ ?_⟩
    · exact (hP.analyticAt s).meromorphicAt.add ((MeromorphicAt.const _ s).mul
        ((MeromorphicAt.const _ s).mul (hL.analyticAt s).meromorphicAt.inv))
    · rw [hfP s hs, localZetaIntegral_indicator_integer_of_unramified ν hω hϖ hs]
  · obtain ⟨P, hP, hfP⟩ := exists_differentiable_eqOn_localZetaIntegral_of_ramified ν hω hf hfc
    exact ⟨P, fun s ↦ (hP.analyticAt s).meromorphicAt, hfP⟩

variable (ω : Kˣ →ₜ* ℂˣ)

/-- **Meromorphic continuation of the gamma factor.** `s ↦ γ(s, ω, ψ)` agrees on the half-plane
`re s + r < 1` with a meromorphic function on `ℂ`. -/
theorem exists_meromorphic_eqOn_gammaFactor :
    ∃ G : ℂ → ℂ, Meromorphic G ∧
      EqOn (gammaFactor ω μ ψ) G {s | s.re + characterExponent K ω < 1} := by
  by_cases hψ : ¬ Continuous ψ ∨ ψ = 1
  · exact ⟨0, fun s ↦ MeromorphicAt.const 0 s, fun s hs ↦
      gammaFactor_eq_zero_of_not_continuous_or_eq_one ω μ ψ hψ hs⟩
  obtain ⟨hψ, h1⟩ := not_or.1 hψ
  replace hψ := not_not.1 hψ
  obtain ⟨Z, hZ, hzZ⟩ := exists_meromorphic_eqOn_localZetaIntegral (unitsHaar K) ω⁻¹
    (isLocallyConstant_fourierIntegral_gammaTestFunction ω hψ μ)
    (hasCompactSupport_fourierIntegral_gammaTestFunction ω h1 μ)
  refine ⟨fun s ↦ Z (1 - s) / (unitsHaar K).real
    (unitFiltration K (ClassFieldTheory.characterConductorExp K ω)), fun s ↦ ?_, fun s hs ↦ ?_⟩
  · exact ((hZ (1 - s)).comp_analyticAt (g := fun s : ℂ ↦ 1 - s)
      (analyticAt_const.sub analyticAt_id)).div (MeromorphicAt.const _ s)
  · rw [gammaFactor_eq ω μ ψ (unitsHaar K), hzZ (one_sub_re_add_characterExponent_inv_pos hs)]

/-- **The gamma factor does not vanish** on the strip `0 < re s + r < 1`. -/
theorem gammaFactor_ne_zero (hψ : Continuous ψ) (h1 : ψ ≠ 1) {s : ℂ}
    (hs₀ : 0 < s.re + characterExponent K ω) (hs₁ : s.re + characterExponent K ω < 1) :
    gammaFactor ω μ ψ s ≠ 0 := by
  -- Some `f` has `𝓕f` equal to Tate's test vector for `ω⁻¹`, whose zeta integral is a volume.
  obtain ⟨f, hf, hfc, hFf⟩ := AddChar.exists_fourierIntegral_eq (AddChar.continuous_inv hψ)
    (inv_ne_one.2 h1) μ (isLocallyConstant_gammaTestFunction ω⁻¹)
    (hasCompactSupport_gammaTestFunction ω⁻¹)
  intro h
  have hFE := localZetaIntegral_functional_equation ω μ (unitsHaar K) ψ hf hfc hs₀ hs₁
  rw [hFf, localZetaIntegral_gammaTestFunction, h, zero_mul, ofReal_eq_zero] at hFE
  exact (measureReal_unitFiltration_pos (unitsHaar K) _).ne' hFE

/-- **Tate's local functional equation for meromorphic continuations.** If `G`, `Z` and `Zhat`
are meromorphic on `ℂ` and agree with `γ(s, ω, ψ)`, `z(s, ω; f)` and `z(s, ω⁻¹; 𝓕f)` on the
respective half-planes `re s + r < 1`, `re s + r > 0` and `re s > r`, then
`Zhat(1 - s) = G(s) Z(s)` as germs on a punctured neighbourhood of every `s₀ ∈ ℂ`, including at
poles. -/
theorem eventuallyEq_mul_of_eqOn_localZetaIntegral (ν : Measure Kˣ) [ν.IsHaarMeasure]
    {f : K → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) {G Z Zhat : ℂ → ℂ}
    (hG : Meromorphic G) (hZ : Meromorphic Z) (hZhat : Meromorphic Zhat)
    (hγG : EqOn (gammaFactor ω μ ψ) G {s | s.re + characterExponent K ω < 1})
    (hzZ : EqOn (𝔷[ν] ω f) Z {s | 0 < s.re + characterExponent K ω})
    (hzZhat : EqOn (𝔷[ν] ω⁻¹ (𝓕[ψ, μ] f)) Zhat {s | 0 < s.re + characterExponent K ω⁻¹})
    (s₀ : ℂ) :
    (fun s ↦ Zhat (1 - s)) =ᶠ[𝓝[≠] s₀] fun s ↦ G s * Z s := by
  set r := characterExponent K ω
  set D : ℂ → ℂ := fun s ↦ Zhat (1 - s) - G s * Z s
  have hD : Meromorphic D := fun s ↦
    ((hZhat (1 - s)).comp_analyticAt (g := fun s : ℂ ↦ 1 - s)
      (analyticAt_const.sub analyticAt_id)).sub ((hG s).mul (hZ s))
  -- `D` vanishes on the open strip `0 < re s + r < 1`, which contains `s₁ = 1/2 - r`.
  have hV : IsOpen {s : ℂ | 0 < s.re + r ∧ s.re + r < 1} :=
    (isOpen_lt continuous_const (continuous_re.add continuous_const)).inter
      (isOpen_lt (continuous_re.add continuous_const) continuous_const)
  set s₁ : ℂ := ((1 / 2 - r : ℝ) : ℂ)
  have hs₁ : 0 < s₁.re + r ∧ s₁.re + r < 1 := by
    simp only [s₁, ofReal_re]
    constructor <;> linarith
  have hD₁ : meromorphicOrderAt D s₁ = ⊤ := by
    refine meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds (Filter.eventually_of_mem
      (hV.mem_nhds hs₁) fun s ⟨h₀, h₁⟩ ↦ ?_))
    have h₂ : 0 < (1 - s).re + characterExponent K ω⁻¹ :=
      one_sub_re_add_characterExponent_inv_pos h₁
    simp only [D, ← hzZhat h₂, ← hγG h₁, ← hzZ h₀,
      localZetaIntegral_functional_equation ω μ ν ψ hf hfc h₀ h₁, sub_self]
  -- Hence `D` vanishes near every point of the connected set `ℂ`.
  have hD₀ := (meromorphicOn_univ.2 hD).meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (mem_univ s₁) (mem_univ s₀) hD₁
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 hD₀] with s hs
  exact sub_eq_zero.1 hs

/-- **Tate's local functional equation, meromorphic form.** Let `a : K → ℝ` be the modulus of `K`,
specified by `μ(x U) = a(x) μ(U)` for every `x` and every measurable `U`, and let `ω` have exponent
`r`, `‖ω(x)‖ = a(x) ^ r`. There is a meromorphic `γ` on `ℂ`, holomorphic and nonzero somewhere,
such that for every locally constant compactly supported `f` the zeta integrals
`z(s, ω; f)` (absolutely convergent for `re s + r > 0`) and `z(s, ω⁻¹; 𝓕f)` (absolutely convergent
for `re s > r`) continue to meromorphic functions `Z` and `Zhat` on `ℂ` with
`Zhat(1 - s) = γ(s) Z(s)` as germs at every point of `ℂ`, including at poles. Here
`𝓕f(y) = ∫ ψ(x y) f(x) dμ(x)`, and the proof takes `γ` to be the continuation of the gamma
factor `TauCeti.TateZeta.gammaFactor` (see `exists_meromorphic_eqOn_gammaFactor`). -/
theorem exists_meromorphic_localZetaIntegral_functional_equation (ν : Measure Kˣ)
    [ν.IsHaarMeasure] (hψ : Continuous ψ) (h1 : ψ ≠ 1) {a : K → ℝ}
    (ha : ∀ (x : K) (U : Set K), MeasurableSet U → μ ((x * ·) '' U) = ENNReal.ofReal (a x) * μ U)
    {r : ℝ} (hr : ∀ x : Kˣ, ‖(ω x : ℂ)‖ = a x ^ r) :
    ∃ γ : ℂ → ℂ, Meromorphic γ ∧ (∃ s, AnalyticAt ℂ γ s ∧ γ s ≠ 0) ∧
      ∀ f : K → ℂ, IsLocallyConstant f → HasCompactSupport f →
        ∃ Z Zhat : ℂ → ℂ, Meromorphic Z ∧ Meromorphic Zhat ∧
          (∀ s : ℂ, 0 < s.re + r →
            Integrable (fun x : Kˣ ↦ f x * (ω x : ℂ) * (a x : ℂ) ^ s) ν ∧
              Z s = localZetaIntegral ν a ω f s) ∧
          (∀ s : ℂ, r < s.re →
            Integrable (fun x : Kˣ ↦ 𝓕[ψ, μ] f x * (ω⁻¹ x : ℂ) * (a x : ℂ) ^ s) ν ∧
              Zhat s = localZetaIntegral ν a ω⁻¹ (𝓕[ψ, μ] f) s) ∧
          ∀ s₀ : ℂ, (fun s ↦ Zhat (1 - s)) =ᶠ[𝓝[≠] s₀] fun s ↦ γ s * Z s := by
  -- The modulus `a` is the normalized absolute value on `Kˣ`, and `r` is the exponent of `ω`.
  have haK (x : Kˣ) : a x = normalizedAbsoluteValue K (x : K) := by
    refine Measure.eq_normalizedAbsoluteValue_of_addHaar_smul_integer μ x.ne_zero ?_
    rw [← ha x _ (Valuation.isClopen_integer (v := valuation K)).isOpen.measurableSet,
      ← Set.image_smul]
    simp only [smul_eq_mul]
  have hza (g : K → ℂ) (χ : Kˣ →ₜ* ℂˣ) : localZetaIntegral ν a χ g = 𝔷[ν] χ g := by
    ext s
    simp only [localZetaIntegral_def, haK]
  have hrω : characterExponent K ω = r :=
    (characterExponent_eq_iff ω r).2 fun x ↦ by rw [hr, haK]
  have hrω' : characterExponent K ω⁻¹ = -r := by rw [characterExponent_inv, hrω]
  obtain ⟨G, hG, hγG⟩ := exists_meromorphic_eqOn_gammaFactor μ ω (ψ := ψ)
  -- `γ` is holomorphic and nonzero at `s₁ = 1/2 - r`, in the strip `0 < re s + r < 1`.
  set s₁ : ℂ := ((1 / 2 - r : ℝ) : ℂ)
  have hs₁ : 0 < s₁.re + characterExponent K ω ∧ s₁.re + characterExponent K ω < 1 := by
    simp only [s₁, ofReal_re, hrω]
    constructor <;> linarith
  have hU : {s : ℂ | s.re + characterExponent K ω < 1} ∈ 𝓝 s₁ :=
    (isOpen_lt (continuous_re.add continuous_const) continuous_const).mem_nhds hs₁.2
  refine ⟨G, hG, ⟨s₁, ((differentiableOn_gammaFactor ω μ ψ).analyticAt hU).congr
    (Filter.eventually_of_mem hU hγG), ?_⟩, fun f hf hfc ↦ ?_⟩
  · rw [← hγG hs₁.2]
    exact gammaFactor_ne_zero μ ω hψ h1 hs₁.1 hs₁.2
  have hFl := AddChar.isLocallyConstant_fourierIntegral (AddChar.continuous_inv hψ) μ hfc
  have hFc := AddChar.hasCompactSupport_fourierIntegral (inv_ne_one.2 h1) μ hf hfc
  obtain ⟨Z, hZ, hzZ⟩ := exists_meromorphic_eqOn_localZetaIntegral ν ω hf hfc
  obtain ⟨Zhat, hZhat, hzZhat⟩ := exists_meromorphic_eqOn_localZetaIntegral ν ω⁻¹ hFl hFc
  refine ⟨Z, Zhat, hZ, hZhat, fun s hs ↦ ⟨?_, ?_⟩, fun s hs ↦ ⟨?_, ?_⟩,
    eventuallyEq_mul_of_eqOn_localZetaIntegral μ ω ν hf hfc hG hZ hZhat hγG hzZ hzZhat⟩
  · simpa only [haK] using localZetaIntegral_convergent ν ω hf.continuous hfc (by rwa [hrω])
  · rw [hza, hzZ (show 0 < s.re + characterExponent K ω by rwa [hrω])]
  · simpa only [haK] using localZetaIntegral_convergent ν ω⁻¹ hFl.continuous hFc
      (by rw [hrω']; linarith)
  · rw [hza, hzZhat (show 0 < s.re + characterExponent K ω⁻¹ by rw [hrω']; linarith)]

end TauCeti.TateZeta
