/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Character
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean

/-!
# Regularized integrals over a local field

Let `K` be a nonarchimedean local field with normalized absolute value `|·|`, let `ψ` be a character
of `Kˣ`, and let `f` be a continuous function on `K` which for all large `x` is equal to
`ψ(x) |x|⁻¹ c`, with a constant vector `c`. If `c ≠ 0`, then the integral of `f` against a Haar
measure converges only if `ψ` decays at infinity. For every `ψ ≠ 1` it has a **regularized value**:
for `a ∈ Kˣ`, the function

`D_a f(x) = f(x) - ψ(a)⁻¹ |a| f(a x)`

has compact support, and if `f` is integrable, then `∫ D_a f = (1 - ψ(a)⁻¹) ∫ f`. So we define the
regularized integral of `f` as `(1 - ψ(a)⁻¹)⁻¹ ∫ D_a f` for any `a` with `ψ(a) ≠ 1`. The value does
not depend on `a`, since `D_a` and `D_b` commute.

The regularized integral agrees with the integral if `f` is integrable, and it obeys the change of
variables rules of the integral for translations and dilations. It serves to define intertwining
operators outside their range of convergence. For `ψ = 1` no factor `1 - ψ(a)⁻¹` is invertible, and
the regularized integral is zero by convention.

## Main definitions

* `TauCeti.HasCharacterTail`: `f(x) = ψ(x) |x|⁻¹ c` for all `x` outside a compact set.
* `TauCeti.dilationSub`: the dilation difference `D_a f`.
* `TauCeti.regularizedIntegral`: the regularized integral.

## Main results

* `TauCeti.HasCharacterTail.isSmoothCharacter`: if `f` is continuous and `c ≠ 0`, then `ψ` is
  smooth.
* `TauCeti.HasCharacterTail.regularizedIntegral_eq`: the regularized integral can be computed with
  any `a` such that `ψ(a) ≠ 1`.
* `TauCeti.regularizedIntegral_eq_integral`: it agrees with the integral of an integrable function.
* `TauCeti.HasCharacterTail.integrable`: `f` is integrable if `|ψ(a)| > 1` for some `a` with
  `|a| < 1`.
* `TauCeti.regularizedIntegral_comp_mul_left` and
  `TauCeti.HasCharacterTail.regularizedIntegral_comp_add_right`: the change of variables under
  dilations and translations.

## References

* D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics 55,
  Cambridge University Press, 1997, §4.5, for the application to intertwining integrals.
-/

public section

noncomputable section

open MeasureTheory ValuativeRel Filter Topology
open scoped NNReal ENNReal

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Functions with a character as tail -/

section Tail

/-- A function `f` on a nonarchimedean local field `K` **has tail `ψ`** with coefficient `c`, for a
character `ψ` of `Kˣ`, if `f(x) = ψ(x) |x|⁻¹ c` for all `x ≠ 0` outside a compact subset of `K`. -/
def HasCharacterTail (ψ : Kˣ →* ℂˣ) (c : E) (f : K → E) : Prop :=
  ∀ᶠ x in cocompact K, ∀ u : Kˣ, (u : K) = x →
    f x = ((ψ u : ℂ) * ((normalizedAbsoluteValue K x : ℚ≥0) : ℂ)⁻¹) • c

variable {ψ : Kˣ →* ℂˣ} {c d : E} {f g : K → E}

/-- The defining condition for a tail `ψ` with coefficient `c`. -/
theorem hasCharacterTail_iff : HasCharacterTail ψ c f ↔ ∀ᶠ x in cocompact K, ∀ u : Kˣ,
    (u : K) = x → f x = ((ψ u : ℂ) * ((normalizedAbsoluteValue K x : ℚ≥0) : ℂ)⁻¹) • c :=
  Iff.rfl

/-- The functions with tail coefficient `0` are the functions of compact support. -/
theorem hasCharacterTail_zero_iff : HasCharacterTail ψ (0 : E) f ↔ HasCompactSupport f := by
  rw [hasCharacterTail_iff, hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
  have h0 : ∀ᶠ x : K in cocompact K, x ≠ 0 := isCompact_singleton.compl_mem_cocompact
  constructor <;> intro h
  · filter_upwards [h, h0] with x hx hx0
    simpa using hx (Units.mk0 x hx0) rfl
  · filter_upwards [h] with x hx u _
    simpa using hx

/-- Tail coefficients add. -/
theorem HasCharacterTail.add (hf : HasCharacterTail ψ c f) (hg : HasCharacterTail ψ d g) :
    HasCharacterTail ψ (c + d) fun x ↦ f x + g x := by
  filter_upwards [hf, hg] with x hx hx' u hu
  rw [hx u hu, hx' u hu, smul_add]

/-- Tail coefficients are compatible with scalar multiplication. -/
theorem HasCharacterTail.const_smul (hf : HasCharacterTail ψ c f) (z : ℂ) :
    HasCharacterTail ψ (z • c) fun x ↦ z • f x := by
  filter_upwards [hf] with x hx u hu
  rw [hx u hu, smul_comm]

/-- Tail coefficients subtract. -/
theorem HasCharacterTail.sub (hf : HasCharacterTail ψ c f) (hg : HasCharacterTail ψ d g) :
    HasCharacterTail ψ (c - d) fun x ↦ f x - g x := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_smul (-1))

/-- Dilation by `a` multiplies the coefficient of the tail by `ψ(a) |a|⁻¹`. -/
theorem HasCharacterTail.comp_mul_left (hf : HasCharacterTail ψ c f) (a : Kˣ) :
    HasCharacterTail ψ (((ψ a : ℂ) * ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ)⁻¹) • c)
      fun x ↦ f (a * x) := by
  filter_upwards [(tendsto_cocompact_mul_left₀ a.ne_zero).eventually hf] with x hx u hu
  rw [hx (a * u) (by rw [Units.val_mul, hu])]
  simp only [map_mul, Units.val_mul, NNRat.cast_mul]
  module

/-- A function which in the coordinate `y = x⁻¹` is `ψ(x) |x|⁻¹ g(y)`, with `g` constant equal to
`c` near `0`, has tail `ψ` with coefficient `c`. -/
theorem HasCharacterTail.of_inv {g : K → E} (hg : ∀ᶠ y in 𝓝 (0 : K), g y = c)
    (hfg : ∀ u : Kˣ, f u =
      ((ψ u : ℂ) * ((normalizedAbsoluteValue K u : ℚ≥0) : ℂ)⁻¹) • g (u⁻¹ : Kˣ)) :
    HasCharacterTail ψ c f := by
  filter_upwards [tendsto_inv_cocompact_nhds_zero.eventually hg] with x hx u hu
  subst hu
  rw [hfg, Units.val_inv_eq_inv_val, hx]

/-- **The tail of a continuous function is a smooth character.** If a continuous function has tail
`ψ` with a nonzero coefficient, then `ψ` has open kernel. -/
theorem HasCharacterTail.isSmoothCharacter (hf : HasCharacterTail ψ c f) (hfc : Continuous f)
    (hc : c ≠ 0) : IsSmoothCharacter ψ := by
  obtain ⟨C, hC, hCf⟩ := mem_cocompact.1 (hasCharacterTail_iff.1 hf)
  -- There is a unit `x` outside `C`, since the normalized valuation is unbounded below on units.
  obtain ⟨n, hn⟩ := hC.exists_subset_setOf_valuation_le_uniformizer_zpow
  obtain ⟨x, hx⟩ : ∃ x : Kˣ, (x : K) ∉ C := by
    obtain ⟨x, hx⟩ := normalizedValuation_surjective (K := K) (.ofAdd (n - 1))
    refine ⟨x, fun h ↦ ?_⟩
    have h' := (valuation_le_uniformizer_zpow_iff x n).1 (hn h)
    rw [hx, toAdd_ofAdd] at h'
    omega
  have hxC : ∀ᶠ u : Kˣ in 𝓝 x, (u : K) ∈ Cᶜ :=
    Units.continuous_val.continuousAt.eventually (hC.isClosed.isOpen_compl.mem_nhds hx)
  -- Near `x`, the vector `ψ(u) c = |u| f(u)` depends continuously on `u`.
  have habs : Continuous fun u : Kˣ ↦ ((normalizedAbsoluteValue K (u : K) : ℚ≥0) : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_normalizedAbsoluteValue.comp
      Units.continuous_val)).congr fun u ↦ by simp
  have hψc : ContinuousAt (fun u : Kˣ ↦ (ψ u : ℂ) • c) x := by
    refine ((habs.smul (hfc.comp Units.continuous_val)).continuousAt (x := x)).congr ?_
    filter_upwards [hxC] with u hu
    have h0 : ((normalizedAbsoluteValue K (u : K) : ℚ≥0) : ℂ) ≠ 0 :=
      NNRat.cast_ne_zero.2 ((normalizedAbsoluteValue K).ne_zero u.ne_zero)
    rw [Pi.smul_apply', Function.comp_apply, hCf hu u rfl, smul_smul, mul_comm (ψ u : ℂ),
      mul_inv_cancel_left₀ h0]
  have hψx : ContinuousAt ψ x := Units.isEmbedding_val₀.continuousAt_iff.2
    ((isClosedEmbedding_smul_left (𝕜 := ℂ) hc).isEmbedding.continuousAt_iff.2 hψc)
  -- A homomorphism which is continuous at one point is continuous.
  have hψ : Continuous ψ := by
    refine continuous_of_continuousAt_one ψ ?_
    have h : (ψ : Kˣ → ℂˣ) = fun u ↦ (ψ x)⁻¹ * ψ (x * u) := by
      ext u
      simp
    rw [h]
    refine continuousAt_const.mul
      (ContinuousAt.comp (g := ψ) ?_ (continuous_const_mul x).continuousAt)
    rwa [mul_one]
  exact ContinuousMonoidHom.isSmoothCharacter ⟨ψ, hψ⟩

/-- A translate of a continuous function with tail `ψ` has tail `ψ` with the same coefficient. -/
theorem HasCharacterTail.comp_add_right (hf : HasCharacterTail ψ c f) (hfc : Continuous f) (t : K) :
    HasCharacterTail ψ c fun x ↦ f (x + t) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact hasCharacterTail_zero_iff.2
      ((hasCharacterTail_zero_iff.1 hf).comp_homeomorph (Homeomorph.addRight t))
  -- Near `1`, the character `ψ` and the absolute value are equal to `1`.
  have hU₁ : ∀ᶠ v in 𝓝 (1 : Kˣ), ψ v = 1 :=
    (isSmoothCharacter_iff.1 (hf.isSmoothCharacter hfc hc)).mem_nhds (one_mem ψ.ker)
  have hU₂ : ∀ᶠ v : Kˣ in 𝓝 1, normalizedAbsoluteValue K (v : K) = 1 := by
    filter_upwards [(isOpen_unitFiltration (K := K) 0).mem_nhds (one_mem _)] with v hv
    exact (normalizedAbsoluteValue_eq_one_iff (v : K)).2 ((mem_unitFiltration_zero v).1 hv)
  have hU := hU₁.and hU₂
  rw [Units.isEmbedding_val₀.nhds_eq_comap, eventually_comap] at hU
  have hlim : Tendsto (fun x : K ↦ 1 + t * x⁻¹) (cocompact K) (𝓝 1) := by
    simpa using (tendsto_inv_cocompact_nhds_zero.const_mul t).const_add 1
  have ht : Tendsto (fun x : K ↦ x + t) (cocompact K) (cocompact K) :=
    (Homeomorph.addRight t).isClosedEmbedding.tendsto_cocompact
  refine hasCharacterTail_iff.2 ?_
  filter_upwards [hlim.eventually hU, ht.eventually (hasCharacterTail_iff.1 hf),
    ht.eventually (isCompact_singleton (x := (0 : K))).compl_mem_cocompact] with x hxU hx hxt u hu
  subst hu
  replace hxt : (u : K) + t ≠ 0 := hxt
  have hv : ((u⁻¹ * Units.mk0 ((u : K) + t) hxt : Kˣ) : K) = 1 + t * (u : K)⁻¹ := by
    rw [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, mul_add, inv_mul_cancel₀ u.ne_zero,
      mul_comm t]
  obtain ⟨h₁, h₂⟩ := hxU _ hv
  rw [map_mul, map_inv, inv_mul_eq_one] at h₁
  rw [Units.val_mul, map_mul, Units.val_mk0, Units.val_inv_eq_inv_val, map_inv₀,
    inv_mul_eq_one₀ ((normalizedAbsoluteValue K).ne_zero u.ne_zero)] at h₂
  rw [hx _ (Units.val_mk0 hxt), h₁, h₂]

end Tail

/-! ### The dilation difference -/

section Dilation

/-- The **dilation difference** `D_a f(x) = f(x) - ψ(a)⁻¹ |a| f(a x)`. It has compact support if `f`
has tail `ψ` (`TauCeti.HasCharacterTail.hasCompactSupport_dilationSub`). -/
def dilationSub (ψ : Kˣ →* ℂˣ) (a : Kˣ) (f : K → E) (x : K) : E :=
  f x - ((ψ a : ℂ)⁻¹ * ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ)) • f (a * x)

variable {ψ : Kˣ →* ℂˣ} {c d : E} {f g : K → E}

/-- The defining formula of the dilation difference. -/
theorem dilationSub_apply (a : Kˣ) (x : K) : dilationSub ψ a f x =
    f x - ((ψ a : ℂ)⁻¹ * ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ)) • f (a * x) :=
  (rfl)

/-- The dilation differences for two elements commute. -/
theorem dilationSub_comm (a b : Kˣ) :
    dilationSub ψ a (dilationSub ψ b f) = dilationSub ψ b (dilationSub ψ a f) := by
  ext x
  simp only [dilationSub_apply, smul_sub, smul_smul, mul_left_comm (a : K) (b : K) x]
  rw [mul_comm ((ψ a : ℂ)⁻¹ * _)]
  abel

/-- The dilation difference of a continuous function is continuous. -/
theorem _root_.Continuous.dilationSub (hf : Continuous f) (a : Kˣ) :
    Continuous (dilationSub ψ a f) :=
  hf.sub ((hf.comp (continuous_const_mul (a : K))).const_smul _)

/-- The dilation difference of a function with tail `ψ` has compact support. -/
theorem HasCharacterTail.hasCompactSupport_dilationSub (hf : HasCharacterTail ψ c f) (a : Kˣ) :
    HasCompactSupport (dilationSub ψ a f) := by
  have ha : ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ) ≠ 0 :=
    NNRat.cast_ne_zero.2 ((normalizedAbsoluteValue K).ne_zero a.ne_zero)
  have h := hf.sub ((hf.comp_mul_left a).const_smul
    ((ψ a : ℂ)⁻¹ * ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ)))
  rw [smul_smul, show (ψ a : ℂ)⁻¹ * ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ) *
    ((ψ a : ℂ) * ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ)⁻¹) = 1 by field_simp [(ψ a).ne_zero],
    one_smul, sub_self] at h
  exact hasCharacterTail_zero_iff.1 h

/-- Telescoping the dilation difference along the powers of `a`. -/
private theorem eq_sum_dilationSub_add (a : Kˣ) (x : K) (n : ℕ) :
    f x = ∑ i ∈ Finset.range n, ((ψ a : ℂ)⁻¹ * ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ)) ^ i •
        dilationSub ψ a f (a ^ i * x) +
      ((ψ a : ℂ)⁻¹ * ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ)) ^ n • f (a ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, dilationSub_apply, ← mul_assoc, ← pow_succ']
    refine ih.trans ?_
    module

variable [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure]

/-- The dilation difference of a continuous function with tail `ψ` is integrable. -/
theorem HasCharacterTail.integrable_dilationSub (hf : HasCharacterTail ψ c f) (hfc : Continuous f)
    (a : Kˣ) : Integrable (dilationSub ψ a f) μ :=
  (hfc.dilationSub a).integrable_of_hasCompactSupport (hf.hasCompactSupport_dilationSub a)

/-- The change of variables `x ↦ a x` in an integral, with the complex scalar `|a|⁻¹`. -/
private theorem integral_comp_units_mul_left (a : Kˣ) (f : K → E) :
    ∫ x, f (a * x) ∂μ = ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ)⁻¹ • ∫ x, f x ∂μ := by
  rw [Measure.integral_comp_mul_left_addHaar μ a.ne_zero, ← Complex.coe_smul, Complex.ofReal_inv,
    Complex.ofReal_nnratCast]

/-- For an integrable function, `∫ D_a f = (1 - ψ(a)⁻¹) ∫ f`. -/
theorem integral_dilationSub (hf : Integrable f μ) (a : Kˣ) :
    ∫ x, dilationSub ψ a f x ∂μ = (1 - (ψ a : ℂ)⁻¹) • ∫ x, f x ∂μ := by
  have ha : ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ) ≠ 0 :=
    NNRat.cast_ne_zero.2 ((normalizedAbsoluteValue K).ne_zero a.ne_zero)
  have hfa : Integrable (fun x ↦ f (a * x)) μ := by
    refine (integrable_map_equiv (MeasurableEquiv.mulLeft₀ (a : K) a.ne_zero) f).1 ?_
    rw [MeasurableEquiv.coe_mulLeft₀, Measure.map_units_mul_left_addHaar]
    exact hf.smul_measure_nnreal
  simp only [dilationSub_apply]
  rw [integral_sub hf (hfa.fun_smul _), integral_smul, integral_comp_units_mul_left]
  match_scalars
  field_simp

/-- The integrals of `D_a f` and `D_b f` are proportional:
`(1 - ψ(b)⁻¹) ∫ D_a f = (1 - ψ(a)⁻¹) ∫ D_b f`. Both sides are the integral of `D_a D_b f`. -/
theorem HasCharacterTail.smul_integral_dilationSub_comm (hf : HasCharacterTail ψ c f)
    (hfc : Continuous f) (a b : Kˣ) :
    (1 - (ψ b : ℂ)⁻¹) • ∫ x, dilationSub ψ a f x ∂μ =
      (1 - (ψ a : ℂ)⁻¹) • ∫ x, dilationSub ψ b f x ∂μ := by
  rw [← integral_dilationSub (hf.integrable_dilationSub hfc a),
    ← integral_dilationSub (hf.integrable_dilationSub hfc b), dilationSub_comm]

end Dilation

/-! ### The regularized integral -/

section Regularized

variable [MeasurableSpace K]

/-- **The regularized integral** of a function `f` with tail `ψ ≠ 1`: the vector
`(1 - ψ(a)⁻¹)⁻¹ ∫ (f(x) - ψ(a)⁻¹ |a| f(a x)) dμ(x)` for a chosen `a` with `ψ(a) ≠ 1`. For continuous
`f` it does not depend on the choice (`TauCeti.HasCharacterTail.regularizedIntegral_eq`). For
`ψ = 1` it is zero by convention. -/
def regularizedIntegral (ψ : Kˣ →* ℂˣ) (μ : Measure K) (f : K → E) : E :=
  let a := Classical.epsilon fun a : Kˣ ↦ ψ a ≠ 1
  (1 - (ψ a : ℂ)⁻¹)⁻¹ • ∫ x, dilationSub ψ a f x ∂μ

variable {ψ : Kˣ →* ℂˣ} {c d : E} {f g : K → E} {μ : Measure K}

omit [MeasurableSpace K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The factor `1 - ψ(a)⁻¹` is nonzero if `ψ(a) ≠ 1`. -/
private theorem one_sub_inv_ne_zero {a : Kˣ} (ha : ψ a ≠ 1) : 1 - (ψ a : ℂ)⁻¹ ≠ 0 := by
  rw [sub_ne_zero, ne_comm, inv_ne_one]
  simpa using ha

/-- For the trivial character the regularized integral is zero by convention. -/
@[simp]
theorem regularizedIntegral_one : regularizedIntegral (1 : Kˣ →* ℂˣ) μ f = 0 := by
  simp [regularizedIntegral]

/-- The regularized integral commutes with scalar multiplication. -/
@[simp]
theorem regularizedIntegral_const_smul (z : ℂ) :
    regularizedIntegral ψ μ (fun x ↦ z • f x) = z • regularizedIntegral ψ μ f := by
  have h (a : Kˣ) : dilationSub ψ a (fun x ↦ z • f x) = fun x ↦ z • dilationSub ψ a f x := by
    ext x
    rw [dilationSub_apply, dilationSub_apply, smul_sub, smul_comm z]
  simp only [regularizedIntegral, h, integral_smul]
  rw [smul_comm]

variable [BorelSpace K] [μ.IsAddHaarMeasure]

/-- The regularized integral can be computed with any `a` such that `ψ(a) ≠ 1`. -/
theorem HasCharacterTail.regularizedIntegral_eq (hf : HasCharacterTail ψ c f) (hfc : Continuous f)
    {a : Kˣ} (ha : ψ a ≠ 1) :
    regularizedIntegral ψ μ f = (1 - (ψ a : ℂ)⁻¹)⁻¹ • ∫ x, dilationSub ψ a f x ∂μ := by
  have hb : ψ (Classical.epsilon fun a : Kˣ ↦ ψ a ≠ 1) ≠ 1 :=
    Classical.epsilon_spec (p := fun a : Kˣ ↦ ψ a ≠ 1) ⟨a, ha⟩
  rw [regularizedIntegral, inv_smul_eq_iff₀ (one_sub_inv_ne_zero hb), smul_comm,
    eq_inv_smul_iff₀ (one_sub_inv_ne_zero ha)]
  exact hf.smul_integral_dilationSub_comm hfc _ a

/-- The regularized integral of an integrable function is its integral, for every `ψ ≠ 1`. -/
theorem regularizedIntegral_eq_integral (hψ : ψ ≠ 1) (hf : Integrable f μ) :
    regularizedIntegral ψ μ f = ∫ x, f x ∂μ := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hψ
  have hb : ψ (Classical.epsilon fun a : Kˣ ↦ ψ a ≠ 1) ≠ 1 :=
    Classical.epsilon_spec (p := fun a : Kˣ ↦ ψ a ≠ 1) ⟨a, ha⟩
  simp only [regularizedIntegral]
  rw [integral_dilationSub hf, inv_smul_smul₀ (one_sub_inv_ne_zero hb)]

/-- The regularized integral is additive on continuous functions with tail `ψ`. -/
theorem HasCharacterTail.regularizedIntegral_add (hf : HasCharacterTail ψ c f)
    (hg : HasCharacterTail ψ d g) (hfc : Continuous f) (hgc : Continuous g) :
    regularizedIntegral ψ μ (fun x ↦ f x + g x) =
      regularizedIntegral ψ μ f + regularizedIntegral ψ μ g := by
  have h (a : Kˣ) : dilationSub ψ a (fun x ↦ f x + g x) =
      fun x ↦ dilationSub ψ a f x + dilationSub ψ a g x := by
    ext x
    simp only [dilationSub_apply, smul_add]
    abel
  simp only [regularizedIntegral, h]
  rw [integral_add (hf.integrable_dilationSub hfc _) (hg.integrable_dilationSub hgc _), smul_add]

/-- Dilation multiplies the regularized integral by `|b|⁻¹`, as for an integral. -/
theorem regularizedIntegral_comp_mul_left (b : Kˣ) :
    regularizedIntegral ψ μ (fun x ↦ f (b * x)) =
      ((normalizedAbsoluteValue K b : ℚ≥0) : ℂ)⁻¹ • regularizedIntegral ψ μ f := by
  have h (a : Kˣ) : dilationSub ψ a (fun x ↦ f (b * x)) = fun x ↦ dilationSub ψ a f (b * x) := by
    ext x
    simp only [dilationSub_apply, mul_left_comm]
  simp only [regularizedIntegral, h]
  rw [integral_comp_units_mul_left, smul_comm]

/-- **Translation invariance.** For continuous `f` with tail `ψ`, the regularized integral of
`x ↦ f(x + t)` is that of `f`. -/
theorem HasCharacterTail.regularizedIntegral_comp_add_right (hf : HasCharacterTail ψ c f)
    (hfc : Continuous f) (t : K) :
    regularizedIntegral ψ μ (fun x ↦ f (x + t)) = regularizedIntegral ψ μ f := by
  rcases eq_or_ne ψ 1 with rfl | hψ
  · simp
  have hftc : Continuous fun x ↦ f (x + t) := hfc.comp (continuous_add_const t)
  have hh := (hf.comp_add_right hfc t).sub hf
  rw [sub_self] at hh
  have hs := hasCharacterTail_zero_iff.1 hh
  have hhc : Continuous fun x ↦ f (x + t) - f x := hftc.sub hfc
  have hadd := hf.regularizedIntegral_add (μ := μ) hh hfc hhc
  simp only [add_sub_cancel] at hadd
  rw [hadd, regularizedIntegral_eq_integral hψ
    (hhc.integrable_of_hasCompactSupport hs), add_eq_left]
  -- A closed ball `B` containing `t` and the support of the difference is a compact subgroup.
  obtain ⟨n, hn⟩ := (hs.isCompact.insert t).exists_subset_setOf_valuation_le_uniformizer_zpow
  let B : AddSubgroup K := (valuation K).leAddSubgroup (uniformizer K ^ n)
  have hBc : IsCompact (B : Set K) := isCompact_leAddSubgroup K _
  have htB : t ∈ B := hn (Set.mem_insert t _)
  have hzero (x : K) (hx : x ∉ (B : Set K)) : f (x + t) - f x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun x ↦ f (x + t) - f x)
      fun h ↦ hx (hn (Set.mem_insert_of_mem t h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    integral_sub (hftc.continuousOn.integrableOn_compact hBc)
      (hfc.continuousOn.integrableOn_compact hBc), sub_eq_zero,
    ← integral_indicator hBc.measurableSet, ← integral_indicator hBc.measurableSet]
  refine Eq.trans ?_ (integral_add_right_eq_self _ t)
  congr 1 with x
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (B.add_mem hx htB)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (B.add_mem_cancel_right htB).1 hx)]

/-- The dilation by `a ^ i` with the factor `(p |a|) ^ i` multiplies a lower integral by `p ^ i`. -/
private theorem lintegral_pow_mul_comp_pow_mul_left (a : Kˣ) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (g : K → ℝ≥0∞) (i : ℕ) :
    ∫⁻ x, (p * ((normalizedAbsoluteValue K a : ℝ≥0) : ℝ≥0∞)) ^ i * g (a ^ i * x) ∂μ =
      p ^ i * ∫⁻ x, g x ∂μ := by
  have ha : ((normalizedAbsoluteValue K a : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (coe_normalizedAbsoluteValue_ne_zero a.ne_zero)
  have hi : ((normalizedAbsoluteValue K a : ℝ≥0) : ℝ≥0∞) ^ i *
      ((normalizedAbsoluteValue K ((a : K) ^ i) : ℝ≥0) : ℝ≥0∞)⁻¹ = 1 := by
    rw [map_pow, NNRat.cast_pow, ENNReal.coe_pow]
    exact ENNReal.mul_inv_cancel (pow_ne_zero i ha) (by finiteness)
  rw [lintegral_const_mul' _ _ (by finiteness),
    Measure.lintegral_comp_mul_left_addHaar μ (pow_ne_zero i a.ne_zero)]
  calc
    _ = p ^ i * (((normalizedAbsoluteValue K a : ℝ≥0) : ℝ≥0∞) ^ i *
          ((normalizedAbsoluteValue K ((a : K) ^ i) : ℝ≥0) : ℝ≥0∞)⁻¹) * ∫⁻ x, g x ∂μ := by ring
    _ = _ := by rw [hi, mul_one]

/-- **Integrability from the tail.** A continuous function with tail `ψ` is integrable if
`|ψ(a)| > 1` for some `a` with `|a| < 1`, that is, if `ψ` decays at infinity. -/
theorem HasCharacterTail.integrable (hf : HasCharacterTail ψ c f) (hfc : Continuous f) {a : Kˣ}
    (ha : normalizedAbsoluteValue K (a : K) < 1) (hψ : 1 < ‖(ψ a : ℂ)‖) : Integrable f μ := by
  set r : ℂ := (ψ a : ℂ)⁻¹ * ((normalizedAbsoluteValue K a : ℚ≥0) : ℂ) with hr
  have hψ1 : ‖(ψ a : ℂ)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hψ
  have hnorm : ‖((normalizedAbsoluteValue K a : ℚ≥0) : ℂ)‖ = (normalizedAbsoluteValue K a : ℝ) := by
    simp only [Complex.norm_nnratCast]
  have hr1 : ‖r‖ < 1 := by
    rw [hr, norm_mul, hnorm]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mod_cast ha.le)).trans_lt hψ1
  have hre : ‖r‖ₑ = ‖(ψ a : ℂ)⁻¹‖ₑ * ((normalizedAbsoluteValue K a : ℝ≥0) : ℝ≥0∞) := by
    rw [hr, eNorm_mul, ← ofReal_norm, ← ofReal_norm (_ : ℂ), hnorm]
    congr 1
    exact ENNReal.ofReal_coe_nnreal (p := (normalizedAbsoluteValue K a : ℝ≥0))
  -- Pointwise, `f` is the sum of the dilates of its dilation difference.
  have hle (x : K) : ‖f x‖ₑ ≤ ∑' i : ℕ, ‖r‖ₑ ^ i * ‖dilationSub ψ a f (a ^ i * x)‖ₑ := by
    have hpow : Tendsto (fun n : ℕ ↦ (a : K) ^ n * x) atTop (𝓝 0) := by
      simpa using (isTopologicallyNilpotent_of_valuation_lt_one
        ((normalizedAbsoluteValue_lt_one_iff _).1 ha)).mul_const x
    have hlim : Tendsto (fun n : ℕ ↦ f x - r ^ n • f (a ^ n * x)) atTop (𝓝 (f x)) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr1).smul ((hfc.tendsto 0).comp hpow))
    refine le_of_tendsto hlim.eNorm (.of_forall fun n ↦ ?_)
    rw [sub_eq_of_eq_add (eq_sum_dilationSub_add (ψ := ψ) (f := f) a x n)]
    refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
      (_root_.sum_le_tsum (Finset.range n)))
    rw [eNorm_smul, eNorm_pow]
  -- The dilates have geometrically decreasing `L¹` norms.
  have hD := hf.integrable_dilationSub (μ := μ) hfc a
  refine ⟨hfc.aestronglyMeasurable, (lintegral_mono hle).trans_lt ?_⟩
  have hterm (i : ℕ) : ∫⁻ x, ‖r‖ₑ ^ i * ‖dilationSub ψ a f (a ^ i * x)‖ₑ ∂μ =
      ‖(ψ a : ℂ)⁻¹‖ₑ ^ i * ∫⁻ x, ‖dilationSub ψ a f x‖ₑ ∂μ := by
    simp only [hre]
    exact lintegral_pow_mul_comp_pow_mul_left a eNorm_ne_top (fun x ↦ ‖dilationSub ψ a f x‖ₑ) i
  have hmeas (i : ℕ) :
      AEMeasurable (fun x ↦ ‖r‖ₑ ^ i * ‖dilationSub ψ a f (a ^ i * x)‖ₑ) μ :=
    (((hfc.dilationSub a).comp (continuous_const_mul _)).eNorm.measurable.const_mul _).aemeasurable
  rw [lintegral_tsum hmeas]
  simp only [hterm]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt ?_)) hD.hasFiniteIntegral
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hψ1

end Regularized

end TauCeti
