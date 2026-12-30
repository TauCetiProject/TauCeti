/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Constant
import Mathlib.LinearAlgebra.LinearPMap
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Marcinkiewicz interpolation for operators on `L^{p₀} + L^{p₁}`

Let `T` be a subadditive operator on `L^{p₀}(μ) + L^{p₁}(μ)`, of **weak types** `(p₀, q₀)` and
`(p₁, q₁)`:

`‖T g‖_{q₀, ∞} ≤ M₀ ‖g‖_{p₀}` for `g ∈ L^{p₀}` and `‖T g‖_{q₁, ∞} ≤ M₁ ‖g‖_{p₁}` for `g ∈ L^{p₁}`,

where `0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁` and `q₀ ≠ q₁`. For `0 < θ < 1` let
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`. Then `Lᵖ ⊆ L^{p₀} + L^{p₁}`,
so `T` is defined on all of `Lᵖ`, and it is of **strong type** `(p, q)`:

`‖T v‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖v‖_p` for every `v ∈ Lᵖ` with `T v` almost everywhere strongly
measurable,

with the constant `K = TauCeti.marcinkiewiczConst q₀ q₁ q`. The weak-type bounds do not imply this
measurability; for a linear operator with values in almost everywhere classes it is automatic, and
the bound holds for every `v ∈ Lᵖ`. This is the classical form of the off-diagonal theorem
(Grafakos, Theorem 1.4.19).

In `TauCeti.MeasureTheory.Integral.Marcinkiewicz.Intersection` the operator is given only on
`L^{p₀} ∩ L^{p₁}`. There the bound holds on the intersection, and the passage to `Lᵖ` is an
extension by density, which needs linearity, a complete target space and `p, q ≥ 1`. On the sum
nothing is extended: the bound concerns the given values of `T`, which may be nonlinear, and it
holds for all positive exponents.

A linear operator on the sum is the same as a pair of linear operators `T₀` on `L^{p₀}` and `T₁` on
`L^{p₁}` that agree on `L^{p₀} ∩ L^{p₁}`. The last theorem is stated for such a pair, which is how
singular integrals and Fourier multipliers are usually given.

## Main declarations

* `TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_add`: the interpolation theorem for subadditive
  operators on `L^{p₀} + L^{p₁}`.
* `LinearMap.eLpNorm_le_marcinkiewiczConst_mul_of_sup`: the same bound for a linear operator on the
  submodule `L^{p₀} ⊔ L^{p₁}` of the almost everywhere classes of functions.
* `LinearMap.exists_continuousLinearMap_of_eLorentzNorm_top_le_of_sup`: for `p, q ≥ 1`, such an
  operator restricts to a bounded operator `Lᵖ → L^q`.
* `LinearMap.exists_continuousLinearMap_of_eLorentzNorm_top_le_of_ae_eq`: the same for a pair of
  linear operators on `L^{p₀}` and `L^{p₁}` that agree on `L^{p₀} ∩ L^{p₁}`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Theorem 1.4.19.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter V, §2.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TauCeti

variable {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [TopologicalSpace E] [ESeminormedAddMonoid E] {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
  {θ : ℝ}

/-- **The off-diagonal Marcinkiewicz interpolation theorem.** Let `T` be an operator, with values
in `[0, ∞]`-valued functions, that is subadditive on `L^{p₀} + L^{p₁}` and of weak types
`(p₀, q₀)` and `(p₁, q₁)`:

`‖T g‖_{q₀, ∞} ≤ M₀ ‖g‖_{p₀}` for `g ∈ L^{p₀}` and `‖T g‖_{q₁, ∞} ≤ M₁ ‖g‖_{p₁}` for `g ∈ L^{p₁}`,

where `0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁` and `q₀ ≠ q₁`. For `0 < θ < 1`,
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`, every `v ∈ Lᵖ` with `T v`
almost everywhere strongly measurable satisfies

`‖T v‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖v‖_p`, `K = TauCeti.marcinkiewiczConst q₀ q₁ q`.

The values of `T` outside `L^{p₀} + L^{p₁}` play no role. The measurability of `T v` is not a
consequence of the weak-type bounds, which only concern `L^{p₀}` and `L^{p₁}`. -/
theorem eLpNorm_le_marcinkiewiczConst_mul_of_add {T : (α → E) → β → ℝ≥0∞} {v : α → E}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁)
    (hqq : q₀ ≠ q₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (hadd : ∀ g₀ g₁ h₀ h₁ : α → E, MemLp g₀ p₀ μ → MemLp g₁ p₁ μ → MemLp h₀ p₀ μ →
      MemLp h₁ p₁ μ → T ((g₀ + g₁) + (h₀ + h₁)) ≤ᵐ[ν] T (g₀ + g₁) + T (h₀ + h₁))
    (h₀ : ∀ g : α → E, MemLp g p₀ μ → eLorentzNorm (T g) q₀ ∞ ν ≤ M₀ * eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, MemLp g p₁ μ → eLorentzNorm (T g) q₁ ∞ ν ≤ M₁ * eLpNorm g p₁ μ)
    (hv : MemLp v p μ) (hTv : AEStronglyMeasurable (T v) ν) :
    eLpNorm (T v) q ν ≤
      ↑(marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm v p μ := by
  refine eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator
    (P := fun g => ∃ g₀ g₁, MemLp g₀ p₀ μ ∧ MemLp g₁ p₁ μ ∧ g₀ + g₁ = g) hp₀ hp₁ hpq₀ hpq₁ hpp hqq
    hθ hp hq (fun S hS => (hv.indicator hS).exists_add_eq_of_mem_uIcc
      (mem_uIcc_of_inv_eq (Ioo_subset_Icc_self hθ) hp)) ?_ (fun g _ => h₀ g) (fun g _ => h₁ g) hv
    hTv
  rintro _ _ ⟨g₀, g₁, hg₀, hg₁, rfl⟩ ⟨k₀, k₁, hk₀, hk₁, rfl⟩
  exact hadd g₀ g₁ k₀ k₁ hg₀ hg₁ hk₀ hk₁

end TauCeti

namespace LinearMap

open TauCeti

variable {α β 𝕜 E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup E] [NormedAddCommGroup F] {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} {θ : ℝ}

section NormedRing

variable [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]

/-- **The off-diagonal Marcinkiewicz bound for a linear operator** `T` on
`L^{p₀}(μ; E) + L^{p₁}(μ; E)` with values in almost everywhere classes of functions. If `T` is of
weak type `(p₀, q₀)` on `L^{p₀}` with constant `M₀` and of weak type `(p₁, q₁)` on `L^{p₁}` with
constant `M₁`, then `‖T f‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` for every `f ∈ Lᵖ`, at the
interpolated exponents, with `K = TauCeti.marcinkiewiczConst q₀ q₁ q`. This is
`AddMonoidHom.eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator` for the inclusion of the
sum. -/
theorem eLpNorm_le_marcinkiewiczConst_mul_of_sup
    (T : ↥(Lp.LpSubmodule 𝕜 E p₀ μ ⊔ Lp.LpSubmodule 𝕜 E p₁ μ) →ₗ[𝕜] (β →ₘ[ν] F)) (hp₀ : p₀ ≠ 0)
    (hp₁ : p₁ ≠ 0) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, MemLp f.val p₀ μ → eLorentzNorm (T f) q₀ ∞ ν ≤ M₀ * eLpNorm f.val p₀ μ)
    (h₁ : ∀ f, MemLp f.val p₁ μ → eLorentzNorm (T f) q₁ ∞ ν ≤ M₁ * eLpNorm f.val p₁ μ)
    (f : ↥(Lp.LpSubmodule 𝕜 E p₀ μ ⊔ Lp.LpSubmodule 𝕜 E p₁ μ)) (hf : MemLp f.val p μ) :
    eLpNorm (T f) q ν ≤
      ↑(marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f.val p μ := by
  refine T.toAddMonoidHom.eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator
    (Submodule.subtype _).toAddMonoidHom hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq h₀ h₁ f hf
    fun S hS => ?_
  -- The truncation lies in `Lᵖ`, which is contained in the sum. Membership in `Lp` is by definition
  -- membership in `Lp.LpSubmodule` (`Lp.coe_LpSubmodule`).
  have hS' := hf.indicator hS
  exact ⟨⟨hS'.toLp _, Lp.LpSubmodule_le_sup_of_mem_uIcc 𝕜
    (mem_uIcc_of_inv_eq (Ioo_subset_Icc_self hθ) hp) (hS'.toLp _).property⟩, hS'.coeFn_toLp⟩

end NormedRing

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- **Marcinkiewicz interpolation of a linear operator on the sum.** Let `T` be a linear operator
on `L^{p₀}(μ; E) + L^{p₁}(μ; E)` with values in almost everywhere classes of functions, of weak
types `(p₀, q₀)` on `L^{p₀}` and `(p₁, q₁)` on `L^{p₁}` with constants `M₀` and `M₁`, where
`0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁` and `q₀ ≠ q₁`. For `0 < θ < 1` let `1 / p = (1 - θ) / p₀ + θ / p₁` and
`1 / q = (1 - θ) / q₀ + θ / q₁`, and suppose `p, q ≥ 1`. Then `T` restricts to a bounded operator
`Lᵖ(μ; E) → L^q(ν; F)` of norm at most `K M₀ ^ (1 - θ) M₁ ^ θ`,
`K = TauCeti.marcinkiewiczConst q₀ q₁ q`. The target `F` need not be complete. -/
theorem exists_continuousLinearMap_of_eLorentzNorm_top_le_of_sup [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (T : ↥(Lp.LpSubmodule 𝕜 E p₀ μ ⊔ Lp.LpSubmodule 𝕜 E p₁ μ) →ₗ[𝕜] (β →ₘ[ν] F)) (hp₀ : p₀ ≠ 0)
    (hp₁ : p₁ ≠ 0) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, MemLp f.val p₀ μ → eLorentzNorm (T f) q₀ ∞ ν ≤ M₀ * eLpNorm f.val p₀ μ)
    (h₁ : ∀ f, MemLp f.val p₁ μ → eLorentzNorm (T f) q₁ ∞ ν ≤ M₁ * eLpNorm f.val p₁ μ) :
    ∃ S : Lp E p μ →L[𝕜] Lp F q ν,
      ‖S‖ ≤ marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ ∧
      ∀ (f : ↥(Lp.LpSubmodule 𝕜 E p₀ μ ⊔ Lp.LpSubmodule 𝕜 E p₁ μ)) (g : Lp E p μ),
        g =ᵐ[μ] f.val → S g =ᵐ[ν] T f := by
  set C : ℝ≥0 := marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ
  -- The inclusion of `Lᵖ` in the sum. Here and in `c` below, `Lp` is by definition the additive
  -- group of `Lp.LpSubmodule` (`Lp.coe_LpSubmodule`).
  let e : Lp E p μ →ₗ[𝕜] ↥(Lp.LpSubmodule 𝕜 E p₀ μ ⊔ Lp.LpSubmodule 𝕜 E p₁ μ) :=
    Submodule.inclusion (Lp.LpSubmodule_le_sup_of_mem_uIcc 𝕜
      (mem_uIcc_of_inv_eq (Ioo_subset_Icc_self hθ) hp))
  have hT (g : Lp E p μ) : eLpNorm (T (e g)) q ν ≤ C * eLpNorm g p μ :=
    T.eLpNorm_le_marcinkiewiczConst_mul_of_sup hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq h₀ h₁ (e g)
      (Lp.memLp g)
  have hTq (g : Lp E p μ) : MemLp (T (e g)) q ν :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').2
      ((hT g).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top g)))
  let c : Lp E p μ →ₗ[𝕜] Lp F q ν :=
    LinearMap.codRestrict (Lp.LpSubmodule 𝕜 F q ν) (T ∘ₗ e) fun g => Lp.mem_Lp_iff_memLp.2 (hTq g)
  -- `c g` has the same underlying function as `T (e g)`: the coercion of `⟨u, _⟩ : Lp` is that
  -- of `u`, by definition.
  have hccoe (g : Lp E p μ) : (c g : β → F) = T (e g) := rfl
  refine ⟨c.mkContinuous C fun g => ?_, c.mkContinuous_norm_le C.coe_nonneg _, fun f g hg => ?_⟩
  · exact Lp.norm_le_mul_norm_of_eLpNorm_le (.of_eq (hccoe g)) .rfl (hT g)
  · -- `e g` is `g` with the membership proof changed, by the definition of `Submodule.inclusion`.
    have hgf : e g = f := Subtype.ext (AEEqFun.ext hg)
    rw [LinearMap.mkContinuous_apply, hccoe, hgf]

/-- **Marcinkiewicz interpolation of a compatible pair of linear operators.** Let `T₀` and `T₁` be
linear operators on `L^{p₀}(μ; E)` and `L^{p₁}(μ; E)`, with values in almost everywhere classes of
functions, that agree on `L^{p₀} ∩ L^{p₁}`. Suppose that `T₀` is of weak type `(p₀, q₀)` with
constant `M₀` and `T₁` of weak type `(p₁, q₁)` with constant `M₁`, where `0 < pᵢ ≤ qᵢ ≤ ∞`,
`p₀ ≠ p₁` and `q₀ ≠ q₁`. For `0 < θ < 1` let `1 / p = (1 - θ) / p₀ + θ / p₁` and
`1 / q = (1 - θ) / q₀ + θ / q₁`, and suppose `p, q ≥ 1`. Then there is a bounded operator
`S : Lᵖ(μ; E) → L^q(ν; F)` with `‖S‖ ≤ K M₀ ^ (1 - θ) M₁ ^ θ`,
`K = TauCeti.marcinkiewiczConst q₀ q₁ q`, such that `S g = T₀ g₀ + T₁ g₁` whenever `g ∈ Lᵖ` is
the sum of `g₀ ∈ L^{p₀}` and `g₁ ∈ L^{p₁}`. Every `g ∈ Lᵖ` is such a sum
(`MeasureTheory.Lp.exists_add_ae_eq_of_mem_uIcc`), so this determines `S`. -/
theorem exists_continuousLinearMap_of_eLorentzNorm_top_le_of_ae_eq [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (T₀ : Lp E p₀ μ →ₗ[𝕜] (β →ₘ[ν] F)) (T₁ : Lp E p₁ μ →ₗ[𝕜] (β →ₘ[ν] F))
    (hT : ∀ (f₀ : Lp E p₀ μ) (f₁ : Lp E p₁ μ), f₀ =ᵐ[μ] f₁ → T₀ f₀ = T₁ f₁) (hp₀ : p₀ ≠ 0)
    (hp₁ : p₁ ≠ 0) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLorentzNorm (T₀ f) q₀ ∞ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLorentzNorm (T₁ f) q₁ ∞ ν ≤ M₁ * eLpNorm f p₁ μ) :
    ∃ S : Lp E p μ →L[𝕜] Lp F q ν,
      ‖S‖ ≤ marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ ∧
      ∀ (g : Lp E p μ) (g₀ : Lp E p₀ μ) (g₁ : Lp E p₁ μ),
        g =ᵐ[μ] g₀ + g₁ → S g =ᵐ[ν] T₀ g₀ + T₁ g₁ := by
  -- Glue `T₀` and `T₁` to a linear map `T` on the sum. Their domains `Lp E pᵢ μ` are by definition
  -- the additive groups of the submodules `Lp.LpSubmodule 𝕜 E pᵢ μ` (`Lp.coe_LpSubmodule`).
  let U₀ : (α →ₘ[μ] E) →ₗ.[𝕜] (β →ₘ[ν] F) := ⟨Lp.LpSubmodule 𝕜 E p₀ μ, T₀⟩
  let U₁ : (α →ₘ[μ] E) →ₗ.[𝕜] (β →ₘ[ν] F) := ⟨Lp.LpSubmodule 𝕜 E p₁ μ, T₁⟩
  have hU (f₀ : U₀.domain) (f₁ : U₁.domain) (h : (f₀ : α →ₘ[μ] E) = f₁) : U₀ f₀ = U₁ f₁ :=
    hT f₀ f₁ (.of_eq (congrArg _ h))
  let T : ↥(Lp.LpSubmodule 𝕜 E p₀ μ ⊔ Lp.LpSubmodule 𝕜 E p₁ μ) →ₗ[𝕜] (β →ₘ[ν] F) :=
    (U₀.sup U₁ hU).toFun
  have hTadd (g₀ : Lp E p₀ μ) (g₁ : Lp E p₁ μ) (z) (hz : g₀.val + g₁.val = z.val) :
      T z = T₀ g₀ + T₁ g₁ := LinearPMap.sup_apply hU g₀ g₁ z hz
  obtain ⟨S, hS, hST⟩ := LinearMap.exists_continuousLinearMap_of_eLorentzNorm_top_le_of_sup
    (p := p) (q := q) T hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq (M₀ := M₀) (M₁ := M₁)
    (fun f hf => by
      have h := hTadd ⟨f.val, Lp.mem_Lp_iff_memLp.2 hf⟩ 0 f (add_zero _)
      rw [map_zero, add_zero] at h
      exact h ▸ h₀ _)
    (fun f hf => by
      have h := hTadd 0 ⟨f.val, Lp.mem_Lp_iff_memLp.2 hf⟩ f (zero_add _)
      rw [map_zero, zero_add] at h
      exact h ▸ h₁ _)
  refine ⟨S, hS, fun g g₀ g₁ hg => ?_⟩
  -- Again by `Lp.coe_LpSubmodule`, `gᵢ.property` is membership in `Lp.LpSubmodule 𝕜 E pᵢ μ`.
  have hz := Submodule.add_mem_sup (S := Lp.LpSubmodule 𝕜 E p₀ μ)
    (T := Lp.LpSubmodule 𝕜 E p₁ μ) g₀.property g₁.property
  refine (hST ⟨_, hz⟩ g (hg.trans (AEEqFun.coeFn_add _ _).symm)).trans ?_
  rw [hTadd g₀ g₁ ⟨_, hz⟩ rfl]
  exact AEEqFun.coeFn_add _ _

end NontriviallyNormedField

end LinearMap
