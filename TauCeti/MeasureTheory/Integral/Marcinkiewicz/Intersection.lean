/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Constant
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Marcinkiewicz interpolation for operators on `L^{p₀} ∩ L^{p₁}`

Let `T` be a subadditive operator defined on `L^{p₀}(μ) ∩ L^{p₁}(μ)`, of **weak types**
`(p₀, q₀)` and `(p₁, q₁)`:

`‖T g‖_{q₀, ∞} ≤ M₀ ‖g‖_{p₀}` and `‖T g‖_{q₁, ∞} ≤ M₁ ‖g‖_{p₁}` for `g ∈ L^{p₀} ∩ L^{p₁}`,

where `0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁` and `q₀ ≠ q₁`. For `0 < θ < 1` let
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`. Then

`‖T g‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖g‖_p` for `g ∈ L^{p₀} ∩ L^{p₁}`

with the constant `K = TauCeti.marcinkiewiczConst q₀ q₁ q`
(`TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le`).

If `T` is linear, with values in almost everywhere classes of functions into a Banach space, and
`p, q ≥ 1`, then `T` extends uniquely to a bounded operator `Lᵖ(μ) → L^q(ν)` of norm at most
`K M₀ ^ (1 - θ) M₁ ^ θ` (`LinearMap.exists_continuousLinearMap_of_eLorentzNorm_top_le`): the
exponent `p` is finite because `p₀ ≠ p₁`, so the simple functions in `Lᵖ`, which lie in every
Lebesgue space, are dense.

The bound on `L^{p₀} ∩ L^{p₁}` is a case of the bound for a subadditive operator on any class `P` of
functions that contains the truncations `v 1_S` of the given `v ∈ Lᵖ`
(`TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator`, in
`TauCeti.MeasureTheory.Integral.Marcinkiewicz.Constant`). The other main case, operators on
`L^{p₀} + L^{p₁}`, is in `TauCeti.MeasureTheory.Integral.Marcinkiewicz.Sum`.

## Main declarations

* `TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le`: the interpolation theorem for
  subadditive operators on `L^{p₀} ∩ L^{p₁}`.
* `LinearMap.eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le`: the same bound for linear
  operators on `L^{p₀} ∩ L^{p₁}`.
* `LinearMap.exists_continuousLinearMap_of_eLorentzNorm_top_le`: the bounded extension of a linear
  operator on `L^{p₀} ∩ L^{p₁}` to `Lᵖ`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Theorem 1.4.19.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter V, §2.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [TopologicalSpace E] [ESeminormedAddMonoid E] {T : (α → E) → β → ℝ≥0∞}
  {v : α → E} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} {θ : ℝ}

/-- **The off-diagonal Marcinkiewicz interpolation theorem on `L^{p₀} ∩ L^{p₁}`.** Let `T` be an
operator, with values in `[0, ∞]`-valued functions, that is subadditive on `L^{p₀} ∩ L^{p₁}` and
there of weak types `(p₀, q₀)` and `(p₁, q₁)`:

`‖T g‖_{q₀, ∞} ≤ M₀ ‖g‖_{p₀}` and `‖T g‖_{q₁, ∞} ≤ M₁ ‖g‖_{p₁}`,

where `0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁` and `q₀ ≠ q₁`. For `0 < θ < 1`,
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`, every
`v ∈ L^{p₀} ∩ L^{p₁}` satisfies

`‖T v‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖v‖_p`, `K = TauCeti.marcinkiewiczConst q₀ q₁ q`.

The values of `T` outside `L^{p₀} ∩ L^{p₁}` play no role. -/
theorem eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (hadd : ∀ g h : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ → MemLp h p₀ μ ∧ MemLp h p₁ μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (h₀ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₀ ∞ ν ≤ M₀ * eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₁ ∞ ν ≤ M₁ * eLpNorm g p₁ μ)
    (hv : MemLp v p₀ μ ∧ MemLp v p₁ μ) :
    eLpNorm (T v) q ν ≤
      ↑(marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm v p μ :=
  eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator
    (P := fun g => MemLp g p₀ μ ∧ MemLp g p₁ μ) hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq
    (fun _ hS => ⟨hv.1.indicator hS, hv.2.indicator hS⟩) hadd (fun g hg _ => h₀ g hg)
    (fun g hg _ => h₁ g hg) (hv.1.of_inv_eq hv.2 (Ioo_subset_Icc_self hθ) hp)
    (aestronglyMeasurable_of_eLorentzNorm_ne_top
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hv.1.eLpNorm_ne_top) (h₀ v hv)))

end TauCeti

namespace LinearMap

open TauCeti

variable {α β 𝕜 E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup E] [NormedAddCommGroup F] {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} {θ : ℝ}

section NormedRing

variable [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]

/-- **The off-diagonal Marcinkiewicz bound for a linear operator** `T` on
`L^{p₀}(μ; E) ∩ L^{p₁}(μ; E)` with values in almost everywhere classes of functions. If `T` is of
weak types `(p₀, q₀)` and `(p₁, q₁)` with constants `M₀` and `M₁`, then
`‖T f‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` at the interpolated exponents, with
`K = TauCeti.marcinkiewiczConst q₀ q₁ q`. This is
`AddMonoidHom.eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator` for the inclusion of the
intersection; no lower bound on the exponents beyond `pᵢ > 0` is needed. -/
theorem eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le
    (T : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ →ₗ[𝕜] (β →ₘ[ν] F)) (hp₀ : p₀ ≠ 0)
    (hp₁ : p₁ ≠ 0) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLorentzNorm (T f) q₀ ∞ ν ≤ M₀ * eLpNorm f.val p₀ μ)
    (h₁ : ∀ f, eLorentzNorm (T f) q₁ ∞ ν ≤ M₁ * eLpNorm f.val p₁ μ)
    (f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁) :
    eLpNorm (T f) q ν ≤
      ↑(marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f.val p μ := by
  -- The inclusion of the intersection in the almost everywhere classes. The two factors compose
  -- because `Lp` is by definition the additive group of `Lp.LpSubmodule` (`Lp.coe_LpSubmodule`).
  let ι := (Lp.LpSubmodule 𝕜 E p₀ μ).subtype ∘ₗ (memLpSubmodule 𝕜 p₁).subtype
  have hf : MemLp f.val p₀ μ ∧ MemLp f.val p₁ μ := ⟨Lp.memLp f.val, memLpSubmodule.memLp f⟩
  refine T.toAddMonoidHom.eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator ι.toAddMonoidHom
    hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq (fun f _ => h₀ f) (fun f _ => h₁ f) f
    (hf.1.of_inv_eq hf.2 (Ioo_subset_Icc_self hθ) hp) fun S hS => ?_
  have hS₀ := hf.1.indicator hS
  exact ⟨⟨hS₀.toLp _, mem_memLpSubmodule.2 ((hf.2.indicator hS).ae_eq hS₀.coeFn_toLp.symm)⟩,
    hS₀.coeFn_toLp⟩

end NormedRing

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- **The Marcinkiewicz extension.** Let `T` be a linear operator on `L^{p₀}(μ; E) ∩ L^{p₁}(μ; E)`
with values in almost everywhere classes of functions into a Banach space `F`, of weak types
`(p₀, q₀)` and `(p₁, q₁)` with constants `M₀` and `M₁`, where `0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁` and
`q₀ ≠ q₁`. For `0 < θ < 1` let `1 / p = (1 - θ) / p₀ + θ / p₁` and
`1 / q = (1 - θ) / q₀ + θ / q₁`, and suppose `p, q ≥ 1`. Then there is a bounded operator
`S : Lᵖ(μ; E) → L^q(ν; F)` with `‖S‖ ≤ K M₀ ^ (1 - θ) M₁ ^ θ`,
`K = TauCeti.marcinkiewiczConst q₀ q₁ q`, that agrees with `T` on `L^{p₀} ∩ L^{p₁}`, and it is the
only bounded operator that does. -/
theorem exists_continuousLinearMap_of_eLorentzNorm_top_le [CompleteSpace F] [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (T : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ →ₗ[𝕜] (β →ₘ[ν] F))
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁)
    (hqq : q₀ ≠ q₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLorentzNorm (T f) q₀ ∞ ν ≤ M₀ * eLpNorm f.val p₀ μ)
    (h₁ : ∀ f, eLorentzNorm (T f) q₁ ∞ ν ≤ M₁ * eLpNorm f.val p₁ μ) :
    ∃ S : Lp E p μ →L[𝕜] Lp F q ν,
      ‖S‖ ≤ marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ ∧
      (∀ (f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁) (g : Lp E p μ),
        g =ᵐ[μ] f.val → S g =ᵐ[ν] T f) ∧
      ∀ S' : Lp E p μ →L[𝕜] Lp F q ν,
        (∀ (f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁) (g : Lp E p μ),
          g =ᵐ[μ] f.val → S' g =ᵐ[ν] T f) → S' = S := by
  have hpt : p ≠ ∞ := fun h =>
    have h' := (eq_top_iff_of_inv_eq hθ hp).1 h
    hpp (h'.1.trans h'.2.symm)
  set C : ℝ≥0 := marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ
  let D := memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁
  have hD (f : D) : MemLp f.val p μ :=
    (Lp.memLp f.val).of_inv_eq (memLpSubmodule.memLp f) (Ioo_subset_Icc_self hθ) hp
  have hT (f : D) : eLpNorm (T f) q ν ≤ C * eLpNorm f.val p μ :=
    T.eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq
      h₀ h₁ f
  have hTq (f : D) : MemLp (T f) q ν :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').2
      ((hT f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hD f).eLpNorm_lt_top))
  -- The inclusion of the intersection in `Lᵖ`, and `T` as a map into `L^q`. As above, `Lp` is by
  -- definition the additive group of `Lp.LpSubmodule` (`Lp.coe_LpSubmodule`).
  let e : D →ₗ[𝕜] Lp E p μ :=
    LinearMap.codRestrict (Lp.LpSubmodule 𝕜 E p μ)
      ((Lp.LpSubmodule 𝕜 E p₀ μ).subtype ∘ₗ D.subtype) fun f => Lp.mem_Lp_iff_memLp.2 (hD f)
  let c : D →ₗ[𝕜] Lp F q ν :=
    LinearMap.codRestrict (Lp.LpSubmodule 𝕜 F q ν) T fun f => Lp.mem_Lp_iff_memLp.2 (hTq f)
  -- `e f` and `c f` have the same underlying functions as `f` and `T f`: the coercion of
  -- `⟨u, _⟩ : Lp` is that of `u`, by definition.
  have hecoe (f : D) : (e f : α → E) = f.val := rfl
  have hccoe (f : D) : (c f : β → F) = T f := rfl
  have hnorm (f : D) : ‖c f‖ ≤ C * ‖e f‖ :=
    Lp.norm_le_mul_norm_of_eLpNorm_le (.of_eq (hccoe f)) (.of_eq (hecoe f)) (hT f)
  have hdense : DenseRange e := by
    -- A simple function in `Lᵖ` lies in every Lebesgue space.
    refine (Lp.simpleFunc.denseRange hpt).mono ?_
    rintro _ ⟨g, rfl⟩
    have hg (r : ℝ≥0∞) : MemLp (g : Lp E p μ) r μ := Lp.simpleFunc.memLp_of_ne_top hpt r g
    refine ⟨⟨(hg p₀).toLp _, mem_memLpSubmodule.2 ((hg p₁).ae_eq (hg p₀).coeFn_toLp.symm)⟩, ?_⟩
    exact Lp.ext (by rw [hecoe]; exact (hg p₀).coeFn_toLp)
  have he {f : D} {g : Lp E p μ} (hg : g =ᵐ[μ] f.val) : g = e f := Lp.ext (by rwa [hecoe])
  refine ⟨c.extendOfNorm e, ?_, fun f g hg => ?_, fun S' hS' => ?_⟩
  · exact_mod_cast LinearMap.opNorm_extendOfNorm_le hdense C.coe_nonneg hnorm
  · rw [he hg, LinearMap.extendOfNorm_eq hdense ⟨C, hnorm⟩]
    exact .of_eq (hccoe f)
  · exact (LinearMap.extendOfNorm_unique hdense C hnorm S'
      (LinearMap.ext fun f => Lp.ext <| by
        rw [LinearMap.comp_apply, hccoe]
        exact hS' f (e f) (.of_eq (hecoe f)))).symm

end NontriviallyNormedField

end LinearMap
