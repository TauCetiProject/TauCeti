/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Truncation
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# The Riesz–Thorin theorem for operators on `L^{p₀} ∩ L^{p₁}`

Let `X` and `Y` be complex normed spaces, and let `T` be a complex-linear operator defined on
`L^{p₀}(μ; X) ∩ L^{p₁}(μ; X)` only, with values in almost everywhere classes of `Y`-valued
functions, such that

`‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}` for `f ∈ L^{p₀} ∩ L^{p₁}`.

For `0 < θ < 1` let `1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`. Then

`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` for `f ∈ L^{p₀} ∩ L^{p₁}`

(`LinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm`), for all source exponents in `[0, ∞]` and
all target exponents in `[1, ∞]`, with arbitrary measures `μ` and `ν`. If `p ≥ 1` and `Y` is
complete, then `T` extends to a bounded operator
`LinearMap.rieszThorinExtension : Lᵖ(μ; X) → L^q(ν; Y)` of norm at most `M₀ ^ (1 - θ) M₁ ^ θ`
(`LinearMap.opNorm_rieszThorinExtension_le`), and this is the only bounded extension
(`LinearMap.eq_rieszThorinExtension`). This includes `p = ∞`, where `p₀ = p₁ = ∞` and `T` is
already defined on all of `L^∞`.

The intersection is the natural domain when `T` is given by a formula that makes sense only for
nice functions, and when an endpoint exponent is infinite: a bound on `L^{p₀} ∩ L^∞` need not
determine an operator on `L^∞`, so there may be no canonical pair of endpoint operators from which
to start. When there is a compatible pair `T₀`, `T₁` of endpoint operators,
`ContinuousLinearMap.rieszThorin` in `TauCeti.MeasureTheory.Integral.RieszThorin.Bochner` is the
operator `Lᵖ → L^q` that sends `f₀ + f₁`, `fᵢ ∈ L^{pᵢ}`, to `T₀ f₀ + T₁ f₁`.

The extensions are consistent. Any bounded `S : Lʳ → Lˢ` that extends `T`, such as an extension to
an endpoint space, agrees with the extension at `θ` on `Lᵖ ∩ Lʳ`
(`LinearMap.coeFn_rieszThorinExtension_ae_eq`), and so do the extensions at two parameters
(`LinearMap.coeFn_rieszThorinExtension_ae_eq_rieszThorinExtension`).

The extension, its uniqueness and its consistency use only the bound `‖T f‖_q ≤ C ‖f‖_p` on
`L^{p₀} ∩ L^{p₁}`; they are the case `C = M₀ ^ (1 - θ) M₁ ^ θ` of
`LinearMap.memLpSubmoduleExtension` in `TauCeti.MeasureTheory.Function.Lp.Operator.Extension`.

## The proof

For `p < ∞` one endpoint exponent `r = pᵢ` is finite, and by the endpoint bound from `Lʳ` it is
enough to bound `T g` for simple functions `g` with support `s` of finite measure
(`LinearMap.eLpNorm_apply_le_of_forall_simpleFunc`). The map `φ ↦ T (φ 1_s)`
(`MeasureTheory.memLpSubmodule.simpleFuncRestrict`) is defined on all simple functions and inherits
the endpoint bounds of `T`, so the Riesz–Thorin theorem on simple functions
(`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm`) bounds `T g`. For `p = ∞`, where `p₀ = p₁ = ∞`, the
`L^q` norm of `T f` is at most the geometric mean of its `L^{q₀}` and `L^{q₁}` norms.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, Theorem 1.1.1.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  2014, Theorem 1.3.4.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace LinearMap

open TauCeti Filter
open scoped Topology

variable {α β X Y : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}

/-! ### The bound on the intersection -/

variable (T : memLpSubmodule ℂ (E := X) (p := p₀) (μ := μ) p₁ →ₗ[ℂ] (β →ₘ[ν] Y))
  (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
  (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
  (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f.val p₀ μ)
  (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f.val p₁ μ)

include hq₀ hq₁ hθ hp hq h₀ h₁ in
/-- The Riesz–Thorin bound for the class `u` of a simple function `g` with support of finite
measure. -/
private theorem eLpNorm_apply_le_of_ae_eq_simpleFunc {g : SimpleFunc α X}
    (hg : μ (Function.support g) ≠ ∞) {u : memLpSubmodule ℂ (E := X) (p := p₀) (μ := μ) p₁}
    (hu : u.val =ᵐ[μ] g) : eLpNorm (T u) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm g p μ := by
  -- `φ ↦ T (φ 1_s)`, with `s` the support of `g`, has the endpoint bounds of `T`.
  have hs := g.measurableSet_support
  set R := memLpSubmodule.simpleFuncRestrict (𝕜 := ℂ) (E := X) (p := p₀) (q := p₁) hg
  have hR (φ : SimpleFunc α X) (r : ℝ≥0∞) : eLpNorm (R φ).val r μ ≤ eLpNorm φ r μ :=
    (eLpNorm_congr_ae (memLpSubmodule.coeFn_simpleFuncRestrict hs hg φ)).trans_le
      (eLpNorm_indicator_le _ hs.nullMeasurableSet)
  have hU₀ (φ : SimpleFunc α X) : eLpNorm ((T ∘ₗ R) φ) q₀ ν ≤ M₀ * eLpNorm φ p₀ μ :=
    (h₀ (R φ)).trans (by gcongr; exact hR φ p₀)
  have hU₁ (φ : SimpleFunc α X) : eLpNorm ((T ∘ₗ R) φ) q₁ ν ≤ M₁ * eLpNorm φ p₁ μ :=
    (h₁ (R φ)).trans (by gcongr; exact hR φ p₁)
  have hRg : R g = u := Subtype.ext (Lp.ext
    ((memLpSubmodule.coeFn_simpleFuncRestrict hs hg g).trans
      (by rw [Set.indicator_support]; exact hu.symm)))
  rw [← hRg, ← comp_apply]
  exact eLpNorm_le_rpow_mul_rpow_mul_eLpNorm hq₀ hq₁ hθ hp hq hU₀ hU₁ g

include hq₀ hq₁ hθ hp hq h₀ h₁ in
/-- **The Riesz–Thorin theorem on `L^{p₀} ∩ L^{p₁}`.** Let `T` be a complex-linear map from
`L^{p₀}(μ; X) ∩ L^{p₁}(μ; X)` to almost everywhere classes of `Y`-valued functions, with
`‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}`, where `q₀, q₁ ≥ 1`. For `0 < θ < 1`,
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`,

`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`

for every `f ∈ L^{p₀} ∩ L^{p₁}`. All exponents may be infinite, and the measures `μ` and
`ν` are arbitrary. -/
theorem eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
    (f : memLpSubmodule ℂ (E := X) (p := p₀) (μ := μ) p₁) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f.val p μ := by
  have hsimple (g : SimpleFunc α X) (u : memLpSubmodule ℂ (E := X) (p := p₀) (μ := μ) p₁)
      (hg : μ (Function.support g) ≠ ∞) (hu : u.val =ᵐ[μ] g) :=
    T.eLpNorm_apply_le_of_ae_eq_simpleFunc hq₀ hq₁ hθ hp hq h₀ h₁ hg hu
  by_cases hp₀ : p₀ = ∞
  swap
  · exact T.eLpNorm_apply_le_of_forall_simpleFunc hp₀ (zero_lt_one.trans_le hq₀).ne' h₀ hsimple
      (Lp.memLp f.val)
  by_cases hp₁ : p₁ = ∞
  swap
  · exact T.eLpNorm_apply_le_of_forall_simpleFunc hp₁ (zero_lt_one.trans_le hq₁).ne' h₁ hsimple
      (memLpSubmodule.memLp f)
  -- For `p₀ = p₁ = p = ∞`, interpolate the norms of `T f`.
  obtain rfl : p = ∞ := (eq_top_iff_of_inv_eq hθ hp).2 ⟨hp₀, hp₁⟩
  subst hp₀ hp₁
  have hθ₀ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2.le
  calc eLpNorm (T f) q ν ≤ eLpNorm (T f) q₀ ν ^ (1 - θ) * eLpNorm (T f) q₁ ν ^ θ :=
        eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (Set.Ioo_subset_Icc_self hθ) hq
    _ ≤ (M₀ * eLpNorm f.val ∞ μ) ^ (1 - θ) * (M₁ * eLpNorm f.val ∞ μ) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow (h₀ f) hθ₀) (ENNReal.rpow_le_rpow (h₁ f) hθ.1.le)
    _ = ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f.val ∞ μ := by
        rw [ENNReal.mul_rpow_one_sub_mul_mul_rpow hθ.1.le hθ.2.le, ENNReal.coe_mul,
          ENNReal.coe_rpow_of_nonneg _ hθ₀, ENNReal.coe_rpow_of_nonneg _ hθ.1.le]

/-! ### The extension to `Lᵖ` -/

include hθ hp in
/-- If `p = ∞`, then both endpoint exponents are infinite. -/
private theorem ne_top_or_eq_top_of_inv_eq : p ≠ ∞ ∨ p₀ = ∞ ∧ p₁ = ∞ :=
  or_iff_not_imp_left.2 fun h ↦ (eq_top_iff_of_inv_eq hθ hp).1 (not_not.1 h)

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] [CompleteSpace Y]

/-- **The Riesz–Thorin extension.** Let `T` be a complex-linear map from
`L^{p₀}(μ; X) ∩ L^{p₁}(μ; X)` to almost everywhere classes of functions into a Banach space `Y`,
with `‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}`, where `q₀, q₁ ≥ 1`. For
`0 < θ < 1`, `1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`, with `p ≥ 1`, this
is the bounded operator `Lᵖ(μ; X) → L^q(ν; Y)` that agrees with `T` on `L^{p₀} ∩ L^{p₁}`
(`LinearMap.coeFn_rieszThorinExtension_of_ae_eq`). It is the only one
(`LinearMap.eq_rieszThorinExtension`), and its norm is at most `M₀ ^ (1 - θ) M₁ ^ θ`
(`LinearMap.opNorm_rieszThorinExtension_le`). The measures `μ` and `ν` are arbitrary. -/
noncomputable def rieszThorinExtension : Lp X p μ →L[ℂ] Lp Y q ν :=
  T.memLpSubmoduleExtension (M₀ ^ (1 - θ) * M₁ ^ θ)
    (fun f ↦ (Lp.memLp f.val).of_inv_eq (memLpSubmodule.memLp f) (Set.Ioo_subset_Icc_self hθ) hp)
    (T.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm hq₀ hq₁ hθ hp hq h₀ h₁)

/-- The Riesz–Thorin extension agrees with `T` on `L^{p₀} ∩ L^{p₁}`. -/
theorem coeFn_rieszThorinExtension_of_ae_eq {f : Lp X p μ}
    {g : memLpSubmodule ℂ (E := X) (p := p₀) (μ := μ) p₁} (hfg : f =ᵐ[μ] g.val) :
    T.rieszThorinExtension hq₀ hq₁ hθ hp hq h₀ h₁ f =ᵐ[ν] T g :=
  T.coeFn_memLpSubmoduleExtension_of_ae_eq _ _ _
    (Lp.dense_setOf_memLp_and_memLp (ne_top_or_eq_top_of_inv_eq hθ hp)) hfg

/-- **The Riesz–Thorin theorem** for the extension: its operator norm from `Lᵖ` to `L^q` is at most
`M₀ ^ (1 - θ) M₁ ^ θ`. -/
theorem opNorm_rieszThorinExtension_le :
    ‖T.rieszThorinExtension hq₀ hq₁ hθ hp hq h₀ h₁‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ :=
  mod_cast T.opNorm_memLpSubmoduleExtension_le (M₀ ^ (1 - θ) * M₁ ^ θ) _ _

/-- **Uniqueness of the Riesz–Thorin extension.** A bounded operator `Lᵖ → L^q` that agrees with
`T` on `L^{p₀} ∩ L^{p₁}` is the Riesz–Thorin extension. -/
theorem eq_rieszThorinExtension {S : Lp X p μ →L[ℂ] Lp Y q ν}
    (hS : ∀ (f : Lp X p μ) (g : memLpSubmodule ℂ (E := X) (p := p₀) (μ := μ) p₁),
      f =ᵐ[μ] g.val → S f =ᵐ[ν] T g) :
    S = T.rieszThorinExtension hq₀ hq₁ hθ hp hq h₀ h₁ :=
  T.eq_memLpSubmoduleExtension _ _ _
    (Lp.dense_setOf_memLp_and_memLp (ne_top_or_eq_top_of_inv_eq hθ hp)) hS

/-! ### Consistency -/

/-- **Consistency with other extensions.** Let `S : Lʳ → Lˢ` be a bounded operator that agrees with
`T` on `L^{p₀} ∩ L^{p₁} ∩ Lʳ`. Then `S` agrees with the Riesz–Thorin extension of `T` on
`Lᵖ ∩ Lʳ`. For `r = p₀` or `r = p₁` this compares the extension with an operator on an endpoint
space; the exponent `r` may be infinite. -/
theorem coeFn_rieszThorinExtension_ae_eq {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)]
    {S : Lp X r μ →L[ℂ] Lp Y s ν}
    (hS : ∀ (f : Lp X r μ) (g : memLpSubmodule ℂ (E := X) (p := p₀) (μ := μ) p₁),
      f =ᵐ[μ] g.val → S f =ᵐ[ν] T g) {f : Lp X p μ} {f' : Lp X r μ} (hf : f =ᵐ[μ] f') :
    T.rieszThorinExtension hq₀ hq₁ hθ hp hq h₀ h₁ f =ᵐ[ν] S f' :=
  T.coeFn_memLpSubmoduleExtension_ae_eq _ _ _ (ne_top_or_eq_top_of_inv_eq hθ hp) hS hf

/-- **Consistency of the Riesz–Thorin extensions.** The extensions of `T` at two parameters `θ` and
`θ'` agree on `L^{p_θ} ∩ L^{p_θ'}`. The constants in the endpoint bounds may differ. -/
theorem coeFn_rieszThorinExtension_ae_eq_rieszThorinExtension {p' q' : ℝ≥0∞} [Fact (1 ≤ p')]
    [Fact (1 ≤ q')] {θ' : ℝ} (hθ' : θ' ∈ Set.Ioo (0 : ℝ) 1)
    (hp' : p'⁻¹ = ENNReal.ofReal (1 - θ') * p₀⁻¹ + ENNReal.ofReal θ' * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ') * q₀⁻¹ + ENNReal.ofReal θ' * q₁⁻¹) {M₀' M₁' : ℝ≥0}
    (h₀' : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀' * eLpNorm f.val p₀ μ)
    (h₁' : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁' * eLpNorm f.val p₁ μ)
    {f : Lp X p μ} {f' : Lp X p' μ} (hf : f =ᵐ[μ] f') :
    T.rieszThorinExtension hq₀ hq₁ hθ hp hq h₀ h₁ f =ᵐ[ν]
      T.rieszThorinExtension hq₀ hq₁ hθ' hp' hq' h₀' h₁' f' :=
  T.coeFn_rieszThorinExtension_ae_eq hq₀ hq₁ hθ hp hq h₀ h₁
    (fun _ _ ↦ T.coeFn_rieszThorinExtension_of_ae_eq hq₀ hq₁ hθ' hp' hq' h₀' h₁') hf

end LinearMap
