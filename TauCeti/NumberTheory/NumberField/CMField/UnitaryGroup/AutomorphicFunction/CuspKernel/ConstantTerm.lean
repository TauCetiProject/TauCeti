/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel.Radical
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Radical
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.MeasurableConvolution
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact

/-!
# Constant terms along unipotent radicals vanish

Let `E` be a CM field, `s` a sign vector, `G(s) = G_∞(s) × G_f` the adelic unitary group, `a` an
adelic matrix and `N = TauCeti.adelicUnipotentRadical s a` its unipotent radical. Let the infinite
component `a_∞` of `a` be nonzero with totally isotropic columns for `diag(s)`, let `Γ` be a
discrete subgroup of `N` of finite covolume for a Haar measure `ν` of `N`, and let `e` be an
idempotent kernel on `G_∞(s)`, for instance a cusp kernel.

If a bounded continuous `F` on `G(s)` is fixed by right convolution `R(e)` over the real points
(`TauCeti.adelicUnitaryGroup.infiniteConv`) and `F(g ·)` is left invariant under `Γ`, then its
constant term along `N` vanishes on the real points: `∫_{Γ \ N} F(g v (y, 1)) dv = 0` for every
`y ∈ G_∞(s)`, the integral over `Γ \ N` being taken against `Subgroup.cutoffMeasure`.

The mean `Ψ(x) = ∫_{Γ \ N} F(g v (x, 1)) dv` is bounded and continuous on `G_∞(s)`. It is fixed by
convolution with `e`, since `F` is, after exchanging the two integrals. It is left invariant under
the real points of the radical, which lie in `N`
(`TauCeti.adelicUnitaryGroup.ofInfinite_mem_adelicUnipotentRadical`), since `N` is unimodular
(`Subgroup.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure`) and the integral over `Γ \ N` is
right invariant. Such functions are killed by `e`
(`TauCeti.IsIdempotentKernel.integral_mul_eq_zero_of_adelicUnipotentRadical`).

## Main results

* `TauCeti.IsIdempotentKernel.integral_adelicUnipotentRadical_eq_zero`: the constant term along
  `N` of a bounded continuous function fixed by `R(e)` vanishes on the real points.

## References

The argument is Godement's proof that matrix coefficients of integrable discrete series are cusp
forms, adapted here to bounded functions on adelic unitary groups fixed by an idempotent kernel.

* R. Godement, C. R. Acad. Sci. Paris 225 (1947), 521–523 and 657–659.
* Barnes, Proc. Edinburgh Math. Soc. 23 (1980): the version closest to the formal proof.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), chapter 7.

## Provenance

`New.Space.integral_unipotentRadical_eq_zero` in
[`Lib/Adelic/AutomorphicForms/UnipotentRadical.lean`][ur] of grh-lean (Apache 2.0, Copyright 2026
Anthropic, PBC). There `Γ` is the group of rational points of a space, the kernel is a cusp kernel,
`a` vanishes at no infinite place and is isotropic at all places; here `Γ` is any discrete subgroup
of `N`, only the idempotence of the kernel is used, and only `a_∞ ≠ 0` and the isotropy of `a_∞`
are assumed. The companions `New.Space.isFiniteMeasure_quotMeasure_of_isCompact` and
`New.Space.norm_le_of_integral_eq_zero` are `Subgroup.isFiniteMeasure_cutoffMeasure_of_isCompact`
and `Subgroup.norm_le_of_integral_cutoffMeasure_eq_zero`. The steps on the real points of the
radical and the exchange of integrals are
`TauCeti.IsIdempotentKernel.integral_mul_eq_zero_of_adelicUnipotentRadical` and
`TauCeti.adelicUnitaryGroup.integral_infiniteConv_comp`.

[ur]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix Set
open scoped BoundedContinuousFunction NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι m : Type*} {s : ι → ℤˣ}

open adelicUnitaryGroup infiniteAdelicUnitaryGroup

variable [Fintype ι] [DecidableEq ι] [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  {e : infiniteAdelicUnitaryGroup E s → ℂ} [μ.IsHaarMeasure] {a : Matrix ι m 𝔸[E]}
  {ν : Measure (adelicUnipotentRadical s a)} [ν.IsHaarMeasure]
  {Γ : Subgroup (adelicUnipotentRadical s a)} [DiscreteTopology Γ]

/-- **The constant term along a unipotent radical vanishes.** Let the infinite component `a_∞` of
the adelic matrix `a` be nonzero with totally isotropic columns, `a_∞ᴴ diag(s) a_∞ = 0`, and let
`Γ` be a discrete subgroup of finite covolume of the radical `N = adelicUnipotentRadical s a`, for a
Haar measure `ν` of `N`. If the bounded continuous `F` on `G(s)` is fixed by right convolution with
an idempotent kernel `e` over the real points and `F (g ·)` is left invariant under `Γ`, then
`∫_{Γ \ N} F(g v (y, 1)) dv = 0` for every `y ∈ G_∞(s)`. -/
theorem IsIdempotentKernel.integral_adelicUnipotentRadical_eq_zero [Finite m]
    (he : IsIdempotentKernel e μ)
    (ha_iso : (a.map Prod.fst)ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
      a.map Prod.fst = 0)
    (ha_ne : a.map Prod.fst ≠ 0) [IsFiniteMeasure (Γ.cutoffMeasure ν)]
    (F : adelicUnitaryGroup E s →ᵇ ℂ) (hF : infiniteConv μ e F = F) (g : adelicUnitaryGroup E s)
    (h_inv : ∀ γ ∈ Γ, ∀ x, F (g * ((γ : adelicUnitaryGroup E s) * x)) = F (g * x))
    (y : infiniteAdelicUnitaryGroup E s) :
    ∫ v, F (g * ((v : adelicUnitaryGroup E s) * ofInfinite E s y)) ∂Γ.cutoffMeasure ν = 0 := by
  have : LocallyCompactSpace (adelicUnipotentRadical s a) :=
    isClosed_adelicUnipotentRadical.locallyCompactSpace
  have : BorelSpace (adelicUnipotentRadical s a) := Subtype.borelSpace _
  have := Γ.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure (μ := ν)
  have h_cont (x : infiniteAdelicUnitaryGroup E s) :
      Continuous fun v : adelicUnipotentRadical s a ↦
        F (g * ((v : adelicUnitaryGroup E s) * ofInfinite E s x)) :=
    F.continuous.comp (continuous_const.mul (continuous_subtypeVal.mul continuous_const))
  -- The mean `Ψ(x)` of `F(g v (x, 1))` over `Γ \ N`.
  let Ψ : infiniteAdelicUnitaryGroup E s →ᵇ ℂ := .ofNormedAddCommGroup
    (fun x ↦ ∫ v, F (g * ((v : adelicUnitaryGroup E s) * ofInfinite E s x)) ∂Γ.cutoffMeasure ν)
    (continuous_of_dominated (fun x ↦ (h_cont x).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ F.norm_coe_le_norm _) (integrable_const ‖F‖)
      (.of_forall fun v ↦ F.continuous.comp (continuous_const.mul
        (continuous_const.mul (continuous_ofInfinite s)))))
    (‖F‖ * (Γ.cutoffMeasure ν).real univ) fun x ↦ norm_integral_le_of_norm_le_const
      (.of_forall fun _ ↦ F.norm_coe_le_norm _)
  have hΨ (x) : Ψ x =
      ∫ v, F (g * ((v : adelicUnitaryGroup E s) * ofInfinite E s x)) ∂Γ.cutoffMeasure ν := rfl
  -- `Ψ` is fixed by convolution with `e`, since `F` is.
  have Ψ_fix : Ψ y = ∫ z, e z * Ψ (y * z) ∂μ :=
    calc Ψ y = ∫ v, infiniteConv μ e F (g * ((v : adelicUnitaryGroup E s) * ofInfinite E s y))
          ∂Γ.cutoffMeasure ν := by rw [hF, hΨ]
      _ = ∫ z, e z * ∫ v, F (g * ((v : adelicUnitaryGroup E s) * ofInfinite E s y) *
          ofInfinite E s z) ∂Γ.cutoffMeasure ν ∂μ :=
        integral_infiniteConv_comp (Γ.cutoffMeasure ν) he.integrable
          (continuous_const.mul (continuous_subtypeVal.mul continuous_const)).measurable
          F.continuous.measurable F.norm_coe_le_norm
      _ = ∫ z, e z * Ψ (y * z) ∂μ := by simp only [hΨ, map_mul, mul_assoc]
  rw [← hΨ y, Ψ_fix]
  -- `Ψ` is left invariant under the real points `(r, 1)` of `N`, since the mean over `Γ \ N` is
  -- right invariant under `N`; such functions are killed by `e`.
  refine he.integral_mul_eq_zero_of_adelicUnipotentRadical ha_iso ha_ne Ψ (fun r hu x ↦ ?_) y
  calc Ψ (r * x) = ∫ v, F (g * (((v * ⟨_, hu⟩ : adelicUnipotentRadical s a) :
        adelicUnitaryGroup E s) * ofInfinite E s x)) ∂Γ.cutoffMeasure ν := by
        simp only [hΨ, map_mul, Subgroup.coe_mul, mul_assoc]
    _ = Ψ x := Γ.integral_cutoffMeasure_mul_right (μ := ν) ⟨_, hu⟩ (h_cont x).measurable
      fun γ v ↦ by
        simpa only [Subgroup.coe_mul, mul_assoc] using h_inv γ γ.property (v * ofInfinite E s x)

end TauCeti
