/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.CharEigendistribution
public import TauCeti.NumberTheory.LocalField.TateZeta.FunctionalEquation
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.Dirac
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.Units
import TauCeti.RepresentationTheory.Dual

/-!
# The spaces `S′(ω)` of `ω`-eigendistributions

Let `F` be a nonarchimedean local field, `S(F) = C_c^∞(F, ℂ)` its Schwartz–Bruhat space of locally
constant compactly supported functions and `S(F)′` its algebraic dual, the space of
distributions. The group `Fˣ` acts on `S(F)` by `r(a) f (x) = f(x a)`, and on distributions by
`⟨r′(a) T, f⟩ = ⟨T, r(a⁻¹) f⟩`. For a quasi-character `ω : Fˣ → ℂˣ`, the space of
**`ω`-eigendistributions** is

`S′(ω) = {T ∈ S(F)′ | r′(a) T = ω(a) T for all a ∈ Fˣ}`,

that is `T(f(a⁻¹ ·)) = ω(a) T(f)` (`TauCeti.TateZeta.mem_eigendistributions_iff`). These spaces
carry Tate's thesis in Kudla's distributional form: Tate's zeta integral `z(s, ω)` is an element of
`S′(ω ω_s)`, and Kudla's local uniqueness theorem `dim S′(ω) = 1` is what makes the local gamma
factor independent of the test function.

Restricting a distribution to the test functions with compact support in `Fˣ`, the extensions by
zero `C_c^∞(Fˣ) ⊂ S(F)` (`TauCeti.extendByZeroUnits`), gives Kudla's left exact sequence (3.2)

`0 → S′(ω)₀ → S′(ω) → C_c^∞(Fˣ)′(ω)`,

where `S′(ω)₀` consists of the eigendistributions supported at `0`, those vanishing on
`C_c^∞(Fˣ)` (`TauCeti.TateZeta.exact_restrictUnits`). The distributions supported at `0` are the
multiples of `δ₀ : f ↦ f(0)`, which is `Fˣ`-invariant, so `S′(ω)₀ = ℂ δ₀` for the trivial
character and `S′(ω)₀ = 0` for every other `ω`. The last space `C_c^∞(Fˣ)′(ω)` is the line spanned
by `ω(x) d^×x` (`TauCeti.charEigenspace_dual_compactlySupportedRep_eq_span_charIntegral`), so on
`C_c^∞(Fˣ)` every `T ∈ S′(ω)` is a multiple of `f ↦ ∫ f(x) ω(x) d^×x`
(`TauCeti.TateZeta.exists_apply_extendByZeroUnits_eq_mul_integral`).

These statements only use the multiplicative structure and the topology: they are proved for a
Hausdorff topological group with zero `G₀` with continuous multiplication and open units, such as
any topological field, acted on by `G₀ˣ` through `TauCeti.compactlySupportedRep`, whose
translation `(a • f)(x) = f(a⁻¹ x)` is `r(a⁻¹)`. In this convention `S′(ω)` is the
`ω⁻¹`-eigenspace of the contragredient representation. The description of `S′(ω)` on `C_c^∞(G₀ˣ)`
also asks for a Haar measure on `G₀ˣ`, a weakly locally compact nonarchimedean group, as for a
nonarchimedean local field. The zeta distribution is constructed for a nonarchimedean local field.

## Main definitions

* `TauCeti.TateZeta.eigendistributions ω`: the space `S′(ω)`.
* `TauCeti.TateZeta.eigendistributionsSupportedAtZero ω`: the space `S′(ω)₀` of
  `ω`-eigendistributions vanishing on `C_c^∞(G₀ˣ)`.
* `TauCeti.TateZeta.restrictUnits ω`: restriction `S′(ω) → C_c^∞(G₀ˣ)′(ω)`.
* `TauCeti.TateZeta.localZetaFunctional ν ω hs`: for a nonarchimedean local field `K` and
  `re s + r > 0` (`r` the exponent of `ω`), the zeta distribution `f ↦ z(s, ω; f)` on `S(K)`.
* `TauCeti.TateZeta.gammaTestVector ω`: Tate's test vector, the indicator of `U(K, c(ω))`, as a
  test function in `S(K)`.

## Main results

* `TauCeti.TateZeta.mem_eigendistributions_iff`: `T ∈ S′(ω)` iff `T(f(a⁻¹ ·)) = ω(a) T(f)`.
* `TauCeti.TateZeta.ker_restrictUnits`, `TauCeti.TateZeta.exact_restrictUnits`: the left exact
  sequence `0 → S′(ω)₀ → S′(ω) → C_c^∞(G₀ˣ)′(ω)`.
* `TauCeti.TateZeta.evalₗ_zero_mem_eigendistributions_one`: `δ₀ ∈ S′(1)`;
  `TauCeti.TateZeta.evalₗ_zero_mem_eigendistributions_iff`: when `δ₀ ≠ 0`, `δ₀ ∈ S′(ω)` exactly
  for `ω = 1`, and `TauCeti.TateZeta.evalₗ_zero_mem_eigendistributions_iff_of_totallyDisconnected`:
  the same with no hypothesis when `G₀` is an l-space.
* `TauCeti.TateZeta.eigendistributionsSupportedAtZero_one`: `S′(1)₀ = ℂ δ₀`;
  `TauCeti.TateZeta.eigendistributionsSupportedAtZero_eq_bot`: `S′(ω)₀ = 0` for `ω ≠ 1`, so
  restriction to `G₀ˣ` is injective on `S′(ω)` (`TauCeti.TateZeta.ker_restrictUnits_of_ne_one`).
* `TauCeti.TateZeta.exists_apply_extendByZeroUnits_eq_mul_integral`: when `G₀ˣ` is a weakly
  locally compact nonarchimedean group with Haar measure `ν` and `ω` is continuous, every
  `T ∈ S′(ω)` restricts on `C_c^∞(G₀ˣ)` to `c ∫ f(x) ω(x) dν(x)` for some constant `c`.
* `TauCeti.TateZeta.localZetaFunctional_mem_eigendistributions`: `z(s, ω) ∈ S′(ω ω_s)`, where
  `ω_s = |·| ^ s`; `TauCeti.TateZeta.localZetaFunctional_ne_zero`: `z(s, ω) ≠ 0`.

## References

* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, pp. 112–115, (3.1)–(3.4).
* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory*, §2.4.
-/

public section

noncomputable section

open LocallyConstant Representation MeasureTheory

namespace TauCeti.TateZeta

section Eigendistribution

variable {G₀ : Type*} [GroupWithZero G₀] [TopologicalSpace G₀] [ContinuousMul G₀]

/-- **The space `S′(ω)` of `ω`-eigendistributions**: the distributions `T` on `C_c^∞(G₀, ℂ)` with
`T(f(a⁻¹ ·)) = ω(a) T(f)` for every `a ∈ G₀ˣ`, that is `r′(a) T = ω(a) T` for the action
`r(a) f = f(· a)` of Tate's thesis. As `G₀ˣ` acts on test functions by `(a • f)(x) = f(a⁻¹ x)`, it
is the `ω⁻¹`-eigenspace of the contragredient representation. -/
def eigendistributions (ω : G₀ˣ →* ℂˣ) :
    Submodule ℂ (Module.Dual ℂ (compactlySupported ℂ G₀ ℂ)) :=
  (compactlySupportedRep ℂ G₀ˣ G₀ ℂ).dual.charEigenspace ω⁻¹

/-- Translating a test function by a unit `a` gives `x ↦ f(a⁻¹ x)`. -/
theorem coe_compactlySupportedRep_units (a : G₀ˣ) (f : compactlySupported ℂ G₀ ℂ) :
    ⇑(compactlySupportedRep ℂ G₀ˣ G₀ ℂ a f : LocallyConstant G₀ ℂ) =
      fun x => (f : LocallyConstant G₀ ℂ) ((a⁻¹ : G₀ˣ) * x) := by
  ext x
  rw [compactlySupportedRep_apply_coe, Units.smul_def, smul_eq_mul]

/-- A distribution `T` is an `ω`-eigendistribution exactly when `T(f(a⁻¹ ·)) = ω(a) T(f)` for every
`a` and every test function `f`. -/
theorem mem_eigendistributions_iff {ω : G₀ˣ →* ℂˣ}
    {T : Module.Dual ℂ (compactlySupported ℂ G₀ ℂ)} :
    T ∈ eigendistributions ω ↔
      ∀ (a : G₀ˣ) (f : compactlySupported ℂ G₀ ℂ),
        T (compactlySupportedRep ℂ G₀ˣ G₀ ℂ a f) = ω a * T f := by
  rw [eigendistributions, mem_charEigenspace_iff]
  refine ⟨fun h a f => ?_, fun h a => LinearMap.ext fun f => ?_⟩
  · have := LinearMap.congr_fun (h a⁻¹) f
    simpa [Module.Dual.transpose_apply] using this
  · simp [Module.Dual.transpose_apply, h]

/-- **`δ₀` is invariant**: evaluation at `0` is an eigendistribution for the trivial character. -/
theorem evalₗ_zero_mem_eigendistributions_one :
    compactlySupported.evalₗ ℂ ℂ (0 : G₀) ∈ eigendistributions (1 : G₀ˣ →* ℂˣ) :=
  mem_eigendistributions_iff.2 fun a f => by simp

/-- Evaluation at `0`, when it is nonzero, is an `ω`-eigendistribution only for the trivial
character `ω`. -/
theorem evalₗ_zero_mem_eigendistributions_iff (h : compactlySupported.evalₗ ℂ ℂ (0 : G₀) ≠ 0)
    {ω : G₀ˣ →* ℂˣ} : compactlySupported.evalₗ ℂ ℂ (0 : G₀) ∈ eigendistributions ω ↔ ω = 1 := by
  refine ⟨fun hω => ?_, fun hω => hω ▸ evalₗ_zero_mem_eigendistributions_one⟩
  obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 h
  rw [LinearMap.zero_apply, compactlySupported.evalₗ_apply] at hf
  refine MonoidHom.ext fun a => Units.ext ?_
  have := mem_eigendistributions_iff.1 hω a f
  simp only [compactlySupported.evalₗ_apply, compactlySupportedRep_apply_coe, smul_zero] at this
  simpa using mul_right_cancel₀ hf (this.symm.trans (one_mul _).symm)

/-- **`δ₀ ∈ S′(ω)` exactly for the trivial character**, when `G₀` is an l-space: there `δ₀` is
surjective, hence nonzero. -/
theorem evalₗ_zero_mem_eigendistributions_iff_of_totallyDisconnected [T2Space G₀]
    [WeaklyLocallyCompactSpace G₀] [TotallyDisconnectedSpace G₀] {ω : G₀ˣ →* ℂˣ} :
    compactlySupported.evalₗ ℂ ℂ (0 : G₀) ∈ eigendistributions ω ↔ ω = 1 := by
  rw [eigendistributions, evalₗ_mem_charEigenspace_dual_compactlySupportedRep_iff
    fun a => smul_zero a]
  exact inv_eq_one (a := ω)

variable [IsOpenUnits G₀] [T2Space G₀]

/-- **The space `S′(ω)₀` of `ω`-eigendistributions supported at `0`**: those vanishing on every
test function with compact support in `G₀ˣ`, extended by zero. -/
def eigendistributionsSupportedAtZero (ω : G₀ˣ →* ℂˣ) :
    Submodule ℂ (Module.Dual ℂ (compactlySupported ℂ G₀ ℂ)) :=
  eigendistributions ω ⊓ (LinearMap.range (extendByZeroUnits ℂ G₀ ℂ).toLinearMap).dualAnnihilator

/-- A distribution lies in `S′(ω)₀` exactly when it is an `ω`-eigendistribution vanishing on every
extension by zero from `G₀ˣ`. -/
theorem mem_eigendistributionsSupportedAtZero_iff {ω : G₀ˣ →* ℂˣ}
    {T : Module.Dual ℂ (compactlySupported ℂ G₀ ℂ)} :
    T ∈ eigendistributionsSupportedAtZero ω ↔
      T ∈ eigendistributions ω ∧ ∀ f, T (extendByZeroUnits ℂ G₀ ℂ f) = 0 := by
  simp only [eigendistributionsSupportedAtZero, Submodule.mem_inf, Submodule.mem_dualAnnihilator,
    LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    IntertwiningMap.coe_toLinearMap]

/-- `S′(ω)₀` is contained in `S′(ω)`. -/
theorem eigendistributionsSupportedAtZero_le (ω : G₀ˣ →* ℂˣ) :
    eigendistributionsSupportedAtZero ω ≤ eigendistributions ω :=
  inf_le_left

/-- **Restriction to `G₀ˣ`**: an `ω`-eigendistribution on `C_c^∞(G₀, ℂ)` restricts, along extension
by zero, to an `ω`-eigendistribution on `C_c^∞(G₀ˣ, ℂ)`. -/
def restrictUnits (ω : G₀ˣ →* ℂˣ) :
    eigendistributions ω →ₗ[ℂ] (compactlySupportedRep ℂ G₀ˣ G₀ˣ ℂ).dual.charEigenspace ω⁻¹ :=
  (extendByZeroUnits ℂ G₀ ℂ).dualMap.charEigenspaceMap ω⁻¹

/-- The restriction of `T` evaluates a test function on `G₀ˣ` at its extension by zero. -/
@[simp]
theorem restrictUnits_apply_apply (ω : G₀ˣ →* ℂˣ) (T : eigendistributions ω)
    (f : compactlySupported ℂ G₀ˣ ℂ) :
    (restrictUnits ω T : Module.Dual ℂ (compactlySupported ℂ G₀ˣ ℂ)) f =
      (T : Module.Dual ℂ (compactlySupported ℂ G₀ ℂ)) (extendByZeroUnits ℂ G₀ ℂ f) := by
  -- `S′(ω)` is by definition the `ω⁻¹`-eigenspace on which `charEigenspaceMap` acts.
  have h := IntertwiningMap.coe_charEigenspaceMap_apply ω⁻¹ (extendByZeroUnits ℂ G₀ ℂ).dualMap T
  exact (LinearMap.congr_fun h f).trans (IntertwiningMap.dualMap_apply_apply _ _ _)

/-- The kernel of restriction to `G₀ˣ` is `S′(ω)₀`. -/
theorem ker_restrictUnits (ω : G₀ˣ →* ℂˣ) :
    LinearMap.ker (restrictUnits ω) =
      (eigendistributionsSupportedAtZero ω).comap (eigendistributions ω).subtype := by
  ext T
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
    mem_eigendistributionsSupportedAtZero_iff, T.property, true_and]
  rw [Subtype.ext_iff, Submodule.coe_zero, LinearMap.ext_iff]
  simp

/-- **Kudla's left exact sequence (3.2)**: `0 → S′(ω)₀ → S′(ω) → C_c^∞(G₀ˣ)′(ω)` is exact at
`S′(ω)`; the first map, an inclusion, is injective. -/
theorem exact_restrictUnits (ω : G₀ˣ →* ℂˣ) :
    Function.Exact (Submodule.inclusion (eigendistributionsSupportedAtZero_le ω))
      (restrictUnits ω) := by
  rw [LinearMap.exact_iff, ker_restrictUnits, Submodule.range_inclusion]

/-- **The invariant distributions supported at `0`** form the line `S′(1)₀ = ℂ δ₀`. -/
theorem eigendistributionsSupportedAtZero_one :
    eigendistributionsSupportedAtZero (1 : G₀ˣ →* ℂˣ) =
      ℂ ∙ compactlySupported.evalₗ ℂ ℂ (0 : G₀) := by
  rw [eigendistributionsSupportedAtZero, dualAnnihilator_range_extendByZeroUnits, inf_eq_right,
    Submodule.span_singleton_le_iff_mem]
  exact evalₗ_zero_mem_eigendistributions_one

/-- **No eigendistribution for a nontrivial character is supported at `0`**: `S′(ω)₀ = 0` for
`ω ≠ 1`, since the distributions supported at `0` are the multiples of the invariant `δ₀`. -/
theorem eigendistributionsSupportedAtZero_eq_bot {ω : G₀ˣ →* ℂˣ} (hω : ω ≠ 1) :
    eigendistributionsSupportedAtZero ω = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun T hT => ?_
  rw [eigendistributionsSupportedAtZero, dualAnnihilator_range_extendByZeroUnits] at hT
  obtain ⟨hTω, c, rfl⟩ := And.imp_right Submodule.mem_span_singleton.1 hT
  by_cases hc : c = 0
  · rw [hc, zero_smul]
  by_cases h0 : compactlySupported.evalₗ ℂ ℂ (0 : G₀) = 0
  · rw [h0, smul_zero]
  have := Submodule.smul_mem _ c⁻¹ hTω
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, evalₗ_zero_mem_eigendistributions_iff h0] at this
  exact absurd this hω

/-- **Restriction to `G₀ˣ` is injective on `S′(ω)` for `ω ≠ 1`**, as `S′(ω)₀ = 0`. -/
theorem ker_restrictUnits_of_ne_one {ω : G₀ˣ →* ℂˣ} (hω : ω ≠ 1) :
    LinearMap.ker (restrictUnits ω) = ⊥ := by
  rw [ker_restrictUnits, eigendistributionsSupportedAtZero_eq_bot hω, Submodule.comap_bot,
    Submodule.ker_subtype]

/-- **An eigendistribution restricts to a multiple of `ω(x) d^×x` on `G₀ˣ`.** When `G₀ˣ` is a
weakly locally compact nonarchimedean group with Haar measure `ν` and `ω` is continuous, every
`T ∈ S′(ω)` agrees on the test functions with compact support in `G₀ˣ` with `c ∫ f(x) ω(x) dν(x)`
for some constant `c`, because the `ω`-eigendistributions on `C_c^∞(G₀ˣ)` form the line spanned by
`ω dν` (`TauCeti.charEigenspace_dual_compactlySupportedRep_eq_span_charIntegral`). -/
theorem exists_apply_extendByZeroUnits_eq_mul_integral [MeasurableSpace G₀ˣ] [BorelSpace G₀ˣ]
    [NonarchimedeanGroup G₀ˣ] [WeaklyLocallyCompactSpace G₀ˣ] (ν : Measure G₀ˣ)
    [ν.IsHaarMeasure] (ω : G₀ˣ →ₜ* ℂˣ) {T : Module.Dual ℂ (compactlySupported ℂ G₀ ℂ)}
    (hT : T ∈ eigendistributions (ω : G₀ˣ →* ℂˣ)) :
    ∃ c : ℂ, ∀ f : compactlySupported ℂ G₀ˣ ℂ,
      T (extendByZeroUnits ℂ G₀ ℂ f) = c * ∫ x, (f : LocallyConstant G₀ˣ ℂ) x * ω x ∂ν := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    ((charEigenspace_dual_compactlySupportedRep_eq_span_charIntegral ν ω).le
      (restrictUnits (ω : G₀ˣ →* ℂˣ) ⟨T, hT⟩).property)
  refine ⟨c, fun f ↦ ?_⟩
  rw [← charIntegral_apply, ← smul_eq_mul, ← LinearMap.smul_apply, hc, restrictUnits_apply_apply]

end Eigendistribution

/-! ### The zeta distribution -/

section Zeta

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

local notation "𝔷[" ν "]" => localZetaIntegral ν (fun x ↦ (normalizedAbsoluteValue _ x : ℝ))

/-- **The zeta distribution** `z(s, ω) : f ↦ z(s, ω; f)` on the test functions `S(K)` of a
nonarchimedean local field, for `s` in the half-plane `re s + r > 0` of absolute convergence, where
`r` is the exponent of the quasi-character `ω`. -/
def localZetaFunctional (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) : Module.Dual ℂ (compactlySupported ℂ K ℂ) where
  toFun f := 𝔷[ν] ω (f : LocallyConstant K ℂ) s
  map_add' f g := by
    rw [Submodule.coe_add, FunLike.coe_add]
    exact localZetaIntegral_add ν _ ω
      (localZetaIntegral_convergent ν ω (f : LocallyConstant K ℂ).continuous
        (mem_compactlySupported.1 f.property) hs)
      (localZetaIntegral_convergent ν ω (g : LocallyConstant K ℂ).continuous
        (mem_compactlySupported.1 g.property) hs)
  map_smul' c f := localZetaIntegral_const_mul ν _ ω c (f : LocallyConstant K ℂ) s

@[simp]
theorem localZetaFunctional_apply (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) (f : compactlySupported ℂ K ℂ) :
    localZetaFunctional ν ω hs f = 𝔷[ν] ω (f : LocallyConstant K ℂ) s :=
  (rfl)

/-- **The zeta distribution is an eigendistribution**: `z(s, ω) ∈ S′(ω ω_s)`, where
`ω_s(x) = |x| ^ s`. -/
theorem localZetaFunctional_mem_eigendistributions (ν : Measure Kˣ) [ν.IsHaarMeasure]
    (ω : Kˣ →ₜ* ℂˣ) {s : ℂ} (hs : 0 < s.re + characterExponent K ω) :
    localZetaFunctional ν ω hs ∈
      eigendistributions ((ω * normalizedAbsCpowCharacter K s : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) := by
  refine mem_eigendistributions_iff.2 fun a f => ?_
  rw [localZetaFunctional_apply, localZetaFunctional_apply, coe_compactlySupportedRep_units,
    localZetaIntegral_comp_inv_mul, MonoidHom.coe_ofClass]

omit [MeasurableSpace K] [BorelSpace K] in
/-- Tate's test vector `TauCeti.TateZeta.gammaTestFunction ω`, the indicator of `U(K, c(ω))`, as a
test function in `S(K)`. -/
def gammaTestVector (ω : Kˣ →ₜ* ℂˣ) : compactlySupported ℂ K ℂ :=
  ⟨⟨gammaTestFunction ω, isLocallyConstant_gammaTestFunction ω⟩,
    mem_compactlySupported.2 (hasCompactSupport_gammaTestFunction ω)⟩

omit [MeasurableSpace K] [BorelSpace K] in
@[simp]
theorem coe_gammaTestVector (ω : Kˣ →ₜ* ℂˣ) :
    ⇑(gammaTestVector ω : LocallyConstant K ℂ) = gammaTestFunction ω :=
  (rfl)

omit [MeasurableSpace K] [BorelSpace K] in
/-- Tate's test vector vanishes at `0`: it is supported on units. -/
@[simp]
theorem gammaTestVector_apply_zero (ω : Kˣ →ₜ* ℂˣ) :
    (gammaTestVector ω : LocallyConstant K ℂ) 0 = 0 := by
  rw [coe_gammaTestVector, gammaTestFunction_def, Set.indicator_of_notMem]
  rintro ⟨u, -, hu⟩
  exact u.ne_zero hu

/-- **The zeta distribution is nonzero**: it takes the value `ν(U(K, c(ω))) ≠ 0` on Tate's test
vector, the indicator of the unit subgroup on which `ω` is trivial. -/
theorem localZetaFunctional_ne_zero (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) : localZetaFunctional ν ω hs ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h (gammaTestVector ω)
  rw [localZetaFunctional_apply, coe_gammaTestVector, LinearMap.zero_apply] at this
  exact (measureReal_unitFiltration_pos ν _).ne' (Complex.ofReal_eq_zero.1
    ((localZetaIntegral_gammaTestFunction ω ν s).symm.trans this))

end Zeta

end TauCeti.TateZeta
