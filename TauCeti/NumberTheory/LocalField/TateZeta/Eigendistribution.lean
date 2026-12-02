/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.TateZeta.FunctionalEquation
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.Dirac

/-!
# Eigendistributions for the scalar action on the Schwartz–Bruhat space

Let `K` be a topological field whose underlying space is an l-space (Hausdorff, locally compact
and totally disconnected), such as a nonarchimedean local field. Its Schwartz–Bruhat space
`S(K) = C_c^∞(K, ℂ)` (`LocallyConstant.compactlySupported ℂ K ℂ`) carries the scalar action of
`Kˣ`, here the translation representation `TauCeti.compactlySupportedRep ℂ Kˣ K ℂ`,
`(a • f)(x) = f(a⁻¹ x)`. In Kudla's notation `r(a) f(x) = f(x a)` this is
`a • f = r(a⁻¹) f`, and the action on distributions `⟨r'(a) T, f⟩ = ⟨T, r(a⁻¹) f⟩` is
`T ↦ T ∘ (a • ·)`. For a character `ω : Kˣ →* ℂˣ` the space of `ω`-eigendistributions is

`S'(ω) = {T ∈ S(K)' | T(f(a⁻¹ ·)) = ω(a) T(f) for all a ∈ Kˣ, f ∈ S(K)}`

(`TauCeti.TateZeta.eigendistributions K ω`), the `ω⁻¹`-eigensubmodule of the contragredient
representation on the algebraic dual `S(K)'`.

Extension by zero `C_c^∞(Kˣ, ℂ) → S(K)` (`TauCeti.TateZeta.unitsExtendByZero`) intertwines the
translation representations, so its transpose restricts eigendistributions on `K` to
eigendistributions on the group `Kˣ` (`TauCeti.TateZeta.eigendistributionsRestrict`). Its kernel,
the eigendistributions vanishing on the test functions supported in `Kˣ`, is the space `S'(ω)₀`
of eigendistributions supported at `0`, and the sequence `0 → S'(ω)₀ → S'(ω) → C_c^∞(Kˣ)'(ω)` is
exact. Since a locally constant test function vanishing at `0` vanishes near `0`, the
distributions supported at `0` are the multiples of the Dirac distribution `δ₀`, and `δ₀` is
invariant. Hence `S'(ω)₀ = ℂ δ₀` for `ω = 1`, while for `ω ≠ 1` it is `0`, so that restriction to
`Kˣ` is injective on `S'(ω)`.

For a nonarchimedean local field, a Haar measure `ν` on `Kˣ`, a quasi-character `ω` of exponent
`r` and `re s + r > 0`, the local zeta integral `f ↦ z(s, ω; f)` is a nonzero element of
`S'(ω ω_s)`, where `ω_s(x) = |x| ^ s` (`TauCeti.TateZeta.localZetaFunctional`).

## Main definitions

* `TauCeti.TateZeta.unitsExtendByZero K R M`: extension by zero `C_c^∞(Kˣ, M) → C_c^∞(K, M)`, as
  an intertwining map of translation representations of `Kˣ`.
* `TauCeti.TateZeta.eigendistributions K ω`: the space `S'(ω)` of `ω`-eigendistributions.
* `TauCeti.TateZeta.eigendistributionsRestrict K ω`: the restriction `S'(ω) → C_c^∞(Kˣ)'(ω)`.
* `TauCeti.TateZeta.localZetaFunctional ν ω hs`: the local zeta integral `f ↦ z(s, ω; f)` as a
  linear functional on `S(K)`.

## Main results

* `TauCeti.TateZeta.range_unitsExtendByZero`: the test functions supported in `Kˣ` are those
  vanishing at `0`.
* `TauCeti.TateZeta.mem_eigendistributions_iff`: `T ∈ S'(ω)` iff `T(f(a⁻¹ ·)) = ω(a) T(f)`.
* `TauCeti.TateZeta.dirac_mem_eigendistributions_iff`: `δ₀ ∈ S'(ω)` iff `ω = 1`.
* `TauCeti.TateZeta.map_subtype_ker_eigendistributionsRestrict`: the kernel of the restriction
  is `S'(ω) ∩ ℂ δ₀`; `map_subtype_ker_eigendistributionsRestrict_one`: for `ω = 1` it is `ℂ δ₀`;
  `ker_eigendistributionsRestrict_of_ne_one`: for `ω ≠ 1` it is `0`.
* `TauCeti.TateZeta.localZetaFunctional_mem_eigendistributions`: `z(s, ω) ∈ S'(ω ω_s)`, and
  `localZetaFunctional_ne_zero`: `z(s, ω) ≠ 0`.

## References

* S. S. Kudla, *Tate's thesis*, in *An introduction to the Langlands program*, Birkhäuser, 2003,
  Chapter 6, §3, pp. 115–117.
-/

public section

noncomputable section

open Function LocallyConstant LocallyConstant.compactlySupported MeasureTheory

namespace TauCeti.TateZeta

section TopologicalField

variable (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K]

/-- The homeomorphism `Kˣ ≃ₜ K ∖ {0}`, `u ↦ u`: Mathlib's `unitsHomeomorphNeZero`, landing in the
open set `{0}ᶜ` from which `LocallyConstant.compactlySupported.extendByZero` extends. -/
private def unitsHomeomorphComplZero : Kˣ ≃ₜ ({0}ᶜ : Set K) :=
  unitsHomeomorphNeZero.trans <|
    (Homeomorph.refl K).subtype fun _ => Set.mem_compl_singleton_iff.symm

@[simp]
private theorem coe_unitsHomeomorphComplZero (u : Kˣ) :
    (unitsHomeomorphComplZero K u : K) = u :=
  (rfl)

@[simp]
private theorem coe_unitsHomeomorphComplZero_symm (x : ({0}ᶜ : Set K)) :
    ((unitsHomeomorphComplZero K).symm x : K) = x := by
  rw [← coe_unitsHomeomorphComplZero, Homeomorph.apply_symm_apply]

section Eigendistributions

variable (ω : Kˣ →* ℂˣ)

/-- **The space `S'(ω)` of `ω`-eigendistributions**: the linear functionals `T` on the
Schwartz–Bruhat space `S(K) = C_c^∞(K, ℂ)` with `T(f(a⁻¹ ·)) = ω(a) T(f)` for all `a ∈ Kˣ`, that
is `r'(a) T = ω(a) T` for the scalar action `r(a) f = f(· a)`. It is the `ω⁻¹`-eigensubmodule of
the contragredient of the translation representation of `Kˣ` on `S(K)`. -/
def eigendistributions : Submodule ℂ (Module.Dual ℂ (compactlySupported ℂ K ℂ)) :=
  (compactlySupportedRep ℂ Kˣ K ℂ).dual.charEigenspace ω⁻¹

theorem eigendistributions_def :
    eigendistributions K ω = (compactlySupportedRep ℂ Kˣ K ℂ).dual.charEigenspace ω⁻¹ :=
  (rfl)

variable {K ω} in
/-- A distribution `T` lies in `S'(ω)` exactly when `T(f(a⁻¹ ·)) = ω(a) T(f)` for every
`a ∈ Kˣ` and every test function `f`. -/
theorem mem_eigendistributions_iff {T : Module.Dual ℂ (compactlySupported ℂ K ℂ)} :
    T ∈ eigendistributions K ω ↔
      ∀ a f, T (compactlySupportedRep ℂ Kˣ K ℂ a f) = ω a * T f := by
  rw [eigendistributions_def, Representation.mem_charEigenspace_iff]
  refine ⟨fun h a f => ?_, fun h a => LinearMap.ext fun f => ?_⟩
  · have := LinearMap.congr_fun (h a⁻¹) f
    simpa [Module.Dual.transpose_apply] using this
  · simpa [Module.Dual.transpose_apply] using h a⁻¹ f

end Eigendistributions

variable [T2Space K]

section Extend

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Extension by zero from `Kˣ` to `K`**: a test function `f` on the multiplicative group `Kˣ`
extends to the test function on `K` equal to `f` on `Kˣ` and to `0` at `0`. It intertwines the
translation representations of `Kˣ` on `C_c^∞(Kˣ, M)` and `C_c^∞(K, M)`. -/
def unitsExtendByZero :
    (compactlySupportedRep R Kˣ Kˣ M).IntertwiningMap (compactlySupportedRep R Kˣ K M) where
  toLinearMap := extendByZero R M (isOpen_compl_singleton (x := (0 : K))) ∘ₗ
    (congrLeft R M (unitsHomeomorphComplZero K)).toLinearMap
  isIntertwining' a := LinearMap.ext fun f => compactlySupported.ext fun x => by
    by_cases hx : x = 0
    · subst hx
      simp
    · have hx' : a⁻¹ • x ∈ ({0}ᶜ : Set K) := (smul_ne_zero_iff_ne _).2 hx
      lift x to ({0}ᶜ : Set K) using hx
      simp only [LinearMap.coe_comp, comp_apply, compactlySupportedRep_apply_coe]
      -- Both sides are values of `f` at points of `Kˣ`, as `a⁻¹ • x ≠ 0`.
      rw [compactlySupported.extendByZero_apply_coe,
        compactlySupported.extendByZero_apply_coe _ _ ⟨_, hx'⟩]
      simp only [LinearEquiv.coe_coe, congrLeft_apply_coe, compactlySupportedRep_apply_coe]
      congr 1
      exact Units.ext (by simp [Units.smul_def])

variable {R M}

private theorem toLinearMap_unitsExtendByZero :
    (unitsExtendByZero K R M).toLinearMap =
      extendByZero R M (isOpen_compl_singleton (x := (0 : K))) ∘ₗ
        (congrLeft R M (unitsHomeomorphComplZero K)).toLinearMap :=
  (rfl)

@[simp]
theorem unitsExtendByZero_apply_units (f : compactlySupported R Kˣ M) (u : Kˣ) :
    (unitsExtendByZero K R M f : LocallyConstant K M) u = (f : LocallyConstant Kˣ M) u := by
  have h := compactlySupported.extendByZero_apply_coe (isOpen_compl_singleton (x := (0 : K)))
    (congrLeft R M (unitsHomeomorphComplZero K) f) (unitsHomeomorphComplZero K u)
  rw [coe_unitsHomeomorphComplZero, congrLeft_apply_coe, Homeomorph.symm_apply_apply] at h
  rw [← Representation.IntertwiningMap.toLinearMap_apply, toLinearMap_unitsExtendByZero]
  exact h

@[simp]
theorem unitsExtendByZero_apply_zero (f : compactlySupported R Kˣ M) :
    (unitsExtendByZero K R M f : LocallyConstant K M) 0 = 0 := by
  rw [← Representation.IntertwiningMap.toLinearMap_apply, toLinearMap_unitsExtendByZero]
  exact compactlySupported.extendByZero_apply_of_notMem _ _ (by simp)

/-- Extension by zero from `Kˣ` is injective. -/
theorem unitsExtendByZero_injective : Injective (unitsExtendByZero K R M) := by
  rw [← Representation.IntertwiningMap.coe_toLinearMap, toLinearMap_unitsExtendByZero,
    LinearMap.coe_comp]
  exact (extendByZero_injective _).comp (LinearEquiv.injective _)

/-- **The test functions supported in `Kˣ`** are exactly those vanishing at `0`: the range of
extension by zero from `Kˣ` is the kernel of the Dirac functional `δ₀`. -/
theorem range_unitsExtendByZero :
    LinearMap.range (unitsExtendByZero K R M).toLinearMap =
      LinearMap.ker (dirac R M (0 : K)) := by
  rw [ker_dirac, toLinearMap_unitsExtendByZero,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

end Extend

variable (ω : Kˣ →* ℂˣ)

/-- **Restriction of eigendistributions to `Kˣ`**: the transpose of extension by zero maps
`S'(ω)` to the space `C_c^∞(Kˣ)'(ω)` of `ω`-eigendistributions on the test functions of the
group `Kˣ`, the `ω⁻¹`-eigensubmodule of the contragredient of its translation representation. -/
def eigendistributionsRestrict :
    eigendistributions K ω →ₗ[ℂ] (compactlySupportedRep ℂ Kˣ Kˣ ℂ).dual.charEigenspace ω⁻¹ :=
  (unitsExtendByZero K ℂ ℂ).dualMap.charEigenspaceMap ω⁻¹

@[simp]
theorem eigendistributionsRestrict_apply_apply (T : eigendistributions K ω)
    (f : compactlySupported ℂ Kˣ ℂ) :
    (eigendistributionsRestrict K ω T : Module.Dual ℂ (compactlySupported ℂ Kˣ ℂ)) f =
      (T : Module.Dual ℂ (compactlySupported ℂ K ℂ)) (unitsExtendByZero K ℂ ℂ f) :=
  (LinearMap.congr_fun (Representation.IntertwiningMap.coe_charEigenspaceMap_apply ω⁻¹
    (unitsExtendByZero K ℂ ℂ).dualMap T) f).trans
      (Representation.IntertwiningMap.dualMap_apply_apply _ _ _)

variable [WeaklyLocallyCompactSpace K] [TotallyDisconnectedSpace K]

/-- **The Dirac distribution `δ₀` lies in `S'(ω)` exactly for the trivial character**: it is
invariant under the scalar action, and it is nonzero. -/
theorem dirac_mem_eigendistributions_iff :
    dirac ℂ ℂ (0 : K) ∈ eigendistributions K ω ↔ ω = 1 := by
  rw [eigendistributions_def,
    dirac_mem_charEigenspace_dual_compactlySupportedRep_iff fun a => smul_zero a]
  exact inv_eq_one (a := ω)

/-- **The eigendistributions supported at `0`.** An `ω`-eigendistribution restricts to zero on
`Kˣ` exactly when it is a multiple of the Dirac distribution `δ₀`: the kernel `S'(ω)₀` of the
restriction `S'(ω) → C_c^∞(Kˣ)'(ω)` is `S'(ω) ∩ ℂ δ₀`. -/
theorem map_subtype_ker_eigendistributionsRestrict :
    (LinearMap.ker (eigendistributionsRestrict K ω)).map (eigendistributions K ω).subtype =
      eigendistributions K ω ⊓ (ℂ ∙ dirac ℂ ℂ (0 : K)) := by
  rw [← dualAnnihilator_range_extendByZero_compl_singleton, ← ker_dirac,
    ← range_unitsExtendByZero K]
  ext T
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
    Submodule.mem_dualAnnihilator, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T.property, fun f => by
      simpa using LinearMap.congr_fun (congr_arg Subtype.val hT) f⟩
  · rintro ⟨hT, h⟩
    exact ⟨⟨T, hT⟩, Subtype.ext (LinearMap.ext fun f => by simpa using h f), rfl⟩

/-- For the trivial character the eigendistributions supported at `0` are the multiples of the
Dirac distribution: `S'(1)₀ = ℂ δ₀`. -/
theorem map_subtype_ker_eigendistributionsRestrict_one :
    (LinearMap.ker (eigendistributionsRestrict K 1)).map (eigendistributions K 1).subtype =
      ℂ ∙ dirac ℂ ℂ (0 : K) := by
  rw [map_subtype_ker_eigendistributionsRestrict, inf_eq_right,
    Submodule.span_singleton_le_iff_mem, dirac_mem_eigendistributions_iff]

/-- **For a nontrivial character no eigendistribution is supported at `0`**: `S'(ω)₀ = 0`, so
restriction to `Kˣ` is injective on `S'(ω)`. -/
theorem ker_eigendistributionsRestrict_of_ne_one (hω : ω ≠ 1) :
    LinearMap.ker (eigendistributionsRestrict K ω) = ⊥ := by
  have h := map_subtype_ker_eigendistributionsRestrict K ω
  have h0 : eigendistributions K ω ⊓ (ℂ ∙ dirac ℂ ℂ (0 : K)) = ⊥ :=
    charEigenspace_dual_compactlySupportedRep_inf_span_dirac (fun a => smul_zero a)
      ((inv_ne_one (a := ω)).2 hω)
  rw [h0] at h
  exact Submodule.map_injective_of_injective (Submodule.injective_subtype _)
    (h.trans (Submodule.map_bot _).symm)

end TopologicalField

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- **The local zeta integral as a distribution**: for a Haar measure `ν` on `Kˣ`, a
quasi-character `ω` of exponent `r` and `re s + r > 0`, the linear functional
`z(s, ω) : f ↦ z(s, ω; f) = ∫ f(x) ω(x) |x| ^ s dν(x)` on the Schwartz–Bruhat space `S(K)`. -/
def localZetaFunctional (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) : Module.Dual ℂ (compactlySupported ℂ K ℂ) where
  toFun f := localZetaIntegral ν (fun x ↦ (normalizedAbsoluteValue K x : ℝ)) ω
    (f : LocallyConstant K ℂ) s
  map_add' f g := localZetaIntegral_add ν _ ω
    (localZetaIntegral_convergent ν ω (f : LocallyConstant K ℂ).continuous
      (mem_compactlySupported.1 f.property) hs)
    (localZetaIntegral_convergent ν ω (g : LocallyConstant K ℂ).continuous
      (mem_compactlySupported.1 g.property) hs)
  map_smul' c _ := localZetaIntegral_const_mul ν _ ω c _ s

@[simp]
theorem localZetaFunctional_apply (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) (f : compactlySupported ℂ K ℂ) :
    localZetaFunctional ν ω hs f =
      localZetaIntegral ν (fun x ↦ (normalizedAbsoluteValue K x : ℝ)) ω
        (f : LocallyConstant K ℂ) s :=
  (rfl)

/-- **The local zeta integral is an eigendistribution**: `z(s, ω) ∈ S'(ω ω_s)`, with
`ω_s(x) = |x| ^ s` the norm-power character. -/
theorem localZetaFunctional_mem_eigendistributions (ν : Measure Kˣ) [ν.IsHaarMeasure]
    (ω : Kˣ →ₜ* ℂˣ) {s : ℂ} (hs : 0 < s.re + characterExponent K ω) :
    localZetaFunctional ν ω hs ∈
      eigendistributions K (ω * normalizedAbsCpowCharacter K s : Kˣ →ₜ* ℂˣ) := by
  rw [mem_eigendistributions_iff]
  intro a f
  have hf : ⇑(compactlySupportedRep ℂ Kˣ K ℂ a f : LocallyConstant K ℂ) =
      fun x ↦ (f : LocallyConstant K ℂ) (((a⁻¹ : Kˣ) : K) * x) :=
    funext fun x ↦ by simp [Units.smul_def]
  -- `ω_{-s}(a⁻¹) = ω_s(a)`, as `ω_{-s} ω_s = ω_0 = 1`.
  have hinv : normalizedAbsCpowCharacter K (-s) a⁻¹ = normalizedAbsCpowCharacter K s a := by
    have h := DFunLike.congr_fun (normalizedAbsCpowCharacter_add K (-s) s) a
    rw [neg_add_cancel, normalizedAbsCpowCharacter_zero] at h
    rw [map_inv, inv_eq_iff_mul_eq_one]
    simpa using h.symm
  have hcoe := coe_normalizedAbsCpowCharacter_apply (-s) a⁻¹
  rw [hinv, Units.val_inv_eq_inv_val] at hcoe
  rw [localZetaFunctional_apply, localZetaFunctional_apply, hf,
    localZetaIntegral_comp_mul_left ν _ ω (fun x ↦ coe_normalizedAbsoluteValue_pos x)
      (fun x y ↦ by simp)]
  simp only [map_inv, Units.val_inv_eq_inv_val, inv_inv, ← hcoe]
  simp

/-- The local zeta integral is a nonzero distribution: it takes the value `ν(U(K, c(ω))) ≠ 0` at
Tate's test vector, the indicator of the unit subgroup on which `ω` is trivial. -/
theorem localZetaFunctional_ne_zero (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) : localZetaFunctional ν ω hs ≠ 0 := by
  intro h
  have h0 := LinearMap.congr_fun h ⟨⟨gammaTestFunction ω, isLocallyConstant_gammaTestFunction ω⟩,
    mem_compactlySupported.2 (hasCompactSupport_gammaTestFunction ω)⟩
  rw [localZetaFunctional_apply, LinearMap.zero_apply, LocallyConstant.coe_mk,
    localZetaIntegral_gammaTestFunction] at h0
  exact (measureReal_unitFiltration_pos ν _).ne' (by exact_mod_cast h0)

end LocalField

end TauCeti.TateZeta
