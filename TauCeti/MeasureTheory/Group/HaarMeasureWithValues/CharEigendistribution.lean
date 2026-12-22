/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.InvariantDistribution
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Module
import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Eigendistributions of a smooth character are unique up to a scalar

Let `G` be a Hausdorff topological group acting on the test functions `C_c^∞(G, k)` by left
translation, `(g • f)(x) = f(g⁻¹ x)`, and let `χ : G →* kˣ` be a smooth character. A
**`χ`-eigendistribution** is a linear form `T` on `C_c^∞(G, k)` in the `χ`-eigensubmodule of the
contragredient, that is with `T(g • f) = χ(g)⁻¹ T(f)` for all `g` and `f`
(`Representation.mem_charEigenspace_dual_iff`). Multiplying test functions by the values of `χ`
identifies the `χ`-eigendistributions with the invariant ones, and these are the Haar measures
(`TauCeti.HaarMeasureWithValues.equivDualInvariants`), unique up to a scalar when `G` has a
compact open subgroup whose pro-order is invertible in `k`. Hence the `χ`-eigendistributions form a
line (`TauCeti.finrank_charEigenspace_dual_compactlySupportedRep`), spanned by any nonzero one
(`TauCeti.charEigenspace_dual_compactlySupportedRep_eq_span`).

Over `ℂ`, with `ν` a Haar measure on a weakly locally compact nonarchimedean group `G` (a locally
profinite group, such as the multiplicative group of a nonarchimedean local field) and
`ω : G →ₜ* ℂˣ` a continuous character, the line is spanned by integration against `ω dν`,

`f ↦ ∫ f(x) ω(x) dν(x)`

(`TauCeti.charIntegral ν ω`), an `ω⁻¹`-eigendistribution for the contragredient
(`TauCeti.charEigenspace_dual_compactlySupportedRep_eq_span_charIntegral`). Continuity of `ω`
already forces it to be smooth, as `ℂˣ` has no small subgroups. In Tate's thesis, for the
multiplicative group of a local field, this says that the distributions on `C_c^∞(Fˣ)` transforming
by `ω` under scaling are the multiples of `ω(x) d^×x`.

## Main definitions

* `TauCeti.charIntegral ν ω`: the distribution `f ↦ ∫ f(x) ω(x) dν(x)` on `C_c^∞(G, ℂ)`.

## Main results

* `TauCeti.charEigenspace_dual_compactlySupportedRep_eq_span`: a nonzero `χ`-eigendistribution
  spans all of them, when `G` has a compact open subgroup of pro-order invertible in `k`.
* `TauCeti.finrank_charEigenspace_dual_compactlySupportedRep`: the `χ`-eigendistributions form a
  line.
* `ContinuousMonoidHom.isSmoothCharacter`: a continuous character of a nonarchimedean group with
  values in `ℂˣ`, or in the units of any normed ring with integer norm homogeneity, is smooth.
* `TauCeti.charIntegral_mem_charEigenspace`: for a left-invariant `ν`, `f ↦ ∫ f ω dν` is an
  `ω⁻¹`-eigendistribution for the contragredient, that is `T(g • f) = ω(g) T(f)`.
* `TauCeti.charIntegral_ne_zero`: it is nonzero for a Haar measure `ν`.
* `TauCeti.charEigenspace_dual_compactlySupportedRep_eq_span_charIntegral`: the
  `ω⁻¹`-eigendistributions are the multiples of `f ↦ ∫ f ω dν`.

## References

* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, pp. 112–115.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.1, for the uniqueness of invariant linear
  functionals on locally constant functions with compact support.
-/

public section

noncomputable section

open LocallyConstant LocallyConstant.compactlySupported MeasureTheory Representation

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G]

section Field

variable [IsTopologicalGroup G] {k : Type*} [Field k] {χ : G →* kˣ}

/-- Multiplying by the values of `χ` turns the translate `g • f` into `χ(g)` times the translate of
the product: `χ · (g • f) = χ(g) (g • (χ · f))`. -/
private theorem smulLocallyConstantₗ_compactlySupportedRep (hχ : IsSmoothCharacter χ) (g : G)
    (f : compactlySupported k G k) :
    smulLocallyConstantₗ k hχ.toLocallyConstant (compactlySupportedRep k G G k g f) =
      (χ g : k) • compactlySupportedRep k G G k g
        (smulLocallyConstantₗ k hχ.toLocallyConstant f) := by
  ext x
  simp only [smulLocallyConstantₗ_apply, smulLocallyConstant_apply, compactlySupportedRep_apply_coe,
    IsSmoothCharacter.coe_toLocallyConstant, smul_eq_mul, SetLike.val_smul, FunLike.coe_smul,
    Pi.smul_apply, map_mul, map_inv, Units.val_mul]
  rw [mul_left_comm, ← mul_assoc (χ g : k), Units.mul_inv, one_mul]

/-- Multiplying by the values of `χ⁻¹` undoes multiplying by the values of `χ`. -/
private theorem smulLocallyConstantₗ_inv_smulLocallyConstantₗ (hχ : IsSmoothCharacter χ)
    (f : compactlySupported k G k) :
    smulLocallyConstantₗ k hχ.toLocallyConstant
      (smulLocallyConstantₗ k hχ.inv.toLocallyConstant f) = f := by
  ext x
  simp

/-- Multiplication by the values of a smooth character is surjective on test functions. -/
private theorem smulLocallyConstantₗ_surjective (hχ : IsSmoothCharacter χ) :
    Function.Surjective (smulLocallyConstantₗ k hχ.toLocallyConstant) :=
  fun f ↦ ⟨_, smulLocallyConstantₗ_inv_smulLocallyConstantₗ hχ f⟩

/-- Composing a `χ`-eigendistribution with multiplication by `χ` gives an invariant
distribution. -/
private theorem dualMap_smulLocallyConstantₗ_mem_invariants (hχ : IsSmoothCharacter χ)
    {T : Module.Dual k (compactlySupported k G k)}
    (hT : T ∈ (compactlySupportedRep k G G k).dual.charEigenspace χ) :
    (smulLocallyConstantₗ k hχ.toLocallyConstant).dualMap T ∈
      (compactlySupportedRep k G G k).dual.invariants := by
  refine Representation.mem_invariants_dual_iff.2 fun g f ↦ ?_
  rw [LinearMap.dualMap_apply, LinearMap.dualMap_apply,
    smulLocallyConstantₗ_compactlySupportedRep hχ, map_smul,
    (mem_charEigenspace_dual_iff _ _).1 hT, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]

/-- Composing an invariant distribution with multiplication by `χ⁻¹` gives a
`χ`-eigendistribution. -/
private theorem dualMap_smulLocallyConstantₗ_inv_mem_charEigenspace (hχ : IsSmoothCharacter χ)
    {S : Module.Dual k (compactlySupported k G k)}
    (hS : S ∈ (compactlySupportedRep k G G k).dual.invariants) :
    (smulLocallyConstantₗ k hχ.inv.toLocallyConstant).dualMap S ∈
      (compactlySupportedRep k G G k).dual.charEigenspace χ := by
  refine (mem_charEigenspace_dual_iff _ _).2 fun g f ↦ ?_
  rw [LinearMap.dualMap_apply, LinearMap.dualMap_apply,
    smulLocallyConstantₗ_compactlySupportedRep hχ.inv, map_smul,
    Representation.apply_of_mem_invariants_dual hS, smul_eq_mul, _root_.inv_apply]

variable {U₀ : OpenSubgroup G}

/-- **Uniqueness of eigendistributions.** If `G` has a compact open subgroup `U₀` of pro-order
invertible in the field `k` and `χ` is a smooth character, every `χ`-eigendistribution for the
contragredient of left translation on `C_c^∞(G, k)` is a multiple of any nonzero one. -/
theorem charEigenspace_dual_compactlySupportedRep_eq_span [T2Space G]
    (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder k U₀) (hχ : IsSmoothCharacter χ)
    {T₀ : Module.Dual k (compactlySupported k G k)}
    (hT₀ : T₀ ∈ (compactlySupportedRep k G G k).dual.charEigenspace χ) (h0 : T₀ ≠ 0) :
    (compactlySupportedRep k G G k).dual.charEigenspace χ = k ∙ T₀ := by
  refine le_antisymm (fun T hT ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hT₀)
  -- Multiplication by `χ` carries both `T` and `T₀` to invariant distributions, which are
  -- multiples of the normalised Haar integral.
  have hΦ := LinearMap.dualMap_injective_of_surjective (smulLocallyConstantₗ_surjective hχ)
  obtain ⟨a, ha⟩ : ∃ a : k, (smulLocallyConstantₗ k hχ.toLocallyConstant).dualMap T =
      a • (HaarMeasureWithValues.normalized k U₀ hU₀ h).integral :=
    ⟨_, HaarMeasureWithValues.eq_smul_integral_normalized_of_mem_invariants_dual hU₀ h
      (dualMap_smulLocallyConstantₗ_mem_invariants hχ hT)⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : k, (smulLocallyConstantₗ k hχ.toLocallyConstant).dualMap T₀ =
      a₀ • (HaarMeasureWithValues.normalized k U₀ hU₀ h).integral :=
    ⟨_, HaarMeasureWithValues.eq_smul_integral_normalized_of_mem_invariants_dual hU₀ h
      (dualMap_smulLocallyConstantₗ_mem_invariants hχ hT₀)⟩
  have hne : a₀ ≠ 0 := by
    rintro rfl
    exact h0 (hΦ (by rw [ha₀, zero_smul, map_zero]))
  refine Submodule.mem_span_singleton.2 ⟨a / a₀, hΦ ?_⟩
  rw [map_smul, ha, ha₀, smul_smul, div_mul_cancel₀ _ hne]

/-- **The eigendistributions of a smooth character form a line.** If `G` has a compact open
subgroup of pro-order invertible in the field `k`, the `χ`-eigendistributions for the contragredient
of left translation on `C_c^∞(G, k)` form a `k`-vector space of dimension one. -/
theorem finrank_charEigenspace_dual_compactlySupportedRep [T2Space G]
    (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder k U₀) (hχ : IsSmoothCharacter χ) :
    Module.finrank k ((compactlySupportedRep k G G k).dual.charEigenspace χ) = 1 := by
  -- Twisting the normalised Haar integral by `χ⁻¹` gives a nonzero `χ`-eigendistribution.
  set J : Module.Dual k (compactlySupported k G k) :=
    (HaarMeasureWithValues.normalized k U₀ hU₀ h).integral
  have hJ : J ≠ 0 := fun hJ ↦ by
    have := LinearMap.congr_fun hJ ⟨compactOpenIndicator (U₀.toCompactOpens hU₀) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩
    simp [J, CompactOpensAddContent.integral_compactOpenIndicator,
      HaarMeasureWithValues.normalized_apply_self] at this
  have hΨ := LinearMap.dualMap_injective_of_surjective (smulLocallyConstantₗ_surjective hχ.inv)
  have h0 : (smulLocallyConstantₗ k hχ.inv.toLocallyConstant).dualMap J ≠ 0 :=
    fun h0 ↦ hJ (hΨ (by rw [h0, map_zero]))
  rw [charEigenspace_dual_compactlySupportedRep_eq_span hU₀ h hχ
    (dualMap_smulLocallyConstantₗ_inv_mem_charEigenspace hχ
      (HaarMeasureWithValues.integral_mem_invariants_dual _)) h0, finrank_span_singleton h0]

end Field

/-- **Continuous characters of nonarchimedean groups are smooth.** A continuous homomorphism from a
nonarchimedean group to the units of a normed ring with integer norm homogeneity, such as `ℂˣ`, has
open kernel: it kills every subgroup near `1`, and there are open ones. -/
theorem _root_.ContinuousMonoidHom.isSmoothCharacter [NonarchimedeanGroup G] {A : Type*}
    [NormedRing A] [NormSMulClass ℤ A] (f : G →ₜ* Aˣ) : IsSmoothCharacter (f : G →* Aˣ) := by
  obtain ⟨N, hN, hNker⟩ := f.exists_mem_nhds_one_forall_le_ker
  obtain ⟨H, hH⟩ := NonarchimedeanGroup.is_nonarchimedean N hN
  exact isSmoothCharacter_iff_exists_openSubgroup.2 ⟨H, hNker H hH⟩

/-! ### Integration against `ω dν` -/

section Integral

variable [MeasurableSpace G] [BorelSpace G]

/-- **Integration against `ω dν`**: the distribution `f ↦ ∫ f(x) ω(x) dν(x)` on the test functions
`C_c^∞(G, ℂ)`, for a measure `ν` that is finite on compact sets and a continuous character
`ω : G →ₜ* ℂˣ`. -/
def charIntegral (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (ω : G →ₜ* ℂˣ) :
    Module.Dual ℂ (compactlySupported ℂ G ℂ) where
  toFun f := ∫ x, (f : LocallyConstant G ℂ) x * ω x ∂ν
  map_add' f f' := by
    have hint (f : compactlySupported ℂ G ℂ) :
        Integrable (fun x ↦ (f : LocallyConstant G ℂ) x * ω x) ν :=
      ((f : LocallyConstant G ℂ).continuous.mul (Units.continuous_val.comp ω.continuous))
        |>.integrable_of_hasCompactSupport (mem_compactlySupported.1 f.property).mul_right
    simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, add_mul]
    exact integral_add (hint f) (hint f')
  map_smul' c f := by
    simp only [SetLike.val_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      RingHom.id_apply]
    exact integral_const_mul c _

variable (ν : Measure G) (ω : G →ₜ* ℂˣ)

section FiniteMeasureOnCompacts

variable [IsFiniteMeasureOnCompacts ν]

@[simp]
theorem charIntegral_apply (f : compactlySupported ℂ G ℂ) :
    charIntegral ν ω f = ∫ x, (f : LocallyConstant G ℂ) x * ω x ∂ν :=
  (rfl)

/-- For the trivial character, `charIntegral` is integration against `ν`. -/
theorem charIntegral_one_apply (f : compactlySupported ℂ G ℂ) :
    charIntegral ν 1 f = ∫ x, (f : LocallyConstant G ℂ) x ∂ν := by
  simp

/-- Rescaling the measure by `c` rescales `charIntegral` by `c`. -/
theorem charIntegral_smul_measure (c : NNReal) :
    charIntegral (c • ν) ω = (c : ℂ) • charIntegral ν ω :=
  LinearMap.ext fun f ↦ by
    rw [charIntegral_apply, integral_smul_nnreal_measure, LinearMap.smul_apply, charIntegral_apply,
      NNReal.smul_def, Complex.real_smul, smul_eq_mul]

/-- **`ω dν` is an eigendistribution.** For a left-invariant `ν`,
`∫ f(g⁻¹ x) ω(x) dν(x) = ω(g) ∫ f(x) ω(x) dν(x)`: integration against `ω dν` is an
`ω⁻¹`-eigendistribution for the contragredient of left translation. -/
theorem charIntegral_mem_charEigenspace [ContinuousMul G] [ν.IsMulLeftInvariant] :
    charIntegral ν ω ∈
      (compactlySupportedRep ℂ G G ℂ).dual.charEigenspace (ω : G →* ℂˣ)⁻¹ := by
  refine (mem_charEigenspace_dual_iff _ _).2 fun g f ↦ ?_
  rw [_root_.inv_apply, inv_inv, charIntegral_apply, charIntegral_apply,
    ← integral_mul_left_eq_self _ g, ← integral_const_mul]
  congr 1
  ext x
  simp only [compactlySupportedRep_apply_coe, smul_eq_mul, inv_mul_cancel_left, map_mul,
    Units.val_mul, MonoidHom.coe_ofClass]
  ring

end FiniteMeasureOnCompacts

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [T2Space G]

/-- **`ω dν` is nonzero** for a Haar measure `ν`: it gives the indicator of a compact open subgroup
`U` on which `ω` is trivial the value `ν(U) > 0`. -/
theorem charIntegral_ne_zero [ν.IsHaarMeasure] : charIntegral ν ω ≠ 0 := by
  obtain ⟨U, hU, hUω⟩ :=
    (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup (G := G)).mem_iff.1
      ((isSmoothCharacter_iff.1 ω.isSmoothCharacter).mem_nhds (Subgroup.one_mem _))
  intro h0
  have h := LinearMap.congr_fun h0 ⟨compactOpenIndicator (U.toCompactOpens hU) 1,
    compactOpenIndicator_mem_compactlySupported _ 1⟩
  have hint : (fun x ↦ (compactOpenIndicator (U.toCompactOpens hU) (1 : ℂ) : G → ℂ) x * ω x) =
      fun x ↦ (U : Set G).indicator 1 x := by
    ext x
    by_cases hx : x ∈ U
    · have hωx : ω x = 1 := MonoidHom.mem_ker.1 (hUω hx)
      rw [Set.indicator_of_mem hx, compactOpenIndicator_of_mem (by simpa using hx), hωx]
      simp
    · rw [Set.indicator_of_notMem hx, compactOpenIndicator_of_notMem (by simpa using hx),
        zero_mul]
  rw [charIntegral_apply, LinearMap.zero_apply, hint, integral_indicator U.isOpen.measurableSet,
    Pi.one_def, setIntegral_const, Complex.real_smul, mul_one] at h
  exact (ENNReal.toReal_pos (U.isOpen.measure_ne_zero ν ⟨1, U.one_mem⟩)
    hU.measure_lt_top.ne).ne' (Complex.ofReal_eq_zero.1 h)

/-- **The eigendistributions of `ω⁻¹` are the multiples of `ω dν`.** On a weakly locally compact
nonarchimedean group with Haar measure `ν`, the linear forms `T` on `C_c^∞(G, ℂ)` with
`T(f(g⁻¹ ·)) = ω(g) T(f)` for every `g` form the line spanned by `f ↦ ∫ f(x) ω(x) dν(x)`. -/
theorem charEigenspace_dual_compactlySupportedRep_eq_span_charIntegral [ν.IsHaarMeasure] :
    (compactlySupportedRep ℂ G G ℂ).dual.charEigenspace (ω : G →* ℂˣ)⁻¹ =
      ℂ ∙ charIntegral ν ω := by
  obtain ⟨U₀, hU₀, -⟩ :=
    (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup (G := G)).mem_iff.1
      Filter.univ_mem
  have : CompactSpace U₀ := isCompact_iff_compactSpace.1 hU₀
  exact charEigenspace_dual_compactlySupportedRep_eq_span hU₀ (hasUnitProOrder_of_algebra ℂ)
    ω.isSmoothCharacter.inv (charIntegral_mem_charEigenspace ν ω)
    (charIntegral_ne_zero ν ω)

end Integral

end TauCeti
