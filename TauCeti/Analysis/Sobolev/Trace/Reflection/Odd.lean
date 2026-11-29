/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Sobolev.Trace.Kernel
public import TauCeti.Analysis.Sobolev.W1p.HyperplaneReflection
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Odd reflection of zero-trace Sobolev functions

For finite `1 ≤ p < ∞`, zero-trace scalar Sobolev functions on the upper half-space correspond
to odd whole-space Sobolev functions under reflection in its boundary. The odd extension
subtracts the reflection of the zero extension, and restriction inverts it. Averaging smooth
compactly supported approximants with their reflections gives dense smooth test functions of
either parity.

## Main declarations

* `TauCeti.W1p.normalReflectionEigenspace`: whole-space Sobolev functions of a fixed reflection
  parity.
* `TauCeti.W1p0.extendByOddReflectionL`: odd extension, with its almost-everywhere formula.
* `TauCeti.W1p0.oddReflectionEquiv`: the continuous linear equivalence, with inverse restriction.
* `TauCeti.W1p0.denseRange_restrict_projectNormalReflectionTestFunction_odd` and
  `TauCeti.W1p.denseRange_restrict_projectNormalReflectionTestFunction_even`: constrained smooth
  approximation on the half-space.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ENNReal} [Fact (1 ≤ p)]

local notation "𝓧" => WithLp 2 (ℝ × E)
local notation "𝓦" => W1p (volume : Measure 𝓧) (⊤ : Opens 𝓧) p
local notation "𝓗" => normalHalfSpace (E := E)

/-- Precomposition of whole-space Sobolev functions by reflection in `{a} × E`. -/
def W1p.normalReflectionL (hp : p ≠ ⊤) (a : ℝ) : 𝓦 →L[ℝ] 𝓦 :=
  W1p.compHyperplaneReflectionL hp (WithLp.toLp 2 ((1 : ℝ), (0 : E))) a (mapsTo_univ _ _)

theorem W1p.value_normalReflectionL_ae (hp : p ≠ ⊤) (a : ℝ) (w : 𝓦) :
    W1p.value (W1p.normalReflectionL hp a w) =ᵐ[volume]
      fun x ↦ W1p.value w (normalReflection E a x) := by
  simpa only [W1p.normalReflectionL, normalReflection_eq_hyperplaneReflection,
    Measure.ae_restrict_coe_opens_top] using
    (W1p.value_compHyperplaneReflectionL_ae hp (ν := WithLp.toLp 2 ((1 : ℝ), (0 : E)))
      (c := a) (mapsTo_univ _ _) w)

theorem W1p.normalReflectionL_apply_twice (hp : p ≠ ⊤) (a : ℝ) (w : 𝓦) :
    W1p.normalReflectionL hp a (W1p.normalReflectionL hp a w) = w :=
  W1p.compHyperplaneReflectionL_compHyperplaneReflectionL hp (mapsTo_univ _ _) w

theorem W1p.norm_normalReflectionL_le (hp : p ≠ ⊤) (a : ℝ) (w : 𝓦) :
    ‖W1p.normalReflectionL hp a w‖ ≤ ‖w‖ := by
  have htop : ((⊤ : Opens 𝓧) : Set 𝓧) = normalReflection E a ⁻¹' (⊤ : Opens 𝓧) := by simp
  have h : W1p.normalReflectionL hp a w =
      W1p.compAffineIsometryEquivL (normalReflection E a) htop w := by
    apply W1p.ext_value
    apply Lp.ext
    rw [Measure.ae_restrict_coe_opens_top]
    refine (W1p.value_normalReflectionL_ae hp a w).trans ?_
    simpa only [Measure.ae_restrict_coe_opens_top] using
      (W1p.value_compAffineIsometryEquivL_ae (normalReflection E a) htop w).symm
  rw [h]
  exact W1p.norm_compAffineIsometryEquivL_le _ _ _

/-- The closed subspace on which whole-space reflection acts by the scalar `ε`. The signs
`-1` and `1` give the odd and even subspaces. -/
abbrev W1p.normalReflectionEigenspace (hp : p ≠ ⊤) (a ε : ℝ) : Submodule ℝ 𝓦 :=
  Module.End.eigenspace (W1p.normalReflectionL hp a).toLinearMap ε

theorem W1p.mem_normalReflectionEigenspace (hp : p ≠ ⊤) (a ε : ℝ) (w : 𝓦) :
    w ∈ W1p.normalReflectionEigenspace hp a ε ↔ W1p.normalReflectionL hp a w = ε • w :=
  Module.End.mem_eigenspace_iff

theorem W1p.isClosed_normalReflectionEigenspace (hp : p ≠ ⊤) (a ε : ℝ) :
    IsClosed (W1p.normalReflectionEigenspace (E := E) hp a ε : Set 𝓦) := by
  change IsClosed ((Module.End.eigenspace
    (W1p.normalReflectionL (E := E) (p := p) hp a).toLinearMap ε : Submodule ℝ 𝓦) : Set 𝓦)
  rw [Module.End.eigenspace_def]
  exact (W1p.normalReflectionL hp a - ε • ContinuousLinearMap.id ℝ 𝓦).isClosed_ker

/-- The reflection eigenvalue equation is equivalent to the almost-everywhere parity law. -/
theorem W1p.mem_normalReflectionEigenspace_iff_ae (hp : p ≠ ⊤) (a ε : ℝ) (w : 𝓦) :
    w ∈ W1p.normalReflectionEigenspace hp a ε ↔
      ∀ᵐ x ∂volume, W1p.value w (normalReflection E a x) = ε * W1p.value w x := by
  rw [W1p.mem_normalReflectionEigenspace]
  have hR := W1p.value_normalReflectionL_ae hp a w
  have hε := W1p.value_smul_ae ε w
  rw [Measure.ae_restrict_coe_opens_top] at hε
  constructor
  · intro h
    rw [h] at hR
    filter_upwards [hR, hε] with x hx hy
    simpa only [Pi.smul_apply, smul_eq_mul] using hx.symm.trans hy
  · intro h
    apply W1p.ext_value
    apply Lp.ext
    rw [Measure.ae_restrict_coe_opens_top]
    filter_upwards [h, hR, hε] with x hx hy hz
    simp only [Pi.smul_apply, smul_eq_mul] at hz
    exact hy.trans (hx.trans hz.symm)

/-- The odd extension of a zero-trace half-space Sobolev function, obtained by subtracting
the reflected zero extension from the zero extension. -/
def W1p0.extendByOddReflectionL (hp : p ≠ ⊤) (a : ℝ) :
    W1p0 (volume : Measure 𝓧) (𝓗 a) p →L[ℝ] 𝓦 :=
  (ContinuousLinearMap.id ℝ 𝓦 - W1p.normalReflectionL hp a).comp
    ((w1p0Submodule volume (⊤ : Opens 𝓧) p).toSubmodule.subtypeL.comp
      (W1p0.extendByZeroL (le_top : 𝓗 a ≤ ⊤)))

theorem W1p0.extendByOddReflectionL_apply (hp : p ≠ ⊤) (a : ℝ)
    (u : W1p0 (volume : Measure 𝓧) (𝓗 a) p) :
    W1p0.extendByOddReflectionL hp a u =
      (W1p0.extendByZeroL le_top u : 𝓦) -
        W1p.normalReflectionL hp a (W1p0.extendByZeroL le_top u : 𝓦) :=
  (rfl)

/-- The odd extension has operator norm at most two. -/
theorem W1p0.norm_extendByOddReflectionL_le (hp : p ≠ ⊤) (a : ℝ)
    (u : W1p0 (volume : Measure 𝓧) (𝓗 a) p) :
    ‖W1p0.extendByOddReflectionL hp a u‖ ≤ 2 * ‖u‖ := by
  rw [W1p0.extendByOddReflectionL_apply, two_mul]
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl
    (W1p.norm_normalReflectionL_le hp a (W1p0.extendByZeroL le_top u : 𝓦))).trans_eq ?_)
  rw [Submodule.norm_coe, W1p0.norm_extendByZeroL]

/-- The bounded odd extension has operator norm at most two. -/
theorem W1p0.opNorm_extendByOddReflectionL_le (hp : p ≠ ⊤) (a : ℝ) :
    ‖W1p0.extendByOddReflectionL (E := E) (p := p) hp a‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two (W1p0.norm_extendByOddReflectionL_le hp a)

/-- Almost everywhere the odd extension is the function on the upper half-space and the
negative reflected function on the lower half-space. -/
theorem W1p0.value_extendByOddReflectionL_ae (hp : p ≠ ⊤) (a : ℝ)
    (u : W1p0 (volume : Measure 𝓧) (𝓗 a) p) :
    W1p.value (W1p0.extendByOddReflectionL hp a u) =ᵐ[volume] fun x ↦
      (𝓗 a : Set 𝓧).indicator (W1p.value (u : W1p volume (𝓗 a) p)) x -
        (𝓗 a : Set 𝓧).indicator (W1p.value (u : W1p volume (𝓗 a) p)) (normalReflection E a x) := by
  let z := (W1p0.extendByZeroL le_top u : 𝓦)
  have hz := W1p0.value_extendByZeroL_top_ae u
  have hsub := W1p.value_sub_ae z (W1p.normalReflectionL hp a z)
  rw [Measure.ae_restrict_coe_opens_top] at hsub
  rw [W1p0.extendByOddReflectionL_apply]
  filter_upwards [hsub, hz, W1p.value_normalReflectionL_ae hp a z,
    (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hz]
    with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₄
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄]

theorem W1p0.extendByOddReflectionL_mem_normalReflectionEigenspace (hp : p ≠ ⊤) (a : ℝ)
    (u : W1p0 (volume : Measure 𝓧) (𝓗 a) p) :
    W1p0.extendByOddReflectionL hp a u ∈ W1p.normalReflectionEigenspace hp a (-1) := by
  let z : 𝓦 := W1p0.extendByZeroL le_top u
  rw [W1p.mem_normalReflectionEigenspace, W1p0.extendByOddReflectionL_apply, map_sub,
    W1p.normalReflectionL_apply_twice]
  calc
    W1p.normalReflectionL hp a z - z = -(z - W1p.normalReflectionL hp a z) :=
      (neg_sub _ _).symm
    _ = (-1 : ℝ) • (z - W1p.normalReflectionL hp a z) := (neg_one_smul ℝ _).symm

theorem W1p0.restrictL_extendByOddReflectionL (hp : p ≠ ⊤) (a : ℝ)
    (u : W1p0 (volume : Measure 𝓧) (𝓗 a) p) :
    W1p.restrictL le_top (W1p0.extendByOddReflectionL hp a u) = (u : W1p volume (𝓗 a) p) := by
  refine W1p.restrictL_eq_of_value_ae_eq le_top ?_
  filter_upwards [ae_restrict_of_ae (W1p0.value_extendByOddReflectionL_ae hp a u),
    ae_restrict_mem (𝓗 a).isOpen.measurableSet] with x h hx
  rw [h, indicator_of_mem hx, indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx),
    sub_zero]

/-- Restriction of an odd Sobolev function has zero trace on the reflecting hyperplane. -/
def W1p.restrictOddNormalReflectionL (hp : p ≠ ⊤) (a : ℝ) :
    W1p.normalReflectionEigenspace (E := E) hp a (-1) →L[ℝ] W1p0 volume (𝓗 a) p :=
  ((W1p.restrictL (le_top : 𝓗 a ≤ ⊤)).comp
    (W1p.normalReflectionEigenspace (E := E) hp a (-1)).subtypeL).codRestrict
    (w1p0Submodule volume (𝓗 a) p).toSubmodule (fun w ↦ by
      have hw := (W1p.mem_normalReflectionEigenspace_iff_ae hp a (-1) (w : 𝓦)).1 w.property
      exact W1p.restrictL_mem_w1p0Submodule_normalHalfSpace_of_odd hp a (w : 𝓦)
        (by simpa only [neg_one_mul] using hw))

theorem W1p.coe_restrictOddNormalReflectionL (hp : p ≠ ⊤) (a : ℝ)
    (w : W1p.normalReflectionEigenspace (E := E) hp a (-1)) :
    (W1p.restrictOddNormalReflectionL (E := E) (p := p) hp a w : W1p volume (𝓗 a) p) =
      W1p.restrictL le_top (w : 𝓦) :=
  (rfl)

theorem W1p0.extendByOddReflectionL_restrictOddNormalReflectionL (hp : p ≠ ⊤) (a : ℝ)
    (w : W1p.normalReflectionEigenspace (E := E) hp a (-1)) :
    W1p0.extendByOddReflectionL hp a (W1p.restrictOddNormalReflectionL (E := E) (p := p) hp a w) =
      (w : 𝓦) := by
  have hz := W1p0.value_extendByOddReflectionL_ae hp a
    (W1p.restrictOddNormalReflectionL (E := E) (p := p) hp a w)
  rw [W1p.coe_restrictOddNormalReflectionL] at hz
  have hi := (ae_eq_restrict_iff_indicator_ae_eq (𝓗 a).isOpen.measurableSet).1
    (W1p.value_restrictL_ae (le_top : 𝓗 a ≤ ⊤) (w : 𝓦))
  have hw := (W1p.mem_normalReflectionEigenspace_iff_ae hp a (-1) (w : 𝓦)).1 w.property
  apply W1p.ext_value
  apply Lp.ext
  rw [Measure.ae_restrict_coe_opens_top]
  filter_upwards [hz, hi, hw,
    (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hi]
    with x hx hix hodd hiρ
  simp only [Function.comp_apply] at hiρ
  rw [hx, hix, hiρ]
  by_cases hxU : x ∈ (𝓗 a : Set 𝓧)
  · rw [indicator_of_mem hxU, indicator_of_notMem (normalReflection_notMem_normalHalfSpace hxU),
      sub_zero]
  by_cases hρU : normalReflection E a x ∈ (𝓗 a : Set 𝓧)
  · rw [indicator_of_notMem hxU, indicator_of_mem hρU, hodd, neg_one_mul, zero_sub, neg_neg]
  have ha : x.fst = a := by
    rw [SetLike.mem_coe, mem_normalHalfSpace, not_lt] at hxU
    rw [SetLike.mem_coe, normalReflection_mem_normalHalfSpace_iff, not_lt] at hρU
    exact le_antisymm hxU hρU
  rw [(normalReflection_eq_self_iff a x).2 ha] at hodd
  rw [indicator_of_notMem hxU, indicator_of_notMem hρU]
  linarith

/-- Odd reflection and restriction identify the zero-trace space with the odd whole-space
Sobolev subspace. Both maps are bounded. -/
def W1p0.oddReflectionEquiv (hp : p ≠ ⊤) (a : ℝ) :
    W1p0 (volume : Measure 𝓧) (𝓗 a) p ≃L[ℝ]
      W1p.normalReflectionEigenspace (E := E) hp a (-1) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((W1p0.extendByOddReflectionL hp a).codRestrict
      (W1p.normalReflectionEigenspace (E := E) hp a (-1))
      (W1p0.extendByOddReflectionL_mem_normalReflectionEigenspace hp a))
    (W1p.restrictOddNormalReflectionL (E := E) (p := p) hp a)
    (ContinuousLinearMap.ext fun w ↦ Subtype.ext
      (W1p0.extendByOddReflectionL_restrictOddNormalReflectionL hp a w))
    (ContinuousLinearMap.ext fun u ↦ Subtype.ext
      (W1p0.restrictL_extendByOddReflectionL hp a u))

theorem W1p0.coe_oddReflectionEquiv_apply (hp : p ≠ ⊤) (a : ℝ)
    (u : W1p0 (volume : Measure 𝓧) (𝓗 a) p) :
    (W1p0.oddReflectionEquiv (E := E) (p := p) hp a u : 𝓦) =
      W1p0.extendByOddReflectionL hp a u :=
  (rfl)

theorem W1p0.oddReflectionEquiv_symm_apply (hp : p ≠ ⊤) (a : ℝ)
    (w : W1p.normalReflectionEigenspace (E := E) hp a (-1)) :
    (W1p0.oddReflectionEquiv (E := E) (p := p) hp a).symm w =
      W1p.restrictOddNormalReflectionL (E := E) (p := p) hp a w :=
  (rfl)

theorem W1p.halfSpaceTrace_restrictOddNormalReflectionL (hp : p ≠ ⊤) (a : ℝ)
    (w : W1p.normalReflectionEigenspace (E := E) hp a (-1)) :
    W1p.halfSpaceTrace hp a (W1p.restrictL le_top (w : 𝓦)) = 0 :=
  (W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero hp a _).1
    (W1p.restrictOddNormalReflectionL (E := E) (p := p) hp a w).property

/-! ### Smooth approximation respecting reflection parity -/

/-- The bounded projection onto the Sobolev functions of reflection parity `ε`. -/
def W1p.normalReflectionProjectionL (hp : p ≠ ⊤) (a ε : ℝ) (hε : ε * ε = 1) :
    𝓦 →L[ℝ] W1p.normalReflectionEigenspace (E := E) hp a ε :=
  let P : 𝓦 →L[ℝ] 𝓦 := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ 𝓦 +
    (ε • W1p.normalReflectionL (E := E) (p := p) hp a : 𝓦 →L[ℝ] 𝓦))
  P.codRestrict (W1p.normalReflectionEigenspace (E := E) (p := p) hp a ε) fun w ↦ by
      rw [W1p.mem_normalReflectionEigenspace]
      change W1p.normalReflectionL hp a ((2⁻¹ : ℝ) • (w + ε • W1p.normalReflectionL hp a w)) =
        ε • ((2⁻¹ : ℝ) • (w + ε • W1p.normalReflectionL hp a w))
      simp only [map_smul, map_add, W1p.normalReflectionL_apply_twice]
      rw [smul_comm ε (2⁻¹ : ℝ)]
      congr 1
      rw [smul_add, smul_smul, hε, one_smul, add_comm]

theorem W1p.coe_normalReflectionProjectionL_apply (hp : p ≠ ⊤) (a ε : ℝ)
    (hε : ε * ε = 1) (w : 𝓦) :
    (W1p.normalReflectionProjectionL (E := E) (p := p) hp a ε hε w : 𝓦) =
      (2⁻¹ : ℝ) • (w + ε • W1p.normalReflectionL hp a w) :=
  (rfl)

theorem W1p.normalReflectionProjectionL_apply_of_mem (hp : p ≠ ⊤) (a ε : ℝ)
    (hε : ε * ε = 1) (w : W1p.normalReflectionEigenspace (E := E) (p := p) hp a ε) :
    W1p.normalReflectionProjectionL (E := E) (p := p) hp a ε hε (w : 𝓦) = w := by
  apply Subtype.ext
  rw [W1p.coe_normalReflectionProjectionL_apply,
    (W1p.mem_normalReflectionEigenspace hp a ε (w : 𝓦)).1 w.property,
    smul_smul, hε, one_smul, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul]

/-- Averaging a compactly supported smooth function with its reflected function gives a
compactly supported smooth function of the requested parity. -/
def projectNormalReflectionTestFunction (a ε : ℝ) (φ : 𝓓((⊤ : Opens 𝓧), ℝ)) :
    𝓓((⊤ : Opens 𝓧), ℝ) :=
  (2⁻¹ : ℝ) • (φ + ε • normalReflectionTestFunction (a := a) (mapsTo_univ _ _) φ)

omit [MeasurableSpace E] [BorelSpace E] in
theorem projectNormalReflectionTestFunction_parity (a ε : ℝ) (hε : ε * ε = 1)
    (φ : 𝓓((⊤ : Opens 𝓧), ℝ)) (x : 𝓧) :
    projectNormalReflectionTestFunction a ε φ (normalReflection E a x) =
      ε * projectNormalReflectionTestFunction a ε φ x := by
  have h : ε * (φ x + ε * φ (normalReflection E a x)) =
      φ (normalReflection E a x) + ε * φ x := by
    rw [mul_add, ← mul_assoc ε ε, hε, one_mul, add_comm]
  simp only [projectNormalReflectionTestFunction, FunLike.coe_smul,
    FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    normalReflectionTestFunction_apply, normalReflection_normalReflection]
  rw [← h]
  ring

/-- The Sobolev projection of a test function is represented by its smooth parity projection. -/
theorem W1p.normalReflectionProjectionL_ofTestFunction (hp : p ≠ ⊤) (a ε : ℝ)
    (hε : ε * ε = 1) (φ : 𝓓((⊤ : Opens 𝓧), ℝ)) :
    (W1p.normalReflectionProjectionL (E := E) (p := p) hp a ε hε
      (W1p.ofTestFunctionₗ volume ⊤ p φ) : 𝓦) =
      W1p.ofTestFunctionₗ volume ⊤ p (projectNormalReflectionTestFunction a ε φ) := by
  have hcomp :
      W1p.normalReflectionL hp a (W1p.ofTestFunctionₗ volume ⊤ p φ) =
        W1p.ofTestFunctionₗ volume ⊤ p
          (normalReflectionTestFunction (a := a) (mapsTo_univ _ _) φ) := by
    have hφ := W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p) φ
    have hψ := W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p)
      (normalReflectionTestFunction (a := a) (mapsTo_univ _ _) φ)
    rw [Measure.ae_restrict_coe_opens_top] at hφ hψ
    apply W1p.ext_value
    apply Lp.ext
    rw [Measure.ae_restrict_coe_opens_top]
    filter_upwards [W1p.value_normalReflectionL_ae hp a (W1p.ofTestFunctionₗ volume ⊤ p φ),
      (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hφ, hψ]
      with x h₁ h₂ h₃
    simpa only [h₁, h₃, normalReflectionTestFunction_apply, Function.comp_apply] using h₂
  rw [W1p.coe_normalReflectionProjectionL_apply, projectNormalReflectionTestFunction,
    map_smul, map_add, map_smul, hcomp]

theorem W1p.denseRange_normalReflectionProjectionL_ofTestFunction (hp : p ≠ ⊤)
    (a ε : ℝ) (hε : ε * ε = 1) :
    DenseRange fun φ : 𝓓((⊤ : Opens 𝓧), ℝ) ↦
      W1p.normalReflectionProjectionL (E := E) (p := p) hp a ε hε
        (W1p.ofTestFunctionₗ volume ⊤ p φ) := by
  have hsurj : Function.Surjective (W1p.normalReflectionProjectionL (E := E) (p := p) hp a ε hε) :=
    fun w ↦ ⟨(w : 𝓦), W1p.normalReflectionProjectionL_apply_of_mem hp a ε hε w⟩
  exact hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top hp)
    (W1p.normalReflectionProjectionL (E := E) (p := p) hp a ε hε).continuous

/-- Odd smooth compactly supported functions have dense restrictions in the zero-trace
half-space Sobolev space. -/
theorem W1p0.denseRange_restrict_projectNormalReflectionTestFunction_odd
    (hp : p ≠ ⊤) (a : ℝ) :
    DenseRange fun φ : 𝓓((⊤ : Opens 𝓧), ℝ) ↦
      W1p.restrictOddNormalReflectionL (E := E) (p := p) hp a
        (W1p.normalReflectionProjectionL (E := E) (p := p) hp a (-1) (by norm_num)
          (W1p.ofTestFunctionₗ volume ⊤ p φ)) := by
  have hsurj : Function.Surjective (W1p.restrictOddNormalReflectionL (E := E) (p := p) hp a) := by
    intro u
    refine ⟨W1p0.oddReflectionEquiv (E := E) (p := p) hp a u, ?_⟩
    exact (W1p0.oddReflectionEquiv (E := E) (p := p) hp a).symm_apply_apply u
  exact hsurj.denseRange.comp
    (W1p.denseRange_normalReflectionProjectionL_ofTestFunction hp a (-1) (by norm_num))
    (W1p.restrictOddNormalReflectionL (E := E) (p := p) hp a).continuous

/-- The canonical approximant in the zero-trace space is the restriction of the smooth odd
projection of the original compactly supported test function. -/
theorem W1p0.coe_restrict_projectNormalReflectionTestFunction_odd
    (hp : p ≠ ⊤) (a : ℝ) (φ : 𝓓((⊤ : Opens 𝓧), ℝ)) :
    (W1p.restrictOddNormalReflectionL (E := E) (p := p) hp a
      (W1p.normalReflectionProjectionL (E := E) (p := p) hp a (-1) (by norm_num)
        (W1p.ofTestFunctionₗ volume ⊤ p φ)) : W1p volume (𝓗 a) p) =
      W1p.restrictL le_top
        (W1p.ofTestFunctionₗ volume ⊤ p (projectNormalReflectionTestFunction a (-1) φ)) := by
  rw [W1p.coe_restrictOddNormalReflectionL, W1p.normalReflectionProjectionL_ofTestFunction]

/-- Even smooth compactly supported functions have dense restrictions in the entire half-space
Sobolev space. -/
theorem W1p.denseRange_restrict_projectNormalReflectionTestFunction_even
    (hp : p ≠ ⊤) (a : ℝ) :
    DenseRange fun φ : 𝓓((⊤ : Opens 𝓧), ℝ) ↦
      W1p.restrictL (le_top : 𝓗 a ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ p (projectNormalReflectionTestFunction a 1 φ)) := by
  let T := (W1p.restrictL (le_top : 𝓗 a ≤ ⊤)).comp
    (W1p.normalReflectionEigenspace (E := E) (p := p) hp a 1).subtypeL
  have hsurj : Function.Surjective T := by
    intro u
    refine ⟨⟨W1p.extendByReflectionL a u, ?_⟩, W1p.restrictL_extendByReflectionL a u⟩
    apply (W1p.mem_normalReflectionEigenspace_iff_ae hp a 1 _).2
    have hu := W1p.value_extendByReflectionL_ae a u
    filter_upwards [hu,
      (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hu]
      with x hx hρ
    simp only [Function.comp_apply, normalReflection_normalReflection] at hρ
    rw [hx, hρ, one_mul, add_comm]
  have hdense := hsurj.denseRange.comp
    (W1p.denseRange_normalReflectionProjectionL_ofTestFunction hp a 1 (by norm_num)) T.continuous
  convert hdense using 1
  funext φ
  simp only [Function.comp_def, T, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [W1p.normalReflectionProjectionL_ofTestFunction]

end TauCeti
