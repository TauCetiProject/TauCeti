/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# The isometry `L²(ν) → L²(μ)` of an absolutely continuous measure

Let `ν ≪ μ` with `ν` σ-finite, and let `h = dν/dμ` be the density. Multiplication by `√h` is a
linear isometry `U : L²(ν; E) → L²(μ; E)` (`TauCeti.rnDerivL2Isometry`). Its adjoint divides by `√h`
on the set where `h ≠ 0`, which carries `ν` (`TauCeti.coeFn_adjoint_rnDerivL2Isometry`), and
`U U†` is multiplication by the indicator of that set
(`TauCeti.coeFn_rnDerivL2Isometry_adjoint_apply`). So `U` is unitary as soon as `μ ≪ ν` as well
(`TauCeti.rnDerivL2IsometryEquiv`).

`TauCeti.weightL2Isometry` is the corresponding equivalence for a measure presented as
`μ.withDensity w` with `w > 0` almost everywhere. Here the density may vanish, so that the range
may be a proper subspace.

## Main declarations

* `TauCeti.ae_rnDeriv_ne_zero_imp`: what holds `ν`-almost everywhere holds `μ`-almost everywhere
  on the set where `dν/dμ ≠ 0`.
* `TauCeti.rnDerivL2Isometry`: the isometry `g ↦ √(dν/dμ) g`.
* `TauCeti.rnDerivL2IsometryEquiv`: the same map as a linear isometric equivalence for mutually
  absolutely continuous measures.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti

section Isometry

variable {α E : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}

/-- If `ν ≪ μ`, a property that holds `ν`-almost everywhere holds at `μ`-almost every point where
the density `dν/dμ` does not vanish. -/
theorem ae_rnDeriv_ne_zero_imp [ν.HaveLebesgueDecomposition μ] (h : ν ≪ μ) {P : α → Prop}
    (hP : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≠ 0 → P x := by
  rw [← ae_withDensity_iff (Measure.measurable_rnDeriv ν μ), Measure.withDensity_rnDeriv_eq _ _ h]
  exact hP

variable [SigmaFinite ν] [ν.HaveLebesgueDecomposition μ]

private theorem withDensity_ofReal_toReal_rnDeriv (h : ν ≪ μ) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (ν.rnDeriv μ x).toReal) = ν := by
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq _ _ h]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hx
  exact ENNReal.ofReal_toReal hx.ne

omit [ν.HaveLebesgueDecomposition μ] in
/-- The density `dν/dμ` is nonzero exactly where its square root is. -/
private theorem ae_sqrt_rnDeriv_ne_zero_iff :
    ∀ᵐ x ∂μ, √(ν.rnDeriv μ x).toReal ≠ 0 ↔ ν.rnDeriv μ x ≠ 0 := by
  filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hx
  rw [Real.sqrt_ne_zero ENNReal.toReal_nonneg, ENNReal.toReal_ne_zero]
  exact and_iff_left hx.ne

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `L²(μ)` seminorm of `√(dν/dμ) g` is the `L²(ν)` seminorm of `g`. -/
theorem eLpNorm_sqrt_rnDeriv_smul (h : ν ≪ μ) {g : α → E} (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x ↦ √(ν.rnDeriv μ x).toReal • g x) 2 μ = eLpNorm g 2 ν := by
  rw [eLpNorm_sqrt_smul_eq_eLpNorm_withDensity μ _
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.aemeasurable hg,
    withDensity_ofReal_toReal_rnDeriv h]

private theorem memLp_sqrt_rnDeriv_smul (h : ν ≪ μ) (g : Lp E 2 ν) :
    MemLp (fun x ↦ √(ν.rnDeriv μ x).toReal • g x) 2 μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_sqrt_rnDeriv_smul h (Lp.stronglyMeasurable g).aestronglyMeasurable]
  exact Lp.eLpNorm_lt_top g

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [SMulCommClass ℝ 𝕜 E]

/-- **The isometry of an absolutely continuous measure.** For `ν ≪ μ`, multiplication by the
square root of the density `dν/dμ` is a linear isometry `L²(ν; E) → L²(μ; E)`. -/
def rnDerivL2Isometry (h : ν ≪ μ) : Lp E 2 ν →ₗᵢ[𝕜] Lp E 2 μ where
  toFun g := (memLp_sqrt_rnDeriv_smul h g).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_rnDeriv_ne_zero_imp h (Lp.coeFn_add f g),
      ae_sqrt_rnDeriv_ne_zero_iff (ν := ν)] with x hx hx0
    by_cases h0 : √(ν.rnDeriv μ x).toReal = 0
    · simp [h0]
    · rw [hx (hx0.1 h0), Pi.add_apply, Pi.add_apply, smul_add]
  map_smul' c g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_rnDeriv_ne_zero_imp h (Lp.coeFn_smul c g),
      ae_sqrt_rnDeriv_ne_zero_iff (ν := ν)] with x hx hx0
    by_cases h0 : √(ν.rnDeriv μ x).toReal = 0
    · simp [h0]
    · rw [hx (hx0.1 h0), Pi.smul_apply, Pi.smul_apply, smul_comm]
  norm_map' g := (Lp.norm_toLp _ (memLp_sqrt_rnDeriv_smul h g)).trans <| by
    rw [Lp.norm_def, eLpNorm_sqrt_rnDeriv_smul h (Lp.stronglyMeasurable g).aestronglyMeasurable]

/-- The isometry `L²(ν; E) → L²(μ; E)` is multiplication by `√(dν/dμ)`. -/
theorem coeFn_rnDerivL2Isometry (h : ν ≪ μ) (g : Lp E 2 ν) :
    rnDerivL2Isometry 𝕜 h g =ᵐ[μ] fun x ↦ √(ν.rnDeriv μ x).toReal • g x :=
  MemLp.coeFn_toLp (memLp_sqrt_rnDeriv_smul h g)

end Isometry

section Adjoint

variable {α E : Type*} {mα : MeasurableSpace α} {μ ν : Measure α} [SigmaFinite ν]
  [ν.HaveLebesgueDecomposition μ] (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Division by `√(dν/dμ)` maps `L²(μ; E)` into `L²(ν; E)`, and multiplying back gives the
restriction to the set where the density does not vanish. -/
private theorem exists_rnDerivL2Isometry_eq_indicator (h : ν ≪ μ) (f : Lp E 2 μ) :
    ∃ g : Lp E 2 ν, g =ᵐ[ν] (fun x ↦ (√(ν.rnDeriv μ x).toReal)⁻¹ • f x) ∧
      rnDerivL2Isometry 𝕜 h g =ᵐ[μ] {x | ν.rnDeriv μ x ≠ 0}.indicator f := by
  have hsm : StronglyMeasurable fun x ↦ (√(ν.rnDeriv μ x).toReal)⁻¹ • f x :=
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.sqrt.inv.stronglyMeasurable.smul
      (Lp.stronglyMeasurable f)
  have hind : (fun x ↦ √(ν.rnDeriv μ x).toReal • (√(ν.rnDeriv μ x).toReal)⁻¹ • f x) =ᵐ[μ]
      {x | ν.rnDeriv μ x ≠ 0}.indicator f := by
    filter_upwards [ae_sqrt_rnDeriv_ne_zero_iff (ν := ν) (μ := μ)] with x hx
    by_cases h0 : ν.rnDeriv μ x = 0
    · simp [h0]
    · rw [Set.indicator_of_mem (by exact h0), smul_inv_smul₀ (hx.2 h0)]
  have hmem : MemLp (fun x ↦ (√(ν.rnDeriv μ x).toReal)⁻¹ • f x) 2 ν := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      ← eLpNorm_sqrt_rnDeriv_smul h hsm.aestronglyMeasurable, eLpNorm_congr_ae hind]
    exact ((Lp.memLp f).indicator
      (Measure.measurable_rnDeriv ν μ
        (measurableSet_singleton 0).compl).nullMeasurableSet).eLpNorm_lt_top
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, (coeFn_rnDerivL2Isometry 𝕜 h _).trans (.trans ?_ hind)⟩
  filter_upwards [ae_rnDeriv_ne_zero_imp h hmem.coeFn_toLp,
    ae_sqrt_rnDeriv_ne_zero_iff (ν := ν)] with x hx hx0
  by_cases h0 : √(ν.rnDeriv μ x).toReal = 0
  · simp [h0]
  · rw [hx (hx0.1 h0)]

/-- For `f ∈ L²(μ)`, the vector `f` minus its restriction to `{dν/dμ ≠ 0}` is orthogonal to the
range of the isometry. -/
private theorem adjoint_rnDerivL2Isometry_eq [CompleteSpace E] (h : ν ≪ μ) {f : Lp E 2 μ}
    {g : Lp E 2 ν} (hg : rnDerivL2Isometry 𝕜 h g =ᵐ[μ] {x | ν.rnDeriv μ x ≠ 0}.indicator f) :
    ContinuousLinearMap.adjoint (rnDerivL2Isometry 𝕜 h).toContinuousLinearMap f = g := by
  refine ext_inner_left 𝕜 fun k ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← (rnDerivL2Isometry 𝕜 h).inner_map_map k g,
    LinearIsometry.coe_toContinuousLinearMap, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg, coeFn_rnDerivL2Isometry 𝕜 h k] with x hx hk
  by_cases h0 : ν.rnDeriv μ x = 0
  · simp [hx, hk, h0]
  · rw [hx, Set.indicator_of_mem (by exact h0)]

variable [CompleteSpace E]

/-- **The adjoint divides by `√(dν/dμ)`**, `ν`-almost everywhere. -/
theorem coeFn_adjoint_rnDerivL2Isometry (h : ν ≪ μ) (f : Lp E 2 μ) :
    ContinuousLinearMap.adjoint (rnDerivL2Isometry 𝕜 h).toContinuousLinearMap f =ᵐ[ν]
      fun x ↦ (√(ν.rnDeriv μ x).toReal)⁻¹ • f x := by
  obtain ⟨g, hg, hgf⟩ := exists_rnDerivL2Isometry_eq_indicator 𝕜 h f
  rw [adjoint_rnDerivL2Isometry_eq 𝕜 h hgf]
  exact hg

/-- **The range projection.** For `U = rnDerivL2Isometry 𝕜 h`, the projection `U U†` is
multiplication by the indicator of the set where `dν/dμ` does not vanish. -/
theorem coeFn_rnDerivL2Isometry_adjoint_apply (h : ν ≪ μ) (f : Lp E 2 μ) :
    rnDerivL2Isometry 𝕜 h
        (ContinuousLinearMap.adjoint (rnDerivL2Isometry 𝕜 h).toContinuousLinearMap f) =ᵐ[μ]
      {x | ν.rnDeriv μ x ≠ 0}.indicator f := by
  obtain ⟨g, -, hgf⟩ := exists_rnDerivL2Isometry_eq_indicator 𝕜 h f
  rw [adjoint_rnDerivL2Isometry_eq 𝕜 h hgf]
  exact hgf

/-- For mutually absolutely continuous measures the isometry is onto. -/
theorem rnDerivL2Isometry_surjective [SigmaFinite μ] (h : ν ≪ μ) (h' : μ ≪ ν) :
    Function.Surjective (rnDerivL2Isometry (E := E) 𝕜 h) := fun f ↦
  ⟨_, Lp.ext <| (coeFn_rnDerivL2Isometry_adjoint_apply 𝕜 h f).trans <| by
    filter_upwards [Measure.rnDeriv_pos' h'] with x hx
    exact Set.indicator_of_mem hx.ne' _⟩

/-- **The unitary of two equivalent measures.** For σ-finite `ν ≪ μ` with `μ ≪ ν`, multiplication
by `√(dν/dμ)` is a linear isometric equivalence `L²(ν; E) ≃ L²(μ; E)`. -/
def rnDerivL2IsometryEquiv [SigmaFinite μ] (h : ν ≪ μ) (h' : μ ≪ ν) :
    Lp E 2 ν ≃ₗᵢ[𝕜] Lp E 2 μ :=
  .ofSurjective (rnDerivL2Isometry 𝕜 h) (rnDerivL2Isometry_surjective 𝕜 h h')

@[simp]
theorem rnDerivL2IsometryEquiv_apply [SigmaFinite μ] (h : ν ≪ μ) (h' : μ ≪ ν) (g : Lp E 2 ν) :
    rnDerivL2IsometryEquiv 𝕜 h h' g = rnDerivL2Isometry 𝕜 h g := by
  rw [rnDerivL2IsometryEquiv, LinearIsometryEquiv.coe_ofSurjective]

end Adjoint

end TauCeti
