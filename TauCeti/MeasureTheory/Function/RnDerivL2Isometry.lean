/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# The isometry `L²(ν) → L²(μ)` of an absolutely continuous measure

Let `ν ≪ μ` with `ν` σ-finite, and let `h = dν/dμ` be the density. Multiplication by `√h` is a
linear isometry `U : L²(ν; E) → L²(μ; E)` (`TauCeti.rnDerivL2Isometry`). Its adjoint divides by `√h`
on the set where `h ≠ 0`, which carries `ν` (`TauCeti.coeFn_adjoint_rnDerivL2Isometry`), and
`U U†` is multiplication by the indicator of that set
(`TauCeti.coeFn_rnDerivL2Isometry_apply_adjoint_apply`). The density may vanish, so the range may
be a proper subspace. If `μ ≪ ν` as well, `U` is unitary (`TauCeti.rnDerivL2IsometryEquiv`): it is
the equivalence `TauCeti.weightL2Isometry` for the weight `h`, which is then positive.

The isometry commutes with the star operation (`TauCeti.star_rnDerivL2Isometry`), and the isometry
of a product measure acts on a product `f ⊗ g` factor by factor
(`TauCeti.rnDerivL2Isometry_prodMul`).

## Main declarations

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
  [SigmaFinite ν] [ν.HaveLebesgueDecomposition μ] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [SMulCommClass ℝ 𝕜 E]

/-- **The isometry of an absolutely continuous measure.** For `ν ≪ μ`, multiplication by the
square root of the density `dν/dμ` is a linear isometry `L²(ν; E) → L²(μ; E)`. -/
def rnDerivL2Isometry (h : ν ≪ μ) : Lp E 2 ν →ₗᵢ[𝕜] Lp E 2 μ where
  toFun g := ((Measure.memLp_two_sqrt_toReal_rnDeriv_smul_iff h).2 (Lp.memLp g)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    refine (h.sqrt_toReal_rnDeriv_smul_ae_eq (Lp.coeFn_add f g)).trans (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, smul_add]
  map_smul' c g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    refine (h.sqrt_toReal_rnDeriv_smul_ae_eq (Lp.coeFn_smul c g)).trans (.of_forall fun x ↦ ?_)
    exact smul_comm _ c (g x)
  norm_map' g :=
    (Lp.norm_toLp _ ((Measure.memLp_two_sqrt_toReal_rnDeriv_smul_iff h).2 (Lp.memLp g))).trans <| by
      rw [Lp.norm_def, Measure.eLpNorm_sqrt_toReal_rnDeriv_smul h]

/-- The isometry `L²(ν; E) → L²(μ; E)` is multiplication by `√(dν/dμ)`. -/
theorem coeFn_rnDerivL2Isometry (h : ν ≪ μ) (g : Lp E 2 ν) :
    rnDerivL2Isometry 𝕜 h g =ᵐ[μ] fun x ↦ √(ν.rnDeriv μ x).toReal • g x :=
  ((Measure.memLp_two_sqrt_toReal_rnDeriv_smul_iff h).2 (Lp.memLp g)).coeFn_toLp

/-- The isometry `L²(ν; E) → L²(μ; E)` commutes with the star operation, as `√(dν/dμ)` is real. -/
@[simp]
theorem star_rnDerivL2Isometry [StarAddMonoid E] [NormedStarGroup E] [StarModule ℝ E] (h : ν ≪ μ)
    (g : Lp E 2 ν) : star (rnDerivL2Isometry 𝕜 h g) = rnDerivL2Isometry 𝕜 h (star g) := by
  refine Lp.ext ((Lp.coeFn_star _).trans ?_)
  filter_upwards [coeFn_rnDerivL2Isometry 𝕜 h g, (coeFn_rnDerivL2Isometry 𝕜 h (star g)).trans
    (h.sqrt_toReal_rnDeriv_smul_ae_eq (Lp.coeFn_star g))] with x hx hx'
  rw [Pi.star_apply, hx, hx', Pi.star_apply, star_smul, star_trivial]

section Equiv

variable [SigmaFinite μ]

/-- **The unitary of two equivalent measures.** For σ-finite `ν ≪ μ` with `μ ≪ ν`, multiplication
by `√(dν/dμ)` is a linear isometric equivalence `L²(ν; E) ≃ L²(μ; E)`. It is
`TauCeti.weightL2Isometry` for the weight `dν/dμ`. -/
def rnDerivL2IsometryEquiv (h : ν ≪ μ) (h' : μ ≪ ν) : Lp E 2 ν ≃ₗᵢ[𝕜] Lp E 2 μ :=
  (castLpₗᵢ ((Measure.withDensity_rnDeriv_eq ν μ h).symm.trans
      (withDensity_congr_ae (Measure.ofReal_toReal_rnDeriv ν μ).symm))).trans
    (weightL2Isometry 𝕜 μ (fun x ↦ (ν.rnDeriv μ x).toReal)
      (Measure.toReal_rnDeriv_pos' h')
      (Measure.measurable_rnDeriv ν μ).ennreal_toReal.aemeasurable)

/-- As a map, the unitary of two equivalent measures is `TauCeti.rnDerivL2Isometry`. -/
@[simp]
theorem rnDerivL2IsometryEquiv_apply (h : ν ≪ μ) (h' : μ ≪ ν) (g : Lp E 2 ν) :
    rnDerivL2IsometryEquiv 𝕜 h h' g = rnDerivL2Isometry 𝕜 h g := by
  refine Lp.ext ?_
  rw [rnDerivL2IsometryEquiv, LinearIsometryEquiv.trans_apply]
  refine (coeFn_weightL2Isometry 𝕜 μ _ _ _ _).trans ?_
  filter_upwards [coeFn_rnDerivL2Isometry 𝕜 h g] with x hx
  rw [hx, coeFn_castLpₗᵢ]

/-- The inverse of the unitary of two equivalent measures divides by `√(dν/dμ)`. -/
theorem coeFn_rnDerivL2IsometryEquiv_symm (h : ν ≪ μ) (h' : μ ≪ ν) (f : Lp E 2 μ) :
    (rnDerivL2IsometryEquiv 𝕜 h h').symm f =ᵐ[μ]
      fun x ↦ (√(ν.rnDeriv μ x).toReal)⁻¹ • f x := by
  rw [rnDerivL2IsometryEquiv, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    castLpₗᵢ_symm]
  exact (Filter.EventuallyEq.of_eq (funext (coeFn_castLpₗᵢ _ _))).trans
    (coeFn_weightL2Isometry_symm 𝕜 μ _ _ _ f)

end Equiv

end Isometry

section Product

variable {α β A : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ₁ ν₁ : Measure α}
  {μ₂ ν₂ : Measure β} [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂]
  [NonUnitalNormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 A] [IsBoundedSMul 𝕜 A] [SMulCommClass ℝ 𝕜 A]

/-- The isometry of a product measure acts on a product vector factor by factor: if `U₁`, `U₂` and
`U` are the isometries of `ν₁ ≪ μ₁`, `ν₂ ≪ μ₂` and `ν₁ ⊗ ν₂ ≪ μ₁ ⊗ μ₂`, then
`U (f ⊗ g) = U₁ f ⊗ U₂ g`. -/
@[simp]
theorem rnDerivL2Isometry_prodMul (h₁ : ν₁ ≪ μ₁) (h₂ : ν₂ ≪ μ₂) (f : Lp A 2 ν₁) (g : Lp A 2 ν₂) :
    rnDerivL2Isometry 𝕜 (h₁.prod h₂) (Lp.prodMul f g) =
      Lp.prodMul (rnDerivL2Isometry 𝕜 h₁ f) (rnDerivL2Isometry 𝕜 h₂ g) := by
  refine Lp.ext ?_
  filter_upwards [(coeFn_rnDerivL2Isometry 𝕜 (h₁.prod h₂) (Lp.prodMul f g)).trans
      ((h₁.prod h₂).sqrt_toReal_rnDeriv_smul_ae_eq (Lp.coeFn_prodMul f g)),
    Measure.rnDeriv_prod_ae_eq h₁ h₂,
    Lp.coeFn_prodMul (rnDerivL2Isometry 𝕜 h₁ f) (rnDerivL2Isometry 𝕜 h₂ g),
    Measure.quasiMeasurePreserving_fst.ae (coeFn_rnDerivL2Isometry 𝕜 h₁ f),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_rnDerivL2Isometry 𝕜 h₂ g)] with z hz hd hz' hf hg
  rw [hz, hz', hf, hg, hd, ENNReal.toReal_mul, Real.sqrt_mul ENNReal.toReal_nonneg,
    smul_mul_smul_comm]

end Product

section Adjoint

variable {α E : Type*} {mα : MeasurableSpace α} {μ ν : Measure α} [SigmaFinite ν]
  [ν.HaveLebesgueDecomposition μ] (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Division by `√(dν/dμ)` maps `L²(μ; E)` into `L²(ν; E)`, and multiplying back gives the
restriction to the set where the density does not vanish. -/
private theorem exists_rnDerivL2Isometry_eq_indicator (h : ν ≪ μ) (f : Lp E 2 μ) :
    ∃ g : Lp E 2 ν, g =ᵐ[ν] (fun x ↦ (√(ν.rnDeriv μ x).toReal)⁻¹ • f x) ∧
      rnDerivL2Isometry 𝕜 h g =ᵐ[μ] {x | ν.rnDeriv μ x ≠ 0}.indicator f := by
  have hind : (fun x ↦ √(ν.rnDeriv μ x).toReal • (√(ν.rnDeriv μ x).toReal)⁻¹ • f x) =ᵐ[μ]
      {x | ν.rnDeriv μ x ≠ 0}.indicator f := by
    filter_upwards [Measure.ae_sqrt_toReal_rnDeriv_eq_zero_iff ν μ] with x hx
    by_cases h0 : ν.rnDeriv μ x = 0
    · simp [h0]
    · rw [Set.indicator_of_mem (by exact h0), smul_inv_smul₀ (mt hx.1 h0)]
  have hmem : MemLp (fun x ↦ (√(ν.rnDeriv μ x).toReal)⁻¹ • f x) 2 ν :=
    (Measure.memLp_two_sqrt_toReal_rnDeriv_smul_iff h).1 <| .ae_eq hind.symm <|
      (Lp.memLp f).indicator
        (Measure.measurable_rnDeriv ν μ (measurableSet_singleton 0).compl).nullMeasurableSet
  exact ⟨hmem.toLp _, hmem.coeFn_toLp, (coeFn_rnDerivL2Isometry 𝕜 h _).trans <|
    (h.sqrt_toReal_rnDeriv_smul_ae_eq hmem.coeFn_toLp).trans hind⟩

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
theorem coeFn_rnDerivL2Isometry_apply_adjoint_apply (h : ν ≪ μ) (f : Lp E 2 μ) :
    rnDerivL2Isometry 𝕜 h
        (ContinuousLinearMap.adjoint (rnDerivL2Isometry 𝕜 h).toContinuousLinearMap f) =ᵐ[μ]
      {x | ν.rnDeriv μ x ≠ 0}.indicator f := by
  obtain ⟨g, -, hgf⟩ := exists_rnDerivL2Isometry_eq_indicator 𝕜 h f
  rw [adjoint_rnDerivL2Isometry_eq 𝕜 h hgf]
  exact hgf

end Adjoint

end TauCeti
