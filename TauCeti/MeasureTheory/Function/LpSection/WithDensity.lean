/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.MeasureTheory.Function.LpSection.Dense

/-!
# Changing the density of `L²` sections by a smooth weight

Let `E` be a smooth complex vector bundle with Hermitian fibres over a compact manifold, let `μ` be
a finite measure on the base, and let `g` be a nowhere vanishing complex smooth function, that is
a unit of the ring of complex smooth functions. For the measure `ν = |g|² μ`, multiplication by
`g` is a unitary

`L²(E, ν) ≃ L²(E, μ)`, `u ↦ g u`

(`TauCeti.LpSection.smulWithDensityEquiv`), since `∫ ‖g u‖² dμ = ∫ ‖u‖² |g|² dμ = ∫ ‖u‖² dν`. It is
built from its action on smooth sections (`TauCeti.LpSection.smulWithDensityEquiv_toLp`), which are
dense in both spaces, and its inverse is multiplication by `g⁻¹`
(`TauCeti.LpSection.smulWithDensityEquiv_symm_toLp`).

Any two measures with smooth positive densities differ by a smooth positive weight `w`
(`TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity`), and `g = √w` then identifies their
`L²` spaces of sections isometrically. This is how an operator that is self-adjoint for one density
is compared with operators on the `L²` space of another. For scalar functions, with an arbitrary
almost everywhere positive weight, the same isometry is `TauCeti.weightL2Isometry`.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace TauCeti.LpSection

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold I ∞ B] [T2Space B] [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B]
  [BorelSpace B] {μ ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
  [ContMDiffVectorBundle ∞ F E I] [ContinuousFiberNorm F E]

omit [FiniteDimensional ℝ EB] [IsManifold I ∞ B] [FiniteDimensional ℂ F]
  [ContMDiffVectorBundle ∞ F E I] in
/-- Multiplication by a smooth function `g` takes `L²` norms for `|g|² μ` to `L²` norms for `μ` on
smooth sections: `‖g u‖_{L²(μ)} = ‖u‖_{L²(|g|² μ)}`. -/
private theorem norm_toLp_smul (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯)
    (hν : ν = μ.withDensity fun x ↦ ENNReal.ofReal (‖g x‖ ^ 2)) (u : Cₛ^∞⟮I; F, E⟯) :
    ‖ContMDiffSection.toLp 2 μ (g • u)‖ = ‖ContMDiffSection.toLp 2 ν u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hw : Measurable fun x ↦ ENNReal.ofReal (‖g x‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.comp g.contMDiff.continuous).pow 2).measurable
  have hμu : ∫ x, ‖ContMDiffSection.toLp 2 μ (g • u) x‖ ^ 2 ∂μ = ∫ x, ‖(g • u) x‖ ^ 2 ∂μ :=
    integral_congr_ae ((ContMDiffSection.coeFn_toLp 2 μ (g • u)).mono fun _ hx ↦
      congrArg (‖·‖ ^ 2) hx)
  have hνu : ∫ x, ‖ContMDiffSection.toLp 2 ν u x‖ ^ 2 ∂ν = ∫ x, ‖u x‖ ^ 2 ∂ν :=
    integral_congr_ae ((ContMDiffSection.coeFn_toLp 2 ν u).mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx)
  rw [norm_sq_eq_integral, norm_sq_eq_integral, hμu, hνu, hν,
    integral_withDensity_eq_integral_toReal_smul hw (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ContMDiffSection.smul_apply_of_normedAlgebra, norm_smul,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_pow]

/-- Multiplication of smooth sections by a unit `g` of the ring of complex smooth functions, as a
linear equivalence with inverse the multiplication by `g⁻¹`. -/
private def smulLinearEquiv (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
    Cₛ^∞⟮I; F, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮I; F, E⟯ where
  toFun u := (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) • u
  invFun u := ((g⁻¹ : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯ˣ) : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) • u
  map_add' := smul_add _
  map_smul' c u := (smul_comm c _ u).symm
  left_inv u := by simp only [smul_smul, Units.inv_mul, one_smul]
  right_inv u := by simp only [smul_smul, Units.mul_inv, one_smul]

/-- **Multiplication by a smooth weight as a unitary.** For a unit `g` of the ring of complex
smooth functions on a compact manifold and the measure `ν = |g|² μ`, multiplication by `g` is a
linear isometric equivalence `L²(E, ν) ≃ L²(E, μ)` of the `L²` spaces of sections of a Hermitian
bundle `E`. On smooth sections it is `u ↦ g u` (`TauCeti.LpSection.smulWithDensityEquiv_toLp`), and
its inverse is multiplication by `g⁻¹` (`TauCeti.LpSection.smulWithDensityEquiv_symm_toLp`). -/
def smulWithDensityEquiv (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯ˣ)
    (hν : ν = μ.withDensity fun x ↦ ENNReal.ofReal (‖(g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) x‖ ^ 2)) :
    LpSection ℂ F E 2 ν ≃ₗᵢ[ℂ] LpSection ℂ F E 2 μ :=
  (smulLinearEquiv g).extendOfIsometry
    (ContMDiffSection.toLp 2 ν) (ContMDiffSection.toLp 2 μ)
    (ContMDiffSection.denseRange_toLp 2 ν ENNReal.ofNat_ne_top)
    (ContMDiffSection.denseRange_toLp 2 μ ENNReal.ofNat_ne_top)
    fun u ↦ norm_toLp_smul (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) hν u

variable (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯ˣ)
  (hν : ν = μ.withDensity fun x ↦ ENNReal.ofReal (‖(g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) x‖ ^ 2))

/-- On the class of a smooth section `u`, `TauCeti.LpSection.smulWithDensityEquiv` is the class of
`g u`. -/
@[simp]
theorem smulWithDensityEquiv_toLp (u : Cₛ^∞⟮I; F, E⟯) :
    smulWithDensityEquiv g hν (ContMDiffSection.toLp 2 ν u) =
      ContMDiffSection.toLp 2 μ ((g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) • u) :=
  LinearEquiv.extendOfIsometry_eq (smulLinearEquiv g) _ _ _ _ _ u

/-- The inverse of `TauCeti.LpSection.smulWithDensityEquiv` is multiplication by `g⁻¹`: on the
class of a smooth section `u`, it is the class of `g⁻¹ u`. -/
@[simp]
theorem smulWithDensityEquiv_symm_toLp (u : Cₛ^∞⟮I; F, E⟯) :
    (smulWithDensityEquiv g hν).symm (ContMDiffSection.toLp 2 μ u) =
      ContMDiffSection.toLp 2 ν (((g⁻¹ : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯ˣ) : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) • u) :=
  LinearEquiv.extendOfIsometry_symm_eq (smulLinearEquiv g) _ _ _ _ _ u

end TauCeti.LpSection
