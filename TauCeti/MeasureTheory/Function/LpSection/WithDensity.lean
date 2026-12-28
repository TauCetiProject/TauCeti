/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.MeasureTheory.Function.LpSection.Dense
public import TauCeti.MeasureTheory.Function.LpSection.DensityChange

/-!
# Changing the density of `L²` sections by a smooth weight

Let `E` be a smooth complex vector bundle with Hermitian fibres over a compact manifold, let `μ` be
a finite measure on the base, and let `g` be a nowhere vanishing complex smooth function, that is
a unit of the ring of complex smooth functions. For the measure `ν = |g|² μ`, multiplication by
`g` is a unitary

`L²(E, ν) ≃ L²(E, μ)`, `u ↦ g u`

(`TauCeti.LpSection.smulWithDensityEquiv`), since `∫ ‖g u‖² dμ = ∫ ‖u‖² |g|² dμ = ∫ ‖u‖² dν`. It
takes smooth sections to smooth sections (`TauCeti.LpSection.smulWithDensityEquiv_toLp`), and so
does its inverse, multiplication by `g⁻¹` (`TauCeti.LpSection.smulWithDensityEquiv_symm_toLp`). It
is the case of a smooth multiplier of the unitary `TauCeti.LpSection.aeSMulWithDensityEquiv` of a
measurable, almost everywhere nonzero one.

The same norm computation holds for smooth sections `u`, `v` of two Hermitian bundles with
`‖v‖² = w ‖u‖²` pointwise and `ν = w μ`
(`TauCeti.LpSection.norm_toLp_eq_norm_toLp_of_norm_sq_eq`), so it also compares two Hermitian
metrics on the same bundle.

Any two measures with smooth positive densities differ by a smooth positive weight `w`
(`TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity`), and `g = √w` then identifies their
`L²` spaces of sections isometrically. This is how an operator that is self-adjoint for one density
is compared with operators on the `L²` space of another.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace TauCeti.LpSection

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [T2Space B] [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B]
  [BorelSpace B] {μ ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E]

section NormSq

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℂ (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [VectorBundle ℂ F' E'] [ContinuousFiberNorm F' E']

/-- **`L²` norms for a density and a change of fibre metric.** Let `u` and `v` be smooth sections of
two Hermitian bundles over `B`. If `‖v x‖² = w x ‖u x‖²` for a nonnegative measurable function `w`,
the norm of `v` in `L²(μ)` is the norm of `u` in `L²(w μ)`. -/
theorem norm_toLp_eq_norm_toLp_of_norm_sq_eq {w : B → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    (hν : ν = μ.withDensity fun x ↦ ENNReal.ofReal (w x)) {u : Cₛ^∞⟮I; F, E⟯}
    {v : Cₛ^∞⟮I; F', E'⟯} (huv : ∀ x, ‖v x‖ ^ 2 = w x * ‖u x‖ ^ 2) :
    ‖ContMDiffSection.toLp 2 μ v‖ = ‖ContMDiffSection.toLp 2 ν u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hμv : ∫ x, ‖ContMDiffSection.toLp 2 μ v x‖ ^ 2 ∂μ = ∫ x, ‖v x‖ ^ 2 ∂μ :=
    integral_congr_ae ((ContMDiffSection.coeFn_toLp 2 μ v).mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx)
  have hνu : ∫ x, ‖ContMDiffSection.toLp 2 ν u x‖ ^ 2 ∂ν = ∫ x, ‖u x‖ ^ 2 ∂ν :=
    integral_congr_ae ((ContMDiffSection.coeFn_toLp 2 ν u).mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx)
  rw [norm_sq_eq_integral, norm_sq_eq_integral, hμv, hνu, hν,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [huv, ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul]

end NormSq

omit [T2Space B] [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] in
/-- A unit of the ring of complex smooth functions vanishes nowhere. -/
private theorem unit_apply_ne_zero (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯ˣ) (x : B) :
    (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) x ≠ 0 := by
  have h := DFunLike.congr_fun g.mul_inv x
  rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_one, Pi.one_apply] at h
  exact left_ne_zero_of_mul_eq_one h

/-- **Multiplication by a smooth weight as a unitary.** For a unit `g` of the ring of complex
smooth functions on a compact manifold and the measure `ν = |g|² μ`, multiplication by `g` is a
linear isometric equivalence `L²(E, ν) ≃ L²(E, μ)` of the `L²` spaces of sections of a Hermitian
bundle `E`. On smooth sections it is `u ↦ g u` (`TauCeti.LpSection.smulWithDensityEquiv_toLp`), and
its inverse is multiplication by `g⁻¹` (`TauCeti.LpSection.smulWithDensityEquiv_symm_toLp`). -/
def smulWithDensityEquiv (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯ˣ)
    (hν : ν = μ.withDensity fun x ↦ ENNReal.ofReal (‖(g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) x‖ ^ 2)) :
    LpSection ℂ F E 2 ν ≃ₗᵢ[ℂ] LpSection ℂ F E 2 μ :=
  -- CHECK: the fibres carry inner products here and only norms in `aeSMulWithDensityEquiv`, so the
  -- norm of `L²` built from the inner product has to unify with the one built from the norm.
  aeSMulWithDensityEquiv
    (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯).contMDiff.continuous.aestronglyMeasurable
    (.of_forall (unit_apply_ne_zero g)) hν

variable (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯ˣ)
  (hν : ν = μ.withDensity fun x ↦ ENNReal.ofReal (‖(g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) x‖ ^ 2))

/-- On the class of a smooth section `u`, `TauCeti.LpSection.smulWithDensityEquiv` is the class of
`g u`. -/
@[simp]
theorem smulWithDensityEquiv_toLp (u : Cₛ^∞⟮I; F, E⟯) :
    smulWithDensityEquiv g hν (ContMDiffSection.toLp 2 ν u) =
      ContMDiffSection.toLp 2 μ ((g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) • u) := by
  have hg : AEStronglyMeasurable (⇑(g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯)) μ :=
    (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯).contMDiff.continuous.aestronglyMeasurable
  have hg₀ : ∀ᵐ x ∂μ, (g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) x ≠ 0 := .of_forall (unit_apply_ne_zero g)
  refine (ext_iff _ _).2 ?_
  filter_upwards [coeFn_aeSMulWithDensityEquiv hg hg₀ hν (ContMDiffSection.toLp 2 ν u),
    (ContMDiffSection.coeFn_toLp 2 ν u).filter_mono
      (absolutelyContinuous_of_eq_withDensity_norm_sq hg hg₀ hν).ae_le,
    ContMDiffSection.coeFn_toLp 2 μ ((g : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) • u)] with x h₁ h₂ h₃
  -- `smulWithDensityEquiv g hν` is `aeSMulWithDensityEquiv` for the multiplier `g`.
  refine h₁.trans ?_
  rw [h₂, h₃, ContMDiffSection.smul_apply_of_normedAlgebra]

/-- The inverse of `TauCeti.LpSection.smulWithDensityEquiv` is multiplication by `g⁻¹`: on the
class of a smooth section `u`, it is the class of `g⁻¹ u`. -/
@[simp]
theorem smulWithDensityEquiv_symm_toLp (u : Cₛ^∞⟮I; F, E⟯) :
    (smulWithDensityEquiv g hν).symm (ContMDiffSection.toLp 2 μ u) =
      ContMDiffSection.toLp 2 ν (((g⁻¹ : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯ˣ) : C^∞⟮I, B; 𝓘(ℝ, ℂ), ℂ⟯) • u) := by
  rw [LinearIsometryEquiv.symm_apply_eq, smulWithDensityEquiv_toLp, smul_smul, g.mul_inv,
    one_smul]

end TauCeti.LpSection
