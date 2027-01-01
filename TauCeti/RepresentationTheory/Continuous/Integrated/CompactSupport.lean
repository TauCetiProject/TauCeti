/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
public import TauCeti.MeasureTheory.Group.Convolution.Basic
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.VonNeumannAlgebra.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Orbit
import TauCeti.MeasureTheory.Integral.CompactlySupported

/-!
# Compactly supported functions acting on a Banach representation

Let `π` be a strongly continuous representation of a topological monoid `G` on a Banach space `V`
(every orbit `g ↦ π g v` is continuous) and `μ` a measure on `G` that is finite on compact sets. A
continuous function `f` with compact support acts on `V` by the **integrated operator**

`π(f) v = ∫ g, f g • π g v ∂μ`,

a bounded operator, linear in `f`. The representation need not be bounded: by the Banach–Steinhaus
theorem the operators `π g` are uniformly bounded for `g` in the support of `f`. If `G` is a
topological group and `μ` is left invariant, then `f ↦ π(f)` turns convolution into composition. If
`π` is a unitary representation of a group and `μ` is inversion invariant, then `π(f)` has the
adjoint `π(f^*)` with `f^* g = conj (f g⁻¹)`.

For integrable functions and uniformly bounded representations of additive monoids the analogous
operator is `ContRepresentation.integratedOperatorL1`.

## Main definitions

* `ContRepresentation.integratedOperatorCc π hπ μ`: the integrated operator `f ↦ π(f)`, a linear
  map from `C_c(G, 𝕜)` to the bounded operators on `V`.

## Main results

* `ContRepresentation.integratedOperatorCc_apply`: `π(f) v = ∫ g, f g • π g v ∂μ`.
* `ContRepresentation.norm_integratedOperatorCc_le`: `‖π(f)‖ ≤ C * ∫ ‖f‖ dμ` when `‖π g‖ ≤ C` on
  the support of `f`.
* `ContRepresentation.exists_integratedOperatorCc_apply_ne_zero`: if `G` is locally
  compact and regular and `μ` is positive on nonempty open sets, no nonzero vector is annihilated by
  every `π(f)`.
* `ContRepresentation.comp_integratedOperatorCc`, `ContRepresentation.integratedOperatorCc_comp`:
  `π h ∘ π(f)` is the operator of a left translate of `f` if left translation by `h` preserves `μ`,
  and `π(f) ∘ π h` is that of a right translate if right translation by `h` preserves `μ`.
* `ContRepresentation.apply_integratedOperatorCc_eq_self`: `π h` fixes `π(f) v` if left translation
  by `h` preserves both `f` and `μ`.
* `ContRepresentation.integratedOperatorCc_eq_comp_of_mconvolution`: `π(f ⋆ f') = π(f) ∘ π(f')` for
  a topological group and a left-invariant measure.
* `ContRepresentation.IsUnitary.adjoint_integratedOperatorCc`: `π(f)† = π(f^*)` for a unitary
  representation and an inversion-invariant measure.
* `ContRepresentation.integratedOperatorCc_mem_adjoin_range`: on a Hilbert space, the operators
  `π(f)` lie in the von Neumann algebra that the operators `π g` generate.
* `ContIntertwiningMap.comp_integratedOperatorCc`: intertwining maps commute with the operators.
* `ContRepresentation.coe_integratedOperatorCc_subrepresentation`: on a closed invariant subspace,
  the integrated operator is the restriction of `π(f)`.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press (2016), §3.2.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped CompactlySupported InnerProductSpace

namespace ContRepresentation

section Monoid

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v) (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ]

include hπ in
/-- The integrand `g ↦ f g • π g v` of the integrated operator is integrable. -/
theorem integrable_compactlySupported_smul (f : C_c(G, 𝕜)) (v : V) :
    Integrable (fun g ↦ f g • π g v) μ :=
  (f.continuous.smul (hπ v)).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right

variable [NormedSpace ℝ V] [CompleteSpace V]

/-- The **integrated operator** of a strongly continuous representation on a Banach space: a
continuous function `f` with compact support acts by `π(f) v = ∫ g, f g • π g v ∂μ`. -/
def integratedOperatorCc : C_c(G, 𝕜) →ₗ[𝕜] V →L[𝕜] V where
  toFun f := orbitIntegralCLM (fun g ↦ f g • (π g : V →L[𝕜] V))
    (integrable_compactlySupported_smul π hπ μ f)
  map_add' f f' := by
    ext v
    simpa [add_smul] using integral_add (integrable_compactlySupported_smul π hπ μ f v)
      (integrable_compactlySupported_smul π hπ μ f' v)
  map_smul' c f := by
    ext v
    simpa [mul_smul] using integral_smul c fun g ↦ f g • π g v

/-- The integrated operator is integration of the orbit against the function. -/
theorem integratedOperatorCc_apply (f : C_c(G, 𝕜)) (v : V) :
    integratedOperatorCc π hπ μ f v = ∫ g, f g • π g v ∂μ :=
  orbitIntegralCLM_apply _ _ v

/-- `‖π(f)‖ ≤ C * ∫ ‖f‖ dμ` when `‖π g‖ ≤ C` on a set containing the support of `f`. -/
theorem norm_integratedOperatorCc_le (f : C_c(G, 𝕜)) {K : Set G} (hK : tsupport f ⊆ K) {C : ℝ}
    (hC : ∀ g ∈ K, ‖(π g : V →L[𝕜] V)‖ ≤ C) :
    ‖integratedOperatorCc π hπ μ f‖ ≤ C * ∫ g, ‖f g‖ ∂μ := by
  have hfC (g : G) : ‖f g • (π g : V →L[𝕜] V)‖ ≤ C * ‖f g‖ := by
    by_cases hg : g ∈ tsupport f
    · rw [norm_smul, mul_comm]
      gcongr
      exact hC g (hK hg)
    · simp [image_eq_zero_of_notMem_tsupport hg]
  rw [← integral_const_mul]
  exact norm_orbitIntegralCLM_le _ _
    ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.const_mul C)
    (.of_forall fun g ↦ (norm_nonneg _).trans (hfC g))
    fun v ↦ .of_forall fun g ↦ (f g • (π g : V →L[𝕜] V)).le_of_opNorm_le (hfC g) v

/-- On a trivial representation, `π(f) v = (∫ f dμ) • v`. -/
@[simp]
theorem integratedOperatorCc_trivial (h : ∀ v, Continuous fun g ↦ trivial 𝕜 G V g v)
    (f : C_c(G, 𝕜)) (v : V) :
    integratedOperatorCc (trivial 𝕜 G V) h μ f v = (∫ g, f g ∂μ) • v := by
  simp [integratedOperatorCc_apply, integral_smul_const]

/-- **Naturality.** Continuous intertwining maps commute with the integrated operators. -/
theorem _root_.ContIntertwiningMap.comp_integratedOperatorCc {W : Type*} [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] [NormedSpace ℝ W] [CompleteSpace W] {π : ContRepresentation 𝕜 G V}
    {σ : ContRepresentation 𝕜 G W} (T : π →ⁱL σ) (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hσ : ∀ w, Continuous fun g ↦ σ g w) (f : C_c(G, 𝕜)) :
    T.toContinuousLinearMap ∘L integratedOperatorCc π hπ μ f =
      integratedOperatorCc σ hσ μ f ∘L T.toContinuousLinearMap := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, integratedOperatorCc_apply]
  rw [← T.toContinuousLinearMap.integral_comp_comm
    (integrable_compactlySupported_smul π hπ μ f v)]
  simp [T.toContinuousLinearMap_apply, T.isIntertwining]

/-- **Nondegeneracy.** On a locally compact regular monoid with a measure that is positive on
nonempty open sets, no nonzero vector is annihilated by all the operators `π(f)`. -/
theorem exists_integratedOperatorCc_apply_ne_zero [RegularSpace G] [LocallyCompactSpace G]
    [μ.IsOpenPosMeasure] {v : V} (hv : v ≠ 0) :
    ∃ f : C_c(G, 𝕜), integratedOperatorCc π hπ μ f v ≠ 0 := by
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hv
  obtain ⟨f, hf⟩ := (φ.continuous.comp (hπ v)).exists_compactlySupported_integral_mul_ne_zero
    (μ := μ) (x₀ := 1) (by simpa using hφ)
  refine ⟨f, fun h ↦ hf ?_⟩
  have h0 := congrArg φ h
  rw [integratedOperatorCc_apply, ← φ.integral_comp_comm
    (integrable_compactlySupported_smul π hπ μ f v), map_zero] at h0
  simpa using h0

/-- **Invariant subspaces.** On a closed subspace `W` invariant under `π`, the integrated operator
of the subrepresentation is the restriction of `π(f)`. -/
@[simp]
theorem coe_integratedOperatorCc_subrepresentation {W : Submodule 𝕜 V} [CompleteSpace W]
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) (f : C_c(G, 𝕜)) (w : W) :
    (integratedOperatorCc (π.subrepresentation W hW) (continuous_subrepresentation_apply hπ) μ f w :
      V) = integratedOperatorCc π hπ μ f w := by
  let ι : π.subrepresentation W hW →ⁱL π :=
    π.subrepresentationInclusion ⟨W, fun g v ↦ hW g v⟩
  have hι (w : W) : ι w = w := π.subrepresentationInclusion_apply ⟨W, fun g v ↦ hW g v⟩ w
  simpa only [ContinuousLinearMap.comp_apply, ContIntertwiningMap.toContinuousLinearMap_apply, hι]
    using DFunLike.congr_fun
      (ι.comp_integratedOperatorCc μ (continuous_subrepresentation_apply hπ) hπ f) w

end Monoid

section Group

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  [CompleteSpace V] (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- **Left translation.** If left translation by `h` preserves `μ`, for instance if `μ` is left
invariant, then `π h ∘ π(f) = π(f')`, where `f' g = f (h⁻¹ * g)`. -/
theorem comp_integratedOperatorCc {h : G} (hμ : MeasurePreserving (h * ·) μ μ)
    {f f' : C_c(G, 𝕜)} (hf' : ∀ g, f' g = f (h⁻¹ * g)) :
    π h ∘L integratedOperatorCc π hπ μ f = integratedOperatorCc π hπ μ f' := by
  ext v
  rw [ContinuousLinearMap.comp_apply, integratedOperatorCc_apply, integratedOperatorCc_apply,
    ← (π h : V →L[𝕜] V).integral_comp_comm (integrable_compactlySupported_smul π hπ μ f v)]
  conv_rhs => rw [← hμ.map_eq]
  rw [integral_map hμ.aemeasurable
    (hμ.map_eq.symm ▸ (integrable_compactlySupported_smul π hπ μ f' v).aestronglyMeasurable)]
  simp [hf', mul_apply_eq_comp]

/-- If left translation by `h` preserves both `μ` and `f`, then `π h` fixes every vector
`π(f) v`. -/
theorem apply_integratedOperatorCc_eq_self {h : G} (hμ : MeasurePreserving (h * ·) μ μ)
    {f : C_c(G, 𝕜)} (hf : ∀ g, f (h * g) = f g) (v : V) :
    π h (integratedOperatorCc π hπ μ f v) = integratedOperatorCc π hπ μ f v := by
  have hf' (g : G) : f g = f (h⁻¹ * g) := by rw [← hf (h⁻¹ * g), mul_inv_cancel_left]
  rw [← ContinuousLinearMap.comp_apply, comp_integratedOperatorCc π hπ μ hμ hf']

/-- **Right translation.** If right translation by `h` preserves `μ`, for instance if `μ` is right
invariant, then `π(f) ∘ π h = π(f')`, where `f' g = f (g * h⁻¹)`. -/
theorem integratedOperatorCc_comp {h : G} (hμ : MeasurePreserving (· * h) μ μ)
    {f f' : C_c(G, 𝕜)} (hf' : ∀ g, f' g = f (g * h⁻¹)) :
    integratedOperatorCc π hπ μ f ∘L π h = integratedOperatorCc π hπ μ f' := by
  ext v
  rw [ContinuousLinearMap.comp_apply, integratedOperatorCc_apply, integratedOperatorCc_apply]
  conv_rhs => rw [← hμ.map_eq]
  rw [integral_map hμ.aemeasurable
    (hμ.map_eq.symm ▸ (integrable_compactlySupported_smul π hπ μ f' v).aestronglyMeasurable)]
  simp [hf', mul_apply_eq_comp]

/-- **Convolution acts by composition.** If `f` is the convolution `f₁ ⋆ₘ[μ] f₂` for a
left-invariant measure `μ`, then `π(f) = π(f₁) ∘ π(f₂)`. -/
theorem integratedOperatorCc_eq_comp_of_mconvolution [IsTopologicalGroup G] [MeasurableMul G]
    [μ.IsMulLeftInvariant] {f f₁ f₂ : C_c(G, 𝕜)} (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) :
    integratedOperatorCc π hπ μ f =
      integratedOperatorCc π hπ μ f₁ ∘L integratedOperatorCc π hπ μ f₂ := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, integratedOperatorCc_apply, hf]
  rw [integral_mconvolution_smul_of_hasCompactSupport (map_continuous f₁)
    f₁.hasCompactSupport (map_continuous f₂) f₂.hasCompactSupport (hπ v)]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [← (π g : V →L[𝕜] V).integral_comp_comm (integrable_compactlySupported_smul π hπ μ f₂ v)]
  simp only [map_mul, mul_apply_eq_comp, map_smul]

end Group

section Unitary

variable {𝕜 G V : Type*} [RCLike 𝕜] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V]
  [CompleteSpace V] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- The matrix coefficients of the integrated operator are the integrals of the matrix coefficients
of the representation: `⟪w, π(f) v⟫ = ∫ g, f g * ⟪w, π g v⟫ ∂μ`. -/
theorem inner_integratedOperatorCc_apply [Monoid G] (π : ContRepresentation 𝕜 G V)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (f : C_c(G, 𝕜)) (w v : V) :
    ⟪w, integratedOperatorCc π hπ μ f v⟫_𝕜 = ∫ g, f g * ⟪w, π g v⟫_𝕜 ∂μ := by
  rw [integratedOperatorCc_apply,
    ← integral_inner (integrable_compactlySupported_smul π hπ μ f v)]
  simp only [inner_smul_right]

/-- **The adjoint of an integrated operator.** For a unitary representation and an
inversion-invariant measure, `π(f)† = π(f')`, where `f' g = conj (f g⁻¹)`. -/
theorem IsUnitary.adjoint_integratedOperatorCc [Group G] [MeasurableInv G] [μ.IsInvInvariant]
    {π : ContRepresentation 𝕜 G V} (hu : IsUnitary π) (hπ : ∀ v, Continuous fun g ↦ π g v)
    {f f' : C_c(G, 𝕜)} (hf' : ∀ g, f' g = starRingEnd 𝕜 (f g⁻¹)) :
    ContinuousLinearMap.adjoint (integratedOperatorCc π hπ μ f) =
      integratedOperatorCc π hπ μ f' := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun w v ↦ ?_).symm
  rw [← inner_conj_symm, inner_integratedOperatorCc_apply, inner_integratedOperatorCc_apply,
    ← integral_conj, ← integral_inv_eq_self (fun g ↦ f g * ⟪w, π g v⟫_𝕜)]
  simp [hf', hu.inner_map_left]

/-- The integrated operators of a representation on a Hilbert space lie in the von Neumann algebra
that its operators generate. -/
theorem integratedOperatorCc_mem_adjoin_range {G V : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (π : ContRepresentation ℂ G V) (hπ : ∀ v, Continuous fun g ↦ π g v)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : C_c(G, ℂ)) :
    integratedOperatorCc π hπ μ f ∈ VonNeumannAlgebra.adjoin (Set.range π) :=
  -- By definition, `integratedOperatorCc` is an `orbitIntegralCLM`.
  VonNeumannAlgebra.orbitIntegralCLM_mem _ _ (integrable_compactlySupported_smul π hπ μ f)
    (.of_forall fun g ↦ SMulMemClass.smul_mem _ (VonNeumannAlgebra.subset_adjoin _ ⟨g, rfl⟩))

end Unitary

end ContRepresentation
