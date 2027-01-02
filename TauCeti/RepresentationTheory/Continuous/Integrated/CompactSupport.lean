/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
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
import TauCeti.MeasureTheory.Integral.PeakFunction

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
* `ContRepresentation.map_eq_zero_of_forall_map_integratedOperatorCc_apply_eq_zero`,
  `ContRepresentation.exists_integratedOperatorCc_apply_ne_zero`: if `G` is locally compact and
  regular and `μ` is positive on nonempty open sets, a bounded operator that kills every `π(f) v`
  kills `v`. In particular no nonzero vector is annihilated by every `π(f)`.
* `ContRepresentation.integratedOperatorCc_eq_comp_of_prod`: for a representation of `G × H`, a
  product of a function on `G` and a function on `H` acts by the composition of their operators.
* `ContRepresentation.comp_integratedOperatorCc`, `ContRepresentation.integratedOperatorCc_comp`:
  `π h ∘ π(f)` is the operator of a left translate of `f` if left translation by `h` preserves `μ`,
  and `π(f) ∘ π h` is that of a right translate if right translation by `h` preserves `μ`.
* `ContRepresentation.apply_integratedOperatorCc_eq_self`: `π h` fixes `π(f) v` if left translation
  by `h` preserves both `f` and `μ`.
* `ContRepresentation.integratedOperatorCc_eq_comp_of_mconvolution`: `π(f ⋆ f') = π(f) ∘ π(f')` for
  a topological group and a left-invariant measure.
* `ContRepresentation.continuous_comp_integratedOperatorCc`: `h ↦ π h ∘ π(f)` is continuous in the
  operator norm for a left-invariant measure.
* `ContRepresentation.isCompactOperator_integratedOperatorCc_of_forall_nhds`: if `π(f)` is compact
  for some nonzero `f ≥ 0` supported in each neighbourhood of `1`, formed with a measure that is
  positive on nonempty open sets, then it is compact for every `f`, formed with any left-invariant
  measure.
* `ContRepresentation.IsUnitary.adjoint_integratedOperatorCc`: `π(f)† = π(f^*)` for a unitary
  representation and an inversion-invariant measure.
* `ContRepresentation.integratedOperatorCc_mem`,
  `ContRepresentation.integratedOperatorCc_mem_adjoin_range`:
  on a Hilbert space, `π(f)` lies in every von Neumann algebra that contains the operators `π g`, in
  particular in the one that they generate.
* `ContIntertwiningMap.comp_integratedOperatorCc`: intertwining maps commute with the operators.
* `ContRepresentation.integratedOperatorCc_restrict`: compatibility with restriction along a
  measure-preserving continuous homomorphism.
* `ContRepresentation.integratedOperatorCc_eq_haarScalarFactor_smul`: two left invariant measures
  give the same operators up to the scalar factor between them.
* `ContRepresentation.isCompactOperator_integratedOperatorCc_restrict`: if all operators `π(f)` are
  compact, then so are those of the representation of an isomorphic group.
* `ContRepresentation.coe_integratedOperatorCc_subrepresentation`: on a closed invariant subspace,
  the integrated operator is the restriction of `π(f)`.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press (2016), §3.2.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti Topology
open scoped CompactlySupported InnerProductSpace Pointwise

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
nonempty open sets, a bounded operator `T` that kills all the vectors `π(f) v` kills `v`. -/
theorem map_eq_zero_of_forall_map_integratedOperatorCc_apply_eq_zero [RegularSpace G]
    [LocallyCompactSpace G] [μ.IsOpenPosMeasure] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] (T : V →L[𝕜] W) {v : V}
    (h : ∀ f : C_c(G, 𝕜), T (integratedOperatorCc π hπ μ f v) = 0) : T v = 0 := by
  by_contra hv
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hv
  obtain ⟨f, hf⟩ := ((φ ∘L T).continuous.comp
    (hπ v)).exists_compactlySupported_integral_mul_ne_zero (μ := μ) (x₀ := 1) (by simpa using hφ)
  have h0 := congrArg φ (h f)
  rw [integratedOperatorCc_apply, ← ContinuousLinearMap.comp_apply,
    ← (φ ∘L T).integral_comp_comm (integrable_compactlySupported_smul π hπ μ f v), map_zero] at h0
  exact hf (by simpa using h0)

/-- **Nondegeneracy.** On a locally compact regular monoid with a measure that is positive on
nonempty open sets, no nonzero vector is annihilated by all the operators `π(f)`. -/
theorem exists_integratedOperatorCc_apply_ne_zero [RegularSpace G] [LocallyCompactSpace G]
    [μ.IsOpenPosMeasure] {v : V} (hv : v ≠ 0) :
    ∃ f : C_c(G, 𝕜), integratedOperatorCc π hπ μ f v ≠ 0 := by
  contrapose! hv
  exact map_eq_zero_of_forall_map_integratedOperatorCc_apply_eq_zero π hπ μ (.id 𝕜 V) hv

/-- **Restriction.** If a continuous homomorphism `φ : H → G` sends the measure `ν` to `μ`, and `f`
and `f ∘ φ` have compact support, then `f ∘ φ` acts on the restriction of `π` to `H` as `f` acts on
`π`. -/
theorem integratedOperatorCc_restrict {H : Type*} [Monoid H] [TopologicalSpace H]
    [MeasurableSpace H] [OpensMeasurableSpace H] {ν : Measure H} [IsFiniteMeasureOnCompacts ν]
    {φ : H →* G} (hφ : Continuous φ) (hν : MeasurePreserving φ ν μ) {f : C_c(G, 𝕜)} {f' : C_c(H, 𝕜)}
    (hf : ∀ h, f' h = f (φ h)) :
    integratedOperatorCc (π.restrict φ) (continuous_restrict_apply hπ hφ) ν f' =
      integratedOperatorCc π hπ μ f := by
  ext v
  rw [integratedOperatorCc_apply, integratedOperatorCc_apply, ← hν.map_eq, integral_map
    hν.aemeasurable (hν.map_eq ▸ (integrable_compactlySupported_smul π hπ μ f v).1)]
  simp [hf]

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

section Prod

variable {𝕜 G H V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [Monoid H] [TopologicalSpace H] [MeasurableSpace H]
  [OpensMeasurableSpace H] [SecondCountableTopologyEither G H] [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] [NormedSpace ℝ V] [CompleteSpace V] (π : ContRepresentation 𝕜 (G × H) V)
  (hπ : ∀ v, Continuous fun p ↦ π p v) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
  (m : Measure H) [IsFiniteMeasureOnCompacts m] [SFinite m]

/-- **A product of functions in separate variables acts by the composition of the two operators**:
if `f (g, h) = a g * b h`, then `π(f) = π(a) ∘ π(b)` for a representation `π` of `G × H` and the
product measure. -/
theorem integratedOperatorCc_eq_comp_of_prod {a : C_c(G, 𝕜)} {b : C_c(H, 𝕜)} {f : C_c(G × H, 𝕜)}
    (hf : ∀ g h, f (g, h) = a g * b h) :
    integratedOperatorCc π hπ (μ.prod m) f =
      integratedOperatorCc (π.restrict (.inl G H))
          (continuous_restrict_apply hπ (.prodMk_left 1)) μ a ∘L
        integratedOperatorCc (π.restrict (.inr G H))
          (continuous_restrict_apply hπ (.prodMk_right 1)) m b := by
  ext v
  rw [integratedOperatorCc_apply, integral_prod _ (integrable_compactlySupported_smul π hπ _ f v),
    ContinuousLinearMap.comp_apply, integratedOperatorCc_apply]
  congr 1 with g
  rw [integratedOperatorCc_apply, ← ContinuousLinearMap.integral_comp_comm _
    (integrable_compactlySupported_smul (π.restrict (.inr G H))
      (continuous_restrict_apply hπ (.prodMk_right 1)) m _ v), ← integral_smul]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  have hπ' : π (g, h) v = π (g, 1) (π (1, h) v) := by rw [← mul_apply_eq_comp, ← map_mul]; simp
  simp [hf, mul_smul, hπ']

end Prod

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

section Compactness

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  [CompleteSpace V] (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)

/-- **Norm continuity of translates.** For a left-invariant measure `m`, the operators
`π h ∘ π(f)` depend continuously on `h` in the operator norm, although `h ↦ π h` is only strongly
continuous. -/
theorem continuous_comp_integratedOperatorCc (m : Measure G)
    [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant] (f : C_c(G, 𝕜)) :
    Continuous fun h ↦ (π h : V →L[𝕜] V) ∘L integratedOperatorCc π hπ m f := by
  obtain hf | _ := f.hasCompactSupport.eq_zero_or_locallyCompactSpace_of_group f.continuous
  · obtain rfl : f = 0 := DFunLike.coe_injective hf
    simp [continuous_const]
  let t (h : G) : C_c(G, 𝕜) := ⟨⟨fun g ↦ f (h⁻¹ * g), by fun_prop⟩,
    f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft h⁻¹)⟩
  have ht (h g : G) : t h g = f (h⁻¹ * g) := rfl
  refine continuous_iff_continuousAt.2 fun h₀ ↦ ?_
  obtain ⟨N, hN, hhN⟩ := exists_compact_mem_nhds h₀
  -- For `h` near `h₀`, all translates of `f` are supported in one compact set `K`.
  have hK : IsCompact (N * tsupport f) := hN.mul f.hasCompactSupport
  have hsupp {h g : G} (hh : h ∈ N) (hg : g ∉ N * tsupport f) : f (h⁻¹ * g) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' ↦ hg ⟨h, hh, _, h', mul_inv_cancel_left h g⟩
  obtain ⟨C, hC⟩ := exists_norm_le_of_isCompact hπ hK.closure
  have hcont : ContinuousOn (fun h ↦ C * ∫ g, ‖f (h⁻¹ * g) - f (h₀⁻¹ * g)‖ ∂m) N :=
    continuousOn_const.mul <| continuousOn_integral_of_compact_support hK
      (by fun_prop) fun h g hh hg ↦ by simp [hsupp hh hg, hsupp (mem_of_mem_nhds hhN) hg]
  refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ?_ (by simpa using (hcont.continuousAt hhN).tendsto)
  filter_upwards [hhN] with h hh
  rw [comp_integratedOperatorCc π hπ m (measurePreserving_mul_left m h) (ht h),
    comp_integratedOperatorCc π hπ m (measurePreserving_mul_left m h₀) (ht h₀), ← map_sub]
  refine norm_integratedOperatorCc_le π hπ m (t h - t h₀) (closure_mono fun g hg ↦ ?_) hC
  by_contra hg'
  exact hg (by simp [ht, hsupp hh hg', hsupp (mem_of_mem_nhds hhN) hg'])

/-- **Compactness of all integrated operators from compactness near `1`.** Let the measure `μ` be
finite on compact sets and positive on nonempty open sets. Suppose that every neighbourhood of `1`
contains the support of some nonzero continuous `f ≥ 0` of compact support for which
`v ↦ ∫ g, f g • π g v ∂μ` is a compact operator. Then `π(φ)` is a compact operator for every
continuous `φ` of compact support: it is a norm limit of operators `(∫ f)⁻¹ • π(f) ∘ π(φ)`. The
measure `m` defining `π(φ)` is left invariant, and need not be `μ`. -/
theorem isCompactOperator_integratedOperatorCc_of_forall_nhds (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (h : ∀ U ∈ 𝓝 (1 : G), ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧
      Function.support f ⊆ U ∧ IsCompactOperator fun v ↦ ∫ g, (f g : 𝕜) • π g v ∂μ)
    (m : Measure G) [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant] (φ : C_c(G, 𝕜)) :
    IsCompactOperator (integratedOperatorCc π hπ m φ) := by
  set A := integratedOperatorCc π hπ m φ
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  have hcont := continuous_comp_integratedOperatorCc π hπ m φ
  obtain ⟨f, hf, hfc, hf0, hfne, hfU, hT⟩ := h _ <| hcont.continuousAt.preimage_mem_nhds
    (x := 1) (Metric.closedBall_mem_nhds _ (half_pos hε))
  have hpos : 0 < ∫ g, f g ∂μ := by
    obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hfne
    exact hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hf0 hg₀
  set c := ∫ g, f g ∂μ
  let f' : C_c(G, 𝕜) := ⟨⟨fun g ↦ (f g : 𝕜), by fun_prop⟩, hfc.comp_left RCLike.ofReal_zero⟩
  have hB (v : V) : integratedOperatorCc π hπ μ f' v = ∫ g, (f g : 𝕜) • π g v ∂μ :=
    integratedOperatorCc_apply π hπ μ f' v
  refine ⟨((c⁻¹ : ℝ) : 𝕜) • (integratedOperatorCc π hπ μ f' ∘L A), ?_, ?_⟩
  · refine IsCompactOperator.smul ?_ _
    refine IsCompactOperator.comp_clm (f := integratedOperatorCc π hπ μ f') ?_ A
    rwa [funext hB]
  rw [dist_eq_norm, norm_sub_rev]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v ↦ ?_).trans_lt
    (half_lt_self hε)
  -- The operator is the average of the operators `π g ∘ A` over the weight `f / ∫ f`.
  let f₀ : C_c(G, ℝ) := ⟨⟨fun g ↦ c⁻¹ * f g, by fun_prop⟩, hfc.mul_left⟩
  have hf₀ : 0 ≤ f₀ := CompactlySupportedContinuousMap.le_def.2 fun g ↦
    mul_nonneg (inv_nonneg.2 hpos.le) (hf0 g)
  have hf₀1 : ∫ g, f₀ g ∂μ = 1 :=
    (integral_const_mul _ _).trans (inv_mul_cancel₀ hpos.ne')
  have hf₀U : tsupport f₀ ⊆ {g | ‖(π g : V →L[𝕜] V) ∘L A - A‖ ≤ ε / 2} := by
    refine closure_minimal (fun g hg ↦ ?_) (isClosed_le (by fun_prop) continuous_const)
    simpa [dist_eq_norm, A, ContinuousLinearMap.one_def] using hfU (right_ne_zero_of_mul hg)
  have h := CompactlySupportedContinuousMap.norm_integral_smul_sub_le hf₀ hf₀1 (hπ (A v))
    (y := A v) (ε := ε / 2 * ‖v‖) fun g hg ↦ ContinuousLinearMap.le_of_opNorm_le _ (hf₀U hg) v
  have hint : ∫ g, f₀ g • π g (A v) ∂μ =
      (((c⁻¹ : ℝ) : 𝕜) • (integratedOperatorCc π hπ μ f' ∘L A)) v := by
    rw [smul_apply, ContinuousLinearMap.comp_apply, hB]
    simp only [f₀, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, mul_smul,
      integral_smul, ← RCLike.real_smul_eq_coe_smul]
  rwa [hint] at h

/-- **Change of the left invariant measure.** The integrated operators for a left invariant measure
`ν` that is finite on compact sets are those for a Haar measure `μ`, multiplied by the scalar factor
between the two measures. Neither measure need be regular. -/
theorem integratedOperatorCc_eq_haarScalarFactor_smul (ν μ : Measure G) [ν.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts ν] [μ.IsHaarMeasure] (f : C_c(G, 𝕜)) :
    integratedOperatorCc π hπ ν f =
      (Measure.haarScalarFactor ν μ : ℝ) • integratedOperatorCc π hπ μ f := by
  ext v
  -- Mathlib compares the integrals of real functions, so apply the continuous real functionals.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
  have h := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport ν μ
    (φ.continuous.comp (f.continuous.smul (hπ v)))
    (f.hasCompactSupport.smul_right.comp_left (map_zero φ))
  simp only [Function.comp_def] at h
  rw [smul_apply, integratedOperatorCc_apply, integratedOperatorCc_apply, map_smul,
    ← φ.integral_comp_comm (integrable_compactlySupported_smul π hπ _ f v),
    ← φ.integral_comp_comm (integrable_compactlySupported_smul π hπ _ f v)]
  simpa [integral_smul_nnreal_measure, NNReal.smul_def] using h

/-- **Compactness along an isomorphism of groups.** Let all the operators `π(f)` be compact, for a
Haar measure on `G`, and let `e : H ≃ₜ* G` be an isomorphism. Then the integrated operators of the
representation `π ∘ e` of `H` are compact, for each left invariant measure on `H` that is finite on
compact sets. -/
theorem isCompactOperator_integratedOperatorCc_restrict (μ : Measure G) [μ.IsHaarMeasure]
    (hc : ∀ f : C_c(G, 𝕜), IsCompactOperator (integratedOperatorCc π hπ μ f))
    {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
    [ν.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ν] (e : H ≃ₜ* G) (f : C_c(H, 𝕜)) :
    IsCompactOperator (integratedOperatorCc (π.restrict (e : H →* G))
      (continuous_restrict_apply hπ e.continuous) ν f) := by
  have : IsTopologicalGroup H := e.toHomeomorph.isInducing.isTopologicalGroup e
  have : (ν.map e).IsMulLeftInvariant :=
    isMulLeftInvariant_map (e : H →ₙ* G) e.continuous.measurable e.surjective
  have : IsFiniteMeasureOnCompacts (ν.map e) :=
    Measure.IsFiniteMeasureOnCompacts.map ν e.toHomeomorph
  let f' : C_c(G, 𝕜) := ⟨⟨f ∘ e.symm, f.continuous.comp e.symm.continuous⟩,
    f.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph⟩
  rw [integratedOperatorCc_restrict π hπ (ν.map e) e.continuous ⟨e.continuous.measurable, rfl⟩
    (f := f') fun p ↦ by simp [f'], integratedOperatorCc_eq_haarScalarFactor_smul π hπ _ μ]
  exact (hc f').smul _

end Compactness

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

/-- A von Neumann algebra that contains the operators of a strongly continuous representation on a
Hilbert space contains its integrated operators. -/
theorem integratedOperatorCc_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Monoid G] {π : ContRepresentation ℂ G H}
    (hπ : ∀ v, Continuous fun g ↦ π g v) (f : C_c(G, ℂ)) {M : VonNeumannAlgebra H}
    (hM : ∀ g, π g ∈ M) : integratedOperatorCc π hπ μ f ∈ M :=
  M.orbitIntegralCLM_mem _ (integrable_compactlySupported_smul π hπ μ f)
    (.of_forall fun g ↦ M.toStarSubalgebra.smul_mem (hM g) _)

/-- The integrated operators of a representation on a Hilbert space lie in the von Neumann algebra
that its operators generate. -/
theorem integratedOperatorCc_mem_adjoin_range {G V : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (π : ContRepresentation ℂ G V) (hπ : ∀ v, Continuous fun g ↦ π g v)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : C_c(G, ℂ)) :
    integratedOperatorCc π hπ μ f ∈ VonNeumannAlgebra.adjoin (Set.range π) :=
  integratedOperatorCc_mem μ hπ f fun g ↦ VonNeumannAlgebra.subset_adjoin _ ⟨g, rfl⟩

end Unitary

end ContRepresentation
