/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.OffDiagonalKernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartSymbol
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SmoothKernel
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CLMApply
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Kernel
import TauCeti.Geometry.Manifold.ContMDiffMap.FundamentalLemma
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Off-diagonal kernels and the topology of pseudodifferential operators between bundles

Let `M` be a manifold modelled on `ℝⁿ`, `E` and `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`, and `μ` a measure on `M` with a smooth positive
density. The topology on the classical pseudodifferential operators `P : Γ(E) → Γ(F)` of order `m`
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`) is defined through all
scalar matrix entries of `P`, in all trivializations. This file describes it through the data in
which the local theory is written:

* the symbols, with values in `V →L[ℂ] W`, of the compressions of `P` to charts
  (`OpenPartialHomeomorph.sectionChartCompressionSymbol`);
* the smooth kernels of `P` off the diagonal. For trivializations `t` of `E` and `t'` of `F` and
  cutoffs `ψ` and `χ` supported in their base sets, with disjoint compact supports, the operator
  `h v ↦ χ · t' (P (h ψ t⁻¹ v))` is the integral operator of a unique smooth function on `M × M`
  with values in `V →L[ℂ] W`, the *off-diagonal kernel* of `P` in the frames. If `P` is given off
  the diagonal by a kernel `K(x, y) : E_y → F_x`, this is `χ(x) ψ(y) t'ₓ K(x, y) t_y⁻¹`.

The charts and frames of one covering family are enough: the topology is the coarsest one for which
the matrix-valued symbols in the charts and the off-diagonal kernels in the frames of the family
are continuous. The proof localizes an operator by partitions of unity. The pieces near the
diagonal are the quantizations of their symbols, those off the diagonal the integral operators of
their kernels, and either way a piece is a continuous function of these data in the topology of
operators, hence so are its matrix entries in all other trivializations.

## Main definitions

* `TauCeti.sectionClassicalPseudodifferentialOperators.offDiagonalKernel`: the smooth kernel, with
  values in `V →L[ℂ] W`, of an operator between bundles localized off the diagonal, in frames.

## Main results

Names without a prefix are in `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `offDiagonalKernel_eq_iff`: the kernel is the only smooth function that represents the localized
  operator.
* `apply_offDiagonalKernel_apply_eq_offDiagonalKernel_entry`: its entries are the scalar
  off-diagonal kernels of the matrix entries of the operator.
* `offDiagonalKernel_apply_of_forall_apply_eq_integral`: the kernel in frames of an operator given
  by a kernel between the fibres.
* `continuous_offDiagonalKernel`: the kernel depends continuously on the operator, in the `C^∞`
  topology.
* `continuous_iff_atlas_offDiagonalKernel`: a family of operators between bundles is continuous
  exactly when its matrix-valued symbols in the charts of a covering family and its off-diagonal
  kernels in the frames of the family are.
* `instTopologicalSpace_eq_atlas_inf_offDiagonalKernel`: the same statement as an equality of
  topologies.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped ContDiff Manifold Distributions Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

namespace sectionClassicalPseudodifferentialOperators

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

/-! ### Off-diagonal kernels in local frames -/

section Kernel

variable [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) [NeZero n]
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  {ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hψ : tsupport ψ ⊆ t.baseSet)
  (hψc : HasCompactSupport ψ)
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hχ : tsupport χ ⊆ t'.baseSet)
  (hχc : HasCompactSupport χ) (hχψ : Disjoint (tsupport χ) (tsupport ψ))

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [NeZero n] in
/-- Cutoffs equal to `1` on the supports of `χ` and `ψ` do not change the entry. -/
private theorem mul_entry_apply_mul {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hf : EqOn f 1 (tsupport χ)) (hg : EqOn g 1 (tsupport ψ))
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m)
    (v : V) (ℓ : W →L[ℂ] ℂ) (h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    f x * (entry t ψ hψ v t' χ hχ ℓ P).val (g * h) x = (entry t ψ hψ v t' χ hχ ℓ P).val h x := by
  have hgh : (g * h) • t.cutoffFrameSection ψ hψ v = h • t.cutoffFrameSection ψ hψ v :=
    ContMDiffSection.ext fun z ↦ by
      by_cases hz : ψ z = 0
      · simp [hz]
      · simp [hg (subset_tsupport _ hz)]
  rw [coe_entry_apply, sectionEntry_apply, sectionEntry_apply, hgh]
  by_cases hx : χ x = 0
  · simp [hx]
  · simp [hf (subset_tsupport _ hx)]

/-- The scalar off-diagonal kernel of the matrix entry `h ↦ χ ℓ(t' (P (h ψ t⁻¹ v)))` of `P`, as a
linear function of `P`, for some cutoffs equal to `1` on the supports of `χ` and `ψ`. -/
private def entryKernel (v : V) (ℓ : W →L[ℂ] ℂ) :
    sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  have h := (hχc.isCompact.exists_contMDiffMap_cutoffs_of_disjoint 𝓘(ℝ, CoordinateSpace n)
    hψc.isCompact hχψ).choose_spec.choose_spec
  classicalPseudodifferentialOperators.offDiagonalKernel m hμ
    (ContMDiffMap.hasCompactSupport_ofReal.2 h.1) (ContMDiffMap.hasCompactSupport_ofReal.2 h.2.1)
    (by rw [ContMDiffMap.tsupport_ofReal, ContMDiffMap.tsupport_ofReal]; exact h.2.2.1) ∘ₗ
      entry t ψ hψ v t' χ hχ ℓ

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The entry of `P` is the integral operator with kernel `entryKernel`. -/
private theorem entry_apply_eq_integral_entryKernel (v : V) (ℓ : W →L[ℂ] ℂ)
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m)
    (h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    (entry t ψ hψ v t' χ hχ ℓ P).val h x =
      ∫ y, entryKernel hμ t hψ hψc t' hχ hχc hχψ v ℓ P (x, y) * h y ∂μ := by
  have hs := (hχc.isCompact.exists_contMDiffMap_cutoffs_of_disjoint 𝓘(ℝ, CoordinateSpace n)
    hψc.isCompact hχψ).choose_spec.choose_spec
  rw [entryKernel, LinearMap.comp_apply,
    ← classicalPseudodifferentialOperators.mul_apply_mul_eq_integral_offDiagonalKernel,
    mul_entry_apply_mul t hψ t' hχ
      (fun x hx ↦ (ContMDiffMap.ofReal_apply _ x).trans
        (congrArg Complex.ofReal (hs.2.2.2.1.self_of_nhdsSet x hx)))
      fun x hx ↦ (ContMDiffMap.ofReal_apply _ x).trans
        (congrArg Complex.ofReal (hs.2.2.2.2.self_of_nhdsSet x hx))]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem hasCompactSupport_entryKernel (v : V) (ℓ : W →L[ℂ] ℂ)
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    HasCompactSupport (entryKernel hμ t hψ hψc t' hχ hχc hχψ v ℓ P) :=
  classicalPseudodifferentialOperators.hasCompactSupport_offDiagonalKernel ..

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem continuous_entryKernel (v : V) (ℓ : W →L[ℂ] ℂ) :
    Continuous (entryKernel (m := m) (E := E) (F := F) hμ t hψ hψc t' hχ hχc hχψ v ℓ) :=
  (classicalPseudodifferentialOperators.continuous_offDiagonalKernel hμ ..).comp
    (continuous_entry ..)

variable (m) in
/-- The **off-diagonal kernel in frames** of a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`: the smooth function on `M × M` with values in `V →L[ℂ] W` that is
the kernel, for the measure `μ`, of `h v ↦ χ · t' (P (h ψ t⁻¹ v))`, where `ψ` and `χ` are cutoffs
with disjoint compact supports in the base sets of trivializations `t` of `E` and `t'` of `F`. It is
the matrix of the scalar kernels of the entries of `P`
(`TauCeti.classicalPseudodifferentialOperators.offDiagonalKernel`), for any cutoffs equal to `1` on
the supports of `χ` and `ψ` (`apply_offDiagonalKernel_apply_eq_offDiagonalKernel_entry`), and does
not depend on the bases used to assemble it (`offDiagonalKernel_eq_iff`).

Smooth functions with values in `V →L[ℂ] W` are a real vector space here, so this is a real-linear
map; `offDiagonalKernel_smul_apply` says that it is complex-linear in the operator. -/
def offDiagonalKernel :
    sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M;
        𝓘(ℝ, V →L[ℂ] W), V →L[ℂ] W⟯ :=
  ∑ i, ∑ j, ContMDiffMap.clmApplyLinearMap (.const ((ContinuousLinearMap.toSpanSingleton ℂ
      (((finBasis ℂ V).coord i).toContinuousLinearMap.smulRight (finBasis ℂ W j))).restrictScalars
        ℝ)) ∘ₗ
    (entryKernel hμ t hψ hψc t' hχ hχc hχψ (finBasis ℂ V i)
      ((finBasis ℂ W).coord j).toContinuousLinearMap).restrictScalars ℝ

/-- The kernel in local frames is the matrix of the scalar kernels of the entries of `P`. -/
private theorem offDiagonalKernel_apply_eq_sum
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m)
    (z : M × M) (v : V) :
    offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P z v =
      ∑ i, ∑ j, entryKernel hμ t hψ hψc t' hχ hχc hχψ (finBasis ℂ V i)
        ((finBasis ℂ W).coord j).toContinuousLinearMap P z •
          (finBasis ℂ V).coord i v • finBasis ℂ W j := by
  simp [offDiagonalKernel, ContMDiffMap.coe_sum, smul_smul]

/-- The off-diagonal kernel is complex-linear in the operator. -/
@[simp]
theorem offDiagonalKernel_smul_apply (c : ℂ)
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m)
    (z : M × M) :
    offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ (c • P) z =
      c • offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P z := by
  ext v
  simp [offDiagonalKernel, ContMDiffMap.coe_sum, Finset.smul_sum, smul_smul, mul_assoc]

/-- The integrand of the kernel formula is integrable. -/
private theorem integrable_smul_offDiagonalKernel_apply
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m)
    (h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (v : V) (x : M) :
    Integrable (fun y ↦ h y • offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P (x, y) v) μ := by
  simp_rw [offDiagonalKernel_apply_eq_sum, Finset.smul_sum, ← smul_assoc (h _), smul_eq_mul,
    mul_comm (h _)]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((ContMDiffMap.contMDiff _).continuous.integrable_kernel_mul h.contMDiff.continuous
      (.inl (hasCompactSupport_entryKernel ..)) x).smul_const _

/-- **The off-diagonal kernel represents the localized operator in frames**: for every
complex-valued smooth function `h` and every vector `v`,
`χ(x) t'ₓ (P (h ψ t⁻¹ v) x) = ∫ h(y) K(x, y) v dμ(y)`. -/
theorem smul_continuousLinearMapAt_apply_eq_integral_offDiagonalKernel
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m)
    (h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (v : V) (x : M) :
    χ x • t'.continuousLinearMapAt ℂ x (P.val (h • t.cutoffFrameSection ψ hψ v) x) =
      ∫ y, h y • offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P (x, y) v ∂μ := by
  have hint i j : Integrable (fun y ↦ entryKernel hμ t hψ hψc t' hχ hχc hχψ (finBasis ℂ V i)
      ((finBasis ℂ W).coord j).toContinuousLinearMap P (x, y) * h y) μ :=
    (ContMDiffMap.contMDiff _).continuous.integrable_kernel_mul h.contMDiff.continuous
      (.inl (hasCompactSupport_entryKernel ..)) x
  -- Expand the kernel, and then `v` and the value of `P`, in the bases.
  simp_rw [offDiagonalKernel_apply_eq_sum, Finset.smul_sum, ← smul_assoc (h _), smul_eq_mul,
    mul_comm (h _)]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).smul_const _]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hint _ j).smul_const _, integral_smul_const,
    ← entry_apply_eq_integral_entryKernel]
  rw [t.cutoffFrameSection_eq_sum_coord_smul ψ hψ (finBasis ℂ V) v, Finset.smul_sum]
  simp_rw [smul_comm h]
  simp only [map_sum, map_smul, ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, coe_entry_apply,
    sectionEntry_apply, LinearMap.coe_toContinuousLinearMap', Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← (finBasis ℂ W).sum_repr (t'.continuousLinearMapAt ℂ x _), Finset.smul_sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_assoc, smul_comm ((finBasis ℂ V).coord i v)]
    simp only [Basis.coord_apply]

/-- **The entries of the off-diagonal kernel are the kernels of the entries**: the matrix entry
`h ↦ χ ℓ(t' (P (h ψ t⁻¹ v)))` is the integral operator with kernel `ℓ(K(x, y) v)`. -/
theorem entry_apply_eq_integral_offDiagonalKernel
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m)
    (v : V) (ℓ : W →L[ℂ] ℂ) (h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    (entry t ψ hψ v t' χ hχ ℓ P).val h x =
      ∫ y, ℓ (offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P (x, y) v) * h y ∂μ := by
  rw [coe_entry_apply, sectionEntry_apply, ← ℓ.map_smul_of_tower,
    smul_continuousLinearMapAt_apply_eq_integral_offDiagonalKernel hμ t hψ hψc t' hχ hχc hχψ,
    ← ℓ.integral_comp_comm (integrable_smul_offDiagonalKernel_apply ..)]
  simp only [map_smul, smul_eq_mul, mul_comm (h _)]

/-- The entry `T ↦ ℓ(T v)`, as a real-linear map. -/
private def evalL (v : V) (ℓ : W →L[ℂ] ℂ) : (V →L[ℂ] W) →L[ℝ] ℂ :=
  (ℓ.comp (ContinuousLinearMap.apply ℂ W v)).restrictScalars ℝ

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] [NeZero n] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem clmApplyLinearMap_evalL_apply (v : V) (ℓ : W →L[ℂ] ℂ)
    (K : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M;
      𝓘(ℝ, V →L[ℂ] W), V →L[ℂ] W⟯) (z : M × M) :
    ContMDiffMap.clmApplyLinearMap (.const (evalL v ℓ)) K z = ℓ (K z v) := by
  simp [ContMDiffMap.clmApplyLinearMap_apply, evalL]

/-- **Uniqueness of the off-diagonal kernel.** The off-diagonal kernel of `P` is the only smooth
function on `M × M` with values in `V →L[ℂ] W` that represents the localized operator in frames,
tested on the compactly supported smooth functions. -/
theorem offDiagonalKernel_eq_iff
    {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m}
    {K : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M;
      𝓘(ℝ, V →L[ℂ] W), V →L[ℂ] W⟯} :
    offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P = K ↔
      ∀ h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport h → ∀ (v : V) (x : M),
        χ x • t'.continuousLinearMapAt ℂ x (P.val (h • t.cutoffFrameSection ψ hψ v) x) =
          ∫ y, h y • K (x, y) v ∂μ := by
  refine ⟨?_, fun hK ↦ ContMDiffMap.ext fun z ↦ ContinuousLinearMap.ext fun v ↦
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ ↦ ?_⟩
  · rintro rfl h - v x
    exact smul_continuousLinearMapAt_apply_eq_integral_offDiagonalKernel hμ t hψ hψc t' hχ hχc hχψ
      P h v x
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rw [← clmApplyLinearMap_evalL_apply, ← clmApplyLinearMap_evalL_apply]
  refine DFunLike.congr_fun (ContMDiffMap.eq_of_forall_integral_mul_eq (μ := μ) fun h hh x ↦ ?_) z
  have hint : Integrable (fun y ↦ h y • K (x, y) v) μ :=
    (h.contMDiff.continuous.smul ((K.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport hh.smul_right
  simp only [clmApplyLinearMap_evalL_apply]
  rw [← entry_apply_eq_integral_offDiagonalKernel, coe_entry_apply, sectionEntry_apply,
    ← ℓ.map_smul_of_tower, hK h hh, ← ℓ.integral_comp_comm hint]
  simp only [map_smul, smul_eq_mul, mul_comm (h _)]

/-- **The entries of the off-diagonal kernel are scalar off-diagonal kernels.** For smooth functions
`f` and `g` with disjoint compact supports, equal to `1` on the supports of `χ` and `ψ`, the entry
`ℓ(K(z) v)` of the off-diagonal kernel `K` of `P` is the scalar off-diagonal kernel, for `f` and
`g`, of the matrix entry `h ↦ χ ℓ(t' (P (h ψ t⁻¹ v)))` of `P`. -/
theorem apply_offDiagonalKernel_apply_eq_offDiagonalKernel_entry
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (hfg : Disjoint (tsupport f) (tsupport g))
    (hf1 : EqOn f 1 (tsupport χ)) (hg1 : EqOn g 1 (tsupport ψ))
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m)
    (v : V) (ℓ : W →L[ℂ] ℂ) (z : M × M) :
    ℓ (offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P z v) =
      classicalPseudodifferentialOperators.offDiagonalKernel m hμ hf hg hfg
        (entry t ψ hψ v t' χ hχ ℓ P) z := by
  rw [← clmApplyLinearMap_evalL_apply]
  refine DFunLike.congr_fun ((classicalPseudodifferentialOperators.offDiagonalKernel_eq_iff hμ hf
    hg hfg).2 fun u _ x ↦ ?_).symm z
  rw [mul_entry_apply_mul t hψ t' hχ hf1 hg1,
    entry_apply_eq_integral_offDiagonalKernel hμ t hψ hψc t' hχ hχc hχψ]
  simp only [clmApplyLinearMap_evalL_apply]

/-- The off-diagonal kernel is supported in the product of the supports of `χ` and `ψ`. -/
theorem tsupport_offDiagonalKernel_subset
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    tsupport (offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P) ⊆ tsupport χ ×ˢ tsupport ψ := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  refine closure_minimal (fun z hz ↦ ?_) ((isClosed_tsupport χ).prod (isClosed_tsupport ψ))
  by_contra hχψz
  refine hz (ContinuousLinearMap.ext fun v ↦
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ ↦ ?_)
  rw [zero_apply, map_zero]
  -- All the pairings of `ℓ(K(x, ·) v)` vanish when `χ(x) = 0`, and those with functions supported
  -- off the support of `ψ` always do.
  obtain ⟨U, hU, hzU, hχU⟩ : ∃ U : Set M, IsOpen U ∧ z.2 ∈ U ∧
      (χ z.1 = 0 ∨ Disjoint U (tsupport ψ)) := by
    rcases not_and_or.1 hχψz with h | h
    · exact ⟨univ, isOpen_univ, mem_univ _, .inl (image_eq_zero_of_notMem_tsupport h)⟩
    · exact ⟨_, (isClosed_tsupport ψ).isOpen_compl, h, .inr disjoint_compl_left⟩
  refine apply_eq_zero_of_forall_integral_contMDiffMap_mul_eq_zero (I := 𝓘(ℝ, CoordinateSpace n))
    (μ := μ) (h := fun y ↦ ℓ (offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P (z.1, y) v))
    ((ℓ.continuous.comp (((ContMDiffMap.contMDiff _).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const)).continuousOn) hU
      (fun h _ hhU ↦ ?_) hzU
  simp_rw [mul_comm (h _)]
  rw [← entry_apply_eq_integral_offDiagonalKernel, coe_entry_apply, sectionEntry_apply]
  rcases hχU with h0 | hdisj
  · rw [h0, zero_smul]
  · have h0 : h • t.cutoffFrameSection ψ hψ v = 0 := ContMDiffSection.ext fun y ↦ by
      by_cases hy : y ∈ tsupport ψ
      · simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hdisj.notMem_of_mem_left (hhU h') hy]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    simp [h0]

/-- The off-diagonal kernels have compact support. -/
theorem hasCompactSupport_offDiagonalKernel
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    HasCompactSupport (offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P) :=
  (hχc.isCompact.prod hψc.isCompact).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_offDiagonalKernel_subset hμ t hψ hψc t' hχ hχc hχψ P)

/-- **The kernel in frames of a kernel between the fibres.** Let `f` and `g` be smooth functions
equal to `1` on the supports of `χ` and `ψ`, and suppose that `f P g` is the integral operator of
kernels `K(x, y) : E_y → F_x`, read weakly through the functionals on the fibres of `F`, which are
continuous in `y` in the trivializations. Then the off-diagonal kernel of `P` in the frames is
`χ(x) ψ(y) t'ₓ K(x, y) t_y⁻¹`. -/
theorem offDiagonalKernel_apply_of_forall_apply_eq_integral
    {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m}
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : EqOn f 1 (tsupport χ))
    (hg : EqOn g 1 (tsupport ψ)) {K : ∀ x y : M, E y →L[ℂ] F x}
    (hK : ∀ x ∈ t'.baseSet, ∀ v, ContinuousOn
      (fun y ↦ t'.continuousLinearMapAt ℂ x (K x y (t.symmL ℂ y v))) t.baseSet)
    (hPK : ∀ s x (φ : F x →L[ℂ] ℂ), φ (f x • P.val (g • s) x) = ∫ y, φ (K x y (s y)) ∂μ)
    (x y : M) (v : V) :
    offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P (x, y) v =
      (ψ y * χ x) • t'.continuousLinearMapAt ℂ x (K x y (t.symmL ℂ y v)) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ ↦ ?_
  rw [ℓ.map_smul_of_tower]
  -- Both sides are continuous in `y`, and represent the entry of `P` at `x`.
  refine congrFun (eq_of_forall_integral_contMDiffMap_mul_eq (I := 𝓘(ℝ, CoordinateSpace n))
    (μ := μ) (h₁ := fun y ↦ ℓ (offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ P (x, y) v))
    (h₂ := fun y ↦ (ψ y * χ x) • ℓ (t'.continuousLinearMapAt ℂ x (K x y (t.symmL ℂ y v))))
    (ℓ.continuous.comp (((ContMDiffMap.contMDiff _).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const)) ?_ fun h _ ↦ ?_) y
  · by_cases hx : x ∈ t'.baseSet
    · have hc := Continuous.smul_of_continuousOn_of_tsupport_subset
        (Complex.continuous_ofReal.comp ψ.contMDiff.continuous)
        ((closure_mono fun y hy ↦ by simpa using hy).trans hψ)
        ((continuous_const (y := (χ x : ℂ))).continuousOn.smul
          (ℓ.continuous.comp_continuousOn (hK x hx v)))
      refine hc.congr fun y ↦ ?_
      simp only [Pi.mul_apply, Function.comp_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_mul]
      ring
    · simpa [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ h)] using continuous_const
  · have hE := sectionEntry_apply_eq_integral (μ := μ) (P := f • (P.val ∘ₗ (g • LinearMap.id)))
      t ψ hψ v t' χ hχ ℓ (K := K) (fun s x φ ↦ by
        rw [← hPK]
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
          ContMDiffSection.smul_apply_of_normedAlgebra]) h x
    rw [sectionEntry_smul_comp_smul, ← coe_entry_apply] at hE
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul,
      Pi.mul_apply] at hE
    rw [mul_entry_apply_mul t hψ t' hχ hf hg,
      entry_apply_eq_integral_offDiagonalKernel hμ t hψ hψc t' hχ hχc hχψ] at hE
    simpa only [mul_comm (h _), smul_eq_mul] using hE

/-- **The off-diagonal kernels depend continuously on the operator** between the bundles, for the
`C^∞` topology on smooth functions on `M × M` with values in `V →L[ℂ] W`. -/
theorem continuous_offDiagonalKernel :
    Continuous (offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ) := by
  refine (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (ContMDiffMap.continuous_clmApplyLinearMap (.const ((ContinuousLinearMap.toSpanSingleton ℂ
      (((finBasis ℂ V).coord i).toContinuousLinearMap.smulRight (finBasis ℂ W j))).restrictScalars
        ℝ))).comp (continuous_entryKernel hμ t hψ hψc t' hχ hχc hχψ (finBasis ℂ V i)
          ((finBasis ℂ W).coord j).toContinuousLinearMap)).congr fun P ↦ ?_
  simp [offDiagonalKernel]

variable {X : Type*} [TopologicalSpace X]

/-- **Operators with continuous off-diagonal kernels are continuous.** If the off-diagonal kernels
of a family of operators `P(y)` between the bundles, in the frames `t` and `t'` and localized by
cutoffs `χ` and `ψ` with disjoint compact supports, are a continuous family in the `C^∞` topology,
then `f P(y) g` is a continuous family of operators of order `m`, for real smooth functions `f` and
`g` with `χ = 1` on the support of `f` and `ψ = 1` on that of `g`. -/
theorem continuous_smul_comp_smul_of_continuous_offDiagonalKernel
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hf : ∀ x ∈ tsupport f, χ x = 1)
    (hg : ∀ x ∈ tsupport g, ψ x = 1)
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m}
    (hP : Continuous fun y ↦ offDiagonalKernel m hμ t hψ hψc t' hχ hχc hχψ (P y)) :
    Continuous fun y ↦ (⟨_, smul_mem_sectionClassicalPseudodifferentialOperators
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators (P y).property
        (ContMDiffMap.ofReal g)) (ContMDiffMap.ofReal f)⟩ :
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m) := by
  refine continuous_smul_comp_smul_of_continuous_entry t hψ t' hχ hf hg fun v ℓ ↦ ?_
  -- The entries are the integral operators of the entries of the kernels.
  refine (classicalPseudodifferentialOperators.continuous_smoothKernelOperator
    (fun _ he ↦ hμ.exists_contDiffOn_integral_eq he)
    ((ContMDiffMap.continuous_clmApplyLinearMap (.const (evalL v ℓ))).comp hP)
    (hχc.isCompact.prod hψc.isCompact) fun y ↦ (ContMDiffMap.tsupport_clmApplyLinearMap_subset _
      _).trans (tsupport_offDiagonalKernel_subset hμ t hψ hψc t' hχ hχc hχψ (P y))).congr fun y ↦
        Subtype.ext <| LinearMap.ext fun h ↦ ContMDiffMap.ext fun x ↦ ?_
  refine (smoothKernelOperator_apply μ _ _ h x).trans (Eq.trans ?_
    (entry_apply_eq_integral_offDiagonalKernel hμ t hψ hψc t' hχ hχc hχψ (P y) v ℓ h x).symm)
  simp only [Function.comp_apply, clmApplyLinearMap_evalL_apply]

end Kernel

/-! ### The topology from one covering family of trivializing charts -/

section Atlas

variable {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet)
  (t' : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t' i)]
  (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)

section Symbols

variable {X : Type*} [TopologicalSpace X]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- If the matrix-valued symbols of a family of operators in a trivializing chart are continuous,
so are the scalar symbols in that chart of all its matrix entries, in arbitrary trivializations. -/
private theorem continuous_chartCompressionSymbol_entry {c : OpenPartialHomeomorph M
      (CoordinateSpace n)} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (T : Trivialization V (π V E)) [MemTrivializationAtlas T] (hcE : c.source ⊆ T.baseSet)
    (T' : Trivialization W (π W F)) [MemTrivializationAtlas T'] (hcF : c.source ⊆ T'.baseSet)
    (φ ψ : 𝓓(⟨c.target, c.open_target⟩, ℝ))
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m}
    (hP : Continuous fun y ↦ c.sectionChartCompressionSymbol hc T hcE T' hcF φ ψ (P y))
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet) (ℓ : W →L[ℂ] ℂ) :
    Continuous fun y ↦ c.chartCompressionSymbol hc φ ψ (entry t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ (P y)) := by
  -- The symbol does not change when the operator is localized by `φ` and `ψ` and read through
  -- larger cutoffs.
  obtain ⟨θ, hθ⟩ := φ.exists_eventually_eq_one_nhdsSet_tsupport_union (n := ⊤) ψ
  refine ((classicalPseudodifferentialOperators.continuous_chartCompressionSymbol hc θ θ).comp
    ((continuous_entry t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ).comp
      (continuous_smul_comp_smul_complexCutoffPullback hc T hcE T' hcF φ ψ hP))).congr fun y ↦ ?_
  refine (c.chartCompressionSymbol_eq_iff hc θ θ).2 fun u x ↦ ?_
  rw [c.quantizeSchwartzValue_chartCompressionSymbol, Function.comp_apply, coe_entry_apply,
    coe_entry_apply,
    sectionEntry_smul_comp_smul,
    c.complexChartCompression_mulLeft_comp_comp_mulLeft_of_eq_one hc
      (fun z hz ↦ hθ.self_of_nhdsSet z (Or.inl hz)) fun z hz ↦ hθ.self_of_nhdsSet z (Or.inr hz)]

end Symbols

variable [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) [NeZero n]

include hμ in
/-- If the off-diagonal kernels of a family of operators in the frames of a covering family of
trivializing charts are continuous, so are the pieces `f P(y) g` between disjoint compact sets. -/
private theorem continuous_smul_comp_smul_of_forall_continuous_offDiagonalKernel
    {X : Type*} [TopologicalSpace X]
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m}
    (hker : ∀ (i j : ι) (χ ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
      (hχ : tsupport χ ⊆ (e i).source) (hψ : tsupport ψ ⊆ (e j).source)
      (hχc : HasCompactSupport χ) (hψc : HasCompactSupport ψ)
      (hχψ : Disjoint (tsupport χ) (tsupport ψ)),
      Continuous fun y ↦ offDiagonalKernel m hμ (t j) (hψ.trans (hE j)) hψc (t' i)
        (hχ.trans (hF i)) hχc hχψ (P y))
    {A B : Set M} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) :
    ∃ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, EqOn f 1 A ∧ EqOn g 1 B ∧
      Continuous fun y ↦ (⟨_, smul_mem_sectionClassicalPseudodifferentialOperators
        (comp_smul_mem_sectionClassicalPseudodifferentialOperators (P y).property g) f⟩ :
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m) := by
  -- Partitions of unity on `A` and `B`, subordinate to the charts and to disjoint neighbourhoods.
  obtain ⟨U, U', hU, hU', hAU, hBU', hUU'⟩ := SeparatedNhds.of_isCompact_isCompact hA hB hAB
  obtain ⟨s, ρ, hρ, hρc, -, -, hρ1⟩ := hA.exists_finset_contMDiff_sum_eq_one
    𝓘(ℝ, CoordinateSpace n) (n := ∞) le_rfl (U := fun i ↦ U ∩ (e i).source)
      (fun i ↦ hU.inter (e i).open_source)
      fun x hx ↦ (hcover x).imp fun _ h ↦ ⟨hAU hx, h⟩
  obtain ⟨s', ρ', hρ', hρ'c, -, -, hρ'1⟩ := hB.exists_finset_contMDiff_sum_eq_one
    𝓘(ℝ, CoordinateSpace n) (n := ∞) le_rfl (U := fun i ↦ U' ∩ (e i).source)
      (fun i ↦ hU'.inter (e i).open_source)
      fun x hx ↦ (hcover x).imp fun _ h ↦ ⟨hBU' hx, h⟩
  refine ⟨∑ i ∈ s, .ofReal (ρ i), ∑ j ∈ s', .ofReal (ρ' j), fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · simp [← Complex.ofReal_sum, hρ1 x hx]
  · simp [← Complex.ofReal_sum, hρ'1 x hx]
  -- Each piece `ρᵢ P ρ'ⱼ` is continuous, through the kernel for slightly larger cutoffs.
  have hterm (i j : ι) : Continuous fun y ↦
      (⟨_, smul_mem_sectionClassicalPseudodifferentialOperators
        (comp_smul_mem_sectionClassicalPseudodifferentialOperators (P y).property
          (ContMDiffMap.ofReal (ρ' j))) (ContMDiffMap.ofReal (ρ i))⟩ :
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m) := by
    obtain ⟨χ, hχ, hχ1, hχc, hχU, -⟩ := (hρc i).isCompact.exists_contMDiff_one_nhds_tsupport_subset
      𝓘(ℝ, CoordinateSpace n) (hU.inter (e i).open_source) (hρ i)
    obtain ⟨ψ, hψ, hψ1, hψc, hψU', -⟩ :=
      (hρ'c j).isCompact.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, CoordinateSpace n)
        (hU'.inter (e j).open_source) (hρ' j)
    exact continuous_smul_comp_smul_of_continuous_offDiagonalKernel hμ (t j) _ hψc (t' i) _ hχc
      (hUU'.mono (hχU.trans inter_subset_left) (hψU'.trans inter_subset_left))
      (fun x hx ↦ hχ1.self_of_nhdsSet x hx) (fun x hx ↦ hψ1.self_of_nhdsSet x hx)
      (hker i j ⟨χ, hχ⟩ ⟨ψ, hψ⟩ (hχU.trans inter_subset_right) (hψU'.trans inter_subset_right) hχc
        hψc _)
  refine (continuous_finsetSum s fun i _ ↦ continuous_finsetSum s' fun j _ ↦ hterm i j).congr
    fun y ↦ Subtype.ext <| LinearMap.ext fun u ↦ ContMDiffSection.ext fun x ↦ ?_
  simp [Finset.sum_smul, Finset.smul_sum]

/-- **Continuous families between bundles, through one atlas and the off-diagonal kernels.** Let
`eᵢ` be charts of the maximal atlas whose sources cover `M`, the source of each `eᵢ` lying in the
base sets of trivializations `tᵢ` of `E` and `t'ᵢ` of `F`, and `μ` a measure with a smooth positive
density. A family `P(y)` of classical pseudodifferential operators of order `m` from `Γ(E)` to
`Γ(F)` is continuous exactly when

* for every `i` and all cutoffs `φ`, `ψ` in the target of `eᵢ`, the `V →L[ℂ] W`-valued symbol of
  the compression of `P(y)` by `φ` and `ψ` is a continuous family of classical symbols;
* for all `i`, `j` and real smooth functions `χ`, `ψ` with disjoint compact supports in the sources
  of `eᵢ` and `eⱼ`, the smooth kernel `χ(x) ψ(y) t'ᵢ K(x, y) tⱼ⁻¹` of `P(y)` in the frames is a
  continuous family in `C^∞(M × M; V →L[ℂ] W)`. -/
theorem continuous_iff_atlas_offDiagonalKernel (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {X : Type*} [tX : TopologicalSpace X]
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m} :
    Continuous P ↔
      (∀ (i : ι) (φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)), Continuous fun y ↦
        (e i).sectionChartCompressionSymbol (he i) (t i) (hE i) (t' i) (hF i) φ ψ (P y)) ∧
      ∀ (i j : ι) (χ ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
        (hχ : tsupport χ ⊆ (e i).source) (hψ : tsupport ψ ⊆ (e j).source)
        (hχc : HasCompactSupport χ) (hψc : HasCompactSupport ψ)
        (hχψ : Disjoint (tsupport χ) (tsupport ψ)),
        Continuous fun y ↦ offDiagonalKernel m hμ (t j) (hψ.trans (hE j)) hψc (t' i)
          (hχ.trans (hF i)) hχc hχψ (P y) := by
  refine ⟨fun h ↦ ⟨fun i φ ψ ↦
      (continuous_sectionChartCompressionSymbol (he i) (t i) (hE i) (t' i) (hF i) φ ψ).comp h,
    fun i j χ ψ hχ hψ hχc hψc hχψ ↦ (continuous_offDiagonalKernel hμ ..).comp h⟩,
    fun ⟨hsymb, hker⟩ ↦ continuous_iff.2 fun t₀ _ ψ₀ hψ₀ v t₀' _ χ₀ hχ₀ ℓ ↦ ?_⟩
  -- Test the scalar entries of `P` in the charts `eᵢ` and off the diagonal.
  refine (classicalPseudodifferentialOperators.continuous_iff_atlas_offDiagonalKernel hμ
    (A := range e) (range_subset_iff.2 he) fun x ↦
      (hcover x).elim fun i hi ↦ ⟨_, mem_range_self i, hi⟩).2 ⟨?_, fun f g hf hg hfg ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩ φ ψ
    exact continuous_chartCompressionSymbol_entry (he i) (t i) (hE i) (t' i) (hF i) φ ψ
      (hsymb i φ ψ) t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ
  · obtain ⟨f₁, g₁, hf₁, hg₁, hc⟩ :=
      continuous_smul_comp_smul_of_forall_continuous_offDiagonalKernel t hE t' hF hμ hcover hker
        hf.isCompact hg.isCompact hfg
    refine ((classicalPseudodifferentialOperators.continuous_offDiagonalKernel hμ hf hg hfg).comp
      ((continuous_entry t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ).comp hc)).congr fun y ↦ ?_
    refine (classicalPseudodifferentialOperators.offDiagonalKernel_eq_iff hμ hf hg hfg).2
      fun u _ x ↦ ?_
    rw [← classicalPseudodifferentialOperators.mul_apply_mul_eq_integral_offDiagonalKernel,
      Function.comp_apply, coe_entry_apply, coe_entry_apply, sectionEntry_smul_comp_smul]
    have hgu : g₁ * (g * u) = g * u := ContMDiffMap.mul_eq_right_of_eqOn_one fun z hz ↦
      hg₁ (subset_tsupport _ (left_ne_zero_of_mul hz))
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hgu, ContMDiffMap.coe_mul,
      Pi.mul_apply]
    by_cases hx : f x = 0
    · simp [hx]
    · rw [hf₁ (subset_tsupport _ hx), Pi.one_apply, one_mul]

/-- **The topology of pseudodifferential operators between bundles as symbol topology plus `C^∞`
topology of kernels.** Let `eᵢ` be charts of the maximal atlas whose sources cover `M`, the source
of each `eᵢ` lying in the base sets of trivializations `tᵢ` of `E` and `t'ᵢ` of `F`, and `μ` a
measure with a smooth positive density. The topology of the classical pseudodifferential operators
of order `m` from `Γ(E)` to `Γ(F)` is the coarsest one for which the `V →L[ℂ] W`-valued symbols in
the charts `eᵢ`, with values in the classical symbols, and the off-diagonal kernels in the frames
`tⱼ` and `t'ᵢ`, with values in `C^∞(M × M; V →L[ℂ] W)`, are continuous. -/
theorem instTopologicalSpace_eq_atlas_inf_offDiagonalKernel
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source) :
    instTopologicalSpace (n := n) (V := V) (E := E) (W := W) (F := F) (m := m) =
      (⨅ (i : ι) (φ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
        (ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
        .induced ((e i).sectionChartCompressionSymbol (he i) (t i) (hE i) (t' i) (hF i) φ ψ)
          inferInstance) ⊓
      ⨅ (i : ι) (j : ι) (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
        (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ (e i).source)
        (hψ : tsupport ψ ⊆ (e j).source) (hχc : HasCompactSupport χ) (hψc : HasCompactSupport ψ)
        (hχψ : Disjoint (tsupport χ) (tsupport ψ)),
        .induced (offDiagonalKernel m hμ (t j) (hψ.trans (hE j)) hψc (t' i) (hχ.trans (hF i)) hχc
          hχψ) inferInstance := by
  refine le_antisymm ?_ (continuous_id_iff_le.1 ?_)
  · simp only [le_inf_iff, le_iInf_iff, ← continuous_iff_le_induced]
    exact (continuous_iff_atlas_offDiagonalKernel he t hE t' hF hμ hcover).1 continuous_id
  · refine (continuous_iff_atlas_offDiagonalKernel he t hE t' hF hμ hcover (tX := (_)) (P := id)).2
      ⟨fun i φ ψ ↦ ?_, fun i j χ ψ hχ hψ hχc hψc hχψ ↦ ?_⟩
    · exact continuous_iff_le_induced.2 (inf_le_left.trans <| iInf_le_of_le i <|
        iInf_le_of_le φ <| iInf_le _ ψ)
    · exact continuous_iff_le_induced.2 (inf_le_right.trans <| iInf_le_of_le i <|
        iInf_le_of_le j <| iInf_le_of_le χ <| iInf_le_of_le ψ <| iInf_le_of_le hχ <|
        iInf_le_of_le hψ <| iInf_le_of_le hχc <| iInf_le_of_le hψc <| iInf_le _ hχψ)

end Atlas

end sectionClassicalPseudodifferentialOperators

end TauCeti
