/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Rectifiable.Varifold
public import TauCeti.MeasureTheory.Measure.Prod.Marginal
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
public import TauCeti.Topology.Grassmannian.StarProjection.StandardBorel
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.MeasureTheory.Covering.Besicovitch
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Disintegration.Differentiation

/-!
# Fibre measures of a varifold

Let `E` be a finite-dimensional real inner product space, `W ⊆ E` open and `V` a `k`-varifold on
`W`, a measure on `W × G(E, k)` that is finite on compact sets. The **fibre measures** of `V` are a
family `x ↦ ν^x` of Borel probability measures on `G(E, k)` with

`∫ f dV = ∫ ∫ f(x, S) dν^x(S) d‖V‖(x)`

for every nonnegative Borel function `f`: the measure `ν^x` describes how `V` distributes its
planes at the point `x`. They are the disintegration `Euclidean.fiberMeasure V` of `V` over its
weight, a kernel from `W` to `G(E, k)`, and are unique at `‖V‖`-almost every point. Here the weight
`‖V‖`, a measure on `E` carried by `W`, is read on `W` as the first marginal `V.fst`: a property
holds at `‖V‖`-almost every point exactly when it holds at `V.fst`-almost every point of `W`
(`Euclidean.ae_weight_iff`).

If `E` has no `k`-planes, then `V = 0` and there is no probability measure on `G(E, k)`; the kernel
is then `0`.

## Main declarations

* `Euclidean.fiberMeasure V`: the kernel of fibre measures of `V`.

## Main results

* `Euclidean.compProd_fst_fiberMeasure`, `Euclidean.lintegral_eq_lintegral_fiberMeasure`,
  `Euclidean.integral_eq_integral_fiberMeasure`: the fibre measures disintegrate `V`.
* `Euclidean.compProd_eq_iff_ae_eq_fiberMeasure`,
  `Euclidean.ae_eq_fiberMeasure_of_forall_apply_prod_eq`: uniqueness, among s-finite kernels and
  among families of probability measures.
* `Euclidean.ae_fiberMeasure_restrictOpens`, `Euclidean.fiberMeasure_restrict_ae_eq`,
  `Euclidean.fiberMeasure_smul_ae_eq`: restricting a varifold to an open subset, or to the pairs
  over a Borel set, or scaling it, does not change its fibre measures.
* `Euclidean.ae_tendsto_setAverage_fiberMeasure`,
  `Euclidean.ae_tendsto_setAverage_closedBall_fiberMeasure`: at `‖V‖`-almost every `x`, for
  every continuous `f`, the averages `‖V‖(B_r(x))⁻¹ ∫_{B_r(x) × G(E, k)} f dV` tend to
  `∫ f(x, S) dν^x(S)` as `r → 0⁺`, for open and for closed balls.
* `Euclidean.ae_fiberMeasure_eq_dirac_iff`: at `‖V‖`-almost every `x` the fibre measure is the Dirac
  mass `δ_{P x}`, exactly when `V` is carried by the graph of the plane field `P`. In particular
  (`Euclidean.ae_fiberMeasure_rectifiableVarifold`) the fibre measure of `v(S, θ)` at almost every
  point for its weight is the Dirac mass at the tangent plane of `S`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, 38.4.
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter Topology Metric TauCeti
open scoped ENNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {k : ℕ} {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}

/-! ### Fibre measures -/

/-- The **fibre measures** of a varifold `V` on `W`: the kernel `x ↦ ν^x` of probability measures on
`G(E, k)` with `∫ f dV = ∫ ∫ f(x, S) dν^x(S) d‖V‖(x)` (Simon, *Lectures on Geometric Measure
Theory*, 38.4). It is unique `‖V‖`-almost everywhere
(`Euclidean.compProd_eq_iff_ae_eq_fiberMeasure`). If `E` has no `k`-planes, it is `0`. -/
noncomputable def fiberMeasure (V : Measure (W × grassmannian ℝ E k)) [SigmaFinite V.fst] :
    Kernel W (grassmannian ℝ E k) :=
  open scoped Classical in
  if _ : Nonempty (grassmannian ℝ E k) then V.sigmaFiniteCondKernel else 0

section SigmaFinite

variable [SigmaFinite V.fst]

/-- When `E` has `k`-planes, the kernel of fibre measures is the conditional kernel of `V` over its
first marginal. -/
theorem fiberMeasure_eq_sigmaFiniteCondKernel [h : Nonempty (grassmannian ℝ E k)] :
    fiberMeasure V = V.sigmaFiniteCondKernel :=
  dite_eq_left h

/-- When `E` has `k`-planes, every fibre measure is a probability measure. -/
instance isMarkovKernel_fiberMeasure [Nonempty (grassmannian ℝ E k)] :
    IsMarkovKernel (fiberMeasure V) :=
  fiberMeasure_eq_sigmaFiniteCondKernel (V := V) ▸ inferInstance

instance isFiniteKernel_fiberMeasure : IsFiniteKernel (fiberMeasure V) := by
  rcases isEmpty_or_nonempty (grassmannian ℝ E k) with h | h
  · rw [fiberMeasure, dite_eq_right (not_nonempty_iff.2 h)]
    infer_instance
  · infer_instance

/-- At `‖V‖`-almost every point the fibre measure is a probability measure. -/
theorem ae_isProbabilityMeasure_fiberMeasure :
    ∀ᵐ x ∂V.fst, IsProbabilityMeasure (fiberMeasure V x) := by
  rcases isEmpty_or_nonempty (grassmannian ℝ E k) with h | h
  · simp [Measure.eq_zero_of_isEmpty V]
  · exact Eventually.of_forall inferInstance

/-- **Disintegration**: `V` is the composition of its weight with the kernel of its fibre
measures. -/
@[simp]
theorem compProd_fst_fiberMeasure : V.fst ⊗ₘ fiberMeasure V = V := by
  rcases isEmpty_or_nonempty (grassmannian ℝ E k) with h | h
  · exact Subsingleton.elim _ _
  · rw [fiberMeasure_eq_sigmaFiniteCondKernel, Measure.compProd_fst_sigmaFiniteCondKernel]

/-- A property that holds `V`-almost everywhere holds, at `‖V‖`-almost every point `x`, for
`ν^x`-almost every plane. -/
theorem ae_ae_fiberMeasure_of_ae {p : W × grassmannian ℝ E k → Prop} (h : ∀ᵐ q ∂V, p q) :
    ∀ᵐ x ∂V.fst, ∀ᵐ S ∂fiberMeasure V x, p (x, S) :=
  Measure.ae_ae_of_ae_compProd (by rwa [compProd_fst_fiberMeasure])

/-- `∫⁻ f dV = ∫⁻ ∫⁻ f(x, S) dν^x(S) d‖V‖(x)` for every `V`-almost everywhere
measurable `f`. -/
theorem lintegral_eq_lintegral_fiberMeasure {f : W × grassmannian ℝ E k → ℝ≥0∞}
    (hf : AEMeasurable f V) : ∫⁻ p, f p ∂V = ∫⁻ x, ∫⁻ S, f (x, S) ∂fiberMeasure V x ∂V.fst := by
  conv_lhs => rw [← compProd_fst_fiberMeasure (V := V)]
  exact Measure.lintegral_compProd₀ (by rwa [compProd_fst_fiberMeasure])

/-- `∫ f dV = ∫ ∫ f(x, S) dν^x(S) d‖V‖(x)` for every integrable `f`. -/
theorem integral_eq_integral_fiberMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : W × grassmannian ℝ E k → F} (hf : Integrable f V) :
    ∫ p, f p ∂V = ∫ x, ∫ S, f (x, S) ∂fiberMeasure V x ∂V.fst := by
  conv_lhs => rw [← compProd_fst_fiberMeasure (V := V)]
  exact Measure.integral_compProd (by rwa [compProd_fst_fiberMeasure])

/-- **Uniqueness of the fibre measures**, among families: if `x ↦ ν x` is a family of
measures on `G(E, k)`, `‖V‖`-almost all of them probability measures, and
`V(A × B) = ∫⁻_A ν x(B) d‖V‖(x)` for all measurable `A` and `B`, then `ν x` is the fibre measure at
`‖V‖`-almost every `x`. The family is not assumed to depend measurably on `x`. -/
theorem ae_eq_fiberMeasure_of_forall_apply_prod_eq {ν : W → Measure (grassmannian ℝ E k)}
    (hprob : ∀ᵐ x ∂V.fst, IsProbabilityMeasure (ν x))
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → V (A ×ˢ B) = ∫⁻ x in A, ν x B ∂V.fst) :
    ν =ᵐ[V.fst] fiberMeasure V :=
  Measure.ae_eq_of_compProd_fst_eq_of_forall_apply_prod_eq compProd_fst_fiberMeasure hprob h

/-- **Uniqueness of the fibre measures**: an s-finite kernel disintegrates `V` over its weight
exactly when it gives the fibre measures at `‖V‖`-almost every point. -/
theorem compProd_eq_iff_ae_eq_fiberMeasure {κ : Kernel W (grassmannian ℝ E k)} [IsSFiniteKernel κ] :
    V.fst ⊗ₘ κ = V ↔ κ =ᵐ[V.fst] fiberMeasure V :=
  Measure.compProd_eq_iff_ae_eq compProd_fst_fiberMeasure

/-! ### Fibre measures of restrictions and multiples -/

/-- The varifold `V⌞A` has the fibre measures of `V` at `‖V‖`-almost every point of the Borel set
`A`. -/
theorem fiberMeasure_restrict_ae_eq {A : Set W} (hA : MeasurableSet A) :
    fiberMeasure (V.restrict (Prod.fst ⁻¹' A)) =ᵐ[V.fst.restrict A] fiberMeasure V := by
  have hfst : (V.restrict (Prod.fst ⁻¹' A)).fst = V.fst.restrict A :=
    (Measure.restrict_map measurable_fst hA).symm
  rw [← hfst]
  refine (compProd_eq_iff_ae_eq_fiberMeasure.1 ?_).symm
  rw [hfst, Measure.compProd_restrict_left _ _ hA, compProd_fst_fiberMeasure, prod_univ]

/-- Scaling a varifold does not change its fibre measures. The multiple `c • V` is only assumed to
have σ-finite first marginal, which is automatic for `c : ℝ≥0`. -/
theorem fiberMeasure_smul_ae_eq {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R)
    [SigmaFinite (c • V).fst] : fiberMeasure (c • V) =ᵐ[(c • V).fst] fiberMeasure V := by
  refine (compProd_eq_iff_ae_eq_fiberMeasure.1 ?_).symm
  rw [Measure.fst_smul, ← smul_one_smul ℝ≥0∞ c V.fst, Measure.compProd_smul_left,
    compProd_fst_fiberMeasure, smul_one_smul]

/-! ### Fibre measures of plane fields -/

/-- At `‖V‖`-almost every `x` the fibre measure of `V` is the Dirac mass at `P x`, exactly when `V`
is carried by the graph of the plane field `P`. -/
theorem ae_fiberMeasure_eq_dirac_iff {P : W → grassmannian ℝ E k} :
    (∀ᵐ x ∂V.fst, fiberMeasure V x = Measure.dirac (P x)) ↔ ∀ᵐ p ∂V, p.2 = P p.1 :=
  Measure.ae_eq_dirac_iff_of_compProd_fst_eq compProd_fst_fiberMeasure

end SigmaFinite

variable [BorelSpace E]

/-! ### Fibre measures of restrictions to open subsets -/

/-- The first marginal of the restriction of a varifold to an open subset is σ-finite. -/
instance sigmaFinite_fst_restrictOpens [SigmaFinite V.fst] {W' : Opens E} (h : W' ≤ W) :
    SigmaFinite (restrictOpens V h).fst := by
  rw [fst_restrictOpens]
  exact .comap _ (W'.isOpen.measurableSet.measurableEmbedding_inclusion h).measurable.nullMeasurable

/-- The restriction of `V` to an open `W' ⊆ W` has the fibre measures of `V` at almost every point
of `W'` for its weight. -/
theorem ae_fiberMeasure_restrictOpens [SigmaFinite V.fst] {W' : Opens E} (h : W' ≤ W) :
    ∀ᵐ x ∂(restrictOpens V h).fst,
      fiberMeasure (restrictOpens V h) x = fiberMeasure V (inclusion h x) := by
  have hi : MeasurableEmbedding (inclusion h : W' → W) :=
    W'.isOpen.measurableSet.measurableEmbedding_inclusion h
  have hκ : (restrictOpens V h).fst ⊗ₘ (fiberMeasure V).comap (inclusion h) hi.measurable =
      restrictOpens V h := by
    have : IsSFiniteKernel (fiberMeasure V) := inferInstance
    have hc := hi.comap_compProd V.fst (fiberMeasure V)
    rw [compProd_fst_fiberMeasure] at hc
    rw [fst_restrictOpens, restrictOpens_def]
    exact hc.symm
  filter_upwards [compProd_eq_iff_ae_eq_fiberMeasure.1 hκ] with x hx
  rw [← hx, Kernel.comap_apply]

/-! ### Fibre measures of a rectifiable varifold -/

/-- For a countably `k`-rectifiable, null measurable set `S`, the fibre measure of `v(S, θ)` at
almost every point for its weight is the Dirac mass at the tangent plane of `S`. -/
theorem ae_fiberMeasure_rectifiableVarifold {S : Set E} {θ : E → ℝ≥0∞}
    [SigmaFinite (rectifiableVarifold k W S θ).fst] (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) {P : E → grassmannian ℝ E k}
    (hP : IsTangentPlaneField k S fun x ↦ (P x : E →L[ℝ] E).range) :
    ∀ᵐ x ∂(rectifiableVarifold k W S θ).fst,
      fiberMeasure (rectifiableVarifold k W S θ) x = Measure.dirac (P x) := by
  -- `P` agrees almost everywhere with a measurable tangent plane field `P'`.
  obtain ⟨P', hPm', hP'⟩ := hS.exists_measurable_isTangentPlaneField hSm (P 0)
  have h := (ae_fiberMeasure_eq_dirac_iff (P := fun x : W ↦ P' x)).2
    ((eq_rectifiableVarifold_iff (W := W) (θ := θ) hS hSm hPm' hP').1 rfl).2
  have hPP' : ∀ᵐ x ∂weight (rectifiableVarifold k W S θ), P x = P' x := by
    rw [weight_rectifiableVarifold hS hSm]
    refine (withDensity_absolutelyContinuous _ _).ae_le <|
      ae_restrict_of_ae_restrict_of_subset inter_subset_left ((ae_restrict_iff'₀ hSm).2 ?_)
    filter_upwards [hP.ae_eq hP' hS hSm] with x hx hxS using grassmannian.ext_range (hx hxS)
  filter_upwards [h, ae_weight_iff.1 hPP'] with x hx hxP
  rw [hx, hxP]

/-! ### Fibre measures as limits of averages over balls -/

/-- **Fibre measures are limits of averages over balls** (Simon, *Lectures on Geometric Measure
Theory*, 38.4). At `‖V‖`-almost every `x ∈ W`, for every continuous function `f` on `W × G(E, k)`,
the averages `‖V‖(B_r(x))⁻¹ ∫_{B_r(x) × G(E, k)} f dV` tend to `∫ f(x, S) dν^x(S)` as `r → 0⁺`. The
exceptional null set does not depend on `f`. -/
theorem ae_tendsto_setAverage_fiberMeasure [IsFiniteMeasureOnCompacts V] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ᵐ x ∂V.fst, ∀ f : C(W × grassmannian ℝ E k, F),
      Tendsto (fun r ↦ ⨍ p in Prod.fst ⁻¹' ball x r, f p ∂V) (𝓝[>] 0)
        (𝓝 (∫ S, f (x, S) ∂fiberMeasure V x)) :=
  Kernel.ae_tendsto_setAverage_preimage_ball compProd_fst_fiberMeasure

/-- The averages of a continuous function over closed balls also tend to its integral against the
fibre measure, at `‖V‖`-almost every point. -/
theorem ae_tendsto_setAverage_closedBall_fiberMeasure [IsFiniteMeasureOnCompacts V] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ᵐ x ∂V.fst, ∀ f : C(W × grassmannian ℝ E k, F),
      Tendsto (fun r ↦ ⨍ p in Prod.fst ⁻¹' closedBall x r, f p ∂V) (𝓝[>] 0)
        (𝓝 (∫ S, f (x, S) ∂fiberMeasure V x)) :=
  Kernel.ae_tendsto_setAverage_preimage_closedBall compProd_fst_fiberMeasure

end Euclidean
