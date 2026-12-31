/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Rectifiable.Varifold
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Covering.Besicovitch
import TauCeti.Probability.Kernel.Disintegration.Differentiation

/-!
# Fibre measures of a varifold

Let `E` be a finite-dimensional real inner product space, `W ⊆ E` open and `V` a `k`-varifold on
`W`, a measure on `W × G(E, k)` that is finite on compact sets. The **fibre measures** of `V` are a
family `x ↦ ν^x` of Borel probability measures on `G(E, k)` with

`∫ f dV = ∫ ∫ f(x, S) dν^x(S) d‖V‖(x)`

for every nonnegative Borel function `f`: the measure `ν^x` describes how `V` distributes its
planes at the point `x`. They are the disintegration `Euclidean.fibreMeasure V` of `V` over its
weight, a kernel from `W` to `G(E, k)`, and are unique at `‖V‖`-almost every point. Here the weight
`‖V‖`, a measure on `E` carried by `W`, is read on `W` as the first marginal `V.fst`: a property
holds at `‖V‖`-almost every point exactly when it holds at `V.fst`-almost every point of `W`
(`Euclidean.ae_weight_iff`).

If `E` has no `k`-planes, then `V = 0` and there is no probability measure on `G(E, k)`; the kernel
is then `0`.

## Main declarations

* `Euclidean.fibreMeasure V`: the kernel of fibre measures of `V`.

## Main results

* `Euclidean.fst_compProd_fibreMeasure`, `Euclidean.lintegral_eq_lintegral_fibreMeasure`,
  `Euclidean.integral_eq_integral_fibreMeasure`: the fibre measures disintegrate `V`.
* `Euclidean.fst_compProd_eq_iff`, `Euclidean.ae_eq_fibreMeasure_of_forall_lintegral_eq`:
  uniqueness, among s-finite kernels and among families of probability measures.
* `Euclidean.ae_tendsto_setAverage_fibreMeasure`,
  `Euclidean.ae_tendsto_setAverage_closedBall_fibreMeasure`: at `‖V‖`-almost every `x`, for
  every continuous `f`, the averages `‖V‖(B_r(x))⁻¹ ∫_{B_r(x) × G(E, k)} f dV` tend to
  `∫ f(x, S) dν^x(S)` as `r → 0⁺`, for open and for closed balls.
* `Euclidean.ae_fibreMeasure_eq_dirac_iff`: the fibre measures are the Dirac masses `δ_{P x}`
  exactly when `V` is carried by the graph of the plane field `P`. In particular
  (`Euclidean.ae_fibreMeasure_rectifiableVarifold`) the fibre measures of `v(S, θ)` are the Dirac
  masses at the tangent planes of `S`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, 38.4.
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter Topology Metric TauCeti
open scoped ENNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {k : ℕ} {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}

/-- The Grassmannian `G(E, k)`, a compact set of operators, is a standard Borel space. -/
instance standardBorelSpace_grassmannian : StandardBorelSpace (grassmannian ℝ E k) :=
  isClosed_grassmannian.measurableSet.standardBorel

/-! ### Fibre measures -/

/-- The **fibre measures** of a varifold `V` on `W`: the kernel `x ↦ ν^x` of probability measures on
`G(E, k)` with `∫ f dV = ∫ ∫ f(x, S) dν^x(S) d‖V‖(x)` (Simon, *Lectures on Geometric Measure
Theory*, 38.4). It is unique `‖V‖`-almost everywhere (`Euclidean.fst_compProd_eq_iff`). If `E` has
no `k`-planes, it is `0`. -/
noncomputable def fibreMeasure (V : Measure (W × grassmannian ℝ E k)) [SigmaFinite V.fst] :
    Kernel W (grassmannian ℝ E k) :=
  open scoped Classical in
  if _ : Nonempty (grassmannian ℝ E k) then V.sigmaFiniteCondKernel else 0

section SigmaFinite

variable [SigmaFinite V.fst]

/-- When `E` has `k`-planes, the kernel of fibre measures is the conditional kernel of `V` over its
first marginal. -/
theorem fibreMeasure_eq_sigmaFiniteCondKernel [h : Nonempty (grassmannian ℝ E k)] :
    fibreMeasure V = V.sigmaFiniteCondKernel :=
  dite_eq_left h

/-- When `E` has `k`-planes, every fibre measure is a probability measure. -/
instance isMarkovKernel_fibreMeasure [Nonempty (grassmannian ℝ E k)] :
    IsMarkovKernel (fibreMeasure V) :=
  fibreMeasure_eq_sigmaFiniteCondKernel (V := V) ▸ inferInstance

instance isFiniteKernel_fibreMeasure : IsFiniteKernel (fibreMeasure V) := by
  rcases isEmpty_or_nonempty (grassmannian ℝ E k) with h | h
  · rw [fibreMeasure, dite_eq_right (not_nonempty_iff.2 h)]
    infer_instance
  · infer_instance

/-- At `‖V‖`-almost every point the fibre measure is a probability measure. -/
theorem ae_isProbabilityMeasure_fibreMeasure :
    ∀ᵐ x ∂V.fst, IsProbabilityMeasure (fibreMeasure V x) := by
  rcases isEmpty_or_nonempty (grassmannian ℝ E k) with h | h
  · simp [Measure.eq_zero_of_isEmpty V]
  · exact Eventually.of_forall inferInstance

/-- **Disintegration**: `V` is the composition of its weight with the kernel of its fibre
measures. -/
@[simp]
theorem fst_compProd_fibreMeasure : V.fst ⊗ₘ fibreMeasure V = V := by
  rcases isEmpty_or_nonempty (grassmannian ℝ E k) with h | h
  · exact Subsingleton.elim _ _
  · rw [fibreMeasure_eq_sigmaFiniteCondKernel, Measure.compProd_fst_sigmaFiniteCondKernel]

/-- A property that holds `V`-almost everywhere holds, at `‖V‖`-almost every point `x`, for
`ν^x`-almost every plane. -/
theorem ae_ae_fibreMeasure_of_ae {p : W × grassmannian ℝ E k → Prop} (h : ∀ᵐ q ∂V, p q) :
    ∀ᵐ x ∂V.fst, ∀ᵐ S ∂fibreMeasure V x, p (x, S) :=
  Measure.ae_ae_of_ae_compProd (by rwa [fst_compProd_fibreMeasure])

/-- `∫⁻ f dV = ∫⁻ ∫⁻ f(x, S) dν^x(S) d‖V‖(x)` for every `V`-almost everywhere
measurable `f`. -/
theorem lintegral_eq_lintegral_fibreMeasure {f : W × grassmannian ℝ E k → ℝ≥0∞}
    (hf : AEMeasurable f V) : ∫⁻ p, f p ∂V = ∫⁻ x, ∫⁻ S, f (x, S) ∂fibreMeasure V x ∂V.fst := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hg' : ∫⁻ p, g p ∂V = ∫⁻ x, ∫⁻ S, g (x, S) ∂fibreMeasure V x ∂V.fst := by
    conv_lhs => rw [← fst_compProd_fibreMeasure (V := V)]
    exact Measure.lintegral_compProd hg
  rw [lintegral_congr_ae hfg, hg']
  exact lintegral_congr_ae ((ae_ae_fibreMeasure_of_ae hfg).mono fun x hx ↦
    (lintegral_congr_ae hx).symm)

/-- `∫ f dV = ∫ ∫ f(x, S) dν^x(S) d‖V‖(x)` for every integrable `f`. -/
theorem integral_eq_integral_fibreMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : W × grassmannian ℝ E k → F} (hf : Integrable f V) :
    ∫ p, f p ∂V = ∫ x, ∫ S, f (x, S) ∂fibreMeasure V x ∂V.fst := by
  conv_lhs => rw [← fst_compProd_fibreMeasure (V := V)]
  exact Measure.integral_compProd (by rwa [fst_compProd_fibreMeasure])

/-- **Uniqueness of the fibre measures**, among families: if `x ↦ ν x` is a family of
measures on `G(E, k)`, `‖V‖`-almost all of them probability measures, and
`∫⁻ f dV = ∫⁻ ∫⁻ f(x, S) dν x(S) d‖V‖(x)` for every measurable `f`, then `ν x` is the fibre measure
at `‖V‖`-almost every `x`. The family is not assumed to depend measurably on `x`. -/
theorem ae_eq_fibreMeasure_of_forall_lintegral_eq {ν : W → Measure (grassmannian ℝ E k)}
    (hprob : ∀ᵐ x ∂V.fst, IsProbabilityMeasure (ν x))
    (h : ∀ f : W × grassmannian ℝ E k → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂V = ∫⁻ x, ∫⁻ S, f (x, S) ∂ν x ∂V.fst) :
    ν =ᵐ[V.fst] fibreMeasure V := by
  rcases isEmpty_or_nonempty (grassmannian ℝ E k) with hE | hE
  · simp [Measure.eq_zero_of_isEmpty V, EventuallyEq]
  · rw [fibreMeasure_eq_sigmaFiniteCondKernel]
    exact V.ae_eq_sigmaFiniteCondKernel_of_forall_lintegral_eq hprob h

/-- **Uniqueness of the fibre measures**: an s-finite kernel disintegrates `V` over its weight
exactly when it gives the fibre measures at `‖V‖`-almost every point. -/
theorem fst_compProd_eq_iff {κ : Kernel W (grassmannian ℝ E k)} [IsSFiniteKernel κ] :
    V.fst ⊗ₘ κ = V ↔ κ =ᵐ[V.fst] fibreMeasure V := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [Measure.compProd_congr h, fst_compProd_fibreMeasure]⟩
  refine ae_eq_fibreMeasure_of_forall_lintegral_eq
    (Measure.ae_isProbabilityMeasure_of_fst_compProd_eq h) fun f hf ↦ ?_
  conv_lhs => rw [← h]
  exact Measure.lintegral_compProd hf

/-! ### Fibre measures of plane fields -/

/-- The fibre measures of `V` are the Dirac masses at the planes `P x` exactly when `V` is carried
by the graph of the plane field `P`. -/
theorem ae_fibreMeasure_eq_dirac_iff {P : W → grassmannian ℝ E k} :
    (∀ᵐ x ∂V.fst, fibreMeasure V x = Measure.dirac (P x)) ↔ ∀ᵐ p ∂V, p.2 = P p.1 := by
  rcases isEmpty_or_nonempty (grassmannian ℝ E k) with h | h
  · simp [Measure.eq_zero_of_isEmpty V]
  · rw [fibreMeasure_eq_sigmaFiniteCondKernel, V.ae_sigmaFiniteCondKernel_eq_dirac_iff]

end SigmaFinite

variable [BorelSpace E]

/-! ### The weight as the first marginal -/

/-- A property holds at `‖V‖`-almost every point exactly when it holds at almost every point of
`W` for the first marginal of `V`. -/
theorem ae_weight_iff {p : E → Prop} : (∀ᵐ x ∂weight V, p x) ↔ ∀ᵐ x : W ∂V.fst, p x := by
  have he : MeasurableEmbedding (Subtype.val : W → E) := .subtypeVal W.isOpen.measurableSet
  -- `Measure.fst` is by definition the pushforward along `Prod.fst`.
  rw [weight_eq_map_map_fst, he.ae_map_iff, Measure.fst]

/-- The first marginal of a varifold is finite on the compact subsets of `W`. -/
instance isFiniteMeasureOnCompacts_fst [IsFiniteMeasureOnCompacts V] :
    IsFiniteMeasureOnCompacts V.fst :=
  Measure.isFiniteMeasureOnCompacts_map_of_isProperMap V isProperMap_fst_of_compactSpace

/-! ### Fibre measures of a rectifiable varifold -/

/-- The fibre measures of `v(S, θ)` are the Dirac masses at the tangent planes of `S`. -/
theorem ae_fibreMeasure_rectifiableVarifold {S : Set E} {θ : E → ℝ≥0∞}
    [SigmaFinite (rectifiableVarifold k W S θ).fst] (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) {P : E → grassmannian ℝ E k}
    (hP : IsTangentPlaneField k S fun x ↦ (P x : E →L[ℝ] E).range) :
    ∀ᵐ x ∂(rectifiableVarifold k W S θ).fst,
      fibreMeasure (rectifiableVarifold k W S θ) x = Measure.dirac (P x) := by
  -- `P` agrees almost everywhere with a measurable tangent plane field `P'`.
  obtain ⟨P', hPm', hP'⟩ := hS.exists_measurable_isTangentPlaneField hSm (P 0)
  have h := (ae_fibreMeasure_eq_dirac_iff (P := fun x : W ↦ P' x)).2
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
theorem ae_tendsto_setAverage_fibreMeasure [IsFiniteMeasureOnCompacts V] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ᵐ x ∂V.fst, ∀ f : C(W × grassmannian ℝ E k, F),
      Tendsto (fun r ↦ ⨍ p in Prod.fst ⁻¹' ball x r, f p ∂V) (𝓝[>] 0)
        (𝓝 (∫ S, f (x, S) ∂fibreMeasure V x)) :=
  Kernel.ae_tendsto_setAverage_preimage_ball fst_compProd_fibreMeasure

/-- The averages of a continuous function over closed balls also tend to its integral against the
fibre measure, at `‖V‖`-almost every point. -/
theorem ae_tendsto_setAverage_closedBall_fibreMeasure [IsFiniteMeasureOnCompacts V] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ᵐ x ∂V.fst, ∀ f : C(W × grassmannian ℝ E k, F),
      Tendsto (fun r ↦ ⨍ p in Prod.fst ⁻¹' closedBall x r, f p ∂V) (𝓝[>] 0)
        (𝓝 (∫ S, f (x, S) ∂fibreMeasure V x)) :=
  Kernel.ae_tendsto_setAverage_preimage_closedBall fst_compProd_fibreMeasure

end Euclidean
