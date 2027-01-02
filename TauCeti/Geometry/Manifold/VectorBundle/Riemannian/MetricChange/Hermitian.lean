/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.MetricChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Complex

/-!
# Smooth families of isometries between Hermitian metrics

Let `E` be a complex vector bundle of finite rank. A Hermitian metric on `E` is determined by its
real part, a real metric invariant under multiplication by `i`. If `h` and `k` are two such metrics,
the canonical transport from `h` to `k` (`ContinuousLinearMap.metricChangeBetween`), the inverse
square root of the Riesz operator of `k` relative to `h`, commutes with multiplication by `i`
(`ContinuousLinearMap.metricChangeBetween_I_smul`): multiplication by `i` is a linear change of
coordinates preserving both metrics, and the transport is natural. So it is a complex-linear
isometry from `h` to `k` (`Bundle.ContMDiffRiemannianMetric.complexMetricChangeBetween`).

For a family `h_p` of `i`-invariant metrics whose inner products are jointly `C^n` in the parameter
and the point, and a fixed one `k`, the transports from `h_p` to `k` and their inverses are jointly
`C^n` (`Bundle.ContMDiffRiemannianMetric.contMDiff_complexMetricChangeBetween`). They identify the
Hermitian bundles `(E, h_p)` with the fixed Hermitian bundle `(E, k)`.

## References

* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007, Chapter 1
  (positive square roots and congruences of inner products).
-/

public section

noncomputable section

open Bundle InnerProductSpace
open scoped ContDiff Manifold

/-- The Riesz operator of a real bilinear form, written as Mathlib's `InnerProductSpace.Dual`
writes it. -/
local postfix:1024 "♯" => continuousLinearMapOfBilin (𝕜 := ℝ)

namespace Bundle.ContMDiffRiemannianMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {F : Type*} [NormedAddCommGroup F]

section InnerProductFibres

/-! ### Fibres with inner products

The transports of `ContinuousLinearMap.metricChangeBetween` are formed with respect to inner
products on the fibres. -/

variable [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, ContinuousConstSMul ℂ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, FiniteDimensional ℝ (E x)]

/-- `Bundle.ContMDiffRiemannianMetric.complexMetricChangeBetween` for a bundle whose fibres carry
some inner products, with respect to which the Riesz operators of the metrics are formed. -/
private def complexMetricChangeBetweenAux (h k : ContMDiffRiemannianMetric IB n F E)
    (hh : ∀ x (v w : E x), h.inner x (Complex.I • v) (Complex.I • w) = h.inner x v w)
    (hk : ∀ x (v w : E x), k.inner x (Complex.I • v) (Complex.I • w) = k.inner x v w) (x : B) :
    E x ≃L[ℂ] E x :=
  ContinuousLinearMap.complexMetricChangeBetweenEquiv
    (h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner x)
    (k.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner x)
    (hh x) (hk x)

variable {h k : ContMDiffRiemannianMetric IB n F E}
  (hh : ∀ x (v w : E x), h.inner x (Complex.I • v) (Complex.I • w) = h.inner x v w)
  (hk : ∀ x (v w : E x), k.inner x (Complex.I • v) (Complex.I • w) = k.inner x v w)

private theorem complexMetricChangeBetweenAux_apply (x : B) (v : E x) :
    h.complexMetricChangeBetweenAux k hh hk x v = (h.inner x).metricChangeBetween (k.inner x) v :=
  ContinuousLinearMap.complexMetricChangeBetweenEquiv_apply _ _ _ _ v

private theorem complexMetricChangeBetweenAux_symm (x : B) :
    (h.complexMetricChangeBetweenAux k hh hk x).symm =
      k.complexMetricChangeBetweenAux h hk hh x :=
  ContinuousLinearMap.complexMetricChangeBetweenEquiv_symm _ _ _ _

private theorem inner_complexMetricChangeBetweenAux (x : B) (v w : E x) :
    k.inner x (h.complexMetricChangeBetweenAux k hh hk x v)
      (h.complexMetricChangeBetweenAux k hh hk x w) = h.inner x v w := by
  rw [complexMetricChangeBetweenAux_apply, complexMetricChangeBetweenAux_apply]
  exact ContinuousLinearMap.apply_metricChangeBetween_metricChangeBetween _ _
    (h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner x)
    (k.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner x) v w

/-- The transports are jointly `C^n` if both metrics are; either may vary with the parameter. -/
private theorem contMDiff_complexMetricChangeBetweenAux
    {h k : P → ContMDiffRiemannianMetric IB n F E}
    (hh : ∀ p x (v w : E x), (h p).inner x (Complex.I • v) (Complex.I • w) = (h p).inner x v w)
    (hk : ∀ p x (v w : E x), (k p).inner x (Complex.I • v) (Complex.I • w) = (k p).inner x v w)
    (hhs : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 ((h q.1).inner q.2)))
    (hks : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 ((k q.1).inner q.2))) :
    ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) q.2
        (((h q.1).complexMetricChangeBetweenAux (k q.1) (hh q.1) (hk q.1) q.2 :
          E q.2 →L[ℂ] E q.2).restrictScalars ℝ)) := by
  have hpos (h : ContMDiffRiemannianMetric IB n F E) (x : B) : IsStrictlyPositive (h.inner x)♯ :=
    h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner x
  refine (hhs.clm_bundle_metricChangeBetween hks (fun q ↦ hpos (h q.1) q.2)
    fun q ↦ hpos (k q.1) q.2).congr fun q ↦ congrArg (TotalSpace.mk' (F →L[ℝ] F) q.2) ?_
  ext v
  exact complexMetricChangeBetweenAux_apply (hh q.1) (hk q.1) q.2 v

end InnerProductFibres

variable [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The canonical transport from `h` to `k` in the fibre over `x`, for metrics on a complex vector
bundle of finite rank that are invariant under multiplication by `i`. It is
`ContinuousLinearMap.metricChangeBetween`, formed with respect to the inner product `k`, as a
complex-linear automorphism of the fibre, and it is an isometry from `h` to `k`
(`Bundle.ContMDiffRiemannianMetric.inner_complexMetricChangeBetween`). -/
def complexMetricChangeBetween (h k : ContMDiffRiemannianMetric IB n F E)
    (hh : ∀ x (v w : E x), h.inner x (Complex.I • v) (Complex.I • w) = h.inner x v w)
    (hk : ∀ x (v w : E x), k.inner x (Complex.I • v) (Complex.I • w) = k.inner x v w) (x : B) :
    E x ≃L[ℂ] E x :=
  -- The metric `k` supplies the inner products in which the transport is formed.
  letI : RiemannianBundle E := ⟨k.toRiemannianMetric⟩
  have (x : B) : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  complexMetricChangeBetweenAux (E := E) h k hh hk x

/-- The canonical transport from `h` to `k` is an isometry from `h` to `k`. -/
@[simp]
theorem inner_complexMetricChangeBetween (h k : ContMDiffRiemannianMetric IB n F E)
    (hh : ∀ x (v w : E x), h.inner x (Complex.I • v) (Complex.I • w) = h.inner x v w)
    (hk : ∀ x (v w : E x), k.inner x (Complex.I • v) (Complex.I • w) = k.inner x v w) (x : B)
    (v w : E x) :
    k.inner x (h.complexMetricChangeBetween k hh hk x v)
      (h.complexMetricChangeBetween k hh hk x w) = h.inner x v w :=
  letI : RiemannianBundle E := ⟨k.toRiemannianMetric⟩
  have (x : B) : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  inner_complexMetricChangeBetweenAux (E := E) hh hk x v w

section Family

variable {h : P → ContMDiffRiemannianMetric IB n F E} (k : ContMDiffRiemannianMetric IB n F E)
  (hh : ∀ p x (v w : E x), (h p).inner x (Complex.I • v) (Complex.I • w) = (h p).inner x v w)
  (hk : ∀ x (v w : E x), k.inner x (Complex.I • v) (Complex.I • w) = k.inner x v w)
  (hhs : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
    (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 ((h q.1).inner q.2)))

include hhs

/-- **Isometries between a smooth family of Hermitian metrics and a fixed one.** Let `h_p` be a
family of real metrics on a complex vector bundle of finite rank, invariant under multiplication by
`i`, whose inner products are jointly `C^n` in the parameter `p` and the point, and let `k` be
another `C^n` metric invariant under multiplication by `i`. The canonical transports from `h_p` to
`k` are jointly `C^n` in `p` and the point. -/
theorem contMDiff_complexMetricChangeBetween :
    ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) q.2
        (((h q.1).complexMetricChangeBetween k (hh q.1) hk q.2 :
          E q.2 →L[ℂ] E q.2).restrictScalars ℝ)) :=
  letI : RiemannianBundle E := ⟨k.toRiemannianMetric⟩
  have (x : B) : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  (contMDiff_complexMetricChangeBetweenAux (E := E) (k := fun _ ↦ k) hh (fun _ ↦ hk) hhs
    (k.contMDiff.comp contMDiff_snd)).congr fun _ ↦ rfl

/-- The inverses of the canonical transports from a jointly `C^n` family `h_p` of metrics invariant
under multiplication by `i` to a fixed one are jointly `C^n` in `p` and the point. -/
theorem contMDiff_complexMetricChangeBetween_symm :
    ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) q.2
        ((((h q.1).complexMetricChangeBetween k (hh q.1) hk q.2).symm :
          E q.2 →L[ℂ] E q.2).restrictScalars ℝ)) := by
  let : RiemannianBundle E := ⟨k.toRiemannianMetric⟩
  have (x : B) : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  refine (contMDiff_complexMetricChangeBetweenAux (E := E) (h := fun _ ↦ k) (fun _ ↦ hk) hh
    (k.contMDiff.comp contMDiff_snd) hhs).congr fun q ↦ congrArg (TotalSpace.mk' (F →L[ℝ] F) q.2) ?_
  exact congr(($(complexMetricChangeBetweenAux_symm (E := E) (hh q.1) hk q.2) :
    E q.2 →L[ℂ] E q.2).restrictScalars ℝ)

end Family

end Bundle.ContMDiffRiemannianMetric
