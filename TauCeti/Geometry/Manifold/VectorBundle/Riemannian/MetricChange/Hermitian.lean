/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.MetricChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# Smooth families of isometries between Hermitian metrics

Let `E` be a complex vector bundle of finite rank. A Hermitian metric on `E` is determined by its
real part, a real metric invariant under multiplication by `i`. If `h` and `k` are two such metrics,
the canonical transport from `h` to `k` (`ContinuousLinearMap.metricChangeBetween`), the inverse
square root of the Riesz operator of `k` relative to `h`, commutes with multiplication by `i`
(`ContinuousLinearMap.metricChangeBetween_I_smul`): multiplication by `i` is a linear change of
coordinates preserving both metrics, and the transport is natural. So it is a complex-linear
isometry from `h` to `k`.

For a family `h_p` of `i`-invariant metrics whose inner products are jointly `C^n` in the parameter
and the point, and a fixed one `k`, this gives complex-linear isometries `T_p` from `h_p` to `k`
which, with their inverses, are jointly `C^n`
(`Bundle.ContMDiffRiemannianMetric.exists_contMDiff_complexLinear_isometry`). They identify the
Hermitian bundles `(E, h_p)` with the fixed Hermitian bundle `(E, k)`.

## References

* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007, Chapter 1
  (positive square roots and congruences of inner products).
-/

public section

open Bundle InnerProductSpace
open scoped ContDiff Manifold

/-- The Riesz operator of a real bilinear form, written as Mathlib's `InnerProductSpace.Dual`
writes it. -/
local postfix:1024 "♯" => continuousLinearMapOfBilin (𝕜 := ℝ)

/-- **The canonical transport between `i`-invariant metrics is complex linear.** Let `W` be a
complex vector space with a real inner product for which it is complete. If the bilinear forms `h`
and `k` have strictly positive Riesz operators and are invariant under multiplication by `i`, the
canonical transport from `h` to `k` commutes with multiplication by `i`. -/
theorem ContinuousLinearMap.metricChangeBetween_I_smul {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
    [ContinuousConstSMul ℂ W] {h k : W →L[ℝ] W →L[ℝ] ℝ}
    (hh : IsStrictlyPositive h♯) (hk : IsStrictlyPositive k♯)
    (hhI : ∀ v w, h (Complex.I • v) (Complex.I • w) = h v w)
    (hkI : ∀ v w, k (Complex.I • v) (Complex.I • w) = k v w) (v : W) :
    h.metricChangeBetween k (Complex.I • v) = Complex.I • h.metricChangeBetween k v := by
  -- Both forms are their own pullbacks along multiplication by `i`.
  let J := Complex.smulIEquiv W
  have hh' : h.bilinearComp (J : W →L[ℝ] W) (J : W →L[ℝ] W) = h := by
    ext v w
    simp [J, hhI]
  have hk' : k.bilinearComp (J : W →L[ℝ] W) (J : W →L[ℝ] W) = k := by
    ext v w
    simp [J, hkI]
  have := metricChangeBetween_bilinearComp h k J hh hk v
  rw [hh', hk', ContinuousLinearEquiv.eq_symm_apply] at this
  simpa [J] using this.symm

namespace Bundle.ContMDiffRiemannianMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {F : Type*} [NormedAddCommGroup F]

/-- `Bundle.ContMDiffRiemannianMetric.exists_contMDiff_complexLinear_isometry` for a bundle whose
fibres carry some inner products, with respect to which the Riesz operators of the metrics are
formed. -/
private theorem exists_contMDiff_complexLinear_isometry_aux [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, ContinuousConstSMul ℂ (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] (k : ContMDiffRiemannianMetric IB n F E)
    (hk : ∀ x (v w : E x), k.inner x (Complex.I • v) (Complex.I • w) = k.inner x v w)
    {h : P → ContMDiffRiemannianMetric IB n F E}
    (hh : ∀ p x (v w : E x), (h p).inner x (Complex.I • v) (Complex.I • w) = (h p).inner x v w)
    (hhs : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 ((h q.1).inner q.2))) :
    ∃ T : P → ∀ x, E x ≃L[ℂ] E x,
      (∀ p x v w, k.inner x (T p x v) (T p x w) = (h p).inner x v w) ∧
      ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
        (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) q.2
          ((T q.1 q.2 : E q.2 →L[ℂ] E q.2).restrictScalars ℝ)) ∧
      ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
        (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) q.2
          (((T q.1 q.2).symm : E q.2 →L[ℂ] E q.2).restrictScalars ℝ)) := by
  have (x : B) : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  have hkpos (x : B) : IsStrictlyPositive (k.inner x)♯ :=
    k.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner x
  have hhpos (p : P) (x : B) : IsStrictlyPositive ((h p).inner x)♯ :=
    (h p).toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner x
  let S (p : P) (x : B) := ((h p).inner x).metricChangeBetweenEquiv (k.inner x) (hhpos p x)
    (hkpos x)
  have hS (p : P) (x : B) (v : E x) : S p x (Complex.I • v) = Complex.I • S p x v := by
    simpa [S] using ContinuousLinearMap.metricChangeBetween_I_smul (hhpos p x) (hkpos x) (hh p x)
      (hk x) v
  let T (p : P) (x : B) : E x ≃L[ℂ] E x :=
    { S p x with map_smul' := (S p x : E x →ₗ[ℝ] E x).map_smul_of_map_I_smul (hS p x) }
  -- `T p x` is `S p x` with its complex-linearity recorded, so as real-linear maps `T p x` and its
  -- inverse are `S p x` and its inverse.
  have hTS (p : P) (x : B) :
      (T p x : E x →L[ℂ] E x).restrictScalars ℝ = (S p x : E x →L[ℝ] E x) := by
    ext; rfl
  have hTS' (p : P) (x : B) :
      ((T p x).symm : E x →L[ℂ] E x).restrictScalars ℝ = ((S p x).symm : E x →L[ℝ] E x) := by
    ext; rfl
  have hks : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 (k.inner q.2)) :=
    k.contMDiff.comp contMDiff_snd
  -- As real-linear maps, `T p x` and its inverse are the transports from `h p` to `k` and back.
  refine ⟨T, fun p x v w ↦ ?_, ?_, ?_⟩
  · have hT (u : E x) : T p x u = ((h p).inner x).metricChangeBetween (k.inner x) u :=
      congr($(hTS p x) u).trans
        (ContinuousLinearMap.metricChangeBetweenEquiv_apply _ _ (hhpos p x) (hkpos x) u)
    rw [hT, hT]
    exact ContinuousLinearMap.apply_metricChangeBetween_metricChangeBetween _ _ (hhpos p x)
      (hkpos x) v w
  · refine (hhs.clm_bundle_metricChangeBetween hks (fun q ↦ hhpos q.1 q.2)
      fun q ↦ hkpos q.2).congr fun q ↦ congrArg (TotalSpace.mk' (F →L[ℝ] F) q.2) ?_
    rw [hTS]
    exact ContinuousLinearMap.coe_metricChangeBetweenEquiv _ _ (hhpos q.1 q.2) (hkpos q.2)
  · refine (hks.clm_bundle_metricChangeBetween hhs (fun q ↦ hkpos q.2)
      fun q ↦ hhpos q.1 q.2).congr fun q ↦ congrArg (TotalSpace.mk' (F →L[ℝ] F) q.2) ?_
    rw [hTS', ContinuousLinearMap.metricChangeBetweenEquiv_symm _ _ (hhpos q.1 q.2) (hkpos q.2)]
    exact ContinuousLinearMap.coe_metricChangeBetweenEquiv _ _ (hkpos q.2) (hhpos q.1 q.2)

/-- **Isometries between a smooth family of Hermitian metrics and a fixed one.** Let `h_p` be a
family of real metrics on a complex vector bundle `E` of finite rank, invariant under multiplication
by `i`, whose inner products are jointly `C^n` in the parameter `p` and the point, and let `k` be
another `C^n` metric invariant under multiplication by `i`. There are complex-linear isomorphisms
`T_p x` of the fibres `E x` carrying `h_p` to `k`, `k (T_p v) (T_p w) = h_p v w`, such that
`T_p x` and `(T_p x)⁻¹` are jointly `C^n` in `p` and `x`. -/
theorem exists_contMDiff_complexLinear_isometry [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
    [∀ x, ContinuousSMul ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (k : ContMDiffRiemannianMetric IB n F E)
    (hk : ∀ x (v w : E x), k.inner x (Complex.I • v) (Complex.I • w) = k.inner x v w)
    {h : P → ContMDiffRiemannianMetric IB n F E}
    (hh : ∀ p x (v w : E x), (h p).inner x (Complex.I • v) (Complex.I • w) = (h p).inner x v w)
    (hhs : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 ((h q.1).inner q.2))) :
    ∃ T : P → ∀ x, E x ≃L[ℂ] E x,
      (∀ p x v w, k.inner x (T p x v) (T p x w) = (h p).inner x v w) ∧
      ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
        (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) q.2
          ((T q.1 q.2 : E q.2 →L[ℂ] E q.2).restrictScalars ℝ)) ∧
      ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
        (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) q.2
          (((T q.1 q.2).symm : E q.2 →L[ℂ] E q.2).restrictScalars ℝ)) :=
  -- The metric `k` supplies the inner products in which the transports are formed.
  letI : RiemannianBundle E := ⟨k.toRiemannianMetric⟩
  exists_contMDiff_complexLinear_isometry_aux (E := E) k hk hh hhs

end Bundle.ContMDiffRiemannianMetric
