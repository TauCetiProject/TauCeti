/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MeanZeroPrimitive
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FiniteAtlas
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ExtDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Distance.Component
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Estimates for mean-zero primitives

Let `M` be a compact manifold with a finite measure `μ` charging every nonempty open set, such as
the Liouville measure of a symplectic form, and let `S = TauCeti.meanZeroPrimitive I μ` send an
exact one-form `α` on `M` to its primitive with mean zero on every connected component. Fix an
auxiliary continuous Riemannian metric on `M`. This file bounds `S α` uniformly by the pointwise
norm of `α`:

`|(S α)(x)| ≤ D ‖α‖_(C⁰)`,

where `D` bounds the Riemannian diameter of each connected component of `M`
(`TauCeti.abs_meanZeroPrimitive_apply_le`). Such a `D` exists because `M` is compact
(`TauCeti.Manifold.exists_riemannianEDist_le_of_mem_connectedComponent`), so one constant serves
for every exact one-form (`TauCeti.exists_forall_abs_meanZeroPrimitive_apply_le`). The constant
`D` depends on the metric and not on `μ`. Since `d (S α) = α`
(`TauCeti.mextDeriv_ofFunction_meanZeroPrimitive`), the differential of `S α` is bounded by
`‖α‖_(C⁰)` as well, so together these bound `S α` in the `C¹` norm by `(D + 1) ‖α‖_(C⁰)`.

The proof has two steps. A primitive `f` of `α`, such as `S α` itself, has differential bounded
by `‖α‖_(C⁰)`, so its oscillation on the component `M_j` of `x` is at most `D ‖α‖_(C⁰)`
(`TauCeti.Manifold.norm_sub_le_mul_toReal_riemannianEDist`). Since `S α` has integral zero over
`M_j`,

`μ(M_j) (S α)(x) = ∫_(M_j) ((S α)(x) - (S α)(y)) dμ(y)`,

whose absolute value is at most `μ(M_j) D ‖α‖_(C⁰)`. As `M_j` is open and nonempty,
`μ(M_j) > 0`.

The norm `‖α‖_(C⁰)` appears as a constant `C` with `|α_x(v)| ≤ C ‖v‖` for every tangent vector `v`,
measured in the Riemannian norm of `T_x M`.

**Higher estimates.** Fix a finite chart atlas with compact coordinate pieces `K i` in the
extended charts at points `c i`, and measure `S α` by its `C^(k+1)` atlas seminorm
`ContMDiffMap.finiteAtlasSeminorm c K (k + 1)`, the largest coordinate derivative of order at
most `k + 1` on the pieces. In each chart, a coordinate derivative of `S α` of order `m + 1` has
the norm of the derivative of order `m` of the coordinate expression `α.inChartAt (c i)` of
`d (S α) = α` (`ContMDiffMap.norm_chartIteratedFDeriv_succ`). So if these derivatives of `α` of
order at most `k` are bounded by `r` on the pieces, then

`‖S α‖_(C^(k+1)) ≤ max (D ‖α‖_(C⁰)) r`

(`TauCeti.finiteAtlasSeminorm_meanZeroPrimitive_le`), again with one constant `D` for every exact
one-form (`TauCeti.exists_forall_finiteAtlasSeminorm_meanZeroPrimitive_le`). Here `α` is measured
by the larger of its Riemannian `C⁰` norm and its `C^k` size in the atlas; these estimates do not
compare the two.

## Main results

* `TauCeti.abs_meanZeroPrimitive_apply_le`: `|(S α)(x)| ≤ C D` when `|α_x(v)| ≤ C ‖v‖`
  everywhere and the connected component of `x` lies within Riemannian distance `D` of `x`.
* `TauCeti.exists_forall_abs_meanZeroPrimitive_apply_le`: on a compact manifold there is one
  constant `D` with `|(S α)(x)| ≤ C D` for every exact one-form `α` bounded by `C`.
* `TauCeti.finiteAtlasSeminorm_meanZeroPrimitive_le`,
  `TauCeti.exists_forall_finiteAtlasSeminorm_meanZeroPrimitive_le`: the `C^(k+1)` atlas seminorm
  of `S α` is at most `max (C D) r` when `α` is bounded by `C` and its coordinate derivatives of
  order at most `k` are bounded by `r` on the pieces of the atlas.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Section 3.1 (normalized primitives and the flux homomorphism).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 10.2 (Hamiltonian
  functions normalized to have mean zero).
-/

public section

open Bundle Manifold MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The uniform estimate for the mean-zero primitive.** Let `α` be an exact one-form with
`|α_x(v)| ≤ C ‖v‖` for every tangent vector `v`, in the Riemannian norm, and suppose that every
point of the connected component of `x` is at Riemannian distance at most `D` from `x`. Then its
mean-zero primitive satisfies `|(S α)(x)| ≤ C D`. -/
theorem abs_meanZeroPrimitive_apply_le (α : exactForms I M 1) {C D : ℝ≥0}
    (hα : ∀ x (v : TangentSpace I x),
      |((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v]| ≤ C * ‖v‖)
    (x : M) (hD : ∀ y ∈ connectedComponent x, riemannianEDist I x y ≤ D) :
    |meanZeroPrimitive I μ α x| ≤ C * D := by
  set f := meanZeroPrimitive I μ α
  -- The differential of `f` is `α`, so it is bounded by `C`.
  have hdf : ∀ z (v : TangentSpace I z), ‖mvfderiv I f z v‖ ≤ C * ‖v‖ := fun z v ↦ by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← mextDeriv_ofFunction_apply,
      mextDeriv_ofFunction_meanZeroPrimitive, Real.norm_eq_abs]
    exact hα z v
  -- Hence `f` oscillates by at most `C D` on the connected component `K` of `x`.
  set K := connectedComponent x
  have hosc : ∀ y ∈ K, ‖f x - f y‖ ≤ C * D := fun y hy ↦
    (Manifold.norm_sub_le_mul_toReal_riemannianEDist (f.contMDiff.of_le (by simp)) hdf
      ((hD y hy).trans_lt ENNReal.coe_lt_top).ne).trans
      (by
        gcongr
        exact ENNReal.toReal_le_of_le_ofReal D.coe_nonneg (by simpa using hD y hy))
  -- Since `f` has integral zero over `K`, the integral of `f x - f y` over `K` is `μ(K) f x`.
  have hint : ∫ y in K, (f x - f y) ∂μ = μ.real K * f x := by
    rw [integral_sub (integrable_const (f x)).integrableOn
      f.contMDiff.continuous.integrable_of_compactSpace.integrableOn, setIntegral_const,
      setIntegral_connectedComponent_meanZeroPrimitive, sub_zero, smul_eq_mul]
  have hK : 0 < μ.real K := by
    have := I.locallyPathConnectedSpace_of_chartedSpace M
    exact ENNReal.toReal_pos (isOpen_connectedComponent.measure_pos μ
      ⟨x, mem_connectedComponent⟩).ne' (measure_ne_top μ K)
  have hle := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ K) hosc
  rw [hint, norm_mul, Real.norm_of_nonneg hK.le, Real.norm_eq_abs, mul_comm (C * D : ℝ)] at hle
  exact le_of_mul_le_mul_left hle hK

variable (I μ) in
/-- **The mean-zero primitive is bounded in the uniform norm.** On a compact manifold with a
continuous Riemannian metric there is a constant `D` such that every exact one-form `α` with
`|α_x(v)| ≤ C ‖v‖` for all tangent vectors has mean-zero primitive bounded by `C D`. One can take
for `D` any bound on the Riemannian diameters of the connected components. -/
theorem exists_forall_abs_meanZeroPrimitive_apply_le
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    ∃ D : ℝ≥0, ∀ (α : exactForms I M 1) (C : ℝ≥0),
      (∀ x (v : TangentSpace I x),
        |((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v]| ≤ C * ‖v‖) →
      ∀ x, |meanZeroPrimitive I μ α x| ≤ C * D := by
  obtain ⟨D, hD⟩ := Manifold.exists_riemannianEDist_le_of_mem_connectedComponent I M
  exact ⟨D, fun α C hα x ↦ abs_meanZeroPrimitive_apply_le α hα x (hD x)⟩

/-! ### Higher estimates in a finite atlas -/

section FiniteAtlas

variable [IsManifold I (⊤ : ℕ∞) M] {ι : Type*} [Fintype ι] (c : ι → M)
  (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)

/-- **The `C^(k+1)` estimate for the mean-zero primitive.** Fix a finite chart atlas with compact
coordinate pieces `K i` in the extended charts at the points `c i`. Let `α` be an exact one-form
with `|α_x(v)| ≤ C ‖v‖` for every tangent vector `v`, in the Riemannian norm, whose coordinate
expressions `α.inChartAt (c i)` have derivatives of order at most `k` bounded by `r` on the pieces,
and let every connected component of `M` lie within Riemannian distance `D` of each of its points.
Then the mean-zero primitive is bounded by `max (C D) r` in the `C^(k+1)` seminorm of the atlas.
The coordinate derivatives of `S α` of positive order are those of `d (S α) = α`, one order lower
(`ContMDiffMap.norm_chartIteratedFDeriv_succ`), and its values are bounded by
`TauCeti.abs_meanZeroPrimitive_apply_le`. -/
theorem finiteAtlasSeminorm_meanZeroPrimitive_le (α : exactForms I M 1) {C D r : ℝ≥0}
    (hα : ∀ x (v : TangentSpace I x),
      |((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v]| ≤ C * ‖v‖)
    (hD : ∀ x : M, ∀ y ∈ connectedComponent x, riemannianEDist I x y ≤ D) (k : ℕ)
    (hr : ∀ i, ∀ m ≤ k, ∀ z ∈ K i,
      ‖iteratedFDerivWithin ℝ m
        (RoughForm.inChartAt ((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) (c i))
        (extChartAt I (c i)).target z‖ ≤ r)
    (hk : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)) :
    ContMDiffMap.finiteAtlasSeminorm c K (k + 1) hk (meanZeroPrimitive I μ α) ≤
      max (C * D : ℝ≥0) r := by
  rw [ContMDiffMap.finiteAtlasSeminorm_le_iff c K (k + 1) hk _ (by positivity)]
  rintro i (_ | m) hm z hz
  · rw [ContMDiffMap.norm_chartIteratedFDeriv_zero, Real.norm_eq_abs]
    exact (abs_meanZeroPrimitive_apply_le α hα _ (hD _)).trans
      (by exact_mod_cast le_max_left _ _)
  · rw [ContMDiffMap.norm_chartIteratedFDeriv_succ, mextDeriv_ofFunction_meanZeroPrimitive]
    exact (hr i m (by omega) z hz).trans (by exact_mod_cast le_max_right _ _)

variable (I μ) in
/-- **The mean-zero primitive is bounded in every `C^(k+1)` atlas seminorm.** On a compact
manifold with a continuous Riemannian metric and a finite chart atlas with compact coordinate
pieces, there is one constant `D` such that every exact one-form `α` with `|α_x(v)| ≤ C ‖v‖` for
all tangent vectors, whose coordinate expressions have derivatives of order at most `k` bounded by
`r` on the pieces, has mean-zero primitive of `C^(k+1)` atlas seminorm at most `max (C D) r`. One
can take for `D` any bound on the Riemannian diameters of the connected components. -/
theorem exists_forall_finiteAtlasSeminorm_meanZeroPrimitive_le
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    ∃ D : ℝ≥0, ∀ (α : exactForms I M 1) (C r : ℝ≥0),
      (∀ x (v : TangentSpace I x),
        |((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v]| ≤ C * ‖v‖) →
      ∀ (k : ℕ), (∀ i, ∀ m ≤ k, ∀ z ∈ K i,
        ‖iteratedFDerivWithin ℝ m
          (RoughForm.inChartAt ((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) (c i))
          (extChartAt I (c i)).target z‖ ≤ r) →
      ∀ hk : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞),
        ContMDiffMap.finiteAtlasSeminorm c K (k + 1) hk (meanZeroPrimitive I μ α) ≤
          max (C * D : ℝ≥0) r := by
  obtain ⟨D, hD⟩ := Manifold.exists_riemannianEDist_le_of_mem_connectedComponent I M
  exact ⟨D, fun α C r hα k hr hk ↦
    finiteAtlasSeminorm_meanZeroPrimitive_le c K α hα hD k hr hk⟩

end FiniteAtlas

end TauCeti
