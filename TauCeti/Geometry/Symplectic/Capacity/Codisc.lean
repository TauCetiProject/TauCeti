/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Capacity.HoferZehnder
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise
import TauCeti.Geometry.Symplectic.Capacity.Retract
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Thom
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Capacities of unit codisc bundles under fibre dilation and change of metric

Let `M` be a manifold with cotangent bundle `T*M`, canonical symplectic form `ω`, and a continuous
Riemannian metric, with unit codisc bundle `D*M = {‖p‖ ≤ 1}`. This file compares the
`π₁`-sensitive Hofer–Zehnder capacities `c°_HZ(U; W)` of subsets of `T*M`
(`TauCeti.SmoothTwoForm.contractibleHZCapacity`) through two facts.

* **Fibre dilation.** For `c > 0`, the fibre dilation `δ_c : p ↦ c • p` pulls `ω` back to `c • ω`
  (`TauCeti.CotangentBundle.mpullback_vectorBundleScalarDiffeomorph_symplecticForm`), so by the
  invariance and conformality of the capacity it multiplies every capacity by `c`:
  `c°_HZ(δ_c U; δ_c W) = c · c°_HZ(U; W)`
  (`TauCeti.CotangentBundle.contractibleHZCapacity_image_vectorBundleScalarDiffeomorph`). This uses
  no metric.
* **Contractibility in `T*M`.** The radial retraction `p ↦ p / max 1 ‖p‖` of `T*M` onto `D*M`
  (`TauCeti.gaugeDiscBundleHomotopyEquiv` for the fibre gauge `p ↦ ‖p‖`) carries a null-homotopy
  in `T*M` of a loop of `D*M` to one in `D*M`. So testing contractibility of fast periodic orbits
  in `D*M` or in `T*M` gives the same capacity, `c°_HZ(D*M) = c°_HZ(D*M; T*M)`
  (`TauCeti.CotangentBundle.contractibleHZCapacity_univ_codiscBundle`).

Together: a set `K` of covectors of norm at most `c`, `c > 0`, lies in `δ_c(D*M)`, so
`c°_HZ(K; T*M) ≤ c · c°_HZ(D*M)`
(`TauCeti.CotangentBundle.contractibleHZCapacity_univ_le_ofReal_mul_of_forall_norm_le`). On a
compact manifold, every compact subset of `T*M` has bounded norm, and `D*M` is compact, so
`c°_HZ(D*M) < ∞` exactly when every compact `K ⊆ T*M` has `c°_HZ(K; T*M) < ∞`
(`TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_lt_top_iff`). The right-hand side
does not mention the metric: whether the unit codisc bundle of a compact manifold has finite
capacity is the same for all continuous Riemannian metrics
(`TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_lt_top_of_lt_top`). This is
how a finiteness theorem
proved for one metric, such as the criteria of Barraud, Damian, Humilière and Oancea for manifolds
abundant with two-spheres, holds for every metric. Quantitatively, if the dual norms of two metrics
satisfy `‖p‖₁ ≤ c ‖p‖₂`, then `D*₂M ⊆ δ_c(D*₁M)` and `c°_HZ(D*₂M) ≤ c · c°_HZ(D*₁M)`.

## Main results

* `TauCeti.CotangentBundle.contractibleHZCapacity_image_vectorBundleScalarDiffeomorph`: fibre
  dilation by `c > 0` multiplies capacities by `c`.
* `TauCeti.CotangentBundle.contractibleHZCapacity_univ_codiscBundle`:
  `c°_HZ(D*M; T*M) = c°_HZ(D*M)`.
* `TauCeti.CotangentBundle.contractibleHZCapacity_univ_le_ofReal_mul_of_forall_norm_le`: a set of
  covectors of norm at most `c` has capacity at most `c · c°_HZ(D*M)` in `T*M`.
* `TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_lt_top_iff`: on a compact manifold,
  `c°_HZ(D*M) < ∞` exactly when every compact subset of `T*M` has finite capacity in `T*M`.
* `TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_lt_top_of_lt_top`: on a
  compact manifold, finiteness of `c°_HZ(D*M)` for one continuous Riemannian metric gives it for
  every other.

## References

* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Chapter 3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

universe u

namespace TauCeti

namespace CotangentBundle

section Dilation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Fibre dilation multiplies capacities.** The fibre dilation `p ↦ c • p` of the cotangent
bundle by `c > 0` pulls the canonical symplectic form back to `c • ω`, so it multiplies the
`π₁`-sensitive Hofer–Zehnder capacity of every set, in every ambient set, by `c`. -/
theorem contractibleHZCapacity_image_vectorBundleScalarDiffeomorph {c : ℝ} (hc : 0 < c)
    (W U : Set (CotangentBundle I M)) :
    (symplecticForm I M).contractibleHZCapacity
        (vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
          (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (fun _ ↦ c) (contMDiff_const (n := ∞))
          (fun _ ↦ hc.ne') '' W)
        (vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
          (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (fun _ ↦ c) (contMDiff_const (n := ∞))
          (fun _ ↦ hc.ne') '' U) =
      ENNReal.ofReal c * (symplecticForm I M).contractibleHZCapacity W U := by
  have hω := isSymplectic_symplecticForm (I := I) (M := M) |>.isNondegenerate
  rw [hω.contractibleHZCapacity_image _ (mpullback_vectorBundleScalarDiffeomorph_symplecticForm
    hc.ne'), hω.contractibleHZCapacity_smul hc]

end Dilation

section Riemannian

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

/-- **The capacity of the unit codisc bundle in the cotangent bundle.** Testing contractibility of
fast periodic orbits in `T*M` instead of in `D*M` does not change the capacity of `D*M`, since
`D*M` is a retract of `T*M`, through the radial retraction `p ↦ p / max 1 ‖p‖`. -/
theorem contractibleHZCapacity_univ_codiscBundle :
    (symplecticForm I M).contractibleHZCapacity univ (codiscBundle I M) =
      (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) := by
  -- `D*M` is the disc bundle of the fibre gauge `z ↦ ‖z.2‖`, whose radial retraction is the
  -- homotopy inverse of the inclusion `D*M → T*M`.
  have hD : gaugeDiscBundle (fun z : CotangentBundle I M ↦ ‖z.snd‖) = codiscBundle I M := by
    ext; simp
  refine isSymplectic_symplecticForm.isNondegenerate.contractibleHZCapacity_univ_eq_of_retraction
    ((Homeomorph.setCongr hD).toContinuousMap.comp
      (gaugeDiscBundleHomotopyEquiv isFiberGauge_norm_snd).symm.toFun) (fun z ↦ ?_) subset_rfl
  ext1
  simp [max_eq_left (mem_codiscBundle.1 z.property)]

/-- **A bound by the capacity of the unit codisc bundle.** A set `K` of covectors of norm at most
`c`, `c > 0`, has capacity at most `c · c°_HZ(D*M)` in `T*M`: it lies in the fibre dilate of `D*M`
by `c`. Taking for `K` the unit codisc bundle of a second metric, on whose covectors the dual norm
of the first metric is at most `c` times that of the second, this compares the capacities of the two
unit codisc bundles. -/
theorem contractibleHZCapacity_univ_le_ofReal_mul_of_forall_norm_le {c : ℝ} (hc : 0 < c)
    {K : Set (CotangentBundle I M)} (hK : ∀ z ∈ K, ‖z.snd‖ ≤ c) :
    (symplecticForm I M).contractibleHZCapacity univ K ≤
      ENNReal.ofReal c *
        (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) := by
  set δ := vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (fun _ ↦ c) (contMDiff_const (n := ∞))
    fun _ ↦ hc.ne'
  -- `K` lies in `δ(D*M)`: a covector `z` of norm at most `c` is `δ(z / c)`.
  have hKδ : K ⊆ δ '' codiscBundle I M := fun z hz ↦ by
    refine ⟨δ.symm z, ?_, δ.apply_symm_apply z⟩
    rw [mem_codiscBundle, vectorBundleScalarDiffeomorph_symm,
      vectorBundleScalarDiffeomorph_apply, norm_smul_snd, Real.norm_of_nonneg (inv_nonneg.2 hc.le),
      inv_mul_le_one₀ hc]
    exact hK z hz
  calc (symplecticForm I M).contractibleHZCapacity univ K
      ≤ (symplecticForm I M).contractibleHZCapacity univ (δ '' codiscBundle I M) :=
        SmoothTwoForm.contractibleHZCapacity_mono subset_rfl hKδ
    _ = (symplecticForm I M).contractibleHZCapacity (δ '' univ) (δ '' codiscBundle I M) := by
        rw [image_univ, range_eq_univ.2 fun y ↦ ⟨δ.symm y, δ.apply_symm_apply y⟩]
    _ = _ := by
        rw [contractibleHZCapacity_image_vectorBundleScalarDiffeomorph hc,
          contractibleHZCapacity_univ_codiscBundle]

/-- **Every compact set of covectors has finite capacity if `D*M` has.** If `c°_HZ(D*M) < ∞`, then
every compact subset of `T*M` has finite capacity in `T*M`: its covectors have bounded norm. -/
theorem contractibleHZCapacity_univ_lt_top_of_isCompact {K : Set (CotangentBundle I M)}
    (hK : IsCompact K)
    (h : (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) < ⊤) :
    (symplecticForm I M).contractibleHZCapacity univ K < ⊤ := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_norm_snd.continuousOn
  have hc : 0 < max C 1 := one_pos.trans_le (le_max_right _ _)
  exact (contractibleHZCapacity_univ_le_ofReal_mul_of_forall_norm_le hc
    fun z hz ↦ (hC ⟨z, hz, rfl⟩).trans (le_max_left _ _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

/-- **Finiteness of the capacity of `D*M` does not depend on the metric.** On a compact manifold
with a continuous Riemannian metric, the unit codisc bundle has finite `π₁`-sensitive
Hofer–Zehnder capacity exactly when every compact subset of the cotangent bundle has finite
capacity in `T*M`. The right-hand side does not involve the metric, so `c°_HZ(D*M) < ∞` for one
continuous Riemannian metric on `M` exactly when it holds for every one. -/
theorem contractibleHZCapacity_codiscBundle_lt_top_iff [CompactSpace M] :
    (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) < ⊤ ↔
      ∀ K : Set (CotangentBundle I M), IsCompact K →
        (symplecticForm I M).contractibleHZCapacity univ K < ⊤ := by
  refine ⟨fun h K hK ↦ contractibleHZCapacity_univ_lt_top_of_isCompact hK h, fun h ↦ ?_⟩
  rw [← contractibleHZCapacity_univ_codiscBundle]
  exact h _ isCompact_codiscBundle

end Metric

variable [CompactSpace M]

/-- **Finiteness of `c°_HZ(D*M)` for one metric gives it for every metric.** On a compact manifold
with two continuous Riemannian metrics `g₁` and `g₂`, if the unit codisc bundle of `g₁` has finite
`π₁`-sensitive Hofer–Zehnder capacity, so has the unit codisc bundle of `g₂`. -/
theorem contractibleHZCapacity_codiscBundle_lt_top_of_lt_top
    (g₁ g₂ : RiemannianBundle fun x : M ↦ TangentSpace I x)
    (hg₁ : letI := g₁; IsContMDiffRiemannianBundle I 0 E fun x : M ↦ TangentSpace I x)
    (hg₂ : letI := g₂; IsContMDiffRiemannianBundle I 0 E fun x : M ↦ TangentSpace I x)
    (h : letI := g₁
      (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) < ⊤) :
    letI := g₂
    (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) < ⊤ := by
  have hK : ∀ K : Set (CotangentBundle I M), IsCompact K →
      (symplecticForm I M).contractibleHZCapacity univ K < ⊤ := by
    let := g₁
    exact contractibleHZCapacity_codiscBundle_lt_top_iff.1 h
  let := g₂
  exact contractibleHZCapacity_codiscBundle_lt_top_iff.2 hK

end Riemannian

end CotangentBundle

end TauCeti
