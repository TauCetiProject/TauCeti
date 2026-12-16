/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel.Joint
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.ParameterJets
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# The radial parallel coframe in exponential coordinates

The exponential differential followed by inverse parallel transport is an operator on the
initial tangent space. Its Gram form is the normal-coordinate metric. Along a ray, the coframe
reads the Jacobi position after multiplying by the radial time.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 5.7.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold.IsNormalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {p : M} {U : Set (TangentSpace I p)}

local notation "V" => TangentSpace I p

/-- Read the differential of the exponential map in the radial parallel frame at its endpoint.
The sum pairs with the transported orthonormal vectors and expresses the result at the centre. -/
def radialExponentialCoframe (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (x : V) : V →L[ℝ] V :=
  (∑ i, InnerProductSpace.rankOne ℝ (b i) (h.radialParallelEndpoint b x (b i))).comp
    (mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) x)

variable (h : IsNormalDomain I M p U) (b : OrthonormalBasis ι ℝ (TangentSpace I p))

/-- Apply the radial coframe by taking the inner products with the transported basis. -/
@[simp]
theorem radialExponentialCoframe_apply (x w : V) :
    h.radialExponentialCoframe b x w =
      ∑ i : ι, ⟪h.radialParallelEndpoint b x (b i),
        mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) x w⟫_ℝ • b i := by
  -- The tangent space of the model at `x` is definitionally the initial tangent space `V`.
  let L : V →L[ℝ] TangentSpace I (riemannianExp I M p x) :=
    mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) x
  change ((∑ i, InnerProductSpace.rankOne ℝ (b i) (h.radialParallelEndpoint b x (b i))).comp L) w =
    ∑ i : ι, ⟪h.radialParallelEndpoint b x (b i), L w⟫_ℝ • b i
  simp only [ContinuousLinearMap.comp_apply, sum_apply, InnerProductSpace.rankOne_apply]

/-- The radial coframe along a valid segment computes the parallel-frame Jacobi position,
with the factor of time from differentiating the scaled ray. -/
theorem radialJacobiPosition_eq_smul_radialExponentialCoframe (x : V) {l r : ℝ}
    (hseg : ∀ s ∈ Icc l r, s • x ∈ U) (h0 : 0 ∈ Icc l r) {t : ℝ} (ht : t ∈ Icc l r) :
    h.radialJacobiPosition b x (h0.1.trans h0.2) hseg t =
      t • h.radialExponentialCoframe b (t • x) := by
  ext w
  rw [radialJacobiPosition_apply, radialFrameCoordinates_apply, smul_apply,
    radialExponentialCoframe_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let L : V →L[ℝ] TangentSpace I (riemannianExp I M p (t • x)) :=
    mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (t • x)
  have hL : mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (t • x) (t • w) =
      t • mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (t • x) w := L.map_smul t w
  rw [h.radialParallelEndpoint_smul b x hseg h0 ht, hL, inner_smul_right, smul_smul]

/-- On a valid normal segment, the Jacobi position family is the time-scaled radial coframe. -/
theorem radialJacobiPositionFamily_eq_smul_radialExponentialCoframe {l r : ℝ}
    (h0 : 0 ∈ Icc l r) {z : ℝ × V} (hseg : ∀ s ∈ Icc l r, s • z.2 ∈ U)
    (ht : z.1 ∈ Icc l r) :
    h.radialJacobiPositionFamily b (h0.1.trans h0.2) z =
      z.1 • h.radialExponentialCoframe b (z.1 • z.2) := by
  rw [h.radialJacobiPositionFamily_eq b _ hseg,
    h.radialJacobiPosition_eq_smul_radialExponentialCoframe b z.2 hseg h0 ht]

/-- At a point of the normal domain, the coframe takes the exponential differential
back to the initial tangent space by inverse radial parallel transport. -/
theorem radialExponentialCoframe_apply_eq_radialParallelIsometry_symm {x : V}
    (hx : x ∈ U) (w : V) :
    h.radialExponentialCoframe b x w =
      (h.radialParallelIsometry b x zero_lt_one (h.smul_mem_Icc hx)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)).symm
        (mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) ((1 : ℝ) • x) w) := by
  let h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  let h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hpos := DFunLike.congr_fun
    (h.radialJacobiPosition_eq_smul_radialExponentialCoframe b x (h.smul_mem_Icc hx) h0 h1) w
  rw [radialJacobiPosition_apply, h.radialFrameCoordinates_eq_symm b x zero_lt_one
    (h.smul_mem_Icc hx) h0 h1, smul_apply] at hpos
  simpa only [one_smul] using hpos.symm

/-- The coframe preserves the pulled-back metric on the normal domain. -/
theorem riemannianExpPullbackMetric_eq_bilinearComp_radialExponentialCoframe {x : V}
    (hx : x ∈ U) :
    riemannianExpPullbackMetric I M p x =
      (innerSL ℝ).bilinearComp (h.radialExponentialCoframe b x)
        (h.radialExponentialCoframe b x) := by
  let h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  let h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  let P := h.radialParallelIsometry b x zero_lt_one (h.smul_mem_Icc hx) h0 h1
  ext u v
  rw [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    h.radialExponentialCoframe_apply_eq_radialParallelIsometry_symm b hx u,
    h.radialExponentialCoframe_apply_eq_radialParallelIsometry_symm b hx v,
    P.symm.inner_map_map]
  exact (congrArg (fun y ↦ riemannianExpPullbackMetric I M p y u v) (one_smul ℝ x).symm).trans
    (riemannianExpPullbackMetric_apply p (1 • x) u v)

/-- The radial coframe is smooth on the open normal domain. -/
theorem contDiffOn_radialExponentialCoframe :
    ContDiffOn ℝ ∞ (h.radialExponentialCoframe b) U := by
  refine contDiffOn_clm_apply.mpr fun w x hx ↦ ?_
  rw [funext fun y ↦ h.radialExponentialCoframe_apply b y w]
  have hexp : ContMDiffAt 𝓘(ℝ, V) I ∞ (riemannianExp I M p) x :=
    contMDiffAt_riemannianExp (h.subset_expDomain hx)
  have hdiff : ContMDiffAt 𝓘(ℝ, V) I.tangent ∞ (fun y : V ↦ TotalSpace.mk' E
      (riemannianExp I M p y) (mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) y w)) x :=
    hexp.mfderiv_apply_modelSpace contDiffAt_id contDiffAt_const (by simp)
  exact (contDiffAt_sum_inner_tangent_smul (fun i ↦ b i)
    (fun i ↦ (h.contMDiffOn_radialParallelEndpoint_apply b (b i)).contMDiffAt
      (h.isOpen.mem_nhds hx)) hdiff).contDiffWithinAt

end TauCeti.Manifold.IsNormalDomain
