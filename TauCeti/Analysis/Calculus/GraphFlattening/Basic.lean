/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Normed.Lp.GraphDomain
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.Topology.MetricSpace.Holder

/-!
# Flattening a graph boundary

For a continuous real function `γ` on a topological space `E`, the shear
`(t, y) ↦ (t - γ(y), y)` is an ambient homeomorphism of the product `WithLp 2 (ℝ × E)`.
It carries the region `γ(y) < t` to the positive normal half-space and its graph to
height zero. Its inverse adds `γ(y)` to the normal coordinate, and so pulls the model domain
`TauCeti.normalEpigraph φ` back to `TauCeti.normalHalfSpace 0`
(`TauCeti.coe_normalHalfSpace_eq_preimage_graphFlattening_symm`).

At points where `γ` is differentiable, the derivative is the linear shear
`(s, z) ↦ (s - Dγ(y) z, z)`. Its determinant is one and its operator norm is at
most `1 + ‖Dγ(y)‖`, as is that of the derivative of the inverse. The shear differs from the
identity by the height alone, so its iterated derivatives of order at least two are bounded by
those of `γ`, and so are those of its inverse. A Hölder bound on `Dγ` over a set of tangential
points passes with the same constant to the derivatives of the shear and of its inverse over the
points above that set; for `α = 1` this makes them Lipschitz when `Dγ` is, which is the
`C^{1,1}` case of a boundary chart. For a `K`-Lipschitz `γ`,
both the shear and its inverse are `(1 + K)`-Lipschitz. Two shears differ pointwise by the
difference of their heights. These are the chart estimates used to
transfer Sobolev trace and extension operators from a half-space to a domain with a graph
boundary.
The shear also preserves Lebesgue measure, requiring only continuity of `γ`, and its inverse
carries Lebesgue measure on the half-space to Lebesgue measure on the region above the graph.
The homeomorphism uses Mathlib's `Equiv.prodShear` to translate each real fiber;
the differential reuses `ContinuousLinearEquiv.skewProd`.

The ambient product is `WithLp 2 (ℝ × E)`, so it has the Euclidean norm when `E`
is an inner product space. The linear shear and its determinant require only a real module
with a topology, with finite dimension for the determinant. The norm estimate needs only a real
seminormed space; the differential results are stated for real normed spaces, without finite
dimension or an inner product. Volume preservation requires a finite-dimensional real inner
product space.

## References

L. C. Evans, *Partial Differential Equations*, Chapter 5, §§5.4–5.5
(boundary flattening for extension and trace theorems).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory
open scoped NNReal

section Topology

variable {E : Type*} [TopologicalSpace E]

/-- The ambient homeomorphism subtracting the height of a continuous graph from the normal
coordinate. -/
def graphFlattening (γ : E → ℝ) (hγ : Continuous γ) :
    WithLp 2 (ℝ × E) ≃ₜ WithLp 2 (ℝ × E) :=
  let c := (WithLp.homeomorphProd 2 ℝ E).trans (Homeomorph.prodComm ℝ E)
  let shear : E × ℝ ≃ₜ E × ℝ :=
    { Equiv.prodShear (Equiv.refl E) (fun y => Equiv.subRight (γ y)) with
      continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hγ.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hγ.comp continuous_fst)) }
  (c.trans shear).trans c.symm

/-- The graph-flattening map subtracts the graph height. -/
@[simp] theorem graphFlattening_apply (γ : E → ℝ) (hγ : Continuous γ)
    (x : WithLp 2 (ℝ × E)) :
    graphFlattening γ hγ x = WithLp.toLp 2 (x.fst - γ x.snd, x.snd) := (rfl)

/-- The inverse graph-flattening map adds the graph height. -/
@[simp] theorem graphFlattening_symm_apply (γ : E → ℝ) (hγ : Continuous γ)
    (x : WithLp 2 (ℝ × E)) :
    (graphFlattening γ hγ).symm x = WithLp.toLp 2 (x.fst + γ x.snd, x.snd) := (rfl)

/-- Inverting graph flattening negates the graph height. -/
theorem graphFlattening_symm (γ : E → ℝ) (hγ : Continuous γ) :
    (graphFlattening γ hγ).symm = graphFlattening (-γ) hγ.neg := by
  ext x
  simp

/-- Flattening takes the region strictly above a graph onto the positive normal half-space. -/
theorem graphFlattening_image_lt (γ : E → ℝ) (hγ : Continuous γ) :
    graphFlattening γ hγ '' {x | γ x.snd < x.fst} =
      {x : WithLp 2 (ℝ × E) | 0 < x.fst} := by
  ext x
  rw [(graphFlattening γ hγ).image_eq_preimage_symm]
  simp

/-- Flattening takes the graph itself onto the zero normal hyperplane. -/
theorem graphFlattening_image_eq (γ : E → ℝ) (hγ : Continuous γ) :
    graphFlattening γ hγ '' {x | x.fst = γ x.snd} =
      {x : WithLp 2 (ℝ × E) | x.fst = 0} := by
  ext x
  rw [(graphFlattening γ hγ).image_eq_preimage_symm]
  simp

/-- Inverse graph flattening pulls the region above the graph of `φ` back to the half-space
`{0 < t}`. -/
theorem coe_normalHalfSpace_eq_preimage_graphFlattening_symm (φ : C(E, ℝ)) :
    (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
      (graphFlattening φ φ.continuous).symm ⁻¹' normalEpigraph φ := by
  rw [← Homeomorph.image_eq_preimage_symm, coe_normalEpigraph, graphFlattening_image_lt,
    coe_normalHalfSpace]

variable [AddCommGroup E] [Module ℝ E] in
private theorem coe_graphFlattening_eq_comp (γ : E → ℝ) (hγ : Continuous γ) :
    ⇑(graphFlattening γ hγ) = (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm ∘
      (fun x : WithLp 2 (ℝ × E) => (x.fst - γ x.snd, x.snd)) := by
  funext x
  simp

end Topology

section Lipschitz

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Two graph flattenings differ pointwise by the difference of their heights. -/
theorem dist_graphFlattening_graphFlattening {γ₁ γ₂ : E → ℝ} (hγ₁ : Continuous γ₁)
    (hγ₂ : Continuous γ₂) (x : WithLp 2 (ℝ × E)) :
    dist (graphFlattening γ₁ hγ₁ x) (graphFlattening γ₂ hγ₂ x) = dist (γ₁ x.snd) (γ₂ x.snd) := by
  rw [WithLp.prod_dist_eq_of_L2]
  -- The normal coordinates differ by the heights, and the tangential coordinates agree.
  simp only [graphFlattening_apply, WithLp.toLp_fst, WithLp.toLp_snd, dist_sub_left, dist_self]
  simp [Real.sqrt_sq dist_nonneg]

/-- Graph flattening by a `K`-Lipschitz height is `(1 + K)`-Lipschitz. -/
theorem lipschitzWith_graphFlattening {γ : E → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    LipschitzWith (1 + K) (graphFlattening γ hγ.continuous) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hxy : graphFlattening γ hγ.continuous x - graphFlattening γ hγ.continuous y =
      (x - y) - WithLp.toLp 2 (γ x.snd - γ y.snd, (0 : E)) := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · simp only [graphFlattening_apply, WithLp.ofLp_sub, Prod.fst_sub, WithLp.ofLp_fst]
      ring
    · simp
  rw [dist_eq_norm, dist_eq_norm, hxy, NNReal.coe_add, NNReal.coe_one]
  calc ‖(x - y) - WithLp.toLp 2 (γ x.snd - γ y.snd, (0 : E))‖
      ≤ ‖x - y‖ + ‖γ x.snd - γ y.snd‖ :=
        (norm_sub_le _ _).trans_eq (by rw [WithLp.norm_toLp_fst])
    _ ≤ ‖x - y‖ + K * ‖x - y‖ := by
        gcongr
        rw [← dist_eq_norm, ← dist_eq_norm]
        refine (hγ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
        rw [dist_eq_norm, dist_eq_norm]
        exact WithLp.norm_snd_le (x := x - y)
    _ = (1 + K) * ‖x - y‖ := by ring

/-- Inverse graph flattening by a `K`-Lipschitz height is `(1 + K)`-Lipschitz. -/
theorem lipschitzWith_graphFlattening_symm {γ : E → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    LipschitzWith (1 + K) (graphFlattening γ hγ.continuous).symm := by
  rw [graphFlattening_symm]
  exact lipschitzWith_graphFlattening hγ.neg

end Lipschitz

section Linear

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- The linear shear subtracting `L z` from the normal coordinate. This is the derivative of
`graphFlattening` when the graph height has derivative `L`. -/
def graphFlatteningL (L : E →L[ℝ] ℝ) :
    WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) :=
  let c := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ E)
  (c.trans ((ContinuousLinearEquiv.refl ℝ E).skewProd
    (ContinuousLinearEquiv.refl ℝ ℝ) (-L))).trans c.symm

/-- The linear graph shear has the expected normal and tangential components. -/
@[simp] theorem graphFlatteningL_apply (L : E →L[ℝ] ℝ) (x : WithLp 2 (ℝ × E)) :
    graphFlatteningL L x = WithLp.toLp 2 (x.fst - L x.snd, x.snd) := by
  simp [graphFlatteningL, sub_eq_add_neg]

/-- Inverting a linear graph shear negates its height functional. -/
@[simp] theorem graphFlatteningL_symm (L : E →L[ℝ] ℝ) :
    (graphFlatteningL L).symm = graphFlatteningL (-L) := by
  ext x
  simp [graphFlatteningL, sub_eq_add_neg]

/-- A linear graph shear has determinant one. -/
@[simp] theorem det_graphFlatteningL [FiniteDimensional ℝ E] (L : E →L[ℝ] ℝ) :
    LinearMap.det (graphFlatteningL L).toLinearEquiv.toLinearMap = 1 := by
  let c := ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ E)).toLinearEquiv
  have he : (graphFlatteningL L).toLinearEquiv =
      (c.trans ((LinearEquiv.refl ℝ E).skewProd
        (LinearEquiv.refl ℝ ℝ) (-L.toLinearMap))).trans c.symm := by
    apply LinearEquiv.ext
    intro x
    simp [c, LinearEquiv.skewProd_apply, sub_eq_add_neg]
  rw [← LinearEquiv.coe_det, he]
  simpa only [LinearEquiv.symm_symm, LinearEquiv.det_skewProd, LinearEquiv.det_refl,
    mul_one, Units.val_one] using congrArg Units.val
      (LinearEquiv.det_conj ((LinearEquiv.refl ℝ E).skewProd
        (LinearEquiv.refl ℝ ℝ) (-L.toLinearMap)) c.symm)

end Linear

section Norm

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of the linear graph shear is bounded by one plus the norm of the height
functional, in the `WithLp 2` (L²) product norm. -/
theorem norm_graphFlatteningL_le (L : E →L[ℝ] ℝ) :
    ‖(graphFlatteningL L).toContinuousLinearMap‖ ≤ 1 + ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hx : graphFlatteningL L x = x - WithLp.toLp 2 (L x.snd, 0) := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext <;> simp
  calc
    ‖graphFlatteningL L x‖ ≤ ‖x‖ + ‖WithLp.toLp 2 (L x.snd, (0 : E))‖ := by
      rw [hx]
      exact norm_sub_le _ _
    _ = ‖x‖ + ‖L x.snd‖ := by rw [WithLp.norm_toLp_fst]
    _ ≤ ‖x‖ + ‖L‖ * ‖x.snd‖ := add_le_add_right (L.le_opNorm _) _
    _ ≤ ‖x‖ + ‖L‖ * ‖x‖ := by
      gcongr
      exact WithLp.norm_snd_le (x := x)
    _ = (1 + ‖L‖) * ‖x‖ := by ring

end Norm

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of graph flattening is the linear shear of the height derivative. -/
theorem hasFDerivAt_graphFlattening {γ : E → ℝ} (hγ : Continuous γ)
    {x : WithLp 2 (ℝ × E)} {L : E →L[ℝ] ℝ} (hL : HasFDerivAt γ L x.snd) :
    HasFDerivAt (graphFlattening γ hγ) (graphFlatteningL L).toContinuousLinearMap x := by
  rw [coe_graphFlattening_eq_comp]
  refine ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp x
    (((WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.sub
      (hL.comp x (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt)).prodMk
        (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt)).congr_fderiv ?_
  ext z
  simp

/-- The Fréchet derivative of graph flattening, at a differentiability point of the height. -/
theorem fderiv_graphFlattening {γ : E → ℝ} (hγ : Continuous γ)
    {x : WithLp 2 (ℝ × E)} (hx : DifferentiableAt ℝ γ x.snd) :
    fderiv ℝ (graphFlattening γ hγ) x =
      (graphFlatteningL (fderiv ℝ γ x.snd)).toContinuousLinearMap :=
  (hasFDerivAt_graphFlattening hγ hx.hasFDerivAt).fderiv

/-- Graph flattening is `C^n` whenever the height function `γ` is `C^n`. -/
theorem contDiff_graphFlattening {n : WithTop ℕ∞} {γ : E → ℝ}
    (hγ : ContDiff ℝ n γ) : ContDiff ℝ n (graphFlattening γ hγ.continuous) := by
  rw [coe_graphFlattening_eq_comp]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff (n := n) |>.comp
    (((WithLp.fstL 2 ℝ ℝ E).contDiff.sub
      (hγ.comp (WithLp.sndL 2 ℝ ℝ E).contDiff)).prodMk
        (WithLp.sndL 2 ℝ ℝ E).contDiff)

/-- The inverse graph chart is `C^n` whenever the height function `γ` is `C^n`. -/
theorem contDiff_graphFlattening_symm {n : WithTop ℕ∞} {γ : E → ℝ}
    (hγ : ContDiff ℝ n γ) : ContDiff ℝ n (graphFlattening γ hγ.continuous).symm := by
  rw [graphFlattening_symm]
  exact contDiff_graphFlattening hγ.neg

/-- The derivative of graph flattening has norm at most `1 + ‖Dγ(y)‖` at a differentiability
point of the height. -/
theorem norm_fderiv_graphFlattening_le {γ : E → ℝ} (hγ : Continuous γ)
    {x : WithLp 2 (ℝ × E)} (hx : DifferentiableAt ℝ γ x.snd) :
    ‖fderiv ℝ (graphFlattening γ hγ) x‖ ≤ 1 + ‖fderiv ℝ γ x.snd‖ := by
  rw [fderiv_graphFlattening hγ hx]
  exact norm_graphFlatteningL_le _

/-- Graph flattening has derivative norm at most `1 + L` when the graph function
has derivative norm bounded by `L`. -/
theorem norm_fderiv_graphFlattening_le_one_add {γ : E → ℝ} {L : ℝ}
    (hγ : Differentiable ℝ γ) (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L)
    (x : WithLp 2 (ℝ × E)) :
    ‖fderiv ℝ (graphFlattening γ hγ.continuous) x‖ ≤ 1 + L :=
  (norm_fderiv_graphFlattening_le hγ.continuous
    (hγ x.snd)).trans (add_le_add le_rfl (hL x.snd))

/-- Two linear graph shears are at operator distance at most the distance of their height
functionals: they differ by the difference of the functionals placed in the normal coordinate. -/
theorem dist_graphFlatteningL_le (L₁ L₂ : E →L[ℝ] ℝ) :
    dist (graphFlatteningL L₁).toContinuousLinearMap (graphFlatteningL L₂).toContinuousLinearMap ≤
      dist L₁ L₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have hx : ((graphFlatteningL L₁).toContinuousLinearMap -
      (graphFlatteningL L₂).toContinuousLinearMap) x = WithLp.toLp 2 ((L₂ - L₁) x.snd, 0) := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext <;> simp
  rw [hx, WithLp.norm_toLp_fst, norm_sub_rev L₁]
  exact ((L₂ - L₁).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (x := x)) (norm_nonneg _))

/-- **Hölder continuity of the derivative of graph flattening, on a set.** If `γ` is differentiable
at the points of `t` and `Dγ` is `α`-Hölder on `t` with constant `K`, then the derivative of graph
flattening is `α`-Hölder with constant `K` on the points whose tangential coordinate lies in `t`. -/
theorem holderOnWith_fderiv_graphFlattening {γ : E → ℝ} (hγ : Continuous γ) {t : Set E}
    (hγt : ∀ y ∈ t, DifferentiableAt ℝ γ y) {K α : ℝ≥0} (hK : HolderOnWith K α (fderiv ℝ γ) t) :
    HolderOnWith K α (fderiv ℝ (graphFlattening γ hγ)) {x | x.snd ∈ t} := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [fderiv_graphFlattening hγ (hγt _ hx), fderiv_graphFlattening hγ (hγt _ hy)]
  refine (dist_graphFlatteningL_le _ _).trans ((hK.dist_le hx hy).trans ?_)
  gcongr
  rw [dist_eq_norm, dist_eq_norm]
  exact WithLp.norm_snd_le (x := x - y)

/-- **Hölder continuity of the derivative of graph flattening.** If `Dγ` is `α`-Hölder with
constant `K`, so is the derivative of graph flattening: two linear shears differ by the difference
of their height functionals placed in the normal coordinate. -/
theorem holderWith_fderiv_graphFlattening {γ : E → ℝ} (hγ : Differentiable ℝ γ) {K α : ℝ≥0}
    (hK : HolderWith K α (fderiv ℝ γ)) :
    HolderWith K α (fderiv ℝ (graphFlattening γ hγ.continuous)) :=
  holderOnWith_univ.1 (by
    simpa using holderOnWith_fderiv_graphFlattening hγ.continuous (fun y _ => hγ y)
      (holderOnWith_univ.2 hK))

/-- **Hölder continuity of the derivative of inverse graph flattening, on a set.** If `γ` is
differentiable at the points of `t` and `Dγ` is `α`-Hölder on `t` with constant `K`, then the
derivative of inverse graph flattening is `α`-Hölder with constant `K` on the points whose
tangential coordinate lies in `t`. -/
theorem holderOnWith_fderiv_graphFlattening_symm {γ : E → ℝ} (hγ : Continuous γ) {t : Set E}
    (hγt : ∀ y ∈ t, DifferentiableAt ℝ γ y) {K α : ℝ≥0} (hK : HolderOnWith K α (fderiv ℝ γ) t) :
    HolderOnWith K α (fderiv ℝ (graphFlattening γ hγ).symm) {x | x.snd ∈ t} := by
  rw [graphFlattening_symm]
  refine holderOnWith_fderiv_graphFlattening hγ.neg (fun y hy => (hγt y hy).neg) ?_
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [fderiv_neg, fderiv_neg, dist_neg_neg]
  exact hK.dist_le hx hy

/-- The derivative of inverse graph flattening has norm at most `1 + ‖Dγ(y)‖` at a
differentiability point of the height. -/
theorem norm_fderiv_graphFlattening_symm_le {γ : E → ℝ} (hγ : Continuous γ)
    {x : WithLp 2 (ℝ × E)} (hx : DifferentiableAt ℝ γ x.snd) :
    ‖fderiv ℝ (graphFlattening γ hγ).symm x‖ ≤ 1 + ‖fderiv ℝ γ x.snd‖ := by
  rw [graphFlattening_symm]
  simpa [fderiv_neg] using norm_fderiv_graphFlattening_le hγ.neg hx.neg

/-- The iterated derivatives of graph flattening of order at least two are bounded by those of the
height: the shear is the identity minus the height placed in the normal coordinate. -/
theorem norm_iteratedFDeriv_graphFlattening_le {n : WithTop ℕ∞} {γ : E → ℝ}
    (hγ : ContDiff ℝ n γ) {i : ℕ} (hi : 2 ≤ i) (hin : (i : WithTop ℕ∞) ≤ n)
    (x : WithLp 2 (ℝ × E)) :
    ‖iteratedFDeriv ℝ i (graphFlattening γ hγ.continuous) x‖ ≤
      ‖iteratedFDeriv ℝ i γ x.snd‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  -- The normal line `s ↦ (s, 0)` and the tangential projection, both of norm at most one.
  set N : ℝ →L[ℝ] WithLp 2 (ℝ × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ ℝ E)
  set P : WithLp 2 (ℝ × E) →L[ℝ] E := WithLp.sndL 2 ℝ ℝ E
  have hN : ‖N‖ ≤ 1 :=
    N.opNorm_le_bound zero_le_one fun s ↦ by simp [N, WithLp.norm_toLp_fst]
  have hP : ‖P‖ ≤ 1 :=
    P.opNorm_le_bound zero_le_one fun y ↦ by simpa [P] using WithLp.norm_snd_le (x := y)
  have heq : ⇑(graphFlattening γ hγ.continuous) =
      ⇑(ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E))) - N ∘ (γ ∘ P) := by
    funext y
    apply (WithLp.ext_iff 2).2
    apply Prod.ext <;> simp [N, P]
  have hg : ContDiff ℝ n (γ ∘ P) := hγ.comp P.contDiff
  rw [heq, iteratedFDeriv_sub_apply (ContinuousLinearMap.id ℝ _).contDiff.contDiffAt
    ((N.contDiff.comp hg).contDiffAt.of_le hin), ContinuousLinearMap.iteratedFDeriv_add_two,
    zero_sub, norm_neg]
  calc ‖iteratedFDeriv ℝ (j + 2) (N ∘ (γ ∘ P)) x‖
      ≤ ‖N‖ * ‖iteratedFDeriv ℝ (j + 2) (γ ∘ P) x‖ :=
        N.norm_iteratedFDeriv_comp_left hg.contDiffAt hin
    _ ≤ 1 * (‖iteratedFDeriv ℝ (j + 2) γ (P x)‖ * 1) := by
        gcongr
        exact (P.norm_iteratedFDeriv_comp_right_le hγ x hin).trans
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hP) (norm_nonneg _))
    _ = ‖iteratedFDeriv ℝ (j + 2) γ x.snd‖ := by simp [P]

/-- The iterated derivatives of inverse graph flattening of order at least two are bounded by
those of the height. -/
theorem norm_iteratedFDeriv_graphFlattening_symm_le {n : WithTop ℕ∞} {γ : E → ℝ}
    (hγ : ContDiff ℝ n γ) {i : ℕ} (hi : 2 ≤ i) (hin : (i : WithTop ℕ∞) ≤ n)
    (x : WithLp 2 (ℝ × E)) :
    ‖iteratedFDeriv ℝ i (graphFlattening γ hγ.continuous).symm x‖ ≤
      ‖iteratedFDeriv ℝ i γ x.snd‖ := by
  rw [graphFlattening_symm]
  simpa [iteratedFDeriv_neg] using
    norm_iteratedFDeriv_graphFlattening_le (γ := -γ) hγ.neg hi hin x

variable [FiniteDimensional ℝ E]

/-- The Jacobian determinant of graph flattening is one wherever the height is differentiable. -/
theorem det_fderiv_graphFlattening {γ : E → ℝ} (hγ : Continuous γ)
    {x : WithLp 2 (ℝ × E)} (hx : DifferentiableAt ℝ γ x.snd) :
    LinearMap.det (fderiv ℝ (graphFlattening γ hγ) x).toLinearMap = 1 := by
  rw [fderiv_graphFlattening hγ hx]
  exact det_graphFlatteningL _

end Differential

section Volume

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [InnerProductSpace ℝ E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- A continuous graph-flattening shear preserves Lebesgue measure. Differentiability of the
height function is unnecessary for this change of variables. -/
theorem measurePreserving_graphFlattening (γ : E → ℝ) (hγ : Continuous γ) :
    MeasurePreserving (graphFlattening γ hγ) := by
  have hs : MeasurePreserving (fun p : E × ℝ => (p.1, p.2 - γ p.1))
      ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (measurable_snd.sub (hγ.measurable.comp measurable_fst))
      (.of_forall fun y => (measurePreserving_sub_right volume (γ y)).map_eq)
  have h := (WithLp.volume_preserving_toLp ℝ E).comp
    (Measure.measurePreserving_swap.comp
      (hs.comp (Measure.measurePreserving_swap.comp
        (WithLp.volume_preserving_ofLp ℝ E))))
  convert h using 1
  ext x
  simp [Function.comp_def]

/-- Inverse graph flattening preserves Lebesgue measure. -/
theorem measurePreserving_graphFlattening_symm (γ : E → ℝ) (hγ : Continuous γ) :
    MeasurePreserving (graphFlattening γ hγ).symm := by
  rw [graphFlattening_symm]
  exact measurePreserving_graphFlattening _ _

/-- Inverse graph flattening carries Lebesgue measure on the half-space `{0 < t}` to Lebesgue
measure on the region above the graph. -/
theorem measurePreserving_graphFlattening_symm_restrict (φ : C(E, ℝ)) :
    MeasurePreserving (graphFlattening φ φ.continuous).symm
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E)))) := by
  rw [coe_normalHalfSpace_eq_preimage_graphFlattening_symm]
  exact (measurePreserving_graphFlattening_symm φ φ.continuous).restrict_preimage
    (normalEpigraph φ).isOpen.measurableSet

end Volume

end TauCeti
