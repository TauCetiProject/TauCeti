/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace

/-!
# The exponential pullback metric

Pulling back the metric by the exponential at `p` gives, for each vector in `T_pM`,
a continuous bilinear form on the fixed space `T_pM`. This field is smooth on the
exponential domain and equals the original inner product at the origin. At any point where
the form is positive definite, the differential of the exponential is invertible.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The dual norm on a tangent space, cached: nested operator-space synthesis otherwise exceeds
the default instance-search limits. -/
local instance instNormedAddCommGroupTangentSpaceDual (p : M) :
    NormedAddCommGroup (TangentSpace I p →L[ℝ] ℝ) :=
  inferInstance

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The dual normed-space structure on a tangent space, cached alongside its norm. -/
local instance instNormedSpaceTangentSpaceDual (p : M) :
    NormedSpace ℝ (TangentSpace I p →L[ℝ] ℝ) :=
  inferInstance

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The operator norm on continuous bilinear forms on a tangent space, cached so third Fréchet
derivatives of `riemannianExpPullbackMetric` elaborate within default instance-search limits. -/
local instance instNormedAddCommGroupTangentSpaceBilin (p : M) :
    NormedAddCommGroup (TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :=
  inferInstance

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The normed-space structure on continuous bilinear forms on a tangent space, cached alongside
its norm. -/
local instance instNormedSpaceTangentSpaceBilin (p : M) :
    NormedSpace ℝ (TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :=
  inferInstance

variable (I M) in
/-- The exponential pullback metric at `p`, as a map from `T_pM` to the fixed space of continuous
bilinear forms on `T_pM`: `v` is sent to `(w, z) ↦ ⟪d exp_p(v) w, d exp_p(v) z⟫`. -/
def riemannianExpPullbackMetric (p : M) (v : TangentSpace I p) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  let L := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  (innerSL ℝ).bilinearComp L L

omit [I.Boundaryless] [T2Space M] in
/-- Evaluating the exponential pullback metric on two vectors. -/
@[simp]
theorem riemannianExpPullbackMetric_apply (p : M) (v w z : TangentSpace I p) :
    riemannianExpPullbackMetric I M p v w z =
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z) := (rfl)

omit [I.Boundaryless] [T2Space M] in
/-- If the exponential pullback form at `x` is positive definite, the differential of the
exponential at `x` is invertible. -/
theorem isInvertible_mfderiv_riemannianExp_of_posDef (p : M) (x : TangentSpace I p)
    (hpos : ∀ v : TangentSpace I p, v ≠ 0 → 0 < riemannianExpPullbackMetric I M p x v v) :
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x).IsInvertible := by
  apply isInvertible_mfderiv_of_inner_pos (TauCeti.finrank_tangentSpace (I := I) p)
  intro v hv
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have hev : e v ≠ 0 := by simpa only [map_zero] using e.injective.ne hv
  have h := hpos (e v) hev
  rw [riemannianExpPullbackMetric_apply] at h
  exact h

omit [I.Boundaryless] [T2Space M] in
/-- A positive quadratic lower bound for the exponential pullback metric forces the
exponential differential at that point to be invertible. -/
theorem isInvertible_mfderiv_riemannianExp_of_mul_norm_sq_le (p : M)
    (x : TangentSpace I p) {a : ℝ} (ha : 0 < a)
    (h : ∀ v : TangentSpace I p, a * ‖v‖ ^ 2 ≤ riemannianExpPullbackMetric I M p x v v) :
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x).IsInvertible :=
  isInvertible_mfderiv_riemannianExp_of_posDef p x fun v hv ↦
    (mul_pos ha (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (h v)

omit [I.Boundaryless] [T2Space M] in
/-- An upper quadratic bound for the exponential pullback controls the norm of the
exponential differential on the given tangent vector. -/
theorem norm_mfderiv_riemannianExp_le_of_pullback_bound {p : M} {b : ℝ}
    (x v : TangentSpace I p)
    (hbound : riemannianExpPullbackMetric I M p x v v ≤ b * ‖v‖ ^ 2) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x v‖ ≤ Real.sqrt b * ‖v‖ := by
  have h : ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x v‖ ^ 2 ≤ b * ‖v‖ ^ 2 := by
    simpa only [riemannianExpPullbackMetric_apply, real_inner_self_eq_norm_sq] using hbound
  exact (Real.le_sqrt_of_sq_le h).trans_eq (by
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])

omit [I.Boundaryless] [T2Space M] in
/-- Any set where a Riemannian metric agrees with the exponential pullback lies in the
exponential domain: positive definiteness forces the exponential differential to be injective. -/
theorem subset_expDomain_of_eqOn_expPullback (p : M) {U : Set (TangentSpace I p)}
    {G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
      (fun v : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) v)}
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) U) :
    U ⊆ expDomain I M p := by
  intro x hx
  apply mem_expDomain_of_injective_mfderiv_riemannianExp
  exact (isInvertible_mfderiv_riemannianExp_of_posDef p x fun v hv ↦ hG hx ▸ G.pos x v hv).injective

/-- At the origin, the exponential pullback metric is the metric of `T_pM`. -/
@[simp]
theorem riemannianExpPullbackMetric_zero (p : M) :
    riemannianExpPullbackMetric I M p 0 = innerSL ℝ := by
  ext w z
  simp only [riemannianExpPullbackMetric_apply, mfderiv_riemannianExp_apply_zero]
  rw [riemannianExp_zero, innerSL_apply_apply]

/-- The exponential pullback metric is smooth on the exponential domain, as a map to the
fixed space of continuous bilinear forms. -/
theorem contDiffOn_riemannianExpPullbackMetric (p : M) :
    ContDiffOn ℝ ∞ (riemannianExpPullbackMetric I M p) (expDomain I M p) := by
  intro x hx
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have h := g.contMDiffAt_pullback
    ((contMDiffOn_riemannianExp (I := I) p).contMDiffAt ((isOpen_expDomain p).mem_nhds hx))
  apply ContDiffAt.contDiffWithinAt
  convert (contMDiffAt_section_model_space_iff.mp h).contDiffAt using 1
  ext x v w
  let L := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x
  -- On the model space the section's fibre is definitionally the fixed space of forms.
  -- Evaluating its `precomp` and `comp` at `v` and `w` gives the metric on `L v` and `L w`.
  change riemannianExpPullbackMetric I M p x v w = g.inner (riemannianExp I M p x) (L v) (L w)
  rw [riemannianExpPullbackMetric_apply]
  exact (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner_eq_inner _ _ _).symm

/-- The exponential pullback metric is smooth at the origin, as a map to the fixed space of
continuous bilinear forms. -/
theorem contDiffAt_riemannianExpPullbackMetric (p : M) :
    ContDiffAt ℝ ∞ (riemannianExpPullbackMetric I M p) 0 :=
  (contDiffOn_riemannianExpPullbackMetric p).contDiffAt
    ((isOpen_expDomain p).mem_nhds (zero_mem_expDomain p))

end TauCeti.Manifold
