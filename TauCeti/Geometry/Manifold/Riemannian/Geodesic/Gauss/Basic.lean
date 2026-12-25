/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Gauss

/-!
# The Gauss lemma for the Riemannian exponential map

The Gauss lemma says that the differential of the exponential map preserves the radial component
of a tangent vector.  If `v` belongs to the natural domain of `exp_p`, then

`<d(exp_p)_v(v), d(exp_p)_v(w)> = <v, w>`.

It is the case of a Riemannian metric in the Gauss lemma for nondegenerate metrics of any signature,
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.apply_mfderivExp_radial`.

The statement is made on the full natural domain of the exponential map.  In particular, every
normal domain inherits it without choosing a smaller ball.

## Main result

* `TauCeti.Manifold.inner_mfderiv_riemannianExp_radial`: the differential of the exponential map
  preserves inner products with the radial direction.
* `TauCeti.Manifold.norm_mfderiv_riemannianExp_radial`: the differential of the exponential map
  preserves the norm of the radial direction.
* `TauCeti.Manifold.inner_mfderiv_riemannianExp_unit_radial` and
  `TauCeti.Manifold.inner_mfderiv_riemannianExp_radial_angular`: unit radial directions stay unit,
  and stay orthogonal to perpendicular directions, under the differential of the exponential map.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3, Lemma 3.5.
* J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2nd ed., 2018, Lemma 6.3.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **The Gauss lemma.** The differential of the Riemannian exponential map preserves the inner
product with the radial direction at every vector in its natural domain. -/
theorem inner_mfderiv_riemannianExp_radial [I.Boundaryless]
    [T2Space M] {p : M} {v w : TangentSpace I p}
    (hv : v ∈ expDomain I M p) :
    inner ℝ
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) =
      inner ℝ v w := by
  open ContMDiffNondegenerateMetric in
  have hg := isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M
  have h := hg.apply_mfderivExp_radial
    (by rwa [← expDomain_eq_expDomain_leviCivitaConnection] : v ∈ _) w
  rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] at h
  -- The two exponential maps are equal, and so are their differentials, read on the model space.
  have hcongr {y : M} (hy : riemannianExp I M p v = y) (a b : TangentSpace I y)
      (ha : (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v : E) = a)
      (hb : (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w : E) = b) :
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) = inner ℝ a b := by
    subst hy
    exact congrArg₂ (inner ℝ) ha hb
  exact (hcongr (congrFun (riemannianExp_eq_exp_leviCivitaConnection p) v) _ _
    (mfderiv_riemannianExp_eq_mfderivExp hv v) (mfderiv_riemannianExp_eq_mfderivExp hv w)).trans h

/-- **Radial norm preservation.** The differential of the Riemannian exponential map preserves
the norm of the radial direction at every vector in its natural domain. -/
@[simp] theorem norm_mfderiv_riemannianExp_radial [I.Boundaryless]
    [T2Space M] {p : M} {v : TangentSpace I p}
    (hv : v ∈ expDomain I M p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
    ← real_inner_self_eq_norm_mul_norm, ← real_inner_self_eq_norm_mul_norm,
    inner_mfderiv_riemannianExp_radial hv]

/-- The differential of the exponential map at `r • v` sends a unit radial direction `v` to a unit
vector. -/
theorem inner_mfderiv_riemannianExp_unit_radial [I.Boundaryless] [T2Space M] {p : M}
    {v : TangentSpace I p} {r : ℝ} (hmem : r • v ∈ expDomain I M p) (hv : ‖v‖ = 1) :
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v) = 1 := by
  have hvinner : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zero_smul, mfderiv_riemannianExp_apply_zero, riemannianExp_zero, hvinner]
  -- `L` is the differential with domain written as `T_p M` rather than as the tangent space of
  -- `T_p M` at `r • v`; only in this form do the linear-map rewrites match syntactically.
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
  have h : inner ℝ (L (r • v)) (L (r • v)) = inner ℝ (r • v) (r • v) :=
    inner_mfderiv_riemannianExp_radial hmem
  rw [L.map_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, hvinner] at h
  have hL : inner ℝ (L v) (L v) = (1 : ℝ) := by
    apply mul_left_cancel₀ hr
    apply mul_left_cancel₀ hr
    simpa only [mul_one] using h
  exact hL

/-- **Gauss orthogonality in radial and angular coordinates.** The differential of the exponential
map at `r • v` sends a radial direction `v` and a vector `r • w` with `w ⟂ v` to orthogonal
vectors. -/
theorem inner_mfderiv_riemannianExp_radial_angular [I.Boundaryless] [T2Space M] {p : M}
    {v w : TangentSpace I p} {r : ℝ} (hmem : r • v ∈ expDomain I M p)
    (hvw : inner ℝ v w = (0 : ℝ)) :
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w)) = 0 := by
  -- `L` is the differential with domain written as `T_p M`, as in
  -- `inner_mfderiv_riemannianExp_unit_radial`.
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
  have hL : inner ℝ (L v) (L (r • w)) = (0 : ℝ) := by
    rcases eq_or_ne r 0 with rfl | hr
    · rw [zero_smul ℝ w, map_zero, inner_zero_right]
    have h : inner ℝ (L (r • v)) (L (r • w)) = inner ℝ (r • v) (r • w) :=
      inner_mfderiv_riemannianExp_radial hmem
    rw [L.map_smul r v, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      hvw, mul_zero, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hr
  exact hL

end TauCeti.Manifold

end
