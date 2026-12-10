/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Bifurcation.Fold
import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# The fixed points born at a fold of a family of maps

Let `φ s : E → E` be a one-parameter family of maps of a finite-dimensional real normed space,
jointly `C²`, and let `x` be a fixed point of `φ t` whose derivative `P* = D(φ t)_x` has the
eigenvalue `1` with a one-dimensional eigenspace, spanned by `v`. Let `ψ` be a functional vanishing
on the range of `P* - 1`. The point `(t, x)` is a *fold* of the fixed points (a saddle-node) when

`b = ψ (D²(φ t)_x (v, v)) · ψ (∂ₜ φ (t, x)) ≠ 0`.

These are the fold conditions of the displacement family `f s = φ s - id`, whose zeros are the
fixed points: `D(f t)_x = P* - 1`, while the second derivative and the derivative in the parameter
of `f` are those of `φ`. So by the fold theorem for zeros
(`TauCeti.exists_mem_nhds_setOf_apply_eq_zero_eq_pair`) there are arbitrarily small neighbourhoods
`U` of `x` in which `x` is the only fixed point of `φ t`, and for `s` near `t`

* if `b (s - t) > 0`, then `φ s` has no fixed point in `U`;
* if `b (s - t) < 0`, then `φ s` has exactly two fixed points `p` and `q` in `U`, with derivatives
  `P` and `Q` such that `det (1 - P) · det (1 - Q) < 0`

(`TauCeti.exists_mem_nhds_fixedPoints_inter_eq_pair`). The sign of `det (1 - P)` is the fixed
point index of a nondegenerate fixed point, so the two fixed points born together, or dying
together, have opposite indices. This is the conclusion that a topological saddle-node
bifurcation (`ContinuousMap.Homotopy.IsSaddleNode`) yields through the homotopy invariance of the
index, derived here from conditions on the derivatives of the family at one point.

Since the neighbourhood can be chosen small, the derivatives `P` and `Q` are as close as wanted to
`P*`. In particular, if `-1` is not an eigenvalue of `P*`, then `det (1 + P)` and `det (1 + Q)` have
the sign of `det (1 + P*)`
(`TauCeti.exists_mem_nhds_fixedPoints_inter_eq_pair_of_det_one_add_ne_zero`); for
area-preserving maps of the plane `det (1 + P*) = 4`. For a return map of a surface, the signs of
`det (1 - ·)` and `det (1 + ·)` prescribe the labels of the orbit tori of `p` and `q` in the mapping
torus (`TauCeti.orbitTorusTwistSign`), and
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.SaddleNode` uses them to show that the birth
of these tori leaves Taubes's count unchanged.

## Main results

* `TauCeti.exists_mem_nhds_fixedPoints_inter_eq_pair`: the birth or death of two fixed points of
  opposite indices at a fold.
* `TauCeti.exists_mem_nhds_fixedPoints_inter_eq_pair_of_det_one_add_ne_zero`: away from the
  eigenvalue `-1`, the two fixed points also have the same sign of `det (1 + ·)`.

## References

* J. Sotomayor, *Generic bifurcations of dynamical systems*, in *Dynamical Systems* (Proc.
  Sympos., Univ. Bahia, Salvador, 1971), Academic Press, 1973, 561–582.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

open Function Filter Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {φ : ℝ → E → E} {t : ℝ} {x : E}

omit [FiniteDimensional ℝ E] in
/-- If the displacement `y ↦ φ s y - y` has a nonsingular derivative at `y`, then its determinant
is `(-1) ^ dim E` times `det (1 - D(φ s)_y)`. -/
private theorem det_one_sub_fderiv_eq {g : E → E} {y : E}
    (h : LinearMap.det (fderiv ℝ (fun z ↦ g z - z) y : E →ₗ[ℝ] E) ≠ 0) :
    (1 - fderiv ℝ g y).det =
      (-1) ^ Module.finrank ℝ E * LinearMap.det (fderiv ℝ (fun z ↦ g z - z) y : E →ₗ[ℝ] E) := by
  rcases (Module.finrank ℝ E).eq_zero_or_pos with h0 | h0
  · -- In dimension zero every determinant is one.
    simp [ContinuousLinearMap.det, LinearMap.det_eq_one_of_finrank_eq_zero h0, h0]
  -- A nonsingular derivative is nonzero, so the displacement, and with it `g`, is differentiable.
  have hd : DifferentiableAt ℝ g y := by
    by_contra hg
    refine h ?_
    rw [fderiv_zero_of_not_differentiableAt fun h' ↦ hg (by simpa using h'.add differentiableAt_id),
      ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero, zero_pow h0.ne']
  rw [fderiv_fun_sub hd differentiableAt_fun_id, fderiv_fun_id, ← LinearMap.det_smul,
    ContinuousLinearMap.det]
  congr 1
  ext z
  simp

/-- **Two fixed points of opposite indices are born or die at a fold.** Let `φ s` be a family of
maps of a finite-dimensional real normed space, jointly `C²` at `(t, x)`, where `x` is a fixed
point of `φ t`. Let the kernel of `D(φ t)_x - 1` be the line through `v`, and let `ψ` vanish on the
range of `D(φ t)_x - 1`, with `b = ψ (D²(φ t)_x (v, v)) · ψ (∂ₜ φ (t, x)) ≠ 0`. Then `x` has a
neighbourhood `U`, inside any prescribed neighbourhood `V` of `x`, in which `x` is the only fixed
point of `φ t`, and for `s` near `t`: if `b (s - t) > 0`, then `φ s` has no fixed point in `U`;
if `b (s - t) < 0`, then `φ s` has exactly two fixed points `p` and `q` in `U`, with
`det (1 - D(φ s)_p) · det (1 - D(φ s)_q) < 0`, so that both are nondegenerate, of opposite
indices. -/
theorem exists_mem_nhds_fixedPoints_inter_eq_pair (hφ : ContDiffAt ℝ 2 (uncurry φ) (t, x))
    (hx : IsFixedPt (φ t) x) {v : E}
    (hker : LinearMap.ker ((fderiv ℝ (φ t) x - 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = ℝ ∙ v)
    {ψ : StrongDual ℝ E} (hψ : ∀ y, ψ (fderiv ℝ (φ t) x y) = ψ y)
    (hb : ψ (fderiv ℝ (fderiv ℝ (φ t)) x v v) * ψ (deriv (fun r ↦ φ r x) t) ≠ 0)
    {V : Set E} (hV : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, U ⊆ V ∧ fixedPoints (φ t) ∩ U = {x} ∧ ∀ᶠ s in 𝓝 t,
      (0 < ψ (fderiv ℝ (fderiv ℝ (φ t)) x v v) * ψ (deriv (fun r ↦ φ r x) t) * (s - t) →
        fixedPoints (φ s) ∩ U = ∅) ∧
      (ψ (fderiv ℝ (fderiv ℝ (φ t)) x v v) * ψ (deriv (fun r ↦ φ r x) t) * (s - t) < 0 →
        ∃ p q, fixedPoints (φ s) ∩ U = {p, q} ∧
          (1 - fderiv ℝ (φ s) p).det * (1 - fderiv ℝ (φ s) q).det < 0) := by
  -- The fixed points of `φ s` are the zeros of the displacement `f s = φ s - id`.
  set f : ℝ → E → E := fun s y ↦ φ s y - y with hf_def
  have hf : ContDiffAt ℝ 2 (uncurry f) (t, x) := hφ.sub contDiffAt_snd
  have hfix (s : ℝ) (U : Set E) : {y ∈ U | f s y = 0} = fixedPoints (φ s) ∩ U := by
    ext y
    simp [f, sub_eq_zero, IsFixedPt, and_comm]
  -- Near `x`, the derivative of `f t` is `D(φ t) - 1`, so `f` satisfies the fold conditions.
  have hD : fderiv ℝ (f t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ (φ t) y - 1 := by
    have h := (continuousAt_const.prodMk continuousAt_id (x := x)).eventually
      (hφ.eventually (by simp))
    filter_upwards [h] with y hy
    have hy' : DifferentiableAt ℝ (φ t) y :=
      (ContDiffAt.uncurry_left hy).differentiableAt two_ne_zero
    rw [hf_def, fderiv_fun_sub hy' differentiableAt_fun_id, fderiv_fun_id,
      ContinuousLinearMap.one_def]
  have hker' : LinearMap.ker (fderiv ℝ (f t) x : E →ₗ[ℝ] E) = ℝ ∙ v := by
    rwa [hD.self_of_nhds]
  have hψ' (y : E) : ψ (fderiv ℝ (f t) x y) = 0 := by
    simp [hD.self_of_nhds, hψ]
  have hD₂ : fderiv ℝ (fderiv ℝ (f t)) x = fderiv ℝ (fderiv ℝ (φ t)) x := by
    rw [hD.fderiv_eq, fderiv_sub_const]
  have hDt : deriv (fun r ↦ f r x) t = deriv (fun r ↦ φ r x) t := deriv_sub_const x
  obtain ⟨U, hU, hUV, h₀, h⟩ := exists_mem_nhds_setOf_apply_eq_zero_eq_pair hf (sub_eq_zero.2 hx)
    hker' hψ' (by rwa [hD₂, hDt]) hV
  rw [hD₂, hDt] at h
  refine ⟨U, hU, hUV, by rwa [← hfix], h.mono fun s ⟨hpos, hneg⟩ ↦
    ⟨fun hs ↦ eq_empty_of_forall_notMem fun y hy ↦ hpos hs y hy.2 (sub_eq_zero.2 hy.1),
      fun hs ↦ ?_⟩⟩
  -- The determinants of `1 - D(φ s)` and of `D(f s)` at the two zeros differ by the same sign.
  obtain ⟨p, q, hset, hdet⟩ := hneg hs
  refine ⟨p, q, by rwa [← hfix], ?_⟩
  rw [det_one_sub_fderiv_eq (left_ne_zero_of_mul hdet.ne),
    det_one_sub_fderiv_eq (right_ne_zero_of_mul hdet.ne), mul_mul_mul_comm, ← mul_pow]
  simpa using hdet

/-- **The fixed points born at a fold away from the eigenvalue `-1`.** Under the hypotheses of
`TauCeti.exists_mem_nhds_fixedPoints_inter_eq_pair`, suppose moreover that `-1` is not an
eigenvalue of `D(φ t)_x`, that is, `det (1 + D(φ t)_x) ≠ 0`. Then `x` has a neighbourhood `U` in
which `x` is the only fixed point of `φ t`, and for `s` near `t`: if `b (s - t) > 0`, then `φ s`
has no fixed point in `U`; if `b (s - t) < 0`, then `φ s` has exactly two fixed points `p` and `q`
in `U`, with `det (1 - D(φ s)_p) · det (1 - D(φ s)_q) < 0`, and `det (1 + D(φ s)_p)` and
`det (1 + D(φ s)_q)` have the sign of `det (1 + D(φ t)_x)`. -/
theorem exists_mem_nhds_fixedPoints_inter_eq_pair_of_det_one_add_ne_zero
    (hφ : ContDiffAt ℝ 2 (uncurry φ) (t, x)) (hx : IsFixedPt (φ t) x) {v : E}
    (hker : LinearMap.ker ((fderiv ℝ (φ t) x - 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = ℝ ∙ v)
    {ψ : StrongDual ℝ E} (hψ : ∀ y, ψ (fderiv ℝ (φ t) x y) = ψ y)
    (hb : ψ (fderiv ℝ (fderiv ℝ (φ t)) x v v) * ψ (deriv (fun r ↦ φ r x) t) ≠ 0)
    (hdet : (1 + fderiv ℝ (φ t) x).det ≠ 0) :
    ∃ U ∈ 𝓝 x, fixedPoints (φ t) ∩ U = {x} ∧ ∀ᶠ s in 𝓝 t,
      (0 < ψ (fderiv ℝ (fderiv ℝ (φ t)) x v v) * ψ (deriv (fun r ↦ φ r x) t) * (s - t) →
        fixedPoints (φ s) ∩ U = ∅) ∧
      (ψ (fderiv ℝ (fderiv ℝ (φ t)) x v v) * ψ (deriv (fun r ↦ φ r x) t) * (s - t) < 0 →
        ∃ p q, fixedPoints (φ s) ∩ U = {p, q} ∧
          (1 - fderiv ℝ (φ s) p).det * (1 - fderiv ℝ (φ s) q).det < 0 ∧
          SignType.sign (1 + fderiv ℝ (φ s) p).det = SignType.sign (1 + fderiv ℝ (φ t) x).det ∧
          SignType.sign (1 + fderiv ℝ (φ s) q).det = SignType.sign (1 + fderiv ℝ (φ t) x).det) := by
  -- Near `(t, x)` the sign of `det (1 + D(φ s)_y)` is that at `(t, x)`, by continuity of the
  -- derivative of the `C²` family.
  have hcont : ContinuousAt (fun z : ℝ × E ↦ (1 + fderiv ℝ (φ z.1) z.2).det) (t, x) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (continuousAt_const.add (hφ.fderiv_slice (m := 1) (by norm_num)).continuousAt)
  have hsgn : ∀ᶠ z in 𝓝 (t, x), SignType.sign (1 + fderiv ℝ (φ z.1) z.2).det =
      SignType.sign (1 + fderiv ℝ (φ t) x).det := by
    rcases hdet.lt_or_gt with h | h
    · filter_upwards [hcont.eventually (gt_mem_nhds h)] with z hz
      rw [sign_neg hz, sign_neg h]
    · filter_upwards [hcont.eventually (lt_mem_nhds h)] with z hz
      rw [sign_pos hz, sign_pos h]
  rw [nhds_prod_eq] at hsgn
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 hsgn
  -- Choose the fixed points inside the neighbourhood of `x` on which the sign is constant.
  obtain ⟨U, hU, hUV, h₀, h⟩ := exists_mem_nhds_fixedPoints_inter_eq_pair hφ hx hker hψ hb hpb
  refine ⟨U, hU, h₀, (h.and hpa).mono fun s ⟨⟨hpos, hneg⟩, hs⟩ ↦ ⟨hpos, fun hb' ↦ ?_⟩⟩
  obtain ⟨p, q, hset, hdet'⟩ := hneg hb'
  have hmem (y : E) (hy : y ∈ ({p, q} : Set E)) : pb y := hUV ((Set.ext_iff.1 hset y).2 hy).2
  exact ⟨p, q, hset, hdet', hpab hs (hmem p (by simp)), hpab hs (hmem q (by simp))⟩

end TauCeti
