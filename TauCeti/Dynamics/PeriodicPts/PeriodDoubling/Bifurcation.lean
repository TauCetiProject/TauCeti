/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Bifurcation.Pitchfork
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Instances.Sign
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Fredholm.DeterminantLine.Endomorphism
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Algebra.Module.Determinant.LinearMap

/-!
# The period doubling of a fixed point, from the derivatives of the family

Let `φ s : E → E` be a one-parameter family of maps of a real Banach space, jointly `C³` near
`(t, p t)`, with a `C³` branch of fixed points `φ s (p s) = p s`. Suppose that the derivative
`P = D(φ t)_{p t}` has no eigenvalue `1`, in the sense that `P - 1` is bijective, that the kernel
of `P + 1` is the line through `v`, and that the range of `P + 1` is the kernel of a functional `ψ`,
so has codimension one. Then `-1` is an eigenvalue of `P` with a one-dimensional eigenspace; it is
algebraically simple exactly when `ψ v ≠ 0`, which is not assumed. Let `a` solve
`P a - a = D²(φ t)_{p t} (v, v)` and put

`κ = (ψ (D³(φ t)_{p t} (v, v, v)) - 3 ψ (D²(φ t)_{p t} (a, v))) · ψ (∂ₛ D(φ s)_{p s} v)`.

When `κ ≠ 0`, the fixed point undergoes a *flip*, or *period doubling*, bifurcation
(`TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`): there is a neighbourhood
`U` of `p t` such that, for `s` near `t`,

* if `κ (s - t) ≥ 0`, the only point of `U` fixed by `φ s ∘ φ s` is `p s`;
* if `κ (s - t) < 0`, the points of `U` fixed by `φ s ∘ φ s` are exactly `p s`, `q` and `φ s q`,
  for some `q` with `φ s q ≠ q`, an orbit of period two;

and these points converge to `p t` as `s` tends to `t`. The first factor of `κ` is the cubic
coefficient of the reduced map on the `-1` eigendirection, corrected by the curvature of the
centre manifold through `a`; the second measures how the derivative moves off `-1` along `v`. When
`ψ v ≠ 0`, so that `-1` is algebraically simple, the eigenvalue `-1` is crossed at speed
`ψ (∂ₛ D(φ s)_{p s} v) / ψ v`.

**The proof.** The points of period two of `φ s` near `p s` are the zeros of the *doubled
displacement*

`F s (u, w) = (φ s (p s + u) - p s - w, φ s (p s + w) - p s - u)`

on `E × E`: a zero `(u, w)` is the orbit `p s + u ↦ p s + w ↦ p s + u`. The family `F` is
equivariant under the exchange `(u, w) ↦ (w, u)` of the two points of the orbit, `F s (0, 0) = 0`
is the fixed point `p s`, and `D(F t)₀ (u, w) = (P u - w, P w - u)`. Since `P - 1` is bijective,
its kernel is the line through `(v, -v)`, on which the exchange acts by `-1`, and its range is the
kernel of `(x, y) ↦ ψ x - ψ y`, which the exchange negates. So the equivariant pitchfork theorem
(`TauCeti.exists_mem_nhds_setOf_apply_eq_zero_pitchfork_of_equivariant`) applies, with
`w = (a, a)`, and its coefficient is `4 κ`: the trivial zero is the fixed point `p s`, and the
orbit `{(u, w), (w, u)}` of the exchange born at the pitchfork is the orbit of period two. The
convergence of the zeros of the pitchfork to `0` lets them be read back as points of a fixed
neighbourhood of `p t`.

**The signs.** When `E` is finite-dimensional, the nondegenerate fixed points of `φ s ∘ φ s` near
the flip have determined signs (`TauCeti.exists_sign_det_one_sub_fderiv_comp_periodDoubling`):
there is a sign `ε ≠ 0` with

* `sign det (1 - P s ∘ P s) = ε · sign (κ (s - t))` for `s ≠ t`, where `P s = D(φ s)_{p s}`;
* `sign det (1 - D(φ s)_{φ s q} ∘ D(φ s)_q) = ε` at the born orbit `{q, φ s q}`.

So the orbit of period two carries, as a fixed point of `φ s ∘ φ s`, the sign that `p s` has on the
other side of `t`. The derivative of the doubled displacement at a zero `(u, w)` is
`(u', w') ↦ (A u' - w', B w' - u')` with `A = D(φ s)_{p s + u}` and `B = D(φ s)_{p s + w}`, whose
determinant is `det (1 - B A)` times that of the exchange of factors, and `B A` is the derivative
of `φ s ∘ φ s` at `p s + u`. The equivariant pitchfork theorem for oriented determinant lines
(`TauCeti.exists_mem_nhds_setOf_apply_eq_zero_pitchfork_of_isDetLineCoherentOn`), applied to the
coherent orientation by the normalized generators of the determinant lines of endomorphisms
(`TauCeti.isDetLineCoherentOn_detLineEndGenerator`), gives the signs of these determinants.

**Plane maps.** For a family of maps of the plane, the return map `Q = D(φ s)_{φ s q} ∘ D(φ s)_q`
of the born orbit also has `det (1 + Q) > 0` close to the flip
(`TauCeti.eventually_det_one_add_fderiv_comp_fderiv_pos`): `Q` is close to `P²` for the derivative
`P = D(φ t)_{p t}` with eigenvalue `-1`, and `det (1 + P²) = 2 + 2 (det P)² > 0`
(`TauCeti.eventually_det_one_add_pos_of_det_one_add_eq_zero`).

## Main results

* `TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`: the points of period at
  most two near a flip point.
* `TauCeti.exists_sign_det_one_sub_fderiv_comp_periodDoubling`: in finite dimensions, the signs
  of `det (1 - D(φ s ∘ φ s))` at these points.
* `TauCeti.exists_mem_nhds_eventually_sign_det_periodDoubling`: the resulting signs of
  `det (1 ∓ D(φ s))` at the fixed point and of `det (1 - D(φ s ∘ φ s))` at the born orbit, on the
  two sides of the flip.
* `TauCeti.eventually_det_one_add_pos_of_det_one_add_eq_zero`: `det (1 + Q) > 0` for a plane map
  `Q` close to `P²`, when `P` has eigenvalue `-1`.
* `TauCeti.eventually_det_one_add_fderiv_comp_fderiv_pos`: the same for the derivatives of the
  second iterates of a family of plane maps near a fixed point with eigenvalue `-1`.

## References

* M. Golubitsky and D. G. Schaeffer, *Singularities and Groups in Bifurcation Theory, Vol. I*,
  Applied Mathematical Sciences 51, Springer, 1985, Chapter VI (bifurcation with `ℤ/2` symmetry).
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences 42, Springer, 1983, Section 3.5 (the flip
  bifurcation).
-/

public section

open Function Set Filter
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The doubled displacement -/

section Doubled

/-- The doubled displacement `(u, w) ↦ (g u - w, g w - u)` of a map `g`, whose zeros are the
orbits `u ↦ w ↦ u` of period at most two. -/
private def doubled (g : E → E) : E × E → E × E := fun z ↦ Prod.map g g z - z.swap

omit [NormedSpace ℝ E] in
private theorem doubled_apply (g : E → E) (z : E × E) :
    doubled g z = (g z.1 - z.2, g z.2 - z.1) := rfl

omit [NormedSpace ℝ E] in
private theorem doubled_swap (g : E → E) (z : E × E) : doubled g z.swap = (doubled g z).swap :=
  rfl

private theorem hasFDerivAt_doubled {g : E → E} {z : E × E} (h₁ : DifferentiableAt ℝ g z.1)
    (h₂ : DifferentiableAt ℝ g z.2) :
    HasFDerivAt (doubled g)
      ((fderiv ℝ g z.1).prodMap (fderiv ℝ g z.2) -
        (ContinuousLinearEquiv.prodComm ℝ E E : E × E →L[ℝ] E × E)) z :=
  (HasFDerivAt.prodMap z h₁.hasFDerivAt h₂.hasFDerivAt).sub
    (ContinuousLinearEquiv.prodComm ℝ E E : E × E →L[ℝ] E × E).hasFDerivAt

/-- Near a point at both of whose coordinates `g` is differentiable nearby, the second derivative
of the doubled displacement is that of `Prod.map g g`, since the exchange is linear. -/
private theorem fderiv_fderiv_doubled_eventuallyEq {g : E → E} {z : E × E}
    (h₁ : ∀ᶠ x in 𝓝 z.1, DifferentiableAt ℝ g x) (h₂ : ∀ᶠ x in 𝓝 z.2, DifferentiableAt ℝ g x) :
    fderiv ℝ (fderiv ℝ (doubled g)) =ᶠ[𝓝 z] fderiv ℝ (fderiv ℝ (Prod.map g g)) := by
  have hz : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y.1 ∧ DifferentiableAt ℝ g y.2 :=
    (continuousAt_fst.tendsto.eventually h₁).and (continuousAt_snd.tendsto.eventually h₂)
  filter_upwards [hz.eventually_nhds] with y hy
  have heq : fderiv ℝ (doubled g) =ᶠ[𝓝 y] fun y' ↦
      fderiv ℝ (Prod.map g g) y' - (ContinuousLinearEquiv.prodComm ℝ E E : E × E →L[ℝ] E × E) :=
    hy.mono fun y' hy' ↦ by
      dsimp only
      rw [(hasFDerivAt_doubled hy'.1 hy'.2).fderiv,
        (HasFDerivAt.prodMap y' hy'.1.hasFDerivAt hy'.2.hasFDerivAt).fderiv]
  rw [heq.fderiv_eq, fderiv_sub_const]

end Doubled

/-! ### The linear algebra of the doubled derivative -/

section Linear

/-- The derivative `(u, w) ↦ (P u - w, P w - u)` of the doubled displacement at a fixed point
with derivative `P`. -/
private noncomputable def doubledLin (P : E →L[ℝ] E) : E × E →L[ℝ] E × E :=
  P.prodMap P - (ContinuousLinearEquiv.prodComm ℝ E E : E × E →L[ℝ] E × E)

private theorem doubledLin_apply (P : E →L[ℝ] E) (z : E × E) :
    doubledLin P z = (P z.1 - z.2, P z.2 - z.1) := by
  obtain ⟨x, y⟩ := z
  simp only [doubledLin, sub_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.prodComm_apply, Prod.swap,
    Prod.mk_sub_mk]

variable {P : E →L[ℝ] E}

/-- The kernel of `(u, w) ↦ (P u - w, P w - u)` is the line through `(v, -v)` when `P - 1` is
injective and the kernel of `P + 1` is the line through `v`. -/
private theorem ker_doubledLin (h1 : Injective ((P - 1 : E →L[ℝ] E) : E → E)) {v : E}
    (hker : LinearMap.ker ((P + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = ℝ ∙ v) :
    LinearMap.ker (doubledLin P : E × E →ₗ[ℝ] E × E) = ℝ ∙ ((v, -v) : E × E) := by
  have hv : P v = -v := by
    have h : v ∈ LinearMap.ker ((P + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
      hker ▸ Submodule.mem_span_singleton_self v
    simpa [eq_neg_iff_add_eq_zero] using h
  ext ⟨u, w⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, doubledLin_apply,
    Submodule.mem_span_singleton]
  simp only [Prod.mk_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨hu, hw⟩
    -- `(P - 1) ((P + 1) u) = P (P u) - u = P w - u = 0`.
    have h0 : (P + 1) u = 0 := h1 (by simp [hu, hw, add_comm])
    have hu' : u ∈ LinearMap.ker ((P + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact h0
    rw [hker, Submodule.mem_span_singleton] at hu'
    obtain ⟨c, rfl⟩ := hu'
    refine ⟨c, Prod.ext rfl ?_⟩
    simp [← hu, hv]
  · rintro ⟨c, hc⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hc
    simp [hv]

/-- The range of `(u, w) ↦ (P u - w, P w - u)` is the kernel of `(x, y) ↦ ψ x - ψ y` when `P - 1`
is surjective and the range of `P + 1` is the kernel of `ψ`. -/
private theorem range_doubledLin (h1 : Surjective ((P - 1 : E →L[ℝ] E) : E → E))
    {ψ : StrongDual ℝ E}
    (hrange : LinearMap.range ((P + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.ker (ψ : E →ₗ[ℝ] ℝ)) :
    LinearMap.range (doubledLin P : E × E →ₗ[ℝ] E × E) =
      LinearMap.ker ((ψ.comp (ContinuousLinearMap.fst ℝ E E) -
        ψ.comp (ContinuousLinearMap.snd ℝ E E) : StrongDual ℝ (E × E)) : E × E →ₗ[ℝ] ℝ) := by
  -- `ψ (P x) = -ψ x`, since `P x + x` lies in the range of `P + 1`.
  have hψ (x : E) : ψ (P x) = -ψ x := by
    have h : (P + 1) x ∈ LinearMap.ker (ψ : E →ₗ[ℝ] ℝ) := hrange ▸ LinearMap.mem_range_self _ x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, add_apply, one_apply_eq_self,
      map_add] at h
    linarith
  ext ⟨a, b⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    doubledLin_apply, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨u, w, rfl, rfl⟩
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_sub, hψ]
    ring
  · intro hab
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd'] at hab
    -- `b + P a` lies in the kernel of `ψ`, so it is `(P + 1) ((P - 1) u)` for some `u`.
    have hba : b + P a ∈ LinearMap.ker (ψ : E →ₗ[ℝ] ℝ) := by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_add, hψ]
      linarith
    rw [← hrange] at hba
    obtain ⟨y, hy⟩ := hba
    obtain ⟨u, rfl⟩ := h1 y
    have hPu : P (P u) - u = b + P a := by
      rw [← hy]
      simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_one,
        LinearMap.add_apply, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, map_sub]
      abel
    refine ⟨u, P u - a, sub_sub_cancel _ _, ?_⟩
    rw [map_sub, sub_right_comm, hPu, add_sub_cancel_right]

end Linear

/-! ### The doubled displacement of a family with a branch of fixed points -/

section Family

variable {φ : ℝ → E → E} {p : ℝ → E} {t : ℝ}

/-- The translate `x ↦ φ s (x + p s) - p s` of `φ s`, which fixes `0` when `φ s` fixes `p s`. -/
private def translate (φ : ℝ → E → E) (p : ℝ → E) (s : ℝ) : E → E := fun x ↦ φ s (x + p s) - p s

/-- The doubled displacement `(u, w) ↦ (φ s (u + p s) - p s - w, φ s (w + p s) - p s - u)` of the
family: its zeros are the orbits of period at most two of `φ s`, read from `p s`. -/
private def periodDoublingFamily (φ : ℝ → E → E) (p : ℝ → E) (s : ℝ) : E × E → E × E :=
  doubled (translate φ p s)

omit [NormedSpace ℝ E] in
private theorem periodDoublingFamily_apply (s : ℝ) (z : E × E) :
    periodDoublingFamily φ p s z = (φ s (z.1 + p s) - p s - z.2, φ s (z.2 + p s) - p s - z.1) := rfl

private theorem fderiv_translate (s : ℝ) :
    fderiv ℝ (translate φ p s) = fun x ↦ fderiv ℝ (φ s) (x + p s) := by
  funext x
  unfold translate
  rw [fderiv_sub_const, fderiv_comp_add_right]

private theorem fderiv_fderiv_translate (s : ℝ) :
    fderiv ℝ (fderiv ℝ (translate φ p s)) = fun x ↦ fderiv ℝ (fderiv ℝ (φ s)) (x + p s) := by
  funext x
  rw [fderiv_translate, fderiv_comp_add_right]

private theorem fderiv_fderiv_fderiv_translate (s : ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (translate φ p s))) =
      fun x ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ (φ s))) (x + p s) := by
  funext x
  rw [fderiv_fderiv_translate, fderiv_comp_add_right]

/-- Near `0`, the translate of `φ t` is `C³`. -/
private theorem eventually_contDiffAt_translate (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t)) :
    ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 3 (translate φ p t) x := by
  have htr : Tendsto (fun x : E ↦ x + p t) (𝓝 0) (𝓝 (p t)) :=
    (continuous_id.add continuous_const).tendsto' (0 : E) (p t) (by simp)
  filter_upwards [htr.eventually (hφ.uncurry_left.eventually (by simp))] with x hx
  exact (hx.comp x (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const

/-- Where `φ r` is differentiable at `z.1 + p r` and at `z.2 + p r`, the derivative of the
doubled displacement at `z` is `(u, w) ↦ (A u - w, B w - u)` with `A = D(φ r)_{z.1 + p r}` and
`B = D(φ r)_{z.2 + p r}`. -/
private theorem fderiv_periodDoublingFamily_of_differentiableAt {r : ℝ} {z : E × E}
    (h₁ : DifferentiableAt ℝ (φ r) (z.1 + p r)) (h₂ : DifferentiableAt ℝ (φ r) (z.2 + p r)) :
    fderiv ℝ (periodDoublingFamily φ p r) z =
      (fderiv ℝ (φ r) (z.1 + p r)).prodMap (fderiv ℝ (φ r) (z.2 + p r)) -
        (ContinuousLinearEquiv.prodComm ℝ E E : E × E →L[ℝ] E × E) := by
  have hd {x : E} (hx : DifferentiableAt ℝ (φ r) (x + p r)) :
      DifferentiableAt ℝ (translate φ p r) x :=
    (hx.comp x (differentiableAt_id.add_const (p r))).sub_const (p r)
  rw [periodDoublingFamily, (hasFDerivAt_doubled (hd h₁) (hd h₂)).fderiv]
  simp only [fderiv_translate]

/-- At a parameter where `φ r` is differentiable at `p r`, the derivative of the doubled
displacement at `0` is `(u, w) ↦ (P u - w, P w - u)` with `P = D(φ r)_{p r}`. -/
private theorem fderiv_periodDoublingFamily {r : ℝ} (hr : DifferentiableAt ℝ (φ r) (p r)) :
    fderiv ℝ (periodDoublingFamily φ p r) 0 = doubledLin (fderiv ℝ (φ r) (p r)) := by
  have hr' : DifferentiableAt ℝ (φ r) ((0 : E × E).1 + p r) := by rwa [Prod.fst_zero, zero_add]
  rw [fderiv_periodDoublingFamily_of_differentiableAt hr' (by rwa [Prod.snd_zero]), doubledLin]
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add]

private theorem fderiv_fderiv_periodDoublingFamily_apply
    (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t)) (k l : E × E) :
    fderiv ℝ (fderiv ℝ (periodDoublingFamily φ p t)) 0 k l =
      (fderiv ℝ (fderiv ℝ (φ t)) (p t) k.1 l.1, fderiv ℝ (fderiv ℝ (φ t)) (p t) k.2 l.2) := by
  have h₀ := eventually_contDiffAt_translate hφ
  have hd := h₀.mono fun x hx ↦ hx.differentiableAt (by norm_num)
  have hdd : DifferentiableAt ℝ (fderiv ℝ (translate φ p t)) 0 :=
    (h₀.self_of_nhds.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  rw [periodDoublingFamily, (fderiv_fderiv_doubled_eventuallyEq hd hd).eq_of_nhds,
    fderiv_fderiv_prodMap hd hd hdd hdd, fderiv_fderiv_translate]
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_prodMap', ContinuousLinearMap.prodMapL_apply, Prod.map_apply']

private theorem fderiv_fderiv_fderiv_periodDoublingFamily_apply
    (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t)) (k l m : E × E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (periodDoublingFamily φ p t))) 0 k l m =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) k.1 l.1 m.1,
        fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) k.2 l.2 m.2) := by
  have h₀ := eventually_contDiffAt_translate hφ
  have hd := h₀.mono fun x hx ↦ hx.differentiableAt (by norm_num)
  rw [periodDoublingFamily, (fderiv_fderiv_doubled_eventuallyEq hd hd).fderiv_eq,
    fderiv_fderiv_fderiv_prodMap_apply h₀.self_of_nhds h₀.self_of_nhds,
    fderiv_fderiv_fderiv_translate]
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add]

/-- The parameter derivative of `D(F r)₀ (v, -v) = (A r v + v, -(A r v + v))`, with
`A r = D(φ r)_{p r}`. -/
private theorem deriv_fderiv_periodDoublingFamily_apply (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t))
    (hp : ContDiffAt ℝ 3 p t) (v : E) :
    deriv (fun r ↦ fderiv ℝ (periodDoublingFamily φ p r) 0 (v, -v)) t =
      (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t, -deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) := by
  have hφr : ∀ᶠ r in 𝓝 t, ContDiffAt ℝ 3 (φ r) (p r) :=
    ((continuousAt_id.prodMk hp.continuousAt).tendsto.eventually
      (hφ.eventually (by simp))).mono fun r hr ↦ hr.uncurry_left
  have hAd : DifferentiableAt ℝ (fun r ↦ fderiv ℝ (φ r) (p r) v) t := by
    have hs' : ContDiffAt ℝ 2 (fun r ↦ fderiv ℝ (φ r) (p r)) t :=
      (hφ.fderiv_slice (m := 2) (by norm_num)).comp t
        ((contDiffAt_id.prodMk hp).of_le (by norm_num))
    exact (hs'.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have heq : (fun r ↦ fderiv ℝ (periodDoublingFamily φ p r) 0 (v, -v)) =ᶠ[𝓝 t]
      fun r ↦ (fderiv ℝ (φ r) (p r) v + v, -(fderiv ℝ (φ r) (p r) v + v)) := by
    filter_upwards [hφr] with r hr
    rw [fderiv_periodDoublingFamily (hr.differentiableAt (by norm_num)), doubledLin_apply]
    simp only [map_neg, sub_neg_eq_add, neg_add']
  have hB : HasDerivAt (fun r ↦ fderiv ℝ (φ r) (p r) v + v)
      (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) t := hAd.hasDerivAt.add_const v
  have hG : HasDerivAt (fun r ↦ (fderiv ℝ (φ r) (p r) v + v, -(fderiv ℝ (φ r) (p r) v + v)))
      (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t, -deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) t :=
    HasDerivAt.prodMk hB (HasDerivAt.neg hB)
  rw [heq.deriv_eq, hG.deriv]

private theorem contDiffAt_uncurry_periodDoublingFamily (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t))
    (hp : ContDiffAt ℝ 3 p t) : ContDiffAt ℝ 3 (uncurry (periodDoublingFamily φ p)) (t, 0) := by
  have hpath₁ : ContDiffAt ℝ 3 (fun q : ℝ × (E × E) ↦ (q.1, q.2.1 + p q.1)) (t, 0) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.add (hp.comp _ contDiffAt_fst))
  have hpath₂ : ContDiffAt ℝ 3 (fun q : ℝ × (E × E) ↦ (q.1, q.2.2 + p q.1)) (t, 0) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.snd.add (hp.comp _ contDiffAt_fst))
  have hφ' : ContDiffAt ℝ 3 (uncurry φ) (t, (0 : E) + p t) := by rwa [zero_add]
  have h₁ := (hφ'.comp (t, (0 : E × E)) hpath₁).sub (hp.comp _ contDiffAt_fst)
  have h₂ := (hφ'.comp (t, (0 : E × E)) hpath₂).sub (hp.comp _ contDiffAt_fst)
  exact (h₁.sub contDiffAt_snd.snd).prodMk (h₂.sub contDiffAt_snd.fst)

omit [NormedSpace ℝ E] in
/-- The points of period two of `φ s` near `p t` are zeros of the doubled displacement in any
given neighbourhood `UF` of `0`, through `x ↦ (x - p s, φ s x - p s)`. -/
private theorem exists_pos_forall_mem_setOf_periodDoublingFamily_eq_zero
    (hφ : ContinuousAt (uncurry φ) (t, p t)) (hp : ContinuousAt p t) (hpt : φ t (p t) = p t)
    {UF : Set (E × E)} (hUF : UF ∈ 𝓝 0) :
    ∃ ρ > 0, ∀ s, dist s t < ρ → ∀ x ∈ Metric.ball (p t) ρ, φ s (φ s x) = x →
      ((x - p s, φ s x - p s) : E × E) ∈ {z ∈ UF | periodDoublingFamily φ p s z = 0} := by
  have hpq : Tendsto (fun q : ℝ × E ↦ p q.1) (𝓝 (t, p t)) (𝓝 (p t)) :=
    (hp.comp continuousAt_fst).tendsto
  have h₁ : Tendsto (fun q : ℝ × E ↦ q.2 - p q.1) (𝓝 (t, p t)) (𝓝 (p t - p t)) :=
    continuousAt_snd.tendsto.sub hpq
  have h₂ : Tendsto (fun q : ℝ × E ↦ φ q.1 q.2 - p q.1) (𝓝 (t, p t)) (𝓝 (φ t (p t) - p t)) :=
    hφ.tendsto.sub hpq
  rw [hpt, sub_self] at h₂
  rw [sub_self] at h₁
  have hcont := h₁.prodMk_nhds h₂
  rw [Prod.mk_zero_zero] at hcont
  obtain ⟨ε, hε, hεUF⟩ := Metric.mem_nhds_iff.1 hUF
  obtain ⟨ρ, hρ, hρe⟩ := Metric.mem_nhds_iff.1 (hcont (Metric.ball_mem_nhds 0 hε))
  refine ⟨ρ, hρ, fun s hs x hx hxx ↦ ⟨hεUF (hρe ((ball_prod_same t (p t) ρ).subset
    (mk_mem_prod (Metric.mem_ball.2 hs) hx))), ?_⟩⟩
  rw [periodDoublingFamily_apply]
  simp [hxx]

omit [NormedSpace ℝ E] in
/-- A zero `z` of the doubled displacement is the orbit `z.1 + p s ↦ z.2 + p s ↦ z.1 + p s`. -/
private theorem apply_eq_of_periodDoublingFamily_eq_zero {s : ℝ} {z : E × E}
    (hz : periodDoublingFamily φ p s z = 0) :
    φ s (z.1 + p s) = z.2 + p s ∧ φ s (z.2 + p s) = z.1 + p s := by
  rw [periodDoublingFamily_apply, Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero] at hz
  exact ⟨by rw [← hz.1, sub_add_cancel], by rw [← hz.2, sub_add_cancel]⟩

omit [NormedSpace ℝ E] in
/-- Points `z.i + p s` of a small `z` lie in `ball (p t) r` when `p s` is close to `p t`. -/
private theorem dist_add_lt {s : ℝ} {r : ℝ} (hps : dist (p s) (p t) < r / 2) {z : E × E}
    (hz : ‖z‖ < r / 2) : dist (z.1 + p s) (p t) < r ∧ dist (z.2 + p s) (p t) < r := by
  have h₁ : ‖z.1‖ < r / 2 := (norm_fst_le z).trans_lt hz
  have h₂ : ‖z.2‖ < r / 2 := (norm_snd_le z).trans_lt hz
  have e₁ : dist (z.1 + p s) (p s) = ‖z.1‖ := by rw [dist_eq_norm, add_sub_cancel_right]
  have e₂ : dist (z.2 + p s) (p s) = ‖z.2‖ := by rw [dist_eq_norm, add_sub_cancel_right]
  exact ⟨by linarith [dist_triangle (z.1 + p s) (p s) (p t)],
    by linarith [dist_triangle (z.2 + p s) (p s) (p t)]⟩

/-- Near `(t, 0)`, `φ s` is differentiable at both points `z.1 + p s` and `z.2 + p s` of a pair
`z`. -/
private theorem exists_mem_nhds_eventually_forall_differentiableAt
    (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t)) (hp : ContinuousAt p t) :
    ∃ V ∈ 𝓝 (0 : E × E), ∀ᶠ s in 𝓝 t, ∀ z ∈ V,
      DifferentiableAt ℝ (φ s) (z.1 + p s) ∧ DifferentiableAt ℝ (φ s) (z.2 + p s) := by
  have hD : ∀ᶠ y : ℝ × E in 𝓝 (t, p t), DifferentiableAt ℝ (φ y.1) y.2 :=
    (hφ.eventually (by simp)).mono fun y hy ↦ hy.uncurry_left.differentiableAt (by norm_num)
  have hpath {i : E × E → E} (hi : Continuous i) (hi0 : i 0 = 0) :
      Tendsto (fun q : ℝ × (E × E) ↦ (q.1, i q.2 + p q.1)) (𝓝 (t, 0)) (𝓝 (t, p t)) := by
    have h : ContinuousAt (fun q : ℝ × (E × E) ↦ (q.1, i q.2 + p q.1)) (t, 0) :=
      continuousAt_fst.prodMk
        ((hi.continuousAt.comp continuousAt_snd).add (hp.comp continuousAt_fst))
    simpa [hi0] using h.tendsto
  have hD₂ := ((hpath continuous_fst rfl).eventually hD).and
    ((hpath continuous_snd rfl).eventually hD)
  rw [nhds_prod_eq] at hD₂
  obtain ⟨Pa, hPa, Pb, hPb, hP⟩ := eventually_prod_iff.1 hD₂
  exact ⟨{z | Pb z}, hPb, hPa.mono fun s hs z hz ↦ hP hs hz⟩

end Family

/-! ### The pitchfork of the doubled displacement -/

variable [CompleteSpace E] {φ : ℝ → E → E} {p : ℝ → E} {t : ℝ}

omit [CompleteSpace E] in
/-- **The pitchfork data of the doubled displacement.** Under the hypotheses of
`TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`, the derivative of the doubled
displacement at `0` sends `(a, a)` to its second derivative at `(v, -v)` twice, and the pitchfork
coefficient of the doubled displacement, for the functional `(x, y) ↦ ψ x - ψ y`, is `4 κ`. -/
private theorem pitchfork_data_periodDoublingFamily
    (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t)) (hp : ContDiffAt ℝ 3 p t) {v : E}
    {ψ : StrongDual ℝ E} {a : E}
    (ha : fderiv ℝ (φ t) (p t) a - a = fderiv ℝ (fderiv ℝ (φ t)) (p t) v v)
    {κ : ℝ} (hκ : (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
      3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
        ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) = κ) :
    fderiv ℝ (periodDoublingFamily φ p t) 0 (a, a) =
      fderiv ℝ (fderiv ℝ (periodDoublingFamily φ p t)) 0 (v, -v) (v, -v) ∧
    ((ψ.comp (ContinuousLinearMap.fst ℝ E E) - ψ.comp (ContinuousLinearMap.snd ℝ E E))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (periodDoublingFamily φ p t))) 0 (v, -v) (v, -v) (v, -v)) -
      3 * (ψ.comp (ContinuousLinearMap.fst ℝ E E) - ψ.comp (ContinuousLinearMap.snd ℝ E E))
        (fderiv ℝ (fderiv ℝ (periodDoublingFamily φ p t)) 0 (a, a) (v, -v))) *
      (ψ.comp (ContinuousLinearMap.fst ℝ E E) - ψ.comp (ContinuousLinearMap.snd ℝ E E))
        (deriv (fun r ↦ fderiv ℝ (periodDoublingFamily φ p r) 0 (v, -v)) t) = 4 * κ := by
  refine ⟨?_, ?_⟩
  · rw [fderiv_periodDoublingFamily (hφ.uncurry_left.differentiableAt (by norm_num)),
      doubledLin_apply, fderiv_fderiv_periodDoublingFamily_apply hφ]
    simp [ha]
  · rw [fderiv_fderiv_fderiv_periodDoublingFamily_apply hφ,
      fderiv_fderiv_periodDoublingFamily_apply hφ, deriv_fderiv_periodDoublingFamily_apply hφ hp,
      ← hκ]
    simp only [map_neg, neg_apply, neg_neg, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_neg_eq_add]
    ring

/-- **The pitchfork of the doubled displacement.** Under the hypotheses of
`TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`, the doubled displacement
satisfies the hypotheses of the equivariant pitchfork theorem for the exchange of the two factors,
with coefficient `4 κ`. -/
private theorem exists_mem_nhds_setOf_periodDoublingFamily_eq_zero
    (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t)) (hp : ContDiffAt ℝ 3 p t)
    (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (h1 : Bijective ((fderiv ℝ (φ t) (p t) - 1 : E →L[ℝ] E) : E → E)) {v : E}
    (hker : LinearMap.ker ((fderiv ℝ (φ t) (p t) + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = ℝ ∙ v)
    {ψ : StrongDual ℝ E}
    (hrange : LinearMap.range ((fderiv ℝ (φ t) (p t) + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.ker (ψ : E →ₗ[ℝ] ℝ))
    {a : E} (ha : fderiv ℝ (φ t) (p t) a - a = fderiv ℝ (fderiv ℝ (φ t)) (p t) v v)
    {κ : ℝ} (hκ : (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
      3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
        ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) = κ) (hκ0 : κ ≠ 0) :
    ∃ UF ∈ 𝓝 (0 : E × E),
      (∀ V ∈ 𝓝 (0 : E × E), ∀ᶠ s in 𝓝 t, {z ∈ UF | periodDoublingFamily φ p s z = 0} ⊆ V) ∧
      ∀ᶠ s in 𝓝 t, (0 ≤ 4 * κ * (s - t) → {z ∈ UF | periodDoublingFamily φ p s z = 0} = {0}) ∧
        (4 * κ * (s - t) < 0 → ∃ z₀, z₀.swap ≠ z₀ ∧
          {z ∈ UF | periodDoublingFamily φ p s z = 0} = {0, z₀, z₀.swap}) := by
  have hF₁ : fderiv ℝ (periodDoublingFamily φ p t) 0 = doubledLin (fderiv ℝ (φ t) (p t)) :=
    fderiv_periodDoublingFamily (hφ.uncurry_left.differentiableAt (by norm_num))
  obtain ⟨hw, hκF⟩ := pitchfork_data_periodDoublingFamily hφ hp ha hκ
  have h := exists_mem_nhds_setOf_apply_eq_zero_pitchfork_of_equivariant
    (contDiffAt_uncurry_periodDoublingFamily hφ hp)
    (hfix.mono fun s hs ↦ by simp [periodDoublingFamily_apply, hs])
    (σ := ContinuousLinearEquiv.prodComm ℝ E E) (τ := ContinuousLinearEquiv.prodComm ℝ E E)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (Eventually.of_forall fun q ↦ by
      simpa only [periodDoublingFamily, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.prodComm_apply] using doubled_swap _ q.2)
    (hF₁ ▸ ker_doubledLin h1.1 hker) (by simp) (hF₁ ▸ range_doubledLin h1.2 hrange)
    (fun y ↦ by simp) hw (by rw [hκF]; exact mul_ne_zero four_ne_zero hκ0)
  rw [hκF] at h
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.prodComm_apply] using h

/-- **The Jacobian signs of the zeros of the doubled displacement.** Under the hypotheses of
`TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`, with `E` finite-dimensional,
there are a sign `ε ≠ 0` and a neighbourhood `UF` of `0` such that, for `s` near `t`, the trivial
zero has Jacobian sign `ε · sign (κ (s - t))` when `s ≠ t`, and, when `κ (s - t) < 0`, every other
zero in `UF` has Jacobian sign `ε`. This is the equivariant pitchfork theorem for the coherent
orientation of the determinant lines by their normalized generators
(`TauCeti.isDetLineCoherentOn_detLineEndGenerator`). -/
private theorem exists_sign_det_fderiv_periodDoublingFamily [FiniteDimensional ℝ E]
    (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t)) (hp : ContDiffAt ℝ 3 p t)
    (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (h1 : Bijective ((fderiv ℝ (φ t) (p t) - 1 : E →L[ℝ] E) : E → E)) {v : E}
    (hker : LinearMap.ker ((fderiv ℝ (φ t) (p t) + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = ℝ ∙ v)
    {ψ : StrongDual ℝ E}
    (hrange : LinearMap.range ((fderiv ℝ (φ t) (p t) + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.ker (ψ : E →ₗ[ℝ] ℝ))
    {a : E} (ha : fderiv ℝ (φ t) (p t) a - a = fderiv ℝ (fderiv ℝ (φ t)) (p t) v v)
    {κ : ℝ} (hκ : (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
      3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
        ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) = κ) (hκ0 : κ ≠ 0) :
    ∃ ε : SignType, ε ≠ 0 ∧ ∃ UF ∈ 𝓝 (0 : E × E), ∀ᶠ s in 𝓝 t,
      (s ≠ t → SignType.sign (fderiv ℝ (periodDoublingFamily φ p s) 0).det =
        ε * SignType.sign (κ * (s - t))) ∧
      (κ * (s - t) < 0 → ∀ z ∈ UF, periodDoublingFamily φ p s z = 0 → z ≠ 0 →
        SignType.sign (fderiv ℝ (periodDoublingFamily φ p s) z).det = ε) := by
  have hF₁ : fderiv ℝ (periodDoublingFamily φ p t) 0 = doubledLin (fderiv ℝ (φ t) (p t)) :=
    fderiv_periodDoublingFamily (hφ.uncurry_left.differentiableAt (by norm_num))
  obtain ⟨hw, hκF⟩ := pitchfork_data_periodDoublingFamily hφ hp ha hκ
  have h := exists_mem_nhds_setOf_apply_eq_zero_pitchfork_of_isDetLineCoherentOn
    (contDiffAt_uncurry_periodDoublingFamily hφ hp)
    (hfix.mono fun s hs ↦ by simp [periodDoublingFamily_apply, hs])
    (σ := ContinuousLinearEquiv.prodComm ℝ E E) (τ := ContinuousLinearEquiv.prodComm ℝ E E)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (Eventually.of_forall fun q ↦ by
      simpa only [periodDoublingFamily, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.prodComm_apply] using doubled_swap _ q.2)
    (hF₁ ▸ ker_doubledLin h1.1 hker) (by simp) (hF₁ ▸ range_doubledLin h1.2 hrange)
    (fun y ↦ by simp) hw (by rw [hκF]; exact mul_ne_zero four_ne_zero hκ0) univ_mem
    (isDetLineCoherentOn_detLineEndGenerator
      (fun q : ℝ × (E × E) ↦ fderiv ℝ (periodDoublingFamily φ p q.1) q.2) univ)
  rw [hκF] at h
  obtain ⟨ε, hε, UF, hUF, h⟩ := h
  -- The sign of `4 κ (s - t)` is that of `κ (s - t)`.
  have h4 (s : ℝ) : SignType.sign (4 * κ * (s - t)) = SignType.sign (κ * (s - t)) := by
    rw [mul_assoc, sign_mul, sign_pos four_pos, one_mul]
  refine ⟨ε, hε, UF, hUF, h.mono fun s hs ↦ ⟨fun hst ↦ ?_, fun hneg z hz hFz hz0 ↦ ?_⟩⟩
  · obtain ⟨hb, hsgn⟩ := hs.1 hst
    rwa [LinearMap.detLineEquivOfBijective_detLineEndGenerator, h4] at hsgn
  · have hneg' : 4 * κ * (s - t) < 0 := by
      rw [mul_assoc]
      exact mul_neg_of_pos_of_neg four_pos hneg
    obtain ⟨x₀, -, hset, ⟨hb₁, h₁⟩, hb₂, h₂⟩ := hs.2.2 hneg'
    have hzmem : z ∈ ({0, x₀, (ContinuousLinearEquiv.prodComm ℝ E E) x₀} : Set (E × E)) :=
      hset ▸ ⟨hz, hFz⟩
    rw [LinearMap.detLineEquivOfBijective_detLineEndGenerator] at h₁ h₂
    rcases hzmem with rfl | rfl | rfl
    · exact absurd rfl hz0
    · exact h₁
    · exact h₂

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The zeros of the doubled displacement, read as points of period two of `φ s` in a fixed
neighbourhood of `p t`. The born orbit `{q, φ s q}` is the zero `(q - p s, φ s q - p s)`. -/
private theorem exists_mem_nhds_setOf_apply_apply_eq_self_of_periodDoublingFamily
    (hφ : ContinuousAt (uncurry φ) (t, p t)) (hp : ContinuousAt p t)
    (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s) {c : ℝ} {UF : Set (E × E)} (hUF : UF ∈ 𝓝 0)
    (hconv : ∀ V ∈ 𝓝 (0 : E × E), ∀ᶠ s in 𝓝 t, {z ∈ UF | periodDoublingFamily φ p s z = 0} ⊆ V)
    (hev : ∀ᶠ s in 𝓝 t, (0 ≤ c * (s - t) → {z ∈ UF | periodDoublingFamily φ p s z = 0} = {0}) ∧
      (c * (s - t) < 0 → ∃ z₀, z₀.swap ≠ z₀ ∧
        {z ∈ UF | periodDoublingFamily φ p s z = 0} = {0, z₀, z₀.swap})) :
    ∃ U ∈ 𝓝 (p t), (∀ V ∈ 𝓝 (p t), ∀ᶠ s in 𝓝 t, {x ∈ U | φ s (φ s x) = x} ⊆ V) ∧
      ∀ᶠ s in 𝓝 t, (0 ≤ c * (s - t) → {x ∈ U | φ s (φ s x) = x} = {p s}) ∧
        (c * (s - t) < 0 → ∃ q, φ s q ≠ q ∧ {x ∈ U | φ s (φ s x) = x} = {p s, q, φ s q} ∧
          (q - p s, φ s q - p s) ∈ {z ∈ UF | periodDoublingFamily φ p s z = 0}) := by
  obtain ⟨ρ, hρ, hA⟩ :=
    exists_pos_forall_mem_setOf_periodDoublingFamily_eq_zero hφ hp hfix.self_of_nhds hUF
  have hpnear {r : ℝ} (hr : 0 < r) : ∀ᶠ s in 𝓝 t, dist (p s) (p t) < r / 2 :=
    hp.tendsto (Metric.ball_mem_nhds _ (half_pos hr))
  refine ⟨Metric.ball (p t) ρ, Metric.ball_mem_nhds _ hρ, fun V hV ↦ ?_, ?_⟩
  · -- The points of period two in the ball converge to `p t`.
    obtain ⟨ρ', hρ', hρ'V⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [hconv _ (Metric.ball_mem_nhds 0 (half_pos hρ')), hpnear hρ',
      Metric.ball_mem_nhds t hρ] with s hsc hps hsρ
    rintro x ⟨hx, hxx⟩
    have h := (dist_add_lt hps (mem_ball_zero_iff.1 (hsc (hA s hsρ x hx hxx)))).1
    rw [sub_add_cancel] at h
    exact hρ'V (Metric.mem_ball.2 h)
  filter_upwards [hev, hconv _ (Metric.ball_mem_nhds 0 (half_pos hρ)), hpnear hρ,
    Metric.ball_mem_nhds t hρ, hfix] with s hs hsc hps hsρ hfs
  have hpsU : p s ∈ Metric.ball (p t) ρ := Metric.mem_ball.2 (hps.trans (half_lt_self hρ))
  have hpsfix : φ s (φ s (p s)) = p s := by rw [hfs, hfs]
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · -- No point of period two is born: the zero is the fixed point `p s`.
    ext x
    refine ⟨fun ⟨hx, hxx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hz := hA s hsρ x hx hxx
      rw [hs.1 hle] at hz
      exact mem_singleton_iff.2 (sub_eq_zero.1 (congrArg Prod.fst (mem_singleton_iff.1 hz)))
    · rw [mem_singleton_iff.1 hx]
      exact ⟨hpsU, hpsfix⟩
  · -- The orbit `{z₀, z₀.swap}` of the exchange is an orbit `{q, φ s q}` of period two.
    obtain ⟨z₀, hz₀, hset⟩ := hs.2 hlt
    have hz₀mem : z₀ ∈ {z ∈ UF | periodDoublingFamily φ p s z = 0} := by
      rw [hset]
      exact Or.inr (Or.inl rfl)
    obtain ⟨hq₁, hq₂⟩ := apply_eq_of_periodDoublingFamily_eq_zero hz₀mem.2
    obtain ⟨hqU, hφqU⟩ := dist_add_lt hps (mem_ball_zero_iff.1 (hsc hz₀mem))
    refine ⟨z₀.1 + p s, fun heq ↦ hz₀ ?_, ?_, by simpa [hq₁] using hz₀mem⟩
    · rw [hq₁] at heq
      have h₂₁ : z₀.2 = z₀.1 := add_right_cancel heq
      exact Prod.ext h₂₁ h₂₁.symm
    ext x
    rw [hq₁]
    refine ⟨fun ⟨hx, hxx⟩ ↦ ?_, ?_⟩
    · have hz := hA s hsρ x hx hxx
      rw [hset] at hz
      rcases hz with hz | hz | hz
      · exact Or.inl (sub_eq_zero.1 (congrArg Prod.fst hz))
      · exact Or.inr (Or.inl (eq_add_of_sub_eq (congrArg Prod.fst hz)))
      · exact Or.inr (Or.inr (eq_add_of_sub_eq (congrArg Prod.fst hz)))
    · rintro (rfl | rfl | rfl)
      · exact ⟨hpsU, hpsfix⟩
      · exact ⟨Metric.mem_ball.2 hqU, by rw [hq₁, hq₂]⟩
      · exact ⟨Metric.mem_ball.2 hφqU, by rw [hq₂, hq₁]⟩

/-! ### The flip bifurcation of a fixed point -/

/-- **The flip bifurcation of a fixed point.** Let `φ s : E → E` be a family of maps of a real
Banach space, jointly `C³` near `(t, p t)`, with a `C³` branch of fixed points `φ s (p s) = p s`
for `s` near `t`. Let `P = D(φ t)_{p t}`, with `P - 1` bijective, let the kernel of `P + 1` be the
line through `v` and its range the kernel of `ψ`, let `P a - a = D²(φ t)_{p t} (v, v)`, and
suppose that

`κ = (ψ (D³(φ t)_{p t} (v, v, v)) - 3 ψ (D²(φ t)_{p t} (a, v))) · ψ (∂ₛ D(φ s)_{p s} v) ≠ 0`.

Then there is a neighbourhood `U` of `p t` such that, for every `s` near `t`:

* if `κ (s - t) ≥ 0`, then `p s` is the only point of `U` with `φ s (φ s x) = x`;
* if `κ (s - t) < 0`, then the points of `U` with `φ s (φ s x) = x` are exactly `p s`, `q` and
  `φ s q`, for some `q` with `φ s q ≠ q`.

So an orbit `{q, φ s q}` of period two is born from `p s` on one side of `t`. Moreover the points of
`U` fixed by `φ s ∘ φ s` converge to `p t` as `s` tends to `t`: they lie in any given neighbourhood
`V` of `p t` for `s` near `t`. -/
theorem exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling
    (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t)) (hp : ContDiffAt ℝ 3 p t)
    (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (h1 : Bijective ((fderiv ℝ (φ t) (p t) - 1 : E →L[ℝ] E) : E → E)) {v : E}
    (hker : LinearMap.ker ((fderiv ℝ (φ t) (p t) + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = ℝ ∙ v)
    {ψ : StrongDual ℝ E}
    (hrange : LinearMap.range ((fderiv ℝ (φ t) (p t) + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.ker (ψ : E →ₗ[ℝ] ℝ))
    {a : E} (ha : fderiv ℝ (φ t) (p t) a - a = fderiv ℝ (fderiv ℝ (φ t)) (p t) v v)
    (hκ : (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
      3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
        ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) ≠ 0) :
    ∃ U ∈ 𝓝 (p t), (∀ V ∈ 𝓝 (p t), ∀ᶠ s in 𝓝 t, {x ∈ U | φ s (φ s x) = x} ⊆ V) ∧
      ∀ᶠ s in 𝓝 t,
      (0 ≤ (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
          3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
          ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) * (s - t) →
        {x ∈ U | φ s (φ s x) = x} = {p s}) ∧
      ((ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
          3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
          ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) * (s - t) < 0 →
        ∃ q, φ s q ≠ q ∧ {x ∈ U | φ s (φ s x) = x} = {p s, q, φ s q}) := by
  obtain ⟨UF, hUF, hconv, hev⟩ :=
    exists_mem_nhds_setOf_periodDoublingFamily_eq_zero hφ hp hfix h1 hker hrange ha rfl hκ
  obtain ⟨U, hU, hUconv, hUs⟩ := exists_mem_nhds_setOf_apply_apply_eq_self_of_periodDoublingFamily
    hφ.continuousAt hp.continuousAt hfix hUF hconv hev
  refine ⟨U, hU, hUconv, hUs.mono fun s hs ↦ ⟨fun hle ↦ hs.1 ?_, fun hlt ↦ ?_⟩⟩
  · rw [mul_assoc]
    exact mul_nonneg (by norm_num) hle
  · obtain ⟨q, hq, hset, -⟩ :=
      hs.2 (by rw [mul_assoc]; exact mul_neg_of_pos_of_neg (by norm_num) hlt)
    exact ⟨q, hq, hset⟩

/-- **The signs of the fixed points at a flip bifurcation.** Let `E` be finite-dimensional, and let
`φ`, `p`, `v`, `ψ`, `a` satisfy the hypotheses of
`TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`, with
`κ = (ψ (D³(φ t)_{p t} (v, v, v)) - 3 ψ (D²(φ t)_{p t} (a, v))) · ψ (∂ₛ D(φ s)_{p s} v) ≠ 0`.
Write `P s = D(φ s)_{p s}`. There are a sign `ε ≠ 0` and a neighbourhood `U` of `p t` such that the
points of `U` fixed by `φ s ∘ φ s` converge to `p t` as `s` tends to `t`, and, for every `s` near
`t`:

* if `s ≠ t`, then `sign det (1 - P s ∘ P s) = ε · sign (κ (s - t))`;
* if `κ (s - t) ≥ 0`, then `p s` is the only point of `U` with `φ s (φ s x) = x`;
* if `κ (s - t) < 0`, then the points of `U` with `φ s (φ s x) = x` are exactly `p s`, `q` and
  `φ s q`, for some `q` with `φ s q ≠ q`, and the derivative `D(φ s)_{φ s q} ∘ D(φ s)_q` of
  `φ s ∘ φ s` at `q` has `sign det (1 - D(φ s)_{φ s q} ∘ D(φ s)_q) = ε`.

So the orbit of period two born on one side of `t` is a nondegenerate fixed point of `φ s ∘ φ s`,
with the sign that the fixed point `p s` has as a fixed point of `φ s ∘ φ s` on the other side. -/
theorem exists_sign_det_one_sub_fderiv_comp_periodDoubling [FiniteDimensional ℝ E]
    (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t)) (hp : ContDiffAt ℝ 3 p t)
    (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (h1 : Bijective ((fderiv ℝ (φ t) (p t) - 1 : E →L[ℝ] E) : E → E)) {v : E}
    (hker : LinearMap.ker ((fderiv ℝ (φ t) (p t) + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = ℝ ∙ v)
    {ψ : StrongDual ℝ E}
    (hrange : LinearMap.range ((fderiv ℝ (φ t) (p t) + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.ker (ψ : E →ₗ[ℝ] ℝ))
    {a : E} (ha : fderiv ℝ (φ t) (p t) a - a = fderiv ℝ (fderiv ℝ (φ t)) (p t) v v)
    (hκ : (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
      3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
        ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) ≠ 0) :
    ∃ ε : SignType, ε ≠ 0 ∧ ∃ U ∈ 𝓝 (p t),
      (∀ V ∈ 𝓝 (p t), ∀ᶠ s in 𝓝 t, {x ∈ U | φ s (φ s x) = x} ⊆ V) ∧
      ∀ᶠ s in 𝓝 t,
      (s ≠ t → SignType.sign (1 - fderiv ℝ (φ s) (p s) ∘L fderiv ℝ (φ s) (p s)).det =
        ε * SignType.sign ((ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
          3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
          ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) * (s - t))) ∧
      (0 ≤ (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
          3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
          ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) * (s - t) →
        {x ∈ U | φ s (φ s x) = x} = {p s}) ∧
      ((ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
          3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
          ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) * (s - t) < 0 →
        ∃ q, φ s q ≠ q ∧ {x ∈ U | φ s (φ s x) = x} = {p s, q, φ s q} ∧
          SignType.sign (1 - fderiv ℝ (φ s) (φ s q) ∘L fderiv ℝ (φ s) q).det = ε) := by
  set κ := (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
    3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
      ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t)
  obtain ⟨UF, hUF, hconv, hev⟩ :=
    exists_mem_nhds_setOf_periodDoublingFamily_eq_zero hφ hp hfix h1 hker hrange ha rfl hκ
  obtain ⟨ε, hε, UF₂, hUF₂, hsign⟩ :=
    exists_sign_det_fderiv_periodDoublingFamily hφ hp hfix h1 hker hrange ha rfl hκ
  obtain ⟨U, hU, hUconv, hUs⟩ := exists_mem_nhds_setOf_apply_apply_eq_self_of_periodDoublingFamily
    hφ.continuousAt hp.continuousAt hfix hUF hconv hev
  -- The exchange of factors has determinant of sign `σ = ±1`.
  set σ := SignType.sign
    (ContinuousLinearEquiv.prodComm ℝ E E : E × E →L[ℝ] E × E).det
  have hσ : σ * σ = 1 := by
    rw [← sign_mul, ContinuousLinearMap.det_prodComm_mul_self, sign_one]
  have hσx {x y : SignType} (h : σ * x = y) : x = σ * y := by
    rw [← h, ← mul_assoc, hσ, one_mul]
  obtain ⟨V, hV, hdV⟩ := exists_mem_nhds_eventually_forall_differentiableAt hφ hp.continuousAt
  refine ⟨σ * ε, mul_ne_zero (by rintro h; simp [h] at hσ) hε, U, hU, hUconv, ?_⟩
  filter_upwards [hUs, hsign, hconv _ (inter_mem hUF₂ hV), hdV] with s hs hsg hsub hds
  refine ⟨fun hst ↦ ?_, fun hle ↦ hs.1 ?_, fun hlt ↦ ?_⟩
  · -- The trivial zero is the fixed point `p s`.
    have h := hsg.1 hst
    obtain ⟨hd₁, hd₂⟩ := hds 0 (mem_of_mem_nhds hV)
    rw [fderiv_periodDoublingFamily_of_differentiableAt hd₁ hd₂,
      ContinuousLinearMap.det_prodMap_sub_prodComm, sign_mul] at h
    simp only [Prod.fst_zero, Prod.snd_zero, zero_add] at h
    exact (hσx h).trans (mul_assoc _ _ _).symm
  · rw [mul_assoc]
    exact mul_nonneg (by norm_num) hle
  · -- The born orbit is the zero `(q - p s, φ s q - p s)`.
    obtain ⟨q, hq, hset, hz⟩ :=
      hs.2 (by rw [mul_assoc]; exact mul_neg_of_pos_of_neg (by norm_num) hlt)
    refine ⟨q, hq, hset, ?_⟩
    have hz0 : (q - p s, φ s q - p s) ≠ 0 := fun h ↦ hq (by
      rw [Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero] at h
      rw [h.2, h.1])
    have h := hsg.2 hlt _ (hsub hz).1 hz.2 hz0
    obtain ⟨hd₁, hd₂⟩ := hds _ (hsub hz).2
    rw [fderiv_periodDoublingFamily_of_differentiableAt hd₁ hd₂,
      ContinuousLinearMap.det_prodMap_sub_prodComm, sign_mul] at h
    simp only [sub_add_cancel] at h
    exact hσx h


/-- **The signs of the fixed points on the two sides of a flip.** Let `E` be finite-dimensional,
and let `φ`, `p`, `v`, `ψ`, `a` satisfy the hypotheses of
`TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`, with
`κ = (ψ (D³(φ t)_{p t} (v, v, v)) - 3 ψ (D²(φ t)_{p t} (a, v))) · ψ (∂ₛ D(φ s)_{p s} v) ≠ 0`.
Write `P s = D(φ s)_{p s}`. There is a neighbourhood `U` of `p t` such that the points of `U` fixed
by `φ s ∘ φ s` converge to `p t` as `s` tends to `t`, and such that for `s₀` and `s₁` near `t` on
the two sides of the flip, `κ (s₀ - t) > 0 > κ (s₁ - t)`:

* the only point of `U` fixed by `φ s₀ ∘ φ s₀` is `p s₀`, and the points of `U` fixed by
  `φ s₁ ∘ φ s₁` are `p s₁` and an orbit `{q, φ s₁ q}` of period two;
* `p s₀` is nondegenerate: `det (1 - P s₀) ≠ 0` and `det (1 + P s₀) ≠ 0`;
* `sign det (1 - P s₁) = sign det (1 - P s₀)` and `sign det (1 + P s₁) = -sign det (1 + P s₀)`;
* the derivative `Q = D(φ s₁)_{φ s₁ q} ∘ D(φ s₁)_q` of `φ s₁ ∘ φ s₁` at `q` has
  `sign det (1 - Q) = sign det (1 - P s₀ ∘ P s₀)`.

These are the signs of a topological period doubling
(`ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_eq`,
`ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_add_eq_neg`,
`ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_comp_eq`), here derived from the
derivatives of the family. -/
theorem exists_mem_nhds_eventually_sign_det_periodDoubling [FiniteDimensional ℝ E]
    (hφ : ContDiffAt ℝ 3 (uncurry φ) (t, p t)) (hp : ContDiffAt ℝ 3 p t)
    (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (h1 : Bijective ((fderiv ℝ (φ t) (p t) - 1 : E →L[ℝ] E) : E → E)) {v : E}
    (hker : LinearMap.ker ((fderiv ℝ (φ t) (p t) + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = ℝ ∙ v)
    {ψ : StrongDual ℝ E}
    (hrange : LinearMap.range ((fderiv ℝ (φ t) (p t) + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.ker (ψ : E →ₗ[ℝ] ℝ))
    {a : E} (ha : fderiv ℝ (φ t) (p t) a - a = fderiv ℝ (fderiv ℝ (φ t)) (p t) v v)
    (hκ : (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
      3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
        ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) ≠ 0) :
    ∃ U ∈ 𝓝 (p t), (∀ V ∈ 𝓝 (p t), ∀ᶠ s in 𝓝 t, {x ∈ U | φ s (φ s x) = x} ⊆ V) ∧
      ∀ᶠ s₀ in 𝓝 t, ∀ᶠ s₁ in 𝓝 t,
      0 < (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
          3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
          ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) * (s₀ - t) →
      (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
          3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
          ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) * (s₁ - t) < 0 →
      {x ∈ U | φ s₀ (φ s₀ x) = x} = {p s₀} ∧
      ∃ q, φ s₁ q ≠ q ∧ {x ∈ U | φ s₁ (φ s₁ x) = x} = {p s₁, q, φ s₁ q} ∧
        (1 - fderiv ℝ (φ s₀) (p s₀)).det ≠ 0 ∧ (1 + fderiv ℝ (φ s₀) (p s₀)).det ≠ 0 ∧
        SignType.sign (1 - fderiv ℝ (φ s₁) (p s₁)).det =
          SignType.sign (1 - fderiv ℝ (φ s₀) (p s₀)).det ∧
        SignType.sign (1 + fderiv ℝ (φ s₁) (p s₁)).det =
          -SignType.sign (1 + fderiv ℝ (φ s₀) (p s₀)).det ∧
        SignType.sign (1 - fderiv ℝ (φ s₁) (φ s₁ q) ∘L fderiv ℝ (φ s₁) q).det =
          SignType.sign (1 - fderiv ℝ (φ s₀) (p s₀) ∘L fderiv ℝ (φ s₀) (p s₀)).det := by
  obtain ⟨ε, hε, U, hU, hconv, hev⟩ :=
    exists_sign_det_one_sub_fderiv_comp_periodDoubling hφ hp hfix h1 hker hrange ha hκ
  set P := fderiv ℝ (φ t) (p t)
  -- The fixed point is nondegenerate at `t`: `det (1 - P) ≠ 0`, since `P - 1` is injective.
  have hsubt : (1 - P).det ≠ 0 := by
    have hPx (z : E) : (P - 1) z = -((1 - P) z) := by simp
    rw [ContinuousLinearMap.det]
    exact fun h0 ↦ LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0
      (LinearMap.ker_eq_bot.2 fun x y hxy ↦ h1.1 (by rw [hPx, hPx]; exact congrArg _ hxy))
  -- So `sign det (1 - P s)` is constant near `t`.
  have hsub : ∀ᶠ s in 𝓝 t,
      SignType.sign (1 - fderiv ℝ (φ s) (p s)).det = SignType.sign (1 - P).det := by
    have hP : ContDiffAt ℝ 2 (fun r ↦ fderiv ℝ (φ r) (p r)) t :=
      (hφ.fderiv_slice (m := 2) (by norm_num)).comp t
        ((contDiffAt_id.prodMk hp).of_le (by norm_num))
    have hc : ContinuousAt (fun s ↦ (1 - fderiv ℝ (φ s) (p s)).det) t :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        (continuousAt_const.sub hP.continuousAt)
    exact (ContinuousAt.comp (f := fun s ↦ (1 - fderiv ℝ (φ s) (p s)).det)
      (continuousAt_sign_of_ne_zero hsubt) hc).eventually_mem
      ((isOpen_discrete {SignType.sign (1 - P).det}).mem_nhds rfl)
  refine ⟨U, hU, hconv, ?_⟩
  filter_upwards [hev, hsub] with s₀ hev₀ hsub₀
  filter_upwards [hev, hsub] with s₁ hev₁ hsub₁ h₀ hlt
  obtain ⟨q, hq, hset, hQ⟩ := hev₁.2.2 hlt
  -- With `det (1 - X ∘ X) = det (1 - X) det (1 + X)`, the signs of the second iterates at `s₀`
  -- and `s₁` are `ε` and `-ε`, while `sign det (1 - P s)` is the nonzero `sign det (1 - P)`.
  have h₀' := hev₀.1 fun h ↦ by simp [h] at h₀
  have h₁' := hev₁.1 fun h ↦ by simp [h] at hlt
  rw [sign_pos h₀, mul_one, ContinuousLinearMap.det_one_sub_comp_self, sign_mul, hsub₀] at h₀'
  rw [sign_neg hlt, ContinuousLinearMap.det_one_sub_comp_self, sign_mul, hsub₁] at h₁'
  have hσ : SignType.sign (1 - P).det ≠ 0 := sign_ne_zero.2 hsubt
  have hadd : SignType.sign (1 + fderiv ℝ (φ s₀) (p s₀)).det ≠ 0 := fun h ↦ hε (by
    rw [← h₀', h, mul_zero])
  refine ⟨hev₀.2.1 h₀.le, q, hq, hset, sign_ne_zero.1 (hsub₀ ▸ hσ), sign_ne_zero.1 hadd,
    hsub₁.trans hsub₀.symm, ?_, ?_⟩
  · exact (by decide : ∀ σ x y e : SignType, σ ≠ 0 → σ * x = e → σ * y = e * -1 → y = -x) _ _ _ _
      hσ h₀' h₁'
  · rw [hQ, ContinuousLinearMap.det_one_sub_comp_self, sign_mul, hsub₀, h₀']

/-! ### The return maps of the born orbit of a family of plane maps -/

section Plane

/-- **The return map of an orbit of period two near a period doubling** has `det (1 + Q) > 0`:
if `P` has eigenvalue `-1`, so that `det (1 + P) = 1 + trace P + det P = 0`, then
`det (1 + P²) = (det P - 1)² + (trace P)² = 2 + 2 (det P)² > 0` (which is `4` when `P` has
determinant one), and `det (1 + Q) > 0` for every `Q` close to `P²`. -/
theorem eventually_det_one_add_pos_of_det_one_add_eq_zero
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : (1 + P).det = 0) :
    ∀ᶠ Q in 𝓝 (P ^ 2), 0 < (1 + Q).det := by
  have hpos : 0 < (1 + P ^ 2).det := by
    rw [Matrix.det_one_add_fin_two] at hP
    have h := Matrix.det_sq_sub_smul_one_fin_two P (-1)
    rw [neg_smul, one_smul, sub_neg_eq_add, add_comm] at h
    rw [h, show P.trace = -1 - P.det by linarith]
    nlinarith [sq_nonneg P.det]
  exact (continuous_const.add continuous_id).matrix_det.continuousAt.eventually (lt_mem_nhds hpos)

/-- **The return maps of the orbits of period two near a period doubling of a family** have
`det (1 + Q) > 0`. Let `φ s` be a family of maps of the plane, jointly `C¹` near `(t, x₀)`, such
that `φ t` fixes `x₀` and `D(φ t)_{x₀}` has eigenvalue `-1`. Then
`det (1 + D(φ s)_{φ s x} ∘ D(φ s)_x) > 0` for `(s, x)` near `(t, x₀)`: the map
`D(φ s)_{φ s x} ∘ D(φ s)_x` is close to `D(φ t)_{x₀}²`
(`TauCeti.eventually_det_one_add_pos_of_det_one_add_eq_zero`). -/
theorem eventually_det_one_add_fderiv_comp_fderiv_pos {φ : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ}
    {t : ℝ} {x₀ : Fin 2 → ℝ} (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t, x₀))
    (hx₀ : φ t x₀ = x₀) (hP : (1 + fderiv ℝ (φ t) x₀).det = 0) :
    ∀ᶠ y in 𝓝 (t, x₀), 0 < (1 + fderiv ℝ (φ y.1) (φ y.1 y.2) ∘L fderiv ℝ (φ y.1) y.2).det := by
  have hD : ContinuousAt (fun y : ℝ × (Fin 2 → ℝ) ↦ fderiv ℝ (φ y.1) y.2) (t, x₀) :=
    (hφ.fderiv_slice (m := 0) (by norm_num)).continuousAt
  have hc : ContinuousAt (fun y : ℝ × (Fin 2 → ℝ) ↦
      (1 + fderiv ℝ (φ y.1) (φ y.1 y.2) ∘L fderiv ℝ (φ y.1) y.2).det) (t, x₀) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (continuousAt_const.add
      ((hD.comp_of_eq (continuousAt_fst.prodMk hφ.continuousAt) (by simp [hx₀])).clm_comp hD))
  rw [ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix'] at hP
  have hpos : 0 < (1 + fderiv ℝ (φ t) (φ t x₀) ∘L fderiv ℝ (φ t) x₀).det := by
    rw [hx₀, ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix',
      ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix'_comp, ← sq]
    exact (eventually_det_one_add_pos_of_det_one_add_eq_zero hP).self_of_nhds
  exact hc.eventually (lt_mem_nhds hpos)

end Plane

end TauCeti
