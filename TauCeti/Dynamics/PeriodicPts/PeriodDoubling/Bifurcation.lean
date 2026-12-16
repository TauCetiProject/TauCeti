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
import TauCeti.Analysis.Calculus.ContDiff.Prod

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

## Main results

* `TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`: the points of period at
  most two near a flip point.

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

/-- At a parameter where `φ r` is differentiable at `p r`, the derivative of the doubled
displacement at `0` is `(u, w) ↦ (P u - w, P w - u)` with `P = D(φ r)_{p r}`. -/
private theorem fderiv_periodDoublingFamily {r : ℝ} (hr : DifferentiableAt ℝ (φ r) (p r)) :
    fderiv ℝ (periodDoublingFamily φ p r) 0 = doubledLin (fderiv ℝ (φ r) (p r)) := by
  have hdr : DifferentiableAt ℝ (translate φ p r) 0 := by
    have hr' : DifferentiableAt ℝ (φ r) (0 + p r) := by rwa [zero_add]
    exact (hr'.comp (0 : E) (differentiableAt_id.add_const (p r))).sub_const (p r)
  rw [periodDoublingFamily, (hasFDerivAt_doubled (z := 0) hdr hdr).fderiv, doubledLin]
  simp only [Prod.fst_zero, Prod.snd_zero, fderiv_translate, zero_add]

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

end Family

/-! ### The pitchfork of the doubled displacement -/

variable [CompleteSpace E] {φ : ℝ → E → E} {p : ℝ → E} {t : ℝ}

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
  have hw : fderiv ℝ (periodDoublingFamily φ p t) 0 (a, a) =
      fderiv ℝ (fderiv ℝ (periodDoublingFamily φ p t)) 0 (v, -v) (v, -v) := by
    rw [hF₁, doubledLin_apply, fderiv_fderiv_periodDoublingFamily_apply hφ]
    simp [ha]
  -- The pitchfork coefficient of the doubled displacement is `4 κ`.
  have hκF : ((ψ.comp (ContinuousLinearMap.fst ℝ E E) - ψ.comp (ContinuousLinearMap.snd ℝ E E))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (periodDoublingFamily φ p t))) 0 (v, -v) (v, -v) (v, -v)) -
      3 * (ψ.comp (ContinuousLinearMap.fst ℝ E E) - ψ.comp (ContinuousLinearMap.snd ℝ E E))
        (fderiv ℝ (fderiv ℝ (periodDoublingFamily φ p t)) 0 (a, a) (v, -v))) *
      (ψ.comp (ContinuousLinearMap.fst ℝ E E) - ψ.comp (ContinuousLinearMap.snd ℝ E E))
        (deriv (fun r ↦ fderiv ℝ (periodDoublingFamily φ p r) 0 (v, -v)) t) = 4 * κ := by
    rw [fderiv_fderiv_fderiv_periodDoublingFamily_apply hφ,
      fderiv_fderiv_periodDoublingFamily_apply hφ, deriv_fderiv_periodDoublingFamily_apply hφ hp,
      ← hκ]
    simp only [map_neg, neg_apply, neg_neg, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_neg_eq_add]
    ring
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

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The zeros of the doubled displacement, read as points of period two of `φ s` in a fixed
neighbourhood of `p t`. -/
private theorem exists_mem_nhds_setOf_apply_apply_eq_self_of_periodDoublingFamily
    (hφ : ContinuousAt (uncurry φ) (t, p t)) (hp : ContinuousAt p t)
    (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s) {c : ℝ} {UF : Set (E × E)} (hUF : UF ∈ 𝓝 0)
    (hconv : ∀ V ∈ 𝓝 (0 : E × E), ∀ᶠ s in 𝓝 t, {z ∈ UF | periodDoublingFamily φ p s z = 0} ⊆ V)
    (hev : ∀ᶠ s in 𝓝 t, (0 ≤ c * (s - t) → {z ∈ UF | periodDoublingFamily φ p s z = 0} = {0}) ∧
      (c * (s - t) < 0 → ∃ z₀, z₀.swap ≠ z₀ ∧
        {z ∈ UF | periodDoublingFamily φ p s z = 0} = {0, z₀, z₀.swap})) :
    ∃ U ∈ 𝓝 (p t), (∀ V ∈ 𝓝 (p t), ∀ᶠ s in 𝓝 t, {x ∈ U | φ s (φ s x) = x} ⊆ V) ∧
      ∀ᶠ s in 𝓝 t, (0 ≤ c * (s - t) → {x ∈ U | φ s (φ s x) = x} = {p s}) ∧
        (c * (s - t) < 0 → ∃ q, φ s q ≠ q ∧ {x ∈ U | φ s (φ s x) = x} = {p s, q, φ s q}) := by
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
    refine ⟨z₀.1 + p s, fun heq ↦ hz₀ ?_, ?_⟩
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
  refine ⟨U, hU, hUconv, hUs.mono fun s hs ↦ ⟨fun hle ↦ hs.1 ?_, fun hlt ↦ hs.2 ?_⟩⟩
  · rw [mul_assoc]
    exact mul_nonneg (by norm_num) hle
  · rw [mul_assoc]
    exact mul_neg_of_pos_of_neg (by norm_num) hlt

end TauCeti
