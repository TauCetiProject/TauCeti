/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Cone estimates for the Hadamard–Perron graph transform

On the unstable cone, bounds on the nonlinear increments give a lower factor
`μ - (1 + γ) * δ` for the unstable component and preserve the cone. This factor gives
expansion when it exceeds one. On the complementary cone, the norm of the new stable component
is at most `λ + (1 + γ⁻¹) * δ` times the original one. On a convex subset of `U × S`,
derivative bounds imply the required nonlinear increment bounds.

`TauCeti.HadamardPerron.IsPerturbedSplit` packages these hypotheses for a map `f` of the box of
radius `r` of `U × S` with `f 0 = 0`: it is a perturbation of a split linear map
`(x, y) ↦ (A x, B y)` with `‖A x‖ ≥ μ ‖x‖` and `‖B‖ ≤ λ`, and the increments of the remainder are at
most `δ (‖Δx‖ + ‖Δy‖)`. The linear map `A` is not assumed surjective. The box is the ball
`Metric.ball (0 : U × S) r` of the maximum norm.

## Main results

* `TauCeti.hadamardPerron_cone_step`: the unstable cone estimate for vectors.
* `TauCeti.hadamardPerron_map_cone_step_of_norm_sub_le`: the unstable cone estimate for a map with
  small nonlinear increments between two points.
* `TauCeti.hadamardPerron_stable_increment_le`: the estimate on the complementary cone.
* `TauCeti.HadamardPerron.isPerturbedSplit_of_fderivWithin`: derivative bounds on the box give a
  perturbed split map.
* `TauCeti.HadamardPerron.IsPerturbedSplit.of_hasFDerivAt`: the derivative of a perturbed split map
  at a point of its box is a perturbed split map.
* `TauCeti.HadamardPerron.IsPerturbedSplit.norm_fst_sub_sub_le`: on the unstable cone of
  differences, the unstable component of a perturbed split map changes by the linear part up to an
  error of `(1 + γ) δ ‖Δx‖`.
* `TauCeti.HadamardPerron.IsPerturbedSplit.mul_norm_fst_sub_le_norm_fst_sub`: so the norm of the
  change is at least `(μ - (1 + γ) δ) ‖Δx‖`, without the smallness condition of `cone_step`.
* `TauCeti.HadamardPerron.IsPerturbedSplit.cone_step`: a perturbed split map sends the unstable cone
  of differences into itself and multiplies the norm of the unstable component by at least
  `μ - (1 + γ) δ`, which is an expansion when this factor exceeds one.

## References

* V. Climenhaga and Ya. Pesin, *Hadamard–Perron theorems and effective hyperbolicity*,
  Theorem 11.1, *Ergodic Theory and Dynamical Systems*, 2016.
  [arXiv:1303.2375](https://arxiv.org/abs/1303.2375).
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Theorem 6.2.8, Cambridge University Press, 1995.
-/

public section

open Metric Set
open scoped NNReal

namespace TauCeti

/-- If a nonnegative quantity is at most `δ * (x + y)` with `x` and `y` nonnegative, then
either `δ` is nonnegative or `x` and `y` both vanish. -/
private theorem nonneg_or_eq_zero_of_le_mul_add {c δ x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : c ≤ δ * (x + y)) : 0 ≤ δ ∨ x = 0 ∧ y = 0 := by
  rcases le_or_gt 0 δ with hδ | hδ
  · exact Or.inl hδ
  · have h0 : x + y ≤ 0 := nonpos_of_mul_nonneg_right (hc.trans h) hδ
    exact Or.inr ⟨by linarith, by linarith⟩

/-- Let `a` and `b` be vectors with `μ * ‖u‖ ≤ ‖a‖` and `‖b‖ ≤ λ * ‖v‖`, typically the images of
`u` and `v` under the linear parts, and let `e` and `d` be increments bounded by
`δ * (‖u‖ + ‖v‖)`. Under the Hadamard–Perron smallness inequality, if `(u, v)` lies in the
unstable cone then so does `(a + e, b + d)`, and `‖a + e‖` is at least `μ - (1 + γ) * δ` times
`‖u‖`. -/
theorem hadamardPerron_cone_step {U S : Type*} [SeminormedAddCommGroup U]
    [SeminormedAddCommGroup S] {μ lam δ γ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    {u a e : U} {v b d : S} (ha : μ * ‖u‖ ≤ ‖a‖) (hb : ‖b‖ ≤ lam * ‖v‖)
    (hcone : ‖v‖ ≤ γ * ‖u‖)
    (he : ‖e‖ ≤ δ * (‖u‖ + ‖v‖)) (hd : ‖d‖ ≤ δ * (‖u‖ + ‖v‖)) :
    ‖b + d‖ ≤ γ * ‖a + e‖ ∧
      (μ - (1 + γ) * δ) * ‖u‖ ≤ ‖a + e‖ := by
  have hinc : δ * (‖u‖ + ‖v‖) ≤ (1 + γ) * δ * ‖u‖ := by
    rcases nonneg_or_eq_zero_of_le_mul_add (norm_nonneg e) (norm_nonneg u) (norm_nonneg v) he
      with hδ | ⟨hu0, hv0⟩
    · nlinarith [mul_le_mul_of_nonneg_left hcone hδ]
    · simp [hu0, hv0]
  have hu : (μ - (1 + γ) * δ) * ‖u‖ ≤ ‖a + e‖ := by
    nlinarith [he.trans hinc, norm_le_add_norm_add a e]
  have hcoef : lam * γ + (1 + γ) * δ ≤ γ * (μ - (1 + γ) * δ) := by
    nlinarith only [hsmall]
  refine ⟨?_, hu⟩
  calc
    ‖b + d‖ ≤ ‖b‖ + ‖d‖ := norm_add_le _ _
    _ ≤ lam * (γ * ‖u‖) + (1 + γ) * δ * ‖u‖ :=
      add_le_add (hb.trans (mul_le_mul_of_nonneg_left hcone hlam)) (hd.trans hinc)
    _ = (lam * γ + (1 + γ) * δ) * ‖u‖ := by ring
    _ ≤ (γ * (μ - (1 + γ) * δ)) * ‖u‖ :=
      mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    _ ≤ γ * ‖a + e‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hu hγ

/-- Let `b` be a vector with `‖b‖ ≤ λ * ‖v‖`, typically the image of `v` under the stable linear
part, and let `d` be an increment bounded by `δ * (‖u‖ + ‖v‖)`. In the complementary cone, the
norm of `b + d` is at most `λ + (1 + γ⁻¹) * δ` times `‖v‖`; this is the factor λ′ of Climenhaga
and Pesin (2016), Theorem 11.1. -/
theorem hadamardPerron_stable_increment_le {U S : Type*} [SeminormedAddCommGroup U]
    [SeminormedAddCommGroup S] {lam δ γ : ℝ} (hγ : 0 < γ)
    {u : U} {v b d : S} (hb : ‖b‖ ≤ lam * ‖v‖) (hcone : γ * ‖u‖ ≤ ‖v‖)
    (hd : ‖d‖ ≤ δ * (‖u‖ + ‖v‖)) :
    ‖b + d‖ ≤ (lam + (1 + γ⁻¹) * δ) * ‖v‖ := by
  have hu : ‖u‖ ≤ γ⁻¹ * ‖v‖ := (le_inv_mul_iff₀ hγ).2 hcone
  have hinc : δ * (‖u‖ + ‖v‖) ≤ δ * (γ⁻¹ * ‖v‖ + ‖v‖) := by
    rcases nonneg_or_eq_zero_of_le_mul_add (norm_nonneg d) (norm_nonneg u) (norm_nonneg v) hd
      with hδ | ⟨hu0, hv0⟩
    · exact mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) hδ
    · simp [hu0, hv0]
  calc
    _ ≤ ‖b‖ + ‖d‖ := norm_add_le _ _
    _ ≤ lam * ‖v‖ + δ * (γ⁻¹ * ‖v‖ + ‖v‖) := add_le_add hb (hd.trans hinc)
    _ = _ := by ring

/-- **The unstable cone estimate for a map.** Let `A` and `B` be linear maps with `μ * ‖u‖ ≤ ‖A u‖`
and `‖B v‖ ≤ λ * ‖v‖`, and let `f` be a map such that, between the points `x` and `y` of `U × S`,
each component of `f - (A, B)` changes by at most `δ * (‖x.1 - y.1‖ + ‖x.2 - y.2‖)`. Under the
Hadamard–Perron smallness inequality, if `x - y` lies in the unstable cone then so does `f x - f y`,
and the norm of its unstable component is at least `μ - (1 + γ) * δ` times `‖x.1 - y.1‖`. -/
theorem hadamardPerron_map_cone_step_of_norm_sub_le {U S : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (A : U →L[ℝ] U) (B : S →L[ℝ] S) {μ lam δ γ : ℝ}
    (hA : ∀ u, μ * ‖u‖ ≤ ‖A u‖) (hB : ∀ v, ‖B v‖ ≤ lam * ‖v‖)
    (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    {f : U × S → U × S} {x y : U × S}
    (hf₁ : ‖((f x).1 - A x.1) - ((f y).1 - A y.1)‖ ≤ δ * (‖x.1 - y.1‖ + ‖x.2 - y.2‖))
    (hf₂ : ‖((f x).2 - B x.2) - ((f y).2 - B y.2)‖ ≤ δ * (‖x.1 - y.1‖ + ‖x.2 - y.2‖))
    (hcone : ‖x.2 - y.2‖ ≤ γ * ‖x.1 - y.1‖) :
    ‖(f x).2 - (f y).2‖ ≤ γ * ‖(f x).1 - (f y).1‖ ∧
      (μ - (1 + γ) * δ) * ‖x.1 - y.1‖ ≤ ‖(f x).1 - (f y).1‖ := by
  have key := hadamardPerron_cone_step hγ hlam hsmall (hA _) (hB _) hcone hf₁ hf₂
  have h₁ : A (x.1 - y.1) + (((f x).1 - A x.1) - ((f y).1 - A y.1)) = (f x).1 - (f y).1 := by
    rw [map_sub]
    abel
  have h₂ : B (x.2 - y.2) + (((f x).2 - B x.2) - ((f y).2 - B y.2)) = (f x).2 - (f y).2 := by
    rw [map_sub]
    abel
  rwa [h₁, h₂] at key

/-- For the map `(u, v) ↦ (A u + r (u, v), B v + s (u, v))` on a convex subset of
`U × S`, derivative bounds on `r` and `s` preserve the unstable-cone condition on differences.
The norm of the new unstable difference is at least `μ - (1 + γ) * δ` times the original norm
`‖x.1 - y.1‖`. -/
theorem hadamardPerron_map_cone_step {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (A : U →L[ℝ] U) (B : S →L[ℝ] S) {μ lam δ γ : ℝ}
    (hA : ∀ u, μ * ‖u‖ ≤ ‖A u‖) (hB : ∀ v, ‖B v‖ ≤ lam * ‖v‖)
    (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) {D : Set (U × S)} (hD : Convex ℝ D)
    {r : U × S → U} {s : U × S → S} (hr : DifferentiableOn ℝ r D)
    (hs : DifferentiableOn ℝ s D) (hr' : ∀ z ∈ D, ‖fderivWithin ℝ r D z‖ ≤ δ)
    (hs' : ∀ z ∈ D, ‖fderivWithin ℝ s D z‖ ≤ δ) {x y : U × S}
    (hx : x ∈ D) (hy : y ∈ D) (hcone : ‖x.2 - y.2‖ ≤ γ * ‖x.1 - y.1‖) :
    ‖(B x.2 + s x) - (B y.2 + s y)‖ ≤ γ * ‖(A x.1 + r x) - (A y.1 + r y)‖ ∧
      (μ - (1 + γ) * δ) * ‖x.1 - y.1‖ ≤ ‖(A x.1 + r x) - (A y.1 + r y)‖ := by
  refine hadamardPerron_map_cone_step_of_norm_sub_le A B hA hB hγ hlam hsmall
    (f := fun z ↦ (A z.1 + r z, B z.2 + s z)) ?_ ?_ hcone
  · simpa only [add_sub_cancel_left] using
      hD.norm_image_sub_le_of_norm_fderivWithin_le_prod hr hr' hx hy
  · simpa only [add_sub_cancel_left] using
      hD.norm_image_sub_le_of_norm_fderivWithin_le_prod hs hs' hx hy

namespace HadamardPerron

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup S]
  [NormedSpace ℝ S]

/-- `IsPerturbedSplit A B μ lam δ r f` says that `f 0 = 0` and that, on the box of radius `r` of
`U × S`, the map `f` is a perturbation of the split linear map `(x, y) ↦ (A x, B y)`:
`‖A x‖ ≥ μ ‖x‖` for all `x`, `B` has norm at most `lam`, and between two points of the box with
difference `(Δx, Δy)` each component of the difference `f - (A, B)` changes by at most
`δ (‖Δx‖ + ‖Δy‖)`. Neither rate is compared with one: `A` need not expand and `B` need not
contract. -/
structure IsPerturbedSplit (A : U →L[ℝ] U) (B : S →L[ℝ] S) (μ lam : ℝ) (δ : ℝ≥0) (r : ℝ)
    (f : U × S → U × S) : Prop where
  map_zero : f 0 = 0
  le_norm_apply : ∀ u, μ * ‖u‖ ≤ ‖A u‖
  opNorm_le : ‖B‖ ≤ lam
  norm_fst_sub_le : ∀ z ∈ ball (0 : U × S) r, ∀ z' ∈ ball (0 : U × S) r,
    ‖((f z).1 - A z.1) - ((f z').1 - A z'.1)‖ ≤ δ * (‖z.1 - z'.1‖ + ‖z.2 - z'.2‖)
  norm_snd_sub_le : ∀ z ∈ ball (0 : U × S) r, ∀ z' ∈ ball (0 : U × S) r,
    ‖((f z).2 - B z.2) - ((f z').2 - B z'.2)‖ ≤ δ * (‖z.1 - z'.1‖ + ‖z.2 - z'.2‖)

/-- A map `(x, y) ↦ (A x + g (x, y), B y + h (x, y))` of the box, where the remainders `g` and `h`
vanish at zero and are differentiable with derivatives of norm at most `δ`, is a perturbed split
map. -/
theorem isPerturbedSplit_of_fderivWithin {A : U →L[ℝ] U} {B : S →L[ℝ] S} {μ lam : ℝ} {δ : ℝ≥0}
    {r : ℝ} (hA : ∀ u, μ * ‖u‖ ≤ ‖A u‖) (hB : ‖B‖ ≤ lam) {g : U × S → U} {h : U × S → S}
    (hg₀ : g 0 = 0) (hh₀ : h 0 = 0) (hg : DifferentiableOn ℝ g (ball 0 r))
    (hh : DifferentiableOn ℝ h (ball 0 r))
    (hg' : ∀ z ∈ ball 0 r, ‖fderivWithin ℝ g (ball 0 r) z‖ ≤ δ)
    (hh' : ∀ z ∈ ball 0 r, ‖fderivWithin ℝ h (ball 0 r) z‖ ≤ δ) :
    IsPerturbedSplit A B μ lam δ r fun z ↦ (A z.1 + g z, B z.2 + h z) where
  map_zero := by simp [hg₀, hh₀]
  le_norm_apply := hA
  opNorm_le := hB
  norm_fst_sub_le z hz z' hz' := by
    simpa only [add_sub_cancel_left] using
      (convex_ball (0 : U × S) r).norm_image_sub_le_of_norm_fderivWithin_le_prod hg hg' hz hz'
  norm_snd_sub_le z hz z' hz' := by
    simpa only [add_sub_cancel_left] using
      (convex_ball (0 : U × S) r).norm_image_sub_le_of_norm_fderivWithin_le_prod hh hh' hz hz'

namespace IsPerturbedSplit

variable {A : U →L[ℝ] U} {B : S →L[ℝ] S} {μ lam : ℝ} {γ δ : ℝ≥0} {r : ℝ} {f : U × S → U × S}

theorem rate_nonneg (hf : IsPerturbedSplit A B μ lam δ r f) : 0 ≤ lam :=
  (norm_nonneg B).trans hf.opNorm_le

/-- If the increments of `p ∘ f - C` are bounded by `δ (‖Δx‖ + ‖Δy‖)` near `z`, so are the values
of its derivative. -/
private theorem norm_apply_sub_le_of_hasFDerivAt {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {T : U × S →L[ℝ] U × S} {z : U × S}
    (hz : z ∈ ball 0 r) (hT : HasFDerivAt f T z) (p C : U × S →L[ℝ] G)
    (hp : ∀ z ∈ ball (0 : U × S) r, ∀ z' ∈ ball (0 : U × S) r,
      ‖(p (f z) - C z) - (p (f z') - C z')‖ ≤ δ * (‖z.1 - z'.1‖ + ‖z.2 - z'.2‖)) (w : U × S) :
    ‖p (T w) - C w‖ ≤ δ * (‖w.1‖ + ‖w.2‖) := by
  have hz₀ : z + (0 : ℝ) • w = z := by simp
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hf : HasDerivAt (fun t : ℝ ↦ f (z + t • w)) (T w) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by rwa [hz₀]) hline
  have hg : HasDerivAt (fun t : ℝ ↦ p (f (z + t • w)) - C (z + t • w)) (p (T w) - C w) 0 :=
    (p.hasFDerivAt.comp_hasDerivAt 0 hf).sub (C.hasFDerivAt.comp_hasDerivAt 0 hline)
  refine hg.le_of_lip' (by positivity) ?_
  filter_upwards [hline.continuousAt.eventually_mem
    (isOpen_ball.mem_nhds (by rwa [hz₀] : z + (0 : ℝ) • w ∈ ball (0 : U × S) r))] with t ht
  refine (hp _ ht _ (by rwa [hz₀])).trans_eq ?_
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, zero_smul, add_zero,
    add_sub_cancel_left, norm_smul, sub_zero]
  ring

/-- The derivative of a perturbed split map at a point of its box is a perturbed split map with
the same constants, on the box of any radius. -/
theorem of_hasFDerivAt (hf : IsPerturbedSplit A B μ lam δ r f) {z : U × S}
    (hz : z ∈ ball 0 r) {T : U × S →L[ℝ] U × S} (hT : HasFDerivAt f T z) (ρ : ℝ) :
    IsPerturbedSplit A B μ lam δ ρ T where
  map_zero := T.map_zero
  le_norm_apply := hf.le_norm_apply
  opNorm_le := hf.opNorm_le
  norm_fst_sub_le w _ w' _ := by
    have := norm_apply_sub_le_of_hasFDerivAt hz hT (.fst ℝ U S) (A ∘L .fst ℝ U S)
      hf.norm_fst_sub_le (w - w')
    rw [sub_sub_sub_comm]
    simpa using this
  norm_snd_sub_le w _ w' _ := by
    have := norm_apply_sub_le_of_hasFDerivAt hz hT (.snd ℝ U S) (B ∘L .snd ℝ U S)
      hf.norm_snd_sub_le (w - w')
    rw [sub_sub_sub_comm]
    simpa using this

/-- If the difference `(Δx, Δy)` of two points of the box satisfies `‖Δy‖ ≤ γ ‖Δx‖`, the difference
of the unstable components of their images is `A Δx` up to an error of norm at most
`(1 + γ) δ ‖Δx‖`. -/
theorem norm_fst_sub_sub_le (hf : IsPerturbedSplit A B μ lam δ r f) {z z' : U × S}
    (hz : z ∈ ball 0 r) (hz' : z' ∈ ball 0 r) (hcone : ‖z.2 - z'.2‖ ≤ γ * ‖z.1 - z'.1‖) :
    ‖(f z).1 - (f z').1 - A (z.1 - z'.1)‖ ≤ (1 + γ) * δ * ‖z.1 - z'.1‖ := by
  rw [map_sub, sub_sub_sub_comm]
  refine (hf.norm_fst_sub_le z hz z' hz').trans ?_
  linarith [mul_le_mul_of_nonneg_left hcone δ.coe_nonneg]

/-- If the difference `(Δx, Δy)` of two points of the box satisfies `‖Δy‖ ≤ γ ‖Δx‖`, the difference
of the unstable components of their images has norm at least `(μ - (1 + γ) δ) ‖Δx‖`. Unlike
`cone_step`, this does not need the smallness condition `δ (1 + γ) ^ 2 ≤ γ (μ - λ)`. -/
theorem mul_norm_fst_sub_le_norm_fst_sub (hf : IsPerturbedSplit A B μ lam δ r f) {z z' : U × S}
    (hz : z ∈ ball 0 r) (hz' : z' ∈ ball 0 r) (hcone : ‖z.2 - z'.2‖ ≤ γ * ‖z.1 - z'.1‖) :
    (μ - (1 + γ) * δ) * ‖z.1 - z'.1‖ ≤ ‖(f z).1 - (f z').1‖ := by
  have h₁ := hf.norm_fst_sub_sub_le hz hz' hcone
  have h₂ := norm_sub_norm_le (A (z.1 - z'.1)) ((f z).1 - (f z').1)
  rw [norm_sub_rev] at h₁
  linarith [hf.le_norm_apply (z.1 - z'.1)]

/-- **Invariance of the unstable cones.** Assume the smallness condition
`δ (1 + γ) ^ 2 ≤ γ (μ - λ)`, which is `RateConditions.cone_gap`. If the difference `(Δx, Δy)` of two
points of the box satisfies `‖Δy‖ ≤ γ ‖Δx‖`, so does the difference of their images, whose unstable
component has norm at least `(μ - (1 + γ) δ) ‖Δx‖`. The unstable component is expanded when
`μ - (1 + γ) δ > 1`, as under `RateConditions` (`RateConditions.one_lt_expansion`). -/
theorem cone_step (hf : IsPerturbedSplit A B μ lam δ r f) (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    {z z' : U × S} (hz : z ∈ ball 0 r) (hz' : z' ∈ ball 0 r)
    (hcone : ‖z.2 - z'.2‖ ≤ γ * ‖z.1 - z'.1‖) :
    ‖(f z).2 - (f z').2‖ ≤ γ * ‖(f z).1 - (f z').1‖ ∧
      (μ - (1 + γ) * δ) * ‖z.1 - z'.1‖ ≤ ‖(f z).1 - (f z').1‖ :=
  hadamardPerron_map_cone_step_of_norm_sub_le A B hf.le_norm_apply
    (B.le_of_opNorm_le hf.opNorm_le) γ.coe_nonneg hf.rate_nonneg hsmall
    (hf.norm_fst_sub_le z hz z' hz') (hf.norm_snd_sub_le z hz z' hz') hcone

end IsPerturbedSplit

end HadamardPerron

end TauCeti
