/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Set.Prod
public import TauCeti.Dynamics.HadamardPerron.Rates
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Dynamics.HadamardPerron.Cone

/-!
# The Hadamard–Perron graph transform

Let `U` and `S` be normed spaces, the unstable and the stable factor, and let `f` be a map of the
box of radius `r` of `U × S` into `U × S` with `f 0 = 0` of the form
`f (x, y) = (A x + g (x, y), B y + h (x, y))`, where `A` is invertible with `‖A x‖ ≥ μ ‖x‖`,
`‖B‖ ≤ λ`, and the increments of `g` and `h` between two points of the box are at most `δ` times
`‖Δx‖ + ‖Δy‖` (`TauCeti.HadamardPerron.IsPerturbedSplit`). This increment bound holds when `g` and
`h` are differentiable with derivatives of norm at most `δ` on the box
(`TauCeti.HadamardPerron.isPerturbedSplit_of_fderivWithin`).

For a slope `γ` satisfying the conditions `TauCeti.HadamardPerron.RateConditions`, the image under
`f` of the graph of a `γ`-Lipschitz map `φ` with `φ 0 = 0` from the ball of radius `r` of `U` to `S`
meets the box in the graph of another such map, the *graph transform*
`TauCeti.HadamardPerron.graphTransform` of `φ`
(`TauCeti.HadamardPerron.IsPerturbedSplit.image_graphOn_inter_ball`).

The box is the ball `Metric.ball (0 : U × S) r` of the maximum norm of the product.

## Main results

* `TauCeti.HadamardPerron.IsPerturbedSplit.cone_step`: `f` maps the unstable cone
  `‖Δy‖ ≤ γ ‖Δx‖` of differences into itself, and multiplies `‖Δx‖` by at least `μ - (1 + γ) δ`.
* `TauCeti.HadamardPerron.IsPerturbedSplit.existsUnique_fst_eq`: every `ξ` in the ball of radius `r`
  is the first component of `f (x, φ x)` for exactly one `x` in that ball.
* `TauCeti.HadamardPerron.IsPerturbedSplit.isGraphMap_graphTransform`: the graph transform preserves
  the `γ`-Lipschitz maps with value zero at zero.
* `TauCeti.HadamardPerron.IsPerturbedSplit.norm_snd_sub_graphTransform_le`: `f` multiplies the
  distance to the graph, measured along the stable factor, by at most `λ + δ (1 + γ)`.

The last statement is the source both of the contraction property of the graph transform and of the
characterisation of the points of the invariant graphs by their backward orbits. The rate
`λ + δ (1 + γ)` may be larger than one, but it is smaller than the expansion `μ - (1 + γ) δ`.

## References

* V. Climenhaga and Ya. Pesin, *Hadamard–Perron theorems and effective hyperbolicity*,
  Theorem 11.1, *Ergodic Theory and Dynamical Systems*, 2016.
  [arXiv:1303.2375](https://arxiv.org/abs/1303.2375).
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Theorem 6.2.8, Cambridge University Press, 1995.
-/

public section

open Function Metric Set
open scoped NNReal

namespace TauCeti.HadamardPerron

variable {U S : Type*} [NormedAddCommGroup U] [NormedAddCommGroup S]

/-- `IsGraphMap γ r φ` says that `φ : U → S` is `γ`-Lipschitz on the ball of radius `r` and
`φ 0 = 0`. The graph transform acts on the graphs of these maps over that ball. -/
structure IsGraphMap (γ : ℝ≥0) (r : ℝ) (φ : U → S) : Prop where
  lipschitzOnWith : LipschitzOnWith γ φ (ball 0 r)
  map_zero : φ 0 = 0

/-- The zero map satisfies the conditions of `IsGraphMap` for every slope. -/
theorem isGraphMap_zero (γ : ℝ≥0) (r : ℝ) : IsGraphMap γ r (0 : U → S) :=
  ⟨(LipschitzWith.const 0).weaken zero_le |>.lipschitzOnWith, rfl⟩

namespace IsGraphMap

variable {γ : ℝ≥0} {r : ℝ} {φ ψ : U → S}

theorem norm_sub_le (hφ : IsGraphMap γ r φ) {x y : U} (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r) :
    ‖φ x - φ y‖ ≤ γ * ‖x - y‖ :=
  hφ.lipschitzOnWith.norm_sub_le hx hy

theorem norm_apply_le (hφ : IsGraphMap γ r φ) {x : U} (hx : x ∈ ball 0 r) :
    ‖φ x‖ ≤ γ * ‖x‖ := by
  have h0 : (0 : U) ∈ ball 0 r := mem_ball_self (pos_of_mem_ball hx)
  simpa only [hφ.map_zero, sub_zero] using hφ.norm_sub_le hx h0

/-- For slope at most one, the graph over the ball of radius `r` lies in the box of radius `r`. -/
theorem mk_mem_ball (hφ : IsGraphMap γ r φ) (hγ : γ ≤ 1) {x : U} (hx : x ∈ ball 0 r) :
    (x, φ x) ∈ ball (0 : U × S) r := by
  rw [mem_ball_zero_iff] at hx ⊢
  refine max_lt hx (((hφ.norm_apply_le (mem_ball_zero_iff.2 hx)).trans ?_).trans_lt hx)
  exact mul_le_of_le_one_left (norm_nonneg x) (by exact_mod_cast hγ)

end IsGraphMap

open Classical in
/-- The graph transform of `φ : U → S` under `f`: at `ξ` in the ball of radius `r`, the second
component of `f (x, φ x)`, where `x` is a point of this ball for which `f (x, φ x)` has first
component `ξ`; and zero for `ξ` outside this ball. -/
noncomputable def graphTransform (f : U × S → U × S) (r : ℝ) (φ : U → S) (ξ : U) : S :=
  if ξ ∈ ball 0 r then
    (f (invFunOn (fun x ↦ (f (x, φ x)).1) (ball 0 r) ξ,
      φ (invFunOn (fun x ↦ (f (x, φ x)).1) (ball 0 r) ξ))).2
  else 0

theorem graphTransform_of_notMem (f : U × S → U × S) {r : ℝ} (φ : U → S) {ξ : U}
    (hξ : ξ ∉ ball 0 r) : graphTransform f r φ ξ = 0 :=
  ite_eq_right hξ

variable [NormedSpace ℝ U] [NormedSpace ℝ S]

/-- `IsPerturbedSplit A B μ lam δ r f` says that `f 0 = 0` and that, on the box of radius `r` of
`U × S`, the map `f` is a perturbation of the split linear map `(x, y) ↦ (A x, B y)`: `A` expands
norms by at least `μ`, `B` has norm at most `lam`, and between two points of the box with difference
`(Δx, Δy)` each component of the difference `f - (A, B)` changes by at most `δ (‖Δx‖ + ‖Δy‖)`. -/
structure IsPerturbedSplit (A : U ≃L[ℝ] U) (B : S →L[ℝ] S) (μ lam : ℝ) (δ : ℝ≥0) (r : ℝ)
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
theorem isPerturbedSplit_of_fderivWithin {A : U ≃L[ℝ] U} {B : S →L[ℝ] S} {μ lam : ℝ} {δ : ℝ≥0}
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

variable {A : U ≃L[ℝ] U} {B : S →L[ℝ] S} {μ lam : ℝ} {γ δ : ℝ≥0} {r : ℝ} {f : U × S → U × S}
  {φ ψ : U → S}

theorem rate_nonneg (hf : IsPerturbedSplit A B μ lam δ r f) : 0 ≤ lam :=
  (norm_nonneg B).trans hf.opNorm_le

/-- **Invariance of the unstable cones.** If the difference `(Δx, Δy)` of two points of the box
satisfies `‖Δy‖ ≤ γ ‖Δx‖`, so does the difference of their images, and `‖Δx‖` grows by a factor of
at least `μ - (1 + γ) δ`. -/
theorem cone_step (hf : IsPerturbedSplit A B μ lam δ r f) (h : RateConditions μ lam γ δ)
    {z z' : U × S} (hz : z ∈ ball 0 r) (hz' : z' ∈ ball 0 r)
    (hcone : ‖z.2 - z'.2‖ ≤ γ * ‖z.1 - z'.1‖) :
    ‖(f z).2 - (f z').2‖ ≤ γ * ‖(f z).1 - (f z').1‖ ∧
      (μ - (1 + γ) * δ) * ‖z.1 - z'.1‖ ≤ ‖(f z).1 - (f z').1‖ := by
  have hB : ‖B (z.2 - z'.2)‖ ≤ lam * ‖z.2 - z'.2‖ := B.le_of_opNorm_le hf.opNorm_le _
  have key := hadamardPerron_cone_step γ.coe_nonneg hf.rate_nonneg h.cone_gap
    (hf.le_norm_apply (z.1 - z'.1)) hB hcone (hf.norm_fst_sub_le z hz z' hz')
    (hf.norm_snd_sub_le z hz z' hz')
  have h₁ : A (z.1 - z'.1) + (((f z).1 - A z.1) - ((f z').1 - A z'.1)) = (f z).1 - (f z').1 := by
    rw [map_sub]
    abel
  have h₂ : B (z.2 - z'.2) + (((f z).2 - B z.2) - ((f z').2 - B z'.2)) = (f z).2 - (f z').2 := by
    rw [map_sub]
    abel
  rwa [h₁, h₂] at key

section Graph

variable (hf : IsPerturbedSplit A B μ lam δ r f) (h : RateConditions μ lam γ δ)
  (hφ : IsGraphMap γ r φ)

include hf h hφ

/-- Along the graph of a graph map, `f` expands the unstable component by at least
`μ - (1 + γ) δ`. -/
theorem mul_norm_sub_le_norm_fst_sub {x y : U} (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r) :
    (μ - (1 + γ) * δ) * ‖x - y‖ ≤ ‖(f (x, φ x)).1 - (f (y, φ y)).1‖ :=
  (hf.cone_step h (hφ.mk_mem_ball h.slope_le_one hx) (hφ.mk_mem_ball h.slope_le_one hy)
    (hφ.norm_sub_le hx hy)).2

/-- The unstable component of `f` along the graph of a graph map is injective. -/
theorem injOn_fst : InjOn (fun x ↦ (f (x, φ x)).1) (ball 0 r) := by
  intro x hx y hy hxy
  have hle := hf.mul_norm_sub_le_norm_fst_sub h hφ hx hy
  rw [sub_eq_zero.2 hxy, norm_zero] at hle
  have hpos := zero_lt_one.trans h.one_lt_expansion
  exact sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (nonpos_of_mul_nonpos_right hle hpos) (norm_nonneg _)))

/-- Every point `ξ` of the ball of radius `r` is the unstable component of `f (x, φ x)` for some `x`
with `‖x‖ ≤ ‖ξ‖`: such `x` are the fixed points of the contraction
`x ↦ A⁻¹ (ξ - g (x, φ x))`. -/
theorem exists_fst_eq [CompleteSpace U] {ξ : U} (hξ : ξ ∈ ball 0 r) :
    ∃ x ∈ ball (0 : U) r, (f (x, φ x)).1 = ξ := by
  have hexp := h.one_lt_expansion
  have hμ : 0 < μ := by
    have : 0 ≤ (1 + (γ : ℝ)) * δ := by positivity
    linarith
  have hsub : closedBall (0 : U) ‖ξ‖ ⊆ ball 0 r :=
    closedBall_subset_ball (mem_ball_zero_iff.1 hξ)
  let P (x : U) : U := A.symm (ξ - ((f (x, φ x)).1 - A x))
  have hA (u : U) : ‖A.symm u‖ ≤ μ⁻¹ * ‖u‖ := by
    rw [le_inv_mul_iff₀ hμ]
    simpa using hf.le_norm_apply (A.symm u)
  have hrem {x y : U} (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r) :
      ‖((f (x, φ x)).1 - A x) - ((f (y, φ y)).1 - A y)‖ ≤ (1 + γ) * δ * ‖x - y‖ := by
    refine (hf.norm_fst_sub_le _ (hφ.mk_mem_ball h.slope_le_one hx) _
      (hφ.mk_mem_ball h.slope_le_one hy)).trans ?_
    have := mul_le_mul_of_nonneg_left (hφ.norm_sub_le hx hy) δ.coe_nonneg
    dsimp only
    linarith
  let K : ℝ≥0 := ⟨μ⁻¹ * ((1 + γ) * δ), by positivity⟩
  have hK : (K : ℝ) < 1 := (inv_mul_lt_iff₀ hμ).2 (by linarith)
  have hlip : LipschitzOnWith K P (closedBall 0 ‖ξ‖) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_left, norm_sub_rev x y]
      refine (hA _).trans ?_
      rw [show (K : ℝ) = μ⁻¹ * ((1 + γ) * δ) from rfl, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hrem (hsub hy) (hsub hx)) (by positivity)
  have hmaps : MapsTo P (closedBall 0 ‖ξ‖) (closedBall 0 ‖ξ‖) := by
    intro x hx
    have h0 := hrem (hsub hx) (hsub (mem_closedBall_self (norm_nonneg ξ)))
    rw [hφ.map_zero, show ((0 : U), (0 : S)) = 0 from rfl, hf.map_zero] at h0
    simp only [Prod.fst_zero, _root_.map_zero, sub_zero] at h0
    rw [mem_closedBall_zero_iff] at hx ⊢
    refine (hA _).trans ((inv_mul_le_iff₀ hμ).2 ?_)
    have hbound : (1 + γ) * δ * ‖x‖ ≤ (1 + γ) * δ * ‖ξ‖ :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    nlinarith [norm_sub_le ξ ((f (x, φ x)).1 - A x), norm_nonneg ξ]
  obtain ⟨x, hx, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps ⟨by exact_mod_cast hK, hlip.mapsToRestrict hmaps⟩
    (mem_closedBall_self (norm_nonneg ξ)) (edist_ne_top _ _)
  refine ⟨x, hsub hx, ?_⟩
  have hAx := congrArg A hfix.eq
  rw [show P x = A.symm (ξ - ((f (x, φ x)).1 - A x)) from rfl, A.apply_symm_apply] at hAx
  rw [sub_eq_iff_eq_add, add_sub_cancel] at hAx
  exact hAx.symm

/-- The unstable component of `f` along the graph of a graph map takes every value in the ball of
radius `r` exactly once on this ball. -/
theorem existsUnique_fst_eq [CompleteSpace U] {ξ : U} (hξ : ξ ∈ ball 0 r) :
    ∃! x, x ∈ ball (0 : U) r ∧ (f (x, φ x)).1 = ξ :=
  let ⟨x, hx, hxξ⟩ := hf.exists_fst_eq h hφ hξ
  ⟨x, ⟨hx, hxξ⟩, fun _ hy ↦ hf.injOn_fst h hφ hy.1 hx (hy.2.trans hxξ.symm)⟩

/-- If `f` maps the point of the graph of `φ` over `x` to a point over the ball of radius `r`, then
this image lies on the graph of the graph transform. -/
theorem graphTransform_fst {x : U} (hx : x ∈ ball 0 r) (hfx : (f (x, φ x)).1 ∈ ball 0 r) :
    graphTransform f r φ (f (x, φ x)).1 = (f (x, φ x)).2 := by
  have hinv : invFunOn (fun x ↦ (f (x, φ x)).1) (ball 0 r) (f (x, φ x)).1 = x :=
    (hf.injOn_fst h hφ).leftInvOn_invFunOn hx
  rw [graphTransform, ite_eq_left hfx, hinv]

/-- The graph transform preserves the graph maps of slope `γ`. -/
theorem isGraphMap_graphTransform [CompleteSpace U] :
    IsGraphMap γ r (graphTransform f r φ) := by
  refine ⟨LipschitzOnWith.of_dist_le_mul fun ξ hξ η hη ↦ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hf.exists_fst_eq h hφ hξ
    obtain ⟨y, hy, rfl⟩ := hf.exists_fst_eq h hφ hη
    rw [hf.graphTransform_fst h hφ hx hξ, hf.graphTransform_fst h hφ hy hη, dist_eq_norm,
      dist_eq_norm]
    exact (hf.cone_step h (hφ.mk_mem_ball h.slope_le_one hx) (hφ.mk_mem_ball h.slope_le_one hy)
      (hφ.norm_sub_le hx hy)).1
  · by_cases h0 : (0 : U) ∈ ball 0 r
    · have hf0 : f (0, φ 0) = 0 := by rw [hφ.map_zero]; exact hf.map_zero
      have := hf.graphTransform_fst h hφ h0 (by rwa [hf0])
      rwa [hf0] at this
    · exact graphTransform_of_notMem f φ h0

/-- **The graph transform.** The image under `f` of the graph of `φ` over the ball of radius `r`
meets the box of radius `r` in the graph of the graph transform of `φ`. -/
theorem image_graphOn_inter_ball [CompleteSpace U] :
    f '' (ball 0 r).graphOn φ ∩ ball 0 r = (ball 0 r).graphOn (graphTransform f r φ) := by
  ext z
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hz⟩
    have hz₁ : (f (x, φ x)).1 ∈ ball (0 : U) r :=
      mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt (mem_ball_zero_iff.1 hz))
    exact mem_graphOn.2 ⟨hz₁, hf.graphTransform_fst h hφ hx hz₁⟩
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨?_, (hf.isGraphMap_graphTransform h hφ).mk_mem_ball h.slope_le_one hξ⟩
    obtain ⟨x, hx, rfl⟩ := hf.exists_fst_eq h hφ hξ
    exact ⟨(x, φ x), mem_image_of_mem _ hx,
      Prod.ext rfl (hf.graphTransform_fst h hφ hx hξ).symm⟩

/-- **Vertical contraction towards the graph.** If a point `z` of the box is mapped by `f` over the
ball of radius `r`, then the distance of `f z` to the graph of the graph transform of `φ`, along the
stable factor, is at most `λ + δ (1 + γ)` times the distance of `z` to the graph of `φ`. -/
theorem norm_snd_sub_graphTransform_le [CompleteSpace U] {z : U × S} (hz : z ∈ ball 0 r)
    (hfz : (f z).1 ∈ ball 0 r) :
    ‖(f z).2 - graphTransform f r φ (f z).1‖ ≤ (lam + δ * (1 + γ)) * ‖z.2 - φ z.1‖ := by
  have hz₁ : z.1 ∈ ball (0 : U) r :=
    mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt (mem_ball_zero_iff.1 hz))
  obtain ⟨x, hx, hxz⟩ := hf.exists_fst_eq h hφ hfz
  have hq : (z.1, φ z.1) ∈ ball (0 : U × S) r := hφ.mk_mem_ball h.slope_le_one hz₁
  -- the point `q` of the graph below `z` and the point `p` whose image lies below `f z`
  have hcone := (hf.cone_step h hq (hφ.mk_mem_ball h.slope_le_one hx) (hφ.norm_sub_le hz₁ hx)).1
  rw [hxz, ← hf.graphTransform_fst h hφ hx (hxz ▸ hfz), hxz] at hcone
  have h₁ := hf.norm_fst_sub_le _ hq z hz
  have h₂ := hf.norm_snd_sub_le z hz _ hq
  simp only [sub_self, norm_zero, zero_add, sub_sub_sub_cancel_right] at h₁ h₂
  have hB : ‖B (z.2 - φ z.1)‖ ≤ lam * ‖z.2 - φ z.1‖ := B.le_of_opNorm_le hf.opNorm_le _
  have h₃ : ‖(f z).2 - (f (z.1, φ z.1)).2‖ ≤ (lam + δ) * ‖z.2 - φ z.1‖ := by
    have hsplit : (f z).2 - (f (z.1, φ z.1)).2 = B (z.2 - φ z.1) +
        (((f z).2 - B z.2) - ((f (z.1, φ z.1)).2 - B (φ z.1))) := by
      rw [map_sub]
      abel
    rw [hsplit, add_mul]
    exact norm_add_le_of_le hB h₂
  rw [norm_sub_rev (φ z.1)] at h₁
  calc ‖(f z).2 - graphTransform f r φ (f z).1‖
      ≤ ‖(f z).2 - (f (z.1, φ z.1)).2‖ +
          ‖(f (z.1, φ z.1)).2 - graphTransform f r φ (f z).1‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ (lam + δ) * ‖z.2 - φ z.1‖ + γ * (δ * ‖z.2 - φ z.1‖) :=
        add_le_add h₃ (hcone.trans (mul_le_mul_of_nonneg_left h₁ γ.coe_nonneg))
    _ = (lam + δ * (1 + γ)) * ‖z.2 - φ z.1‖ := by ring

/-- **The graph transform is a contraction** for the distance `sup ‖φ x - ψ x‖ / ‖x‖`: if
`‖φ x - ψ x‖ ≤ C ‖x‖` on the ball of radius `r`, then the graph transforms satisfy the same estimate
with `C` multiplied by the ratio of `λ + δ (1 + γ)` and `μ - (1 + γ) δ`. -/
theorem norm_graphTransform_sub_le [CompleteSpace U] (hψ : IsGraphMap γ r ψ) {C : ℝ}
    (hC : ∀ x ∈ ball (0 : U) r, ‖φ x - ψ x‖ ≤ C * ‖x‖) {ξ : U} (hξ : ξ ∈ ball 0 r) :
    ‖graphTransform f r φ ξ - graphTransform f r ψ ξ‖ ≤
      (lam + δ * (1 + γ)) / (μ - (1 + γ) * δ) * C * ‖ξ‖ := by
  have hρ := zero_lt_one.trans h.one_lt_expansion
  have hθ : 0 ≤ lam + δ * (1 + (γ : ℝ)) := add_nonneg hf.rate_nonneg (by positivity)
  obtain ⟨x, hx, hxξ⟩ := hf.exists_fst_eq h hψ hξ
  have h0 : (0 : U) ∈ ball 0 r := mem_ball_self (pos_of_mem_ball hx)
  have hf0 : f (0, ψ 0) = 0 := by rw [hψ.map_zero]; exact hf.map_zero
  have hexp := hf.mul_norm_sub_le_norm_fst_sub h hψ hx h0
  rw [hf0, hxξ, Prod.fst_zero, sub_zero, sub_zero, ← le_div_iff₀' hρ] at hexp
  have hvert := hf.norm_snd_sub_graphTransform_le h hφ (hψ.mk_mem_ball h.slope_le_one hx)
    (hxξ ▸ hξ)
  rw [← hf.graphTransform_fst h hψ hx (hxξ ▸ hξ), hxξ, norm_sub_rev, norm_sub_rev (ψ x)] at hvert
  refine hvert.trans ?_
  have hC' : ‖φ x - ψ x‖ ≤ C * (‖ξ‖ / (μ - (1 + γ) * δ)) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · have hξ0 : ξ = 0 := by rw [← hxξ, hf0, Prod.fst_zero]
      simp [hφ.map_zero, hψ.map_zero, hξ0]
    · have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC x hx))
        (norm_pos_iff.2 hx0)
      exact (hC x hx).trans (mul_le_mul_of_nonneg_left hexp hC0)
  exact (mul_le_mul_of_nonneg_left hC' hθ).trans_eq (by ring)

end Graph

end IsPerturbedSplit

end TauCeti.HadamardPerron
