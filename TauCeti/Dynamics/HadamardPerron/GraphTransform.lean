/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HadamardPerron.Cone
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import TauCeti.Analysis.Normed.Operator.NonlinearRightInverse

/-!
# The Hadamard–Perron graph transform

Let `U` and `S` be normed spaces, the unstable and the stable factor, and let `f` be a map of the
box of radius `r` of `U × S` which is a perturbation of a split linear map with rates `μ` and `λ`
and perturbation size `δ` (`TauCeti.HadamardPerron.IsPerturbedSplit`).

Let the slope `γ ≤ 1` satisfy the smallness condition `δ (1 + γ) ^ 2 ≤ γ (μ - λ)`, and let
`μ - (1 + γ) δ ≥ 1`; both hold under `TauCeti.HadamardPerron.RateConditions`. The image under `f` of
the graph of a `γ`-Lipschitz map `φ` with `φ 0 = 0` from the ball of radius `r` of `U` to `S`
meets the box in the graph of another such map, the *graph transform*
`TauCeti.HadamardPerron.graphTransform` of `φ`, if `U` is complete and the linear part of `f` on
`U` is surjective (`TauCeti.HadamardPerron.IsPerturbedSplit.image_graphOn_inter_ball`).

Completeness of `U` and surjectivity of the linear part make the image of the graph cover the ball
of radius `r`, and are assumed in `exists_fst_eq`, `existsUnique_fst_eq`,
`isGraphMap_graphTransform`, `image_graphOn_inter_ball` and `norm_graphTransform_sub_le`. The
estimates `mul_norm_sub_le`, `norm_snd_sub_le_of_fst_eq` and `norm_snd_sub_snd_le` for points of
graphs and their images hold without them. The smallness condition is not needed for the lower
bounds `mul_norm_sub_le_norm_fst_sub` and `mul_norm_sub_le`, nor for their consequences `injOn_fst`,
`existsUnique_fst_eq` and `graphTransform_eq_of_fst_eq`.

The box is the ball `Metric.ball (0 : U × S) r` of the maximum norm of the product.

## Main results

* `TauCeti.HadamardPerron.IsGraphMap.norm_fderiv_le` and
  `TauCeti.HadamardPerron.isGraphMap_of_norm_fderiv_le`: the derivatives of a `γ`-Lipschitz map
  have norm at most `γ`, and conversely a differentiable map through zero with this bound is
  `γ`-Lipschitz.
* `TauCeti.HadamardPerron.IsPerturbedSplit.mul_norm_sub_le`: on the graph of a
  `γ`-Lipschitz map through zero, `f` multiplies distances by at least `μ - (1 + γ) δ`.
* `TauCeti.HadamardPerron.IsPerturbedSplit.existsUnique_fst_eq`: every `ξ` in the ball of
  radius `r` is the first component of `f (x, φ x)` for exactly one `x` in that ball.
* `TauCeti.HadamardPerron.IsPerturbedSplit.isGraphMap_graphTransform`: the graph transform
  preserves the `γ`-Lipschitz maps with value zero at zero.
* `TauCeti.HadamardPerron.IsPerturbedSplit.norm_snd_sub_le_of_fst_eq`: `f` multiplies the
  distance to the graph, measured along the stable factor, by at most `λ + δ (1 + γ)`.
* `TauCeti.HadamardPerron.IsPerturbedSplit.norm_graphTransform_sub_le`: the graph transform
  multiplies the distance `sup ‖φ x - ψ x‖ / ‖x‖` by at most
  `(λ + δ (1 + γ)) / (μ - (1 + γ) δ)`.

The graph transform is a contraction for this distance when `λ + δ (1 + γ) < μ - (1 + γ) δ`, as is
the case under `RateConditions` (`TauCeti.HadamardPerron.RateConditions.contraction_lt_one`). The
rate `λ + δ (1 + γ)` itself may be larger than one, and then `f` need not contract the distance to
the graph. The estimate along the stable factor is the source both of the estimate for the graph
transform and of the characterisation of the points of the invariant graphs by their backward
orbits.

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

/-- Two graph maps of slope `γ` differ by at most `2 γ ‖x‖`. -/
theorem norm_sub_apply_le (hφ : IsGraphMap γ r φ) (hψ : IsGraphMap γ r ψ) {x : U}
    (hx : x ∈ ball 0 r) : ‖φ x - ψ x‖ ≤ 2 * γ * ‖x‖ :=
  (norm_sub_le_of_le (hφ.norm_apply_le hx) (hψ.norm_apply_le hx)).trans_eq (by ring)

/-- The derivative of a graph map of slope `γ` has norm at most `γ`. -/
theorem norm_fderiv_le [NormedSpace ℝ U] [NormedSpace ℝ S] (hφ : IsGraphMap γ r φ) {x : U}
    (hx : x ∈ ball 0 r) : ‖fderiv ℝ φ x‖ ≤ γ :=
  norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hφ.lipschitzOnWith

end IsGraphMap

/-- A differentiable map through zero whose derivative has norm at most `γ` is a graph map of slope
`γ`. -/
theorem isGraphMap_of_norm_fderiv_le [NormedSpace ℝ U] [NormedSpace ℝ S] {γ : ℝ≥0} {r : ℝ}
    {φ : U → S} (hφ : DifferentiableOn ℝ φ (ball 0 r))
    (hφ' : ∀ x ∈ ball (0 : U) r, ‖fderiv ℝ φ x‖ ≤ γ) (h0 : φ 0 = 0) : IsGraphMap γ r φ :=
  ⟨(convex_ball 0 r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun _ hx ↦ hφ.differentiableAt (isOpen_ball.mem_nhds hx)) hφ', h0⟩

open Classical in
/-- The graph transform of `φ : U → S` under `f`: at `ξ` in the ball of radius `r`, the second
component of `f (x, φ x)`, where `x` is a point of this ball for which `f (x, φ x)` has first
component `ξ`; and zero for `ξ` outside this ball. If there is no such `x`, which under the
hypotheses of `IsPerturbedSplit.exists_fst_eq` does not happen, the value is arbitrary. -/
noncomputable def graphTransform (f : U × S → U × S) (r : ℝ) (φ : U → S) (ξ : U) : S :=
  if ξ ∈ ball 0 r then
    (f (invFunOn (fun x ↦ (f (x, φ x)).1) (ball 0 r) ξ,
      φ (invFunOn (fun x ↦ (f (x, φ x)).1) (ball 0 r) ξ))).2
  else 0

theorem graphTransform_of_notMem (f : U × S → U × S) {r : ℝ} (φ : U → S) {ξ : U}
    (hξ : ξ ∉ ball 0 r) : graphTransform f r φ ξ = 0 :=
  ite_eq_right hξ

variable [NormedSpace ℝ U] [NormedSpace ℝ S]

namespace IsPerturbedSplit

variable {A : U →L[ℝ] U} {B : S →L[ℝ] S} {μ lam : ℝ} {γ δ : ℝ≥0} {r : ℝ} {f : U × S → U × S}
  {φ ψ : U → S}

section Expansion

variable (hf : IsPerturbedSplit A B μ lam δ r f) (hγ : γ ≤ 1) (hφ : IsGraphMap γ r φ)

include hf hγ hφ

/-- Between two points of the graph of a graph map, `f` multiplies the norm of the difference of the
unstable components by at least `μ - (1 + γ) δ`. -/
theorem mul_norm_sub_le_norm_fst_sub {x y : U} (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r) :
    (μ - (1 + γ) * δ) * ‖x - y‖ ≤ ‖(f (x, φ x)).1 - (f (y, φ y)).1‖ := by
  have h₁ := hf.norm_fst_sub_le _ (hφ.mk_mem_ball hγ hx) _ (hφ.mk_mem_ball hγ hy)
  have h₂ := mul_le_mul_of_nonneg_left (hφ.norm_sub_le hx hy) δ.coe_nonneg
  have h₃ := norm_sub_norm_le (A (x - y)) ((f (x, φ x)).1 - (f (y, φ y)).1)
  rw [sub_sub_sub_comm, ← map_sub, norm_sub_rev] at h₁
  linarith [hf.le_norm_apply (x - y)]

/-- **Lower bound for distances on graphs.** Between two points of the graph of a graph map, `f`
multiplies the distance by at least `μ - (1 + γ) δ`. So `f` expands distances on the graph when this
factor exceeds one, as under `RateConditions` (`RateConditions.one_lt_expansion`). -/
theorem mul_norm_sub_le {z z' : U × S} (hz : z ∈ (ball 0 r).graphOn φ)
    (hz' : z' ∈ (ball 0 r).graphOn φ) :
    (μ - (1 + γ) * δ) * ‖z - z'‖ ≤ ‖f z - f z'‖ := by
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨y, hy, rfl⟩ := hz'
  have hnorm : ‖((x, φ x) : U × S) - (y, φ y)‖ = ‖x - y‖ := by
    refine max_eq_left ((hφ.norm_sub_le hx hy).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hγ)
  rw [hnorm]
  exact (hf.mul_norm_sub_le_norm_fst_sub hγ hφ hx hy).trans
    (norm_fst_le (f (x, φ x) - f (y, φ y)))

/-- The unstable component of `f` along the graph of a graph map is injective. -/
theorem injOn_fst (hexp : 0 < μ - (1 + γ) * δ) : InjOn (fun x ↦ (f (x, φ x)).1) (ball 0 r) := by
  intro x hx y hy hxy
  have hle := hf.mul_norm_sub_le_norm_fst_sub hγ hφ hx hy
  rw [sub_eq_zero.2 hxy, norm_zero] at hle
  exact sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (nonpos_of_mul_nonpos_right hle hexp) (norm_nonneg _)))

/-- If `U` is complete and `A` is surjective, every point `ξ` of the ball of radius `r` is the
unstable component of `f (x, φ x)` for some `x` in this ball. -/
theorem exists_fst_eq [CompleteSpace U] (hA : Surjective A) (hexp : 1 ≤ μ - (1 + γ) * δ)
    {ξ : U} (hξ : ξ ∈ ball 0 r) : ∃ x ∈ ball (0 : U) r, (f (x, φ x)).1 = ξ := by
  have hμ : 0 < μ := by
    have : 0 ≤ (1 + (γ : ℝ)) * δ := by positivity
    linarith
  have hμ' : (μ⁻¹.toNNReal : ℝ) = μ⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hμ).le
  have happrox : ApproximatesLinearOn (fun x ↦ (f (x, φ x)).1) A (ball 0 r) ((1 + γ) * δ) := by
    intro x hx y hy
    have hle := hf.norm_fst_sub_le _ (hφ.mk_mem_ball hγ hx) _ (hφ.mk_mem_ball hγ hy)
    have hδ := mul_le_mul_of_nonneg_left (hφ.norm_sub_le hx hy) δ.coe_nonneg
    rw [sub_sub_sub_comm, ← map_sub] at hle
    push_cast
    linarith
  have hanti : AntilipschitzWith μ⁻¹.toNNReal A := A.antilipschitz_of_bound fun x ↦ by
    rw [hμ', le_inv_mul_iff₀ hμ]
    exact hf.le_norm_apply x
  have hsurj := happrox.surjOn_closedBall_of_nonlinearRightInverse (.ofAntilipschitzWith hanti hA)
    (norm_nonneg ξ) (closedBall_subset_ball (mem_ball_zero_iff.1 hξ))
  rw [ContinuousLinearMap.NonlinearRightInverse.ofAntilipschitzWith_nnNorm, hμ', inv_inv,
    hφ.map_zero, Prod.mk_zero_zero, hf.map_zero, Prod.fst_zero] at hsurj
  obtain ⟨x, hx, hxξ⟩ := hsurj (mem_closedBall_zero_iff.2
    (le_mul_of_one_le_left (norm_nonneg ξ) (by push_cast; exact hexp)))
  exact ⟨x, closedBall_subset_ball (mem_ball_zero_iff.1 hξ) hx, hxξ⟩

/-- If `U` is complete and `A` is surjective, the unstable component of `f` along the graph of a
graph map takes every value in the ball of radius `r` exactly once on this ball. -/
theorem existsUnique_fst_eq [CompleteSpace U] (hA : Surjective A) (hexp : 1 ≤ μ - (1 + γ) * δ)
    {ξ : U} (hξ : ξ ∈ ball 0 r) : ∃! x, x ∈ ball (0 : U) r ∧ (f (x, φ x)).1 = ξ :=
  let ⟨x, hx, hxξ⟩ := hf.exists_fst_eq hγ hφ hA hexp hξ
  ⟨x, ⟨hx, hxξ⟩, fun _ hy ↦
    hf.injOn_fst hγ hφ (zero_lt_one.trans_le hexp) hy.1 hx (hy.2.trans hxξ.symm)⟩

/-- The value of the graph transform at a point `ξ` of the ball of radius `r` is the stable
component of `f (x, φ x)`, for any `x` in this ball for which `ξ` is the unstable component. -/
theorem graphTransform_eq_of_fst_eq (hexp : 0 < μ - (1 + γ) * δ) {x ξ : U} (hx : x ∈ ball 0 r)
    (hξ : ξ ∈ ball 0 r) (hxξ : (f (x, φ x)).1 = ξ) : graphTransform f r φ ξ = (f (x, φ x)).2 := by
  have hinv : invFunOn (fun x ↦ (f (x, φ x)).1) (ball 0 r) (f (x, φ x)).1 = x :=
    (hf.injOn_fst hγ hφ hexp).leftInvOn_invFunOn hx
  rw [graphTransform, ite_eq_left hξ, ← hxξ, hinv]

end Expansion

section Graph

variable (hf : IsPerturbedSplit A B μ lam δ r f) (hγ : γ ≤ 1)
  (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hφ : IsGraphMap γ r φ)

include hf hγ hsmall hφ

/-- If `U` is complete and `A` is surjective, the graph transform preserves the graph maps of slope
`γ`. -/
theorem isGraphMap_graphTransform [CompleteSpace U] (hA : Surjective A)
    (hexp : 1 ≤ μ - (1 + γ) * δ) : IsGraphMap γ r (graphTransform f r φ) := by
  have hexp₀ := zero_lt_one.trans_le hexp
  refine ⟨LipschitzOnWith.of_dist_le_mul fun ξ hξ η hη ↦ ?_, ?_⟩
  · obtain ⟨x, hx, hxξ⟩ := hf.exists_fst_eq hγ hφ hA hexp hξ
    obtain ⟨y, hy, hyη⟩ := hf.exists_fst_eq hγ hφ hA hexp hη
    rw [hf.graphTransform_eq_of_fst_eq hγ hφ hexp₀ hx hξ hxξ,
      hf.graphTransform_eq_of_fst_eq hγ hφ hexp₀ hy hη hyη, dist_eq_norm, dist_eq_norm,
      ← hxξ, ← hyη]
    exact (hf.cone_step hsmall (hφ.mk_mem_ball hγ hx) (hφ.mk_mem_ball hγ hy)
      (hφ.norm_sub_le hx hy)).1
  · by_cases h0 : (0 : U) ∈ ball 0 r
    · have hf0 : f (0, φ 0) = 0 := by rw [hφ.map_zero, Prod.mk_zero_zero, hf.map_zero]
      rw [hf.graphTransform_eq_of_fst_eq hγ hφ hexp₀ h0 h0 (by rw [hf0, Prod.fst_zero]), hf0,
        Prod.snd_zero]
    · exact graphTransform_of_notMem f φ h0

/-- **The graph transform.** If `U` is complete and `A` is surjective, the image under `f` of the
graph of `φ` over the ball of radius `r` meets the box of radius `r` in the graph of the graph
transform of `φ`. -/
theorem image_graphOn_inter_ball [CompleteSpace U] (hA : Surjective A)
    (hexp : 1 ≤ μ - (1 + γ) * δ) :
    f '' (ball 0 r).graphOn φ ∩ ball 0 r = (ball 0 r).graphOn (graphTransform f r φ) := by
  have hexp₀ := zero_lt_one.trans_le hexp
  ext z
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hz⟩
    have hz₁ : (f (x, φ x)).1 ∈ ball (0 : U) r :=
      mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt (mem_ball_zero_iff.1 hz))
    exact mem_graphOn.2 ⟨hz₁, hf.graphTransform_eq_of_fst_eq hγ hφ hexp₀ hx hz₁ rfl⟩
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨?_, (hf.isGraphMap_graphTransform hγ hsmall hφ hA hexp).mk_mem_ball hγ hξ⟩
    obtain ⟨x, hx, hxξ⟩ := hf.exists_fst_eq hγ hφ hA hexp hξ
    exact ⟨(x, φ x), mem_image_of_mem _ hx,
      Prod.ext hxξ (hf.graphTransform_eq_of_fst_eq hγ hφ hexp₀ hx hξ hxξ).symm⟩

/-- **Distance to the graph along the stable factor.** Let `z` be a point of the box, and let the
point of the graph of `φ` over `x` have an image under `f` with the same unstable component as
`f z`. Then the distance of these images is at most `λ + δ (1 + γ)` times the distance of `z` to the
graph of `φ` along the stable factor. This factor may be one or larger. -/
theorem norm_snd_sub_le_of_fst_eq {z : U × S} (hz : z ∈ ball 0 r) {x : U} (hx : x ∈ ball 0 r)
    (hxz : (f (x, φ x)).1 = (f z).1) :
    ‖(f z).2 - (f (x, φ x)).2‖ ≤ (lam + δ * (1 + γ)) * ‖z.2 - φ z.1‖ := by
  have hz₁ : z.1 ∈ ball (0 : U) r :=
    mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt (mem_ball_zero_iff.1 hz))
  have hq : (z.1, φ z.1) ∈ ball (0 : U × S) r := hφ.mk_mem_ball hγ hz₁
  -- compare both images with that of the point of the graph below `z`
  have hcone := (hf.cone_step hsmall hq (hφ.mk_mem_ball hγ hx)
    (hφ.norm_sub_le hz₁ hx)).1
  rw [hxz] at hcone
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
  calc ‖(f z).2 - (f (x, φ x)).2‖
      ≤ ‖(f z).2 - (f (z.1, φ z.1)).2‖ + ‖(f (z.1, φ z.1)).2 - (f (x, φ x)).2‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ (lam + δ) * ‖z.2 - φ z.1‖ + γ * (δ * ‖z.2 - φ z.1‖) :=
        add_le_add h₃ (hcone.trans (mul_le_mul_of_nonneg_left h₁ γ.coe_nonneg))
    _ = (lam + δ * (1 + γ)) * ‖z.2 - φ z.1‖ := by ring

/-- **Distance between the images of two graphs.** Suppose that the images under `f` of the point
of the graph of `φ` over `x` and of the point of the graph of `ψ` over `y` have the same unstable
component `ξ`. If `‖φ y - ψ y‖ ≤ C ‖y‖`, then the distance of these images is at most `C ‖ξ‖`
multiplied by `(λ + δ (1 + γ)) / (μ - (1 + γ) δ)`. -/
theorem norm_snd_sub_snd_le (hψ : IsGraphMap γ r ψ) (hexp : 0 < μ - (1 + γ) * δ) {C : ℝ}
    {x y : U} (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r) (hC : ‖φ y - ψ y‖ ≤ C * ‖y‖)
    (hxy : (f (x, φ x)).1 = (f (y, ψ y)).1) :
    ‖(f (x, φ x)).2 - (f (y, ψ y)).2‖ ≤
      (lam + δ * (1 + γ)) / (μ - (1 + γ) * δ) * C * ‖(f (y, ψ y)).1‖ := by
  have hθ : 0 ≤ lam + δ * (1 + (γ : ℝ)) := add_nonneg hf.rate_nonneg (by positivity)
  have hf0 : f (0, ψ 0) = 0 := by rw [hψ.map_zero, Prod.mk_zero_zero, hf.map_zero]
  have hy' := hf.mul_norm_sub_le_norm_fst_sub hγ hψ hy (mem_ball_self (pos_of_mem_ball hy))
  rw [hf0, Prod.fst_zero, sub_zero, sub_zero, ← le_div_iff₀' hexp] at hy'
  have hvert := hf.norm_snd_sub_le_of_fst_eq hγ hsmall hφ (hψ.mk_mem_ball hγ hy) hx hxy
  rw [norm_sub_rev, norm_sub_rev (ψ y)] at hvert
  have hC' : ‖φ y - ψ y‖ ≤ C * (‖(f (y, ψ y)).1‖ / (μ - (1 + γ) * δ)) := by
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [hf0]
      simp [hφ.map_zero, hψ.map_zero]
    · have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hC)
        (norm_pos_iff.2 hy0)
      exact hC.trans (mul_le_mul_of_nonneg_left hy' hC0)
  exact (hvert.trans (mul_le_mul_of_nonneg_left hC' hθ)).trans_eq (by ring)

/-- **Lipschitz estimate for the graph transform.** The graph transform multiplies the distance
`sup ‖φ x - ψ x‖ / ‖x‖` by at most `(λ + δ (1 + γ)) / (μ - (1 + γ) δ)`: if `U` is complete, `A` is
surjective and `‖φ x - ψ x‖ ≤ C ‖x‖` on the ball of radius `r`, then the graph transforms satisfy
the same estimate with `C` multiplied by this factor. It is a contraction when
`λ + δ (1 + γ) < μ - (1 + γ) δ`, as under `RateConditions` (`RateConditions.contraction_lt_one`). -/
theorem norm_graphTransform_sub_le [CompleteSpace U] (hψ : IsGraphMap γ r ψ) (hA : Surjective A)
    (hexp : 1 ≤ μ - (1 + γ) * δ) {C : ℝ} (hC : ∀ x ∈ ball (0 : U) r, ‖φ x - ψ x‖ ≤ C * ‖x‖)
    {ξ : U} (hξ : ξ ∈ ball 0 r) :
    ‖graphTransform f r φ ξ - graphTransform f r ψ ξ‖ ≤
      (lam + δ * (1 + γ)) / (μ - (1 + γ) * δ) * C * ‖ξ‖ := by
  have hexp₀ := zero_lt_one.trans_le hexp
  obtain ⟨x, hx, hxξ⟩ := hf.exists_fst_eq hγ hφ hA hexp hξ
  obtain ⟨y, hy, hyξ⟩ := hf.exists_fst_eq hγ hψ hA hexp hξ
  rw [hf.graphTransform_eq_of_fst_eq hγ hφ hexp₀ hx hξ hxξ,
    hf.graphTransform_eq_of_fst_eq hγ hψ hexp₀ hy hξ hyξ]
  simpa only [hyξ] using
    hf.norm_snd_sub_snd_le hγ hsmall hφ hψ hexp₀ hx hy (hC y hy) (hxξ.trans hyξ.symm)

end Graph

end IsPerturbedSplit

end TauCeti.HadamardPerron
