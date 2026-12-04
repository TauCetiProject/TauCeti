/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Iterated derivatives of a map and of its coordinates in a basis

Let `b` be a basis of a finite-dimensional normed space `G` over `𝕜 = ℝ` or `ℂ`, and `f : E → G` a
map on a real normed space that is `C^i` at a point `x`. Since `f = ∑ₗ (b.coord l ∘ f) • b l`, the
`i`-th derivative of `f` at `x` is bounded by those of its coordinates:
`‖D^i f(x)‖ ≤ ∑ₗ ‖b l‖ ‖D^i (b.coord l ∘ f)(x)‖` (`Module.Basis.norm_iteratedFDeriv_le_sum`).
The derivatives are taken over `ℝ`, so for a complex space `G` the coordinates are complex-valued
functions of a real variable, as for the frame coefficients of a section of a complex vector bundle
over a real manifold.

Conversely, a coordinate of a map `g : E → PiLp q β` is the postcomposition of `g` with the
coordinate projection, of norm at most one, so its derivatives are bounded by those of `g`
(`PiLp.norm_iteratedFDeriv_apply_le`).
-/

public section

namespace Module.Basis

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G]
  [FiniteDimensional 𝕜 G] {ι : Type*} [Fintype ι]

/-- The `i`-th derivative at `x` of a map into a finite-dimensional space that is `C^i` at `x` is
bounded by the `i`-th derivatives at `x` of its coordinates in a basis `b`, weighted by the norms
of the basis vectors. -/
theorem norm_iteratedFDeriv_le_sum (b : Basis ι 𝕜 G) {f : E → G} {i : ℕ} {x : E}
    (hf : ContDiffAt ℝ i f x) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ ∑ l, ‖b l‖ * ‖iteratedFDeriv ℝ i (fun y ↦ b.coord l (f y)) x‖ := by
  have hΛ (l : ι) : ContDiffAt ℝ i (fun y ↦ b.coord l (f y)) x :=
    ((LinearMap.toContinuousLinearMap (b.coord l)).restrictScalars ℝ).contDiff.contDiffAt.comp
      x hf
  have hf' : f = fun y ↦ ∑ l, (ContinuousLinearMap.id ℝ 𝕜).smulRight (b l) (b.coord l (f y)) :=
    funext fun y ↦ by simp [b.sum_repr (f y)]
  nth_rewrite 1 [hf']
  refine (TauCeti.norm_iteratedFDeriv_sum_comp_left_le (𝕜 := ℝ) Finset.univ
    (fun l ↦ (ContinuousLinearMap.id ℝ 𝕜).smulRight (b l)) fun l _ ↦ hΛ l).trans
    (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ by simp [norm_smul, mul_comm]

end Module.Basis

namespace PiLp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ j, NormedAddCommGroup (β j)]
  [∀ j, NormedSpace 𝕜 (β j)] {q : ENNReal} [Fact (1 ≤ q)]

/-- The `n`-th derivative at `x` of a coordinate of a map into `PiLp q β` that is `C^N` at `x`,
`n ≤ N`, is bounded by the `n`-th derivative of the map. -/
theorem norm_iteratedFDeriv_apply_le {g : E → PiLp q β} {N : WithTop ℕ∞} {n : ℕ} {x : E}
    (hg : ContDiffAt 𝕜 N g x) (hn : n ≤ N) (j : ι) :
    ‖iteratedFDeriv 𝕜 n (fun y ↦ g y j) x‖ ≤ ‖iteratedFDeriv 𝕜 n g x‖ := by
  set P : PiLp q β →L[𝕜] β j := PiLp.proj q β j
  have hfun : (fun y ↦ g y j) = P ∘ g := funext fun y ↦ by simp [P]
  have hP : ‖P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa [P] using norm_apply_le v j
  rw [hfun]
  exact (P.norm_iteratedFDeriv_comp_left hg hn).trans (mul_le_of_le_one_left (norm_nonneg _) hP)

end PiLp
