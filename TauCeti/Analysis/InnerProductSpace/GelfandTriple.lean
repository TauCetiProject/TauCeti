/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The Gelfand triple `V ↪ H ↪ V*`

Let `ι : V →L[ℝ] H` be a continuous linear map from a real seminormed space `V` into a real inner
product space `H`, which need only be seminormed. Pairing with `H` through `ι` gives the continuous
linear map

`ι.gelfandDual : H →L[ℝ] StrongDual ℝ V`, `h ↦ (x ↦ ⟪h, ι x⟫)`.

When `H` is normed and `ι` is injective with dense range, `V ↪ H ↪ V*` is a **Gelfand triple**
(also called an evolution triple, with `H` the pivot space): `ι.gelfandDual` is then injective
as well (`ContinuousLinearMap.gelfandDual_injective`), so `H` sits inside `V*`, and the pairing of
`V*` with `V` restricts on `H × V` to the inner product of `H`. When `V` is reflexive, `H` is
moreover dense in `V*` (`ContinuousLinearMap.denseRange_gelfandDual_iff`). The standard example is
`H¹₀(Ω) ↪ L²(Ω) ↪ H⁻¹(Ω)`. Evolution equations `u' + A u = f` are posed in such a triple: the
solution takes values in `V`, while its time derivative takes values in `V*`.

The composite `ι.gelfandDual ∘ ι : V →L[ℝ] StrongDual ℝ V` is the symmetric bilinear form
`(x, y) ↦ ⟪ι x, ι y⟫` (`ContinuousLinearMap.flip_gelfandDual_comp`).

## Main declarations

* `ContinuousLinearMap.gelfandDual`: the map `H → V*`, `h ↦ ⟪h, ι ·⟫`.
* `ContinuousLinearMap.gelfandDual_apply`: its defining formula.
* `ContinuousLinearMap.norm_gelfandDual`: its norm is `‖ι‖`.
* `ContinuousLinearMap.gelfandDual_injective`: for normed `H`, it is injective when `ι` has dense
  range.
* `ContinuousLinearMap.denseRange_gelfandDual_iff`: for reflexive `V` and normed `H`, it has dense
  range exactly when `ι` is injective.
* `ContinuousLinearMap.flip_gelfandDual_comp`: the form `⟪ι x, ι y⟫` on `V` is symmetric.
* `ContinuousLinearMap.gelfandDual_apply_map_eq_comp`: an operator `m` on `V` symmetric for this
  form moves from `ι (m w)` to the test argument,
  `ι.gelfandDual (ι (m w)) = ι.gelfandDual (ι w) ∘ m`.
* `ContinuousLinearMap.isCoercive_add_smul_gelfandDual_comp`: Gårding's inequality for `A` makes
  `A + β ι* ι` coercive, where `ι*` is `ι.gelfandDual`.
* `IsCoercive.exists_garding`: conversely, coercivity of `B + β ⟪ι ·, ι ·⟫` gives Gårding's
  inequality for `B`.
* `ContinuousLinearMap.gelfandDual_comp_injective_iff`: for normed `H`, the composite `V → V*` is
  injective exactly when `ι` is.
* `ContinuousLinearMap.isInvertible_gelfandDual_comp`: an injective pivot map from a
  finite-dimensional normed space has an invertible Gram map.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.9.2 and §7.1.
* E. Zeidler, *Nonlinear Functional Analysis and its Applications II/A*, Chapter 23.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

section Seminormed

variable [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : V →L[ℝ] H)

/-- The map `H → V*`, `h ↦ (x ↦ ⟪h, ι x⟫)`, induced by a continuous linear map `ι : V →L[ℝ] H`
into a real inner product space. When `H` is normed and `ι` is injective with dense range, this
is the second embedding of the Gelfand triple `V ↪ H ↪ V*`. -/
def gelfandDual : H →L[ℝ] StrongDual ℝ V :=
  ((compL ℝ V H ℝ).flip ι).comp (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)

/-- The defining formula of `ContinuousLinearMap.gelfandDual`. -/
@[simp]
theorem gelfandDual_apply (h : H) (x : V) : ι.gelfandDual h x = ⟪h, ι x⟫_ℝ := by
  simp [gelfandDual]

/-- The map `H → V*` of a Gelfand triple has the same norm as `ι`. -/
@[simp]
theorem norm_gelfandDual : ‖ι.gelfandDual‖ = ‖ι‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun h ↦
    opNorm_le_bound _ (by positivity) fun x ↦ ?_)
    (opNorm_le_bound ι (norm_nonneg ι.gelfandDual) fun x ↦ ?_)
  · rw [gelfandDual_apply, mul_right_comm]
    grw [norm_inner_le_norm, ι.le_opNorm x]
    exact (mul_comm _ _).le
  · -- Test `ι.gelfandDual (ι x)` on `x`: it returns `⟪ι x, ι x⟫ = ‖ι x‖²`.
    have h := ι.gelfandDual.le_opNorm₂ (ι x) x
    rw [gelfandDual_apply, real_inner_self_eq_norm_mul_norm, norm_mul, norm_norm,
      mul_right_comm] at h
    rcases (norm_nonneg (ι x)).eq_or_lt with hx | hx
    · rw [← hx]
      positivity
    exact le_of_mul_le_mul_right h hx

/-- The bilinear form `(x, y) ↦ ⟪ι x, ι y⟫` that the composite `V → H → V*` defines on `V` is
symmetric. -/
@[simp]
theorem flip_gelfandDual_comp : (ι.gelfandDual.comp ι).flip = ι.gelfandDual.comp ι := by
  ext x y
  simp [real_inner_comm]

/-- If `m : V →L[ℝ] V` is symmetric for the pairing `⟪ι v, ι w⟫`, then the functional of `ι (m w)`
is that of `ι w` precomposed with `m`. This moves `m` from the `H` argument to the `V` argument of
the pairing of `V*` with `V`. -/
theorem gelfandDual_apply_map_eq_comp {m : V →L[ℝ] V}
    (hm : ∀ v w, ⟪ι (m v), ι w⟫_ℝ = ⟪ι v, ι (m w)⟫_ℝ) (w : V) :
    ι.gelfandDual (ι (m w)) = (ι.gelfandDual (ι w)).comp m := by
  ext v
  simpa using hm w v

/-- **Gårding's inequality** `α ‖v‖² - β ‖ι v‖² ≤ A v v` makes the form
`(x, y) ↦ A x y + β ⟪ι x, ι y⟫` coercive. -/
theorem isCoercive_add_smul_gelfandDual_comp {A : V →L[ℝ] StrongDual ℝ V} {α β : ℝ} (hα : 0 < α)
    (hA : ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A v v) :
    IsCoercive (A + β • ι.gelfandDual.comp ι) := by
  refine ⟨α, hα, fun v ↦ ?_⟩
  simp only [add_apply, smul_apply, comp_apply, gelfandDual_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  linarith [hA v]

end Seminormed

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : V →L[ℝ] H)

/-- If `ι` has dense range, the map `H → V*` is injective: an element of `H` orthogonal to the
dense subspace `ι(V)` is zero. Together with an injective `ι`, this makes `V ↪ H ↪ V*` a chain
of continuous embeddings. -/
theorem gelfandDual_injective (hι : DenseRange ι) : Function.Injective ι.gelfandDual := by
  refine (injective_iff_map_eq_zero _).2 fun h hh ↦ hι.eq_zero_of_inner_left ℝ fun x ↦ ?_
  simpa using congr($hh x)

/-- For reflexive `V`, the map `H → V*` has dense range exactly when `ι` is injective. Together
with `ContinuousLinearMap.gelfandDual_injective`, this makes both embeddings of a Gelfand triple
`V ↪ H ↪ V*` over a reflexive space dense. -/
theorem denseRange_gelfandDual_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V)) (ι : V →L[ℝ] H) :
    DenseRange ι.gelfandDual ↔ Function.Injective ι := by
  refine ⟨fun h ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun hι ↦ ?_⟩
  · -- Evaluation at `x` vanishes on the dense range, hence on all of `V*`.
    have hzero : ⇑(NormedSpace.inclusionInDoubleDual ℝ V x) = 0 :=
      h.equalizer (NormedSpace.inclusionInDoubleDual ℝ V x).continuous continuous_zero
        (funext fun y ↦ by simp [hx])
    exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun f ↦ by
      simpa using congrFun hzero f
  · -- Otherwise a nonzero element of `V** = V` annihilates the range, so `ι` sends it to zero.
    intro f
    by_contra hf
    obtain ⟨Φ, hΦ, hΦf⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one
      (S := ι.gelfandDual.range.topologicalClosure) (Submodule.isClosed_topologicalClosure _) hf
    obtain ⟨x, rfl⟩ := hV Φ
    have hx : ι x = 0 := by
      simpa using hΦ _ (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ (ι x)))
    simp [(injective_iff_map_eq_zero ι).1 hι x hx] at hΦf

/-- The composite `ι.gelfandDual ∘ ι : V → V*` is injective exactly when `ι` is: testing
`ι.gelfandDual (ι x)` on `x` returns `‖ι x‖²`. -/
theorem gelfandDual_comp_injective_iff :
    Function.Injective (ι.gelfandDual.comp ι) ↔ Function.Injective ι := by
  refine ⟨fun h ↦ (coe_comp ι.gelfandDual ι ▸ h).of_comp, fun hι ↦ ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ (injective_iff_map_eq_zero ι).1 hι x ?_
  simpa using congr($hx x)

/-- For an injective pivot map on a finite-dimensional normed space, the Gram map
`j.gelfandDual.comp j` is invertible. -/
theorem isInvertible_gelfandDual_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (j : F →L[ℝ] H) (hj : Function.Injective j) :
    (j.gelfandDual.comp j).IsInvertible :=
  isInvertible_of_injective (j.gelfandDual_comp_injective_iff.2 hj)

end ContinuousLinearMap

namespace IsCoercive

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If the shifted form `B' = B + β ⟪ι ·, ι ·⟫` is coercive, then `B` satisfies **Gårding's
inequality** `α ‖v‖² - β ‖ι v‖² ≤ B v v` for some `α > 0`. This is the converse of
`ContinuousLinearMap.isCoercive_add_smul_gelfandDual_comp`. -/
theorem exists_garding {B B' : V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {β : ℝ} (hB : IsCoercive B')
    (hBB' : ∀ v, B' v v = B v v + β * ‖ι v‖ ^ 2) :
    ∃ α, 0 < α ∧ ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ B v v := by
  obtain ⟨α, hα, hcoer⟩ := hB
  refine ⟨α, hα, fun v ↦ ?_⟩
  have h := hcoer v
  rw [hBB'] at h
  rw [sq, ← mul_assoc]
  linarith

end IsCoercive
