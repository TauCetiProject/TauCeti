/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.DirectionalDerivative
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct

import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.Analysis.Convex.LocalUpperBound
import TauCeti.Topology.Instances.EReal

/-!
# The max formula

Let `f : E → EReal` have convex real epigraph on a real topological vector space `E` (addition and
scalar multiplication continuous), and let `f x ≠ ⊥` and `f` be bounded above by a real number near
`x`, for instance because `f` is finite and continuous at `x`. Then the directional derivative
`d ↦ dirDeriv f x d` is a real-valued sublinear function bounded above near `0`, and for every
direction `d` it is the largest value `u d` over the continuous linear subgradients `u` of `f` at
`x`: the *max formula*. The supremum is attained by a Hahn–Banach extension of
`t • d ↦ t * dirDeriv f x d` dominated by `dirDeriv f x`.

In finite dimension a convex function is bounded above by a real number near every interior point
of its effective domain, so the max formula holds at every such point where `f` is not `⊥`. On a
finite-dimensional inner product space it is restated for the inner product, through the
correspondence of `TauCeti.Analysis.Convex.Subdifferential.InnerProduct` between the subgradients
for the evaluation pairing and those for `innerₗ E`.

## Main results

* `TauCeti.isGreatest_dirDeriv_of_eventually_le`: the max formula under a local upper bound.
* `TauCeti.isGreatest_dirDeriv`: the max formula at a point of continuity where `f` is finite.
* `TauCeti.isGreatest_dirDeriv_of_mem_interior`: the max formula at an interior point of the
  domain in finite dimension, for the evaluation pairing.
* `TauCeti.isGreatest_dirDeriv_innerₗ_of_mem_interior`: the max formula at an interior point of
  the domain in finite dimension, for the inner product.

## References

* J. M. Borwein and J. D. Vanderwerff, *Convex Functions*, Cambridge University Press, 2010,
  Theorem 4.1.10, p. 131.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Theorem 17.18, p. 296.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed.,
  Springer, 2006, Theorem 3.1.8, p. 36.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {E : Type*} {f : E → EReal} {x : E}

section TopologicalVectorSpace

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- A real vector space with continuous addition and scalar multiplication is a topological
additive group: negation is scalar multiplication by `-1`. -/
local instance : IsTopologicalAddGroup E := { toContinuousNeg := .of_continuousConstSMul ℝ E }

/-- **The max formula under a local upper bound.** Let `f : E → EReal` have convex real epigraph
on a real topological vector space, with `f x ≠ ⊥` and `f` bounded above by a real number near
`x`. Then for every direction `d`, the directional derivative `dirDeriv f x d` is the greatest
value of `u d` over the continuous linear subgradients `u` of `f` at `x`. -/
theorem isGreatest_dirDeriv_of_eventually_le (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hxb : f x ≠ ⊥) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) (d : E) :
    IsGreatest ((fun u : StrongDual ℝ E => (u d : EReal)) ''
      subdifferential (topDualPairing ℝ E).flip f x) (dirDeriv f x d) := by
  have hint : x ∈ interior {y | f y ≠ ⊤} := mem_interior_iff_mem_nhds.2 <|
    hM.mono fun _ h ↦ ne_top_of_le_ne_top (EReal.coe_ne_top M) h
  have hx : f x ≠ ⊤ := interior_subset hint
  have hfin (v : E) : dirDeriv f x v = ((dirDeriv f x v).toReal : EReal) :=
    (EReal.coe_toReal (dirDeriv_ne_top_of_mem_interior hxb hint v)
      (hf.dirDeriv_ne_bot_of_mem_interior hxb hint v)).symm
  -- The directional derivative is a real sublinear function, bounded above near `0`.
  have hhom (c : ℝ) (hc : 0 < c) (v : E) :
      (dirDeriv f x (c • v)).toReal = c * (dirDeriv f x v).toReal := by
    rw [dirDeriv_smul_of_pos hc, EReal.toReal_mul, EReal.toReal_coe]
  have hadd (v w : E) :
      (dirDeriv f x (v + w)).toReal ≤ (dirDeriv f x v).toReal + (dirDeriv f x w).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← hfin, ← hfin, ← hfin]
    exact hf.dirDeriv_add_le_of_mem_interior hint v w
  have hnear : ∀ᶠ v in 𝓝 (0 : E), (dirDeriv f x v).toReal ≤ M - (f x).toReal := by
    have hs : Tendsto (fun v : E ↦ x + v) (𝓝 0) (𝓝 x) :=
      (continuous_const.add continuous_id).tendsto' 0 x (add_zero x)
    filter_upwards [hs.eventually hM] with v hv
    rw [← EReal.coe_le_coe_iff, ← hfin, EReal.coe_sub, EReal.coe_toReal hx hxb]
    exact dirDeriv_le_sub.trans (EReal.sub_le_sub hv le_rfl)
  obtain ⟨u, hu_le, hu_d⟩ :=
    exists_continuousLinearMap_le_sublinear_apply_eq _ hhom hadd hnear d
  refine ⟨⟨u, (mem_subdifferential_iff_forall_le_dirDeriv _).2 fun v ↦ ?_, ?_⟩, ?_⟩
  · rw [LinearMap.flip_apply, topDualPairing_apply, hfin]
    exact EReal.coe_le_coe_iff.2 (hu_le v)
  · dsimp only
    rw [hu_d, ← hfin]
  · rintro _ ⟨w, hw, rfl⟩
    simpa only [LinearMap.flip_apply, topDualPairing_apply] using
      (mem_subdifferential_iff_forall_le_dirDeriv _).1 hw d

/-- **The max formula.** Let `f : E → EReal` have convex real epigraph on a real topological
vector space, and let `f` be finite and continuous at `x`. Then for every direction `d`, the
directional derivative `dirDeriv f x d` is the greatest value of `u d` over the continuous linear
subgradients `u` of `f` at `x`; in particular the subdifferential is nonempty. -/
theorem isGreatest_dirDeriv (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hxb : f x ≠ ⊥)
    (hx : f x ≠ ⊤) (hc : ContinuousAt f x) (d : E) :
    IsGreatest ((fun u : StrongDual ℝ E => (u d : EReal)) ''
      subdifferential (topDualPairing ℝ E).flip f x) (dirDeriv f x d) := by
  obtain ⟨M, hM⟩ := hc.exists_eventually_le_real_of_ne_top hx
  exact isGreatest_dirDeriv_of_eventually_le hf hxb hM d

end TopologicalVectorSpace

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The max formula at an interior point of the domain.** Let `f : E → EReal` have convex real
epigraph on a finite-dimensional real normed space, and let `x` be an interior point of its
effective domain with `f x ≠ ⊥`. Then for every direction `d`, the directional derivative
`dirDeriv f x d` is the greatest value of `u d` over the continuous linear subgradients `u` of `f`
at `x`; in particular the subdifferential is nonempty. -/
theorem isGreatest_dirDeriv_of_mem_interior (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hxb : f x ≠ ⊥) (hx : x ∈ interior {x | f x ≠ ⊤}) (d : E) :
    IsGreatest ((fun u : StrongDual ℝ E => (u d : EReal)) ''
      subdifferential (topDualPairing ℝ E).flip f x) (dirDeriv f x d) :=
  let ⟨_, hM⟩ := hf.exists_eventually_le_real_of_mem_interior hx
  isGreatest_dirDeriv_of_eventually_le hf hxb hM d

end Normed

section InnerProduct

open InnerProductSpace RealInnerProductSpace

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The max formula at an interior point of the domain, for the inner product.** Let
`f : E → EReal` have convex real epigraph on a finite-dimensional real inner product space, and let
`x` be an interior point of its effective domain with `f x ≠ ⊥`. Then for every direction `d`, the
directional derivative `dirDeriv f x d` is the greatest value of `⟪d, y⟫` over the subgradients `y`
of `f` at `x` for the inner product. -/
theorem isGreatest_dirDeriv_innerₗ_of_mem_interior (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hxb : f x ≠ ⊥) (hx : x ∈ interior {x | f x ≠ ⊤}) (d : E) :
    IsGreatest ((fun y : E => (⟪d, y⟫ : EReal)) '' subdifferential (innerₗ E) f x)
      (dirDeriv f x d) := by
  have h := isGreatest_dirDeriv_of_mem_interior hf hxb hx d
  rw [subdifferential_topDualPairing_flip_eq_image_toDual, image_image] at h
  simpa only [toDual_apply_apply, real_inner_comm] using h

end InnerProduct

end TauCeti
