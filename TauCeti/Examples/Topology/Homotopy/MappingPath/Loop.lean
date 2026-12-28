/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.Homotopy.MappingPath.Loop
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic

/-!
# Concatenation of loops on the path fibration of the circle is not an action

The path fibration of the circle over `1` is the mapping-path fibre of the identity of `Circle`
over `1`: the pairs `(x, γ)` of a point `x` and a path `γ` on the unit interval from `x` to `1`,
with the projection to `x`. The loops at `1` act on it by concatenation,
`(x, γ) · ℓ = (x, γ · ℓ)` (`TauCeti.MappingPathFiber.transPath`), but only up to homotopy: the
circle is path connected and has more than one point, so neither the unit law nor associativity
holds (`TauCeti.MappingPathFiber.forall_transPath_refl_eq_iff`,
`TauCeti.MappingPathFiber.forall_transPath_transPath_eq_iff`). The two bracketings of
`(x, γ) · ℓ · δ` differ by a reparametrization of the unit interval.

The Moore-path model of the same fibre, `TauCeti.MooreReplacement.Fiber`, has Moore paths of any
duration, and concatenation adds durations; the Moore loops act on it strictly
(`TauCeti.MooreReplacement.Fiber.act_one`, `TauCeti.MooreReplacement.Fiber.act_mul`). The
comparison of the two actions therefore holds only up to the specified homotopies of
`TauCeti.Topology.PathSpace.Moore.Replacement.MappingPathFiber`.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapters I.7 and III.2.
-/

open TauCeti

/-- Concatenation of loops onto the path fibration of the circle is neither unital nor
associative. The fibre is nonempty, as it contains the constant path at `1`, and `1` is not alone in
its path component, which contains `-1 = exp (π i)`. -/
example :
    (¬ ∀ q : MappingPathFiber (ContinuousMap.id Circle) 1,
      MappingPathFiber.transPath _ _ _ (q, Path.refl 1) = q) ∧
    ¬ ∀ (q : MappingPathFiber (ContinuousMap.id Circle) 1) (ℓ δ : Path (1 : Circle) 1),
      MappingPathFiber.transPath _ _ _ (MappingPathFiber.transPath _ _ _ (q, ℓ), δ) =
        MappingPathFiber.transPath _ _ _ (q, ℓ.trans δ) := by
  have hne : Nonempty (MappingPathFiber (ContinuousMap.id Circle) 1) :=
    ⟨⟨(1, ContinuousMap.const _ 1), rfl, rfl⟩⟩
  have hk : pathComponent (1 : Circle) ≠ {1} := fun h ↦ by
    have hz : Circle.exp Real.pi ∈ pathComponent (1 : Circle) := PathConnectedSpace.joined _ _
    rw [h, Set.mem_singleton_iff] at hz
    have := congrArg (fun z : Circle ↦ (z : ℂ)) hz
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at this
  rw [MappingPathFiber.forall_transPath_refl_eq_iff,
    MappingPathFiber.forall_transPath_transPath_eq_iff, not_or, not_isEmpty_iff]
  exact ⟨⟨hne, hk⟩, hne, hk⟩

/-- The Moore loops act strictly on the Moore model of the same fibre: the loop of duration zero
acts as the identity. -/
example (x : MooreReplacement.Fiber (ContinuousMap.id Circle) 1) : x.act 1 = x :=
  MooreReplacement.Fiber.act_one x

/-- The Moore loops act strictly on the Moore model of the same fibre: acting by a product is
acting by its factors in turn. -/
example (x : MooreReplacement.Fiber (ContinuousMap.id Circle) 1)
    (ω ω' : MooreLoopSpace Circle 1) : x.act (ω * ω') = (x.act ω).act ω' :=
  MooreReplacement.Fiber.act_mul x ω ω'
