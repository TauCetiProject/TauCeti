/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Continuous algebraic operations on `Lᵖ` products for every exponent

For every exponent `p`, including `p < 1` where `PiLp p β` carries no normed structure, the
topology, the additive group and the scalar actions of `PiLp p β` are those of `Π i, β i`. So
`PiLp p β` has continuous addition, negation, subtraction or scalar multiplication (jointly
or for a fixed scalar), and is a topological additive group, as soon as every factor does or is.
The instances are pulled back along `PiLp.homeomorph p β`, or along
`PiLp.continuousLinearEquiv p ℤ β`, a continuous additive
equivalence with `Π i, β i`. Continuous subtraction is checked coordinatewise instead, since
Mathlib has no `ContinuousSub` instance on `Π i, β i`.

All these classes are propositions, so for `1 ≤ p` and normed factors these instances form no
diamond with the ones coming from the normed structure on `PiLp p β`.

Since `PiLp.homeomorph p β` is a homeomorphism, frontiers of sets described through the
underlying function are computed there (`Set.frontier_preimage_ofLp`).

Finally, `PiLp.continuous_sumElim_ofLp` extends the coordinates of a point of `PiLp p` by a fixed
family on a second index type continuously (for instance `w ↦ (1, w)` on Euclidean space), and
`PiLp.continuous_toLp_mul_star` gives continuity of conjugate tensor kernels
`x ↦ WithLp.toLp p (fun i ↦ W₁ x i.1 * star (W₂ x i.2))` from coordinatewise continuity of `W₁`
and `W₂`.
-/

public section

open scoped ENNReal

namespace PiLp

variable {p : ℝ≥0∞} {ι : Type*} {β : ι → Type*} [∀ i, TopologicalSpace (β i)]

section AddCommGroup

variable [∀ i, AddCommGroup (β i)]

/-- For every exponent, a product `PiLp p β` of spaces with continuous addition has continuous
addition. -/
instance instContinuousAdd [∀ i, ContinuousAdd (β i)] : ContinuousAdd (PiLp p β) :=
  (PiLp.continuousLinearEquiv p ℤ β).toHomeomorph.isInducing.continuousAdd
    (PiLp.continuousLinearEquiv p ℤ β)

/-- For every exponent, a product `PiLp p β` of spaces with continuous negation has continuous
negation. -/
instance instContinuousNeg [∀ i, ContinuousNeg (β i)] : ContinuousNeg (PiLp p β) :=
  (PiLp.homeomorph p β).isInducing.continuousNeg fun x ↦ WithLp.ofLp_neg p x

/-- For every exponent, a product `PiLp p β` of spaces with continuous subtraction has continuous
subtraction. -/
instance instContinuousSub [∀ i, ContinuousSub (β i)] : ContinuousSub (PiLp p β) where
  continuous_sub := continuous_induced_rng.2 <| continuous_pi fun i ↦ by
    simpa only [Function.comp_apply, WithLp.ofLp_sub, Pi.sub_apply, Pi.sub_def] using
      ((PiLp.continuous_apply p β i).comp continuous_fst).sub
        ((PiLp.continuous_apply p β i).comp continuous_snd)

/-- For every exponent, a product `PiLp p β` of topological additive groups is a topological
additive group. -/
instance instIsTopologicalAddGroup [∀ i, IsTopologicalAddGroup (β i)] :
    IsTopologicalAddGroup (PiLp p β) :=
  (PiLp.continuousLinearEquiv p ℤ β).toHomeomorph.isInducing.isTopologicalAddGroup
    (PiLp.continuousLinearEquiv p ℤ β)

end AddCommGroup

/-- For every exponent, a product `PiLp p β` of spaces on which `R` acts by continuous maps is a
space on which `R` acts by continuous maps. -/
instance instContinuousConstSMul {R : Type*} [∀ i, SMul R (β i)]
    [∀ i, ContinuousConstSMul R (β i)] : ContinuousConstSMul R (PiLp p β) :=
  (PiLp.homeomorph p β).isInducing.continuousConstSMul id fun {c x} ↦ WithLp.ofLp_smul p c x

/-- For every exponent, scalar multiplication on `PiLp p β` is jointly continuous when it
is jointly continuous on each factor. -/
instance instContinuousSMul {R : Type*} [TopologicalSpace R] [∀ i, SMul R (β i)]
    [∀ i, ContinuousSMul R (β i)] : ContinuousSMul R (PiLp p β) :=
  (PiLp.homeomorph p β).isInducing.continuousSMul continuous_id fun {c x} ↦
    WithLp.ofLp_smul p c x

/-- For every exponent, the frontier of a set of `PiLp p β` given by a condition on the
underlying function is given by the frontier of that condition. -/
theorem _root_.Set.frontier_preimage_ofLp (S : Set (Π i, β i)) :
    frontier (WithLp.ofLp ⁻¹' S : Set (PiLp p β)) = WithLp.ofLp ⁻¹' frontier S := by
  simpa only [← Homeomorph.coe_toEquiv, PiLp.toEquiv_homeomorph, Set.preimage,
    WithLp.equiv_apply] using ((PiLp.homeomorph p β).preimage_frontier S).symm

/-- For every exponent, extending the coordinates of a point of `PiLp p (fun _ : ι ↦ R)` by a fixed
family `f` on a second index type `κ` gives a continuous map to `κ ⊕ ι → R`. For instance, the
homogeneous lift `w ↦ (1, w)` of Euclidean space is continuous. -/
theorem continuous_sumElim_ofLp {κ R : Type*} [TopologicalSpace R] (f : κ → R) :
    Continuous fun x : PiLp p (fun _ : ι ↦ R) ↦ (Sum.elim f x.ofLp : κ ⊕ ι → R) :=
  continuous_pi fun j ↦ by
    rcases j with j | j
    exacts [continuous_const, PiLp.continuous_apply p _ j]

/-- For every exponent, if `W₁` and `W₂` are coordinatewise continuous, then the conjugate tensor
kernel `x ↦ WithLp.toLp p (fun i ↦ W₁ x i.1 * star (W₂ x i.2))` is continuous. -/
theorem continuous_toLp_mul_star {X κ R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [Mul R] [ContinuousMul R] [Star R] [ContinuousStar R] {W₁ : X → ι → R} {W₂ : X → κ → R}
    (hW₁ : ∀ i, Continuous fun x ↦ W₁ x i) (hW₂ : ∀ j, Continuous fun x ↦ W₂ x j) :
    Continuous fun x ↦ (WithLp.toLp p fun i : ι × κ ↦ W₁ x i.1 * star (W₂ x i.2) :
      PiLp p fun _ : ι × κ ↦ R) :=
  (PiLp.continuous_toLp p _).comp <| continuous_pi fun i ↦
    (hW₁ i.1).mul (continuous_star.comp (hW₂ i.2))

end PiLp
