/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.Algebra.Module.GradedModule.SignTwist
import TauCeti.Algebra.Lie.OfAssociative

/-!
# Commutators of homogeneous endomorphisms

Let `V` be a graded module. This file computes two commutators of endomorphisms of `V`.

* If `H` acts on each graded piece by a scalar that is additive in the degree, for instance as a
  Cartan operator does on weight spaces, then a homogeneous endomorphism is an eigenvector of the
  commutator with `H`.
* If the signs of two homogeneous endomorphisms `T` and `U` are changed on each graded piece, and
  `T U` and `U T` get the same sign in degree `μ`, then in this degree the commutator gets this
  sign.

The Lie algebra of all homogeneous endomorphisms is not defined here. For graded Lie algebras see
`TauCeti.Algebra.Lie.Graded.Subalgebra`.

## Main results

* `LinearMap.IsHomogeneous.lie_eq_smul`: `[H, T] = p(ν) T` for `T` of degree `ν`.
* `LinearMap.IsHomogeneous.lie_signTwist_apply`: the commutator of two homogeneous endomorphisms
  with signs.
-/

public section

open _root_.Module TauCeti

namespace LinearMap.IsHomogeneous

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K Q V : Type*} [DecidableEq Q] [AddCommGroup V]

/-- If `H` is multiplication by `p(μ)` on the piece of degree `μ`, for an additive map `p` to a ring
`S` that acts on `V`, and `T` is homogeneous of degree `ν`, then `[H, T] = p(ν) T`. The ring `S` can
be `ℤ`, or `K` itself if `K` is commutative. -/
theorem lie_eq_smul {S : Type*} [Semiring K] [Module K V] [AddZeroClass Q] [Ring S] [Module S V]
    [SMulCommClass K S V] [LinearMap.CompatibleSMul V V S K] {G : InternalGrading K V Q}
    {p : Q →+ S} {H T : End K V} {ν : Q} (hT : LinearMap.IsHomogeneous T G.piece G.piece ν)
    (hH : ∀ μ, ∀ x ∈ G.piece μ, H x = p μ • x) : ⁅H, T⁆ = p ν • T :=
  G.linearMap_ext fun μ x hx => by
    rw [End.commutator_apply, hH _ _ (hT.map_mem hx), hH μ x hx, T.map_smul_of_tower, ← sub_smul,
      map_add, add_sub_cancel_left, LinearMap.smul_apply]

/-- Let `T` and `U` be homogeneous of degrees `a` and `b`. If `T U` and `U T` get the same sign
`t(μ) s(μ + b) = s(μ) t(μ + a)` in degree `μ`, then on this piece the commutator of `T` with the
signs `s` and `U` with the signs `t` is this sign times the commutator of `T` and `U`. -/
theorem lie_signTwist_apply [Ring K] [Module K V] [Add Q] {G : InternalGrading K V Q}
    {T U : End K V} {a b : Q} (hT : LinearMap.IsHomogeneous T G.piece G.piece a)
    (hU : LinearMap.IsHomogeneous U G.piece G.piece b) {s t : Q → ℤˣ} {μ : Q}
    (hs : t μ * s (μ + b) = s μ * t (μ + a)) {x : V} (hx : x ∈ G.piece μ) :
    ⁅G.signTwist s T, G.signTwist t U⁆ x = (t μ * s (μ + b)) • ⁅T, U⁆ x := by
  simp only [End.commutator_apply, G.signTwist_apply_of_mem _ _ hx, LinearMap.map_smul_of_tower,
    G.signTwist_apply_of_mem _ _ (hT.map_mem hx), G.signTwist_apply_of_mem _ _ (hU.map_mem hx),
    smul_smul, smul_sub]
  rw [hs]

end LinearMap.IsHomogeneous
