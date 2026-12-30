/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Continuity and bounds for the values of characters over a splitting algebra

Let `T = Spec H` be an affine group over `k` which becomes diagonalizable over `L`, and let `X` be
the group of its characters over `L`. Assume that `L` has no zero divisors and that `L ⊗[k] H` is
torsion-free over `L`. Then the points of `T` with values in an `L`-algebra `A` correspond to the
homomorphisms `X →* Aˣ` (`TauCeti.MultiplicativeType.splitPointsMulEquiv`). This file shows that the
value of a character at a point depends continuously on the point, and that bounds for the values of
all characters give bounds for the values of every function on `T`.

## Main results

* `TauCeti.MultiplicativeType.continuous_splitPointsMulEquiv_apply`: the value of a character at a
  point is continuous in the point.
* `TauCeti.MultiplicativeType.exists_forall_valuation_apply_le`: every function on `Spec H` has
  bounded valuation on the points at which all characters have valuation at most `1`.
-/

public section

open TensorProduct WithConv
open scoped TauCeti.PointTopology

namespace TauCeti.MultiplicativeType

variable {k L H : Type*} [CommSemiring k] [CommRing L] [NoZeroDivisors L] [Algebra k L]
  [CommSemiring H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  (A : Type*) [CommSemiring A] [Algebra L A] [Algebra k A] [IsScalarTower k L A]
  (hsplit : SplitsOver k L H)

/-- The homomorphism attached to a point `b` sends a character over `L` to its value at the point of
the scalar extension `L ⊗[k] H` given by `b`. -/
theorem splitPointsMulEquiv_apply (b : WithConv (H →ₐ[k] A)) (χ : CharacterGroup k L H) :
    splitPointsMulEquiv A hsplit b χ =
      χ.characterValue A (AlgHom.baseChangePointsMulEquiv (K := L) b) :=
  Units.ext <| by
    rw [val_splitPointsMulEquiv_apply, GroupLike.val_characterValue,
      AlgHom.baseChangePointsMulEquiv_apply_ofConv]

/-- The value at a character over `L` of the homomorphism attached to a point is continuous in the
point. -/
theorem continuous_splitPointsMulEquiv_apply [TopologicalSpace A] [IsTopologicalSemiring A]
    (χ : CharacterGroup k L H) :
    Continuous fun b : WithConv (H →ₐ[k] A) ↦ splitPointsMulEquiv A hsplit b χ := by
  simp only [splitPointsMulEquiv_apply, ← PointTopology.baseChangePointsContinuousMulEquiv_apply]
  exact (χ.continuous_characterValue).comp
    (PointTopology.baseChangePointsContinuousMulEquiv (K := L)).continuous

/-- For a valuation `v` of `A`, the values `v (f(b))` of a function `f` on `Spec H` are bounded on
the set of points `b` at which every character `χ` over `L` satisfies `v (χ(b)) ≤ 1`. -/
theorem exists_forall_valuation_apply_le {A Γ₀ : Type*} [CommRing A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation A Γ₀) (f : H) :
    ∃ γ : Γ₀, ∀ b : WithConv (H →ₐ[k] A),
      (∀ χ : CharacterGroup k L H, v (splitPointsMulEquiv A hsplit b χ) ≤ 1) →
        v (b.ofConv f) ≤ γ := by
  -- Bound the values of every element of `L ⊗[k] H`, by induction on its expansion in characters.
  suffices h : ∀ z ∈ Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))),
      ∃ γ : Γ₀, ∀ b : WithConv (H →ₐ[k] A),
        (∀ χ : CharacterGroup k L H, v (splitPointsMulEquiv A hsplit b χ) ≤ 1) →
          v (AlgHom.liftEquiv k L H A b.ofConv z) ≤ γ by
    simpa using h (1 ⊗ₜ f) (hsplit ▸ Submodule.mem_top)
  intro z hz
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨χ, rfl⟩ := hx
    exact ⟨1, fun b hb ↦ by simpa using hb χ⟩
  | zero => exact ⟨0, fun b _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨γ, hγ⟩ := hx
    obtain ⟨δ, hδ⟩ := hy
    exact ⟨max γ δ, fun b hb ↦ by
      rw [map_add]
      exact (v.map_add _ _).trans (max_le_max (hγ b hb) (hδ b hb))⟩
  | smul c x _ hx =>
    obtain ⟨γ, hγ⟩ := hx
    exact ⟨v (algebraMap L A c) * γ, fun b hb ↦ by
      rw [map_smul, Algebra.smul_def, map_mul]
      gcongr
      exact hγ b hb⟩

end TauCeti.MultiplicativeType
