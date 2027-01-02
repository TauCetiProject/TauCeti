/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Tangent.Vector
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.WeylPoint
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Tangent.Criteria
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints

/-!
# The coroot and the reflection of an `sl₂`-triple of weight vectors

Let `G` be an affine group of finite type over a field `k` of characteristic zero, and let
`D(X) → G` be a homomorphism from a diagonalizable group, where `X` is the group of characters.
Let `(h, x, y)` be an `sl₂`-triple in `Lie G` such that `x` has weight `α`, `y` has weight `-α`, and
`h` is the tangent vector of `D(X)` that differentiates each character `χ` to `c χ`.

If `D(X)` is a closed subgroup, then the numbers `c χ` are integers: `c` comes from a cocharacter
`β` of `D(X)` with `⟨α, β⟩ = 2`, which is the restriction of the homomorphism `SL₂ → G` of the
triple to the diagonal torus. If `X` is free, then the Weyl element of the triple, the image of
`[[0, -1], [1, 0]]`, normalizes the torus `D(X)` and acts on its characters as the reflection
`χ ↦ χ - ⟨χ, β⟩ α`. All these objects are defined over `k`, which need not be algebraically closed.

## Main results

* `IsSl2Triple.exists_cocharacter_eq_cocharacter`: the coroot of the triple.
* `IsSl2Triple.conjugatesBy_weylPoint`: the Weyl element of the triple acts as the reflection.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 21.b and Theorem 21.11.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., §13.18.
-/

public section

open Module TauCeti

universe u

namespace IsSl2Triple

variable {k H : Type u} {X : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup X] {π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)}
  {α : X} {x y : Dual k (Bialgebra.CotangentSpace k H)}

/-- **The coroot of an `sl₂`-triple.** Let `(h, x, y)` be an `sl₂`-triple in which `h` is tangent to
a closed diagonalizable subgroup `D(X)` and `x` is a vector of weight `α`. Then the cocharacter of
the triple is a cocharacter `β` of `D(X)` with `⟨α, β⟩ = 2`, and `h` is its tangent vector. -/
theorem exists_cocharacter_eq_cocharacter (hπ : Function.Surjective π) {c : X →ₗ[ℤ] k}
    {f : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (t : IsSl2Triple (Derivation.cotangentLinearEquiv (B := k) (BialgHom.tangentVector π c))
      (Derivation.cotangentLinearEquiv (B := k) x) f)
    (hx : x ∈ Derivation.adjointWeightSpace π (.ofAdd α)) :
    ∃ β : X →ₗ[ℤ] ℤ, β α = 2 ∧ c = Algebra.linearMap ℤ k ∘ₗ β ∧
      π.cocharacter β.toAddMonoidHom.toMultiplicative = t.cocharacter := by
  obtain ⟨β, hβ, rfl⟩ := BialgHom.exists_cocharacter_eq_of_cotangentLinearEquiv_tangentVector_eq hπ
    (l := t.cocharacter) t.derivationComp_cocharacter_unit.symm
  refine ⟨β, ?_, rfl, hβ⟩
  have h := t.eq_two_of_lie_h_e_eq_smul (BialgHom.lie_cotangentLinearEquiv_tangentVector _ _ hx)
  rw [LinearMap.comp_apply, Algebra.linearMap_apply, eq_intCast] at h
  exact_mod_cast h

attribute [local instance] Derivation.adjointComodule in
/-- **The reflection of an `sl₂`-triple.** Let `(h, x, y)` be an `sl₂`-triple in which `h` is the
tangent vector of a cocharacter `β` of a torus `D(X) → G`, and `x` and `y` are vectors of weights
`α` and `-α` with `⟨α, β⟩ = 2`. Then the Weyl element of the triple acts on the characters of the
torus as the reflection `χ ↦ χ - ⟨χ, β⟩ α`. -/
theorem conjugatesBy_weylPoint [Module.Free ℤ X] {β : X →ₗ[ℤ] ℤ}
    (hβ : β α = 2)
    (t : IsSl2Triple (Derivation.cotangentLinearEquiv (B := k)
      (BialgHom.tangentVector π (Algebra.linearMap ℤ k ∘ₗ β)))
      (Derivation.cotangentLinearEquiv (B := k) x) (Derivation.cotangentLinearEquiv (B := k) y))
    (hx : x ∈ Derivation.adjointWeightSpace π (.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace π (.ofAdd (-α))) :
    π.ConjugatesBy t.weylPoint (reflection hβ).toAddEquiv.toAddMonoidHom.toMultiplicative := by
  have : Module.IsTorsionFree ℤ H := .trans_faithfulSMul ℤ k H
  refine BialgHom.conjugatesBy_iff_forall_basePointsRepresentation_tangentVector.mpr fun c ↦ ?_
  apply (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).injective
  rw [Derivation.cotangentLinearEquiv_basePointsRepresentation]
  -- Write `c` as the sum of a multiple of `β` and a map that vanishes on `α`. The tangent vector of
  -- the latter commutes with the triple.
  set b : X →ₗ[ℤ] k := Algebra.linearMap ℤ k ∘ₗ β with hb
  have hbα : b α = 2 := by simp [hb, hβ]
  set c₀ := c - (c α / 2) • b with hc₀
  have hc₀α : c₀ α = 0 := by simp [hc₀, hbα]
  have h₀ : Derivation.adjointRepresentation k H k t.weylPoint
      (Derivation.cotangentLinearEquiv (B := k) (BialgHom.tangentVector π c₀)) =
        Derivation.cotangentLinearEquiv (B := k) (BialgHom.tangentVector π c₀) := by
    rw [weylPoint_def]
    refine t.adjointRepresentation_mapDomain_sl2CoordinateMap_eq_self ?_ ?_ _
    · rw [BialgHom.lie_cotangentLinearEquiv_tangentVector _ _ hx, hc₀α, ← map_smul,
        zero_smul, map_zero]
    · rw [BialgHom.lie_cotangentLinearEquiv_tangentVector _ _ hy, map_neg, hc₀α, neg_zero,
        ← map_smul, zero_smul, map_zero]
  have h₁ : Derivation.adjointRepresentation k H k t.weylPoint
      (Derivation.cotangentLinearEquiv (B := k) (BialgHom.tangentVector π ((c α / 2) • b))) =
        -Derivation.cotangentLinearEquiv (B := k) (BialgHom.tangentVector π ((c α / 2) • b)) := by
    rw [map_smul, map_smul, map_smul, t.adjointRepresentation_weylPoint_h, smul_neg]
  have hc : c = c₀ + (c α / 2) • b := by rw [hc₀, sub_add_cancel]
  have hs : c ∘ₗ (reflection hβ).toAddEquiv.toAddMonoidHom.toIntLinearMap =
      c₀ - (c α / 2) • b := by
    ext χ
    have hr : (c ∘ₗ (reflection hβ).toAddEquiv.toAddMonoidHom.toIntLinearMap) χ =
        c χ - β χ * c α := by simp [reflection_apply]
    have hv : (c₀ - (c α / 2) • b) χ = c χ - c α / 2 * β χ - c α / 2 * β χ := by simp [hc₀, hb]
    rw [hr, hv]
    ring
  rw [hs]
  clear_value c₀
  conv_lhs => rw [hc]
  simp only [sub_eq_add_neg, map_add, map_neg, h₀, h₁]

end IsSl2Triple
