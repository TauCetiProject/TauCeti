/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.TameGroup
public import TauCeti.NumberTheory.LocalField.Tame.Quotient
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod

/-!
# The discrete tame group in the tame quotient of a local field

Let `K` be a nonarchimedean local field with residue field of order `q`. Let `σ` be an arithmetic
Frobenius lift, and let `τ` be an element of inertia whose tame character topologically generates
`ℤ̂^{(p')}(1)`. In the tame quotient `G_K^t` they satisfy the Iwasawa relation `σ τ σ⁻¹ = τ ^ q`.
This file proves that they satisfy no other relation: the abstract subgroup of `G_K^t` that they
generate is the group `TauCeti.TameGroup q ≅ ℤ[1/q] ⋊ ℤ`. It is dense in `G_K^t`.

This is the first step in the discretization of the Weil group, which replaces the tame quotient by
this finitely presented group.

## Main results

* `TauCeti.IsArithFrobeniusLift.tameGroupLift_injective`: the homomorphism from the tame group to
  `G_K^t` given by `σ` and `τ` is injective.
* `TauCeti.IsArithFrobeniusLift.denseRange_tameGroupLift`: it has dense image.
* `TauCeti.not_isOfFinOrder_inertiaTameCharacter`: a topological generator of `ℤ̂^{(p')}(1)` has
  infinite order.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.2 and §2.1.
* K. Iwasawa, *On Galois groups of local fields*, Trans. Amer. Math. Soc. 80 (1955).
-/

public section

open ValuativeRel

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A topological generator of `ℤ̂^{(p')}(1)` has infinite order. -/
theorem not_isOfFinOrder_inertiaTameCharacter {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤) :
    ¬ IsOfFinOrder (inertiaTameCharacter K τ) := fun h ↦ by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have hp := CharP.prime_ringChar 𝓀[K]
  -- The `n`-th power map is trivial on a dense subgroup, so it is trivial.
  have hall (x : PrimeToPTateModule (ringChar 𝓀[K]) (AlgebraicClosure K)) : x ^ n = 1 := by
    have hx : x ∈ (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure := hτ ▸ trivial
    refine closure_minimal ?_ (isClosed_eq (continuous_pow n) continuous_const) hx
    rintro _ ⟨k, rfl⟩
    change (_ ^ k) ^ n = 1
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hpow, one_zpow]
  -- A primitive root of unity of order `m = p * n + 1` contradicts this.
  let m : {m : ℕ // m ≠ 0 ∧ m.Coprime (ringChar 𝓀[K])} :=
    ⟨ringChar 𝓀[K] * n + 1, Nat.succ_ne_zero _, by simp⟩
  have : NeZero ((m : ℕ) : K) := ⟨natCast_ne_zero_of_isUnit
    (IsLocalRing.isUnit_natCast_iff_not_dvd.2 (hp.coprime_iff_not_dvd.1 m.property.2.symm))⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) m
  obtain ⟨ρ, hρ⟩ := proj_inertiaTameCharacter_surjective K m hζ.toRootsOfUnity
  have hζn : ζ ^ n = 1 := by
    have := congrArg (fun x ↦ ((PrimeToPTateModule.proj m x : (AlgebraicClosure K)ˣ) :
      AlgebraicClosure K)) (hall (inertiaTameCharacter K ρ))
    simpa [hρ] using this
  have hle : ringChar 𝓀[K] * n + 1 ≤ n := Nat.le_of_dvd hn (hζ.dvd_of_pow_eq_one _ hζn)
  exact absurd hle (by nlinarith [hp.one_lt])

namespace IsArithFrobeniusLift

variable {σ : Field.absoluteGaloisGroup K} {τ : inertiaSubgroup K}

/-- **The discrete tame group.** The classes of an arithmetic Frobenius lift `σ` and of a
topological generator `τ` of tame inertia satisfy no relation other than the consequences of
`σ τ σ⁻¹ = τ ^ q`: the homomorphism from the tame group to the tame quotient is injective. -/
theorem tameGroupLift_injective (hσ : IsArithFrobeniusLift K σ)
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤) :
    Function.Injective
      (TameGroup.lift (hσ.toTameQuotient_mul_toTameQuotient_mul_inv τ.property)) := by
  refine TameGroup.injective_of_not_isOfFinOrder ?_ fun n hn ↦ ?_
  · rw [TameGroup.lift_τ, ← tameInertiaHom_inertiaTameCharacter]
    exact fun h ↦ not_isOfFinOrder_inertiaTameCharacter hτ
      ((Function.Injective.isOfFinOrder_iff (f := (tameInertiaHom K).toMonoidHom)
        (tameInertiaHom_injective K)).1 h)
  · -- The unramified coordinate of a power of `σ` is its exponent, and that of `τ` is zero.
    obtain ⟨k, hk⟩ := hn
    have := congrArg (tameQuotientToZHat K) hk
    simp only [TameGroup.lift_τ, TameGroup.lift_arithFrob, map_zpow, hσ.tameQuotientToZHat_eq_gen,
      ← tameInertiaHom_inertiaTameCharacter, tameQuotientToZHat_tameInertiaHom, one_zpow] at this
    refine Multiplicative.ofAdd.injective (zHat.ofInt_injective ?_)
    rw [zHat.ofInt_ofAdd, ← this, ofAdd_zero, map_one]

/-- The discrete tame group is dense in the tame quotient. -/
theorem denseRange_tameGroupLift (hσ : IsArithFrobeniusLift K σ)
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤) :
    DenseRange (TameGroup.lift (hσ.toTameQuotient_mul_toTameQuotient_mul_inv τ.property)) := by
  have h := hσ.topologicalClosure_closure_tameQuotient_eq_top hτ
  rw [← toTameQuotient_apply, ← toTameQuotient_apply, Set.pair_comm] at h
  refine dense_iff_closure_eq.2 ?_
  rw [← MonoidHom.coe_range, TameGroup.range_eq_closure, TameGroup.lift_τ,
    TameGroup.lift_arithFrob]
  exact congrArg SetLike.coe h

end IsArithFrobeniusLift

end TauCeti
