/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.Analysis.Complex.Circle.SmoothCharacter
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Smooth additive characters of a local field

Let `F` be a nonarchimedean local field with residue field of order `q`, a power of the prime `p`.
The values of a smooth additive character `ψ` of `F` have `p`-power order, because `p ^ n * x` tends
to `0`. An element `ζ` of `p`-power order of a commutative ring `A` is `1` modulo every maximal
ideal that contains `p`. So if `ψ x - 1` is a unit in `A` for some `x`, then `p` and `q` are units
in `A`. In particular, over a field of characteristic `p` every smooth additive character of `F` is
trivial.

The additive group of `F` is the union of its closed balls, which are compact subgroups. So a smooth
additive character of `F` with values in `ℂˣ` comes from a continuous one with values in the unit
circle.

## Main results

* `TauCeti.iSup_toSubgroup_leAddSubgroup`: the closed balls of a valuation exhaust the additive
  group of the ring.
* `TauCeti.IsSmoothCharacter.exists_continuous_circleToUnits_compAddChar_eq`: a smooth additive
  character `F → ℂˣ` comes from a continuous character with values in the unit circle.
* `TauCeti.IsSmoothCharacter.isUnit_natCard_residueField`: `q` is a unit in `A` if `ψ x - 1` is.
-/

public section

open Filter Topology
open scoped ValuativeRel

namespace TauCeti

/-- The closed balls `{x | v x ≤ γ}` of a valuation `v` exhaust the additive group of the ring, here
written multiplicatively. -/
theorem iSup_toSubgroup_leAddSubgroup {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) :
    ⨆ γ, AddSubgroup.toSubgroup (v.leAddSubgroup γ) = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun x ↦ Subgroup.mem_iSup_of_mem (v x.toAdd) (by simp)

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type*} [CommRing A]

/-- Let `ψ` be a smooth additive character of a nonarchimedean local field `F` with values in the
units of a commutative ring `A`. If `ψ x - 1` is a unit in `A` for some `x`, then so is the order of
the residue field of `F`. -/
theorem IsSmoothCharacter.isUnit_natCard_residueField {ψ : AddChar F Aˣ}
    (hψ : IsSmoothCharacter ψ.toMonoidHom) {x : F} (hx : IsUnit ((ψ x : A) - 1)) :
    IsUnit (Nat.card 𝓀[F] : A) := by
  rw [FiniteField.isUnit_natCast_natCard_iff]
  set p := ringChar 𝓀[F]
  have hpp : p.Prime := CharP.char_prime_of_ne_zero 𝓀[F] (CharP.char_ne_zero_of_finite 𝓀[F] p)
  -- Since `p ^ n * x` tends to `0`, the value `ψ x` has order a power of `p`.
  have hv : ValuativeRel.valuation F (p : F) < 1 := by
    have h : (p : 𝒪[F]) ∈ 𝓂[F] := IsLocalRing.natCast_ringChar_mem_maximalIdeal 𝒪[F]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one] at h
    simpa using h
  have ht : Tendsto (fun n : ℕ ↦ (p : F) ^ n * x) atTop (𝓝 0) := by
    simpa using (isTopologicallyNilpotent_of_valuation_lt_one hv).mul_const x
  have hker : ∀ᶠ y in 𝓝 (0 : F), ψ y = 1 :=
    (isSmoothCharacter_iff.1 hψ).mem_nhds (one_mem ψ.toMonoidHom.ker)
  obtain ⟨n, hn⟩ := (ht.eventually hker).exists
  have hpow : (ψ x : A) ^ p ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow, hn,
      Units.val_one]
  exact isUnit_of_dvd_unit (hpp.dvd_sub_one_pow_of_pow_eq_one hpow) (hx.pow (p ^ n))

/-- A smooth character of a nonarchimedean local field `F` with values in `ℂˣ` comes from a
continuous character with values in the unit circle. -/
theorem IsSmoothCharacter.exists_continuous_circleToUnits_compAddChar_eq {φ : AddChar F ℂˣ}
    (hφ : IsSmoothCharacter φ.toMonoidHom) :
    ∃ ψ : AddChar F Circle, Continuous ψ ∧ Circle.toUnits.compAddChar ψ = φ := by
  -- `AddSubgroup.toSubgroup` keeps the underlying set, and `Multiplicative F` has the topology of
  -- `F`, so the balls are compact in `Multiplicative F` by definition.
  obtain ⟨φ', hφ', he⟩ := hφ.exists_continuous_toUnits_comp_eq
    (K := fun γ ↦ AddSubgroup.toSubgroup ((ValuativeRel.valuation F).leAddSubgroup γ))
    (isCompact_leAddSubgroup F) (iSup_toSubgroup_leAddSubgroup _)
  refine ⟨AddChar.toMonoidHomEquiv.symm φ', ?_, DFunLike.ext _ _ fun x ↦ ?_⟩
  · simpa only [AddChar.coe_toMonoidHomEquiv_symm] using hφ'.comp continuous_ofAdd
  · simpa using DFunLike.congr_fun he (.ofAdd x)

end TauCeti
