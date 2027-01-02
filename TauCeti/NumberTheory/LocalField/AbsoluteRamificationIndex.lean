/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.RingTheory.Valuation.ValuativeRel.Basic
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.InertiaDegree
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# The absolute ramification index of a mixed-characteristic local field

Let `p` be prime and let `K` be a nonarchimedean local field carrying the structure of a finite
compatible extension of `ℚ_[p]`. This file defines the absolute ramification index

`TauCeti.absoluteRamificationIndex K p = e(K/ℚ_[p])`.

For a compatible extension, its characteristic calculation identifies it with the normalized
valuation of `p` in `K`. Consequently the index of `ℚ_[p]` itself is one, and in a tower over
`ℚ_[p]` the absolute index is multiplied by the relative ramification index.

The definition is confined to mixed characteristic by requiring an algebra structure over
`ℚ_[p]`; there is no artificial value for equal-characteristic local fields.

## Main definitions

* `TauCeti.FinitePadicExtension`: a bundled finite compatible extension structure over `ℚ_[p]`.
* `TauCeti.absoluteRamificationIndex`: the ramification index of `K/ℚ_[p]`.

## Main results

* `TauCeti.FinitePadicExtension.continuousSMul`: scalar multiplication by `ℚ_[p]` on a finite
  extension is continuous.
* `TauCeti.FinitePadicExtension.charZero`: a finite extension of `ℚ_[p]` has characteristic zero.
* `TauCeti.absoluteRamificationIndex_eq_ramificationIndex`: the absolute ramification index is
  the ramification index of `K/ℚ_[p]`.
* `TauCeti.absoluteRamificationIndex_pos`: the absolute ramification index is positive.
* `TauCeti.absoluteRamificationIndex_eq_natCastValuation`: the absolute ramification index is
  the normalized valuation of `p` in `K`.
* `TauCeti.natCastValuation_eq_absoluteRamificationIndex_mul_padicValNat`: the valuation of a
  natural-number cast in a finite extension of `ℚ_[p]`.
* `TauCeti.natCard_quotient_span_natCast_eq_pow_finrank_mul_padicValNat`: the quotient of `𝒪[K]`
  by a nonzero natural number `n` has `p ^ ([K : ℚ_[p]] · v_p(n))` elements.
* `TauCeti.valuation_natCast_eq_pow_mul_padicValNat`: the same valuation, as a power of the
  valuation of a uniformizer.
* `TauCeti.absoluteRamificationIndex_padic`: the absolute ramification index of `ℚ_[p]` is one.
* `TauCeti.residuePrime_mem_maximalIdeal`: the residue prime lies in the maximal ideal of `𝒪[K]`.
* `TauCeti.valuation_residuePrime_lt_one`: the residue prime has valuation less than one.
* `TauCeti.charP_residueField`: the residue field has characteristic `p`.
* `TauCeti.coprime_ringChar_residueField`: a number prime to `p` is prime to the residue
  characteristic.
* `TauCeti.absoluteRamificationIndex_tower`: the absolute index is multiplicative in a tower.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter II, §1.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §6.
-/

public section
noncomputable section

open ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

/-- A nonarchimedean local field equipped as a finite compatible extension of `ℚ_[p]`.

The algebra structure is bundled so that the finiteness and compatibility conditions constrain
the domain of `absoluteRamificationIndex` without becoming unused arguments of its definition. -/
class FinitePadicExtension (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] where
  /-- The `ℚ_[p]`-algebra structure on the extension. -/
  algebra : Algebra ℚ_[p] K
  /-- The extension has finite degree over `ℚ_[p]`. -/
  [toModuleFinite : letI := algebra; Module.Finite ℚ_[p] K]
  /-- The algebra map is compatible with the valuative relations. -/
  [toValuativeExtension : letI := algebra; ValuativeExtension ℚ_[p] K]

namespace FinitePadicExtension

attribute [instance] toModuleFinite toValuativeExtension

@[instance_reducible]
instance toAlgebra (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [h : FinitePadicExtension K p] :
    Algebra ℚ_[p] K := h.algebra

/-- Package existing finite compatible extension instances as a `FinitePadicExtension`. -/
instance ofInstances (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] K]
    [Module.Finite ℚ_[p] K] [ValuativeExtension ℚ_[p] K] : FinitePadicExtension K p where
  algebra := inferInstance
  toModuleFinite := inferInstance
  toValuativeExtension := inferInstance

/-- Scalar multiplication by `ℚ_[p]` on a finite extension `K` is continuous, since the algebra
map is. -/
instance continuousSMul (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p] :
    ContinuousSMul ℚ_[p] K :=
  continuousSMul_of_algebraMap ℚ_[p] K (continuous_algebraMap_of_valuativeExtension ℚ_[p] K)

/-- A finite extension of `ℚ_[p]` has characteristic zero. This is not an instance: `p` is not
determined by `CharZero K`. -/
theorem charZero (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p] :
    CharZero K :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective

/-- The prime `p` is nonzero in a finite extension of `ℚ_[p]`. -/
instance neZero_natCast (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p] :
    NeZero (p : K) :=
  have := charZero K p
  ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩

/-- A natural number not divisible by `p` is a unit in a finite extension of `ℚ_[p]`. -/
theorem isUnit_natCast_of_not_dvd {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]
    {n : ℕ} (hpn : ¬ p ∣ n) : IsUnit (n : K) :=
  have := charZero K p
  (Nat.cast_ne_zero.mpr (by rintro rfl; exact hpn (dvd_zero p)) : (n : K) ≠ 0).isUnit

end FinitePadicExtension

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

/-- The absolute ramification index of a finite compatible extension of `ℚ_[p]`. -/
def absoluteRamificationIndex (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p] : ℕ :=
  ramificationIndex ℚ_[p] K

/-- The absolute ramification index of `K` is the ramification index of `K/ℚ_[p]`. -/
theorem absoluteRamificationIndex_eq_ramificationIndex :
    absoluteRamificationIndex K p = ramificationIndex ℚ_[p] K := by
  rw [absoluteRamificationIndex]

/-- The absolute ramification index is positive. -/
theorem absoluteRamificationIndex_pos : 0 < absoluteRamificationIndex K p := by
  exact ramificationIndex_pos (K := ℚ_[p]) (L := K)

variable {K p} in
/-- Every depth `j` above the ramification index `e` satisfies `e < (p - 1) * j`. This is the
bound under which `p`-adic exponential and logarithm converge on the `j`-th power of the maximal
ideal. -/
theorem absoluteRamificationIndex_lt_sub_one_mul_of_lt {j : ℕ}
    (h : absoluteRamificationIndex K p < j) : absoluteRamificationIndex K p < (p - 1) * j :=
  h.trans_le <| Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)

/-- The depth `e + 1` satisfies the bound `e < (p - 1) * (e + 1)`, so it lies beyond the
convergence threshold of the `p`-adic exponential and logarithm. -/
theorem absoluteRamificationIndex_lt_sub_one_mul_succ :
    absoluteRamificationIndex K p < (p - 1) * (absoluteRamificationIndex K p + 1) :=
  absoluteRamificationIndex_lt_sub_one_mul_of_lt (Nat.lt_succ_self _)

variable {K p} in
/-- A unit filtration depth satisfying the exponential convergence bound is at least one. -/
theorem one_le_of_absoluteRamificationIndex_lt_sub_one_mul {i : ℕ}
    (h : absoluteRamificationIndex K p < (p - 1) * i) : 1 ≤ i :=
  Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt h)

/-- In a finite extension `K/ℚ_[p]`, the normalized valuation of a nonzero natural number is the
absolute ramification index times its `p`-adic valuation. -/
theorem natCastValuation_eq_absoluteRamificationIndex_mul_padicValNat
    (n : ℕ) (hn : n ≠ 0) :
    natCastValuation K n
        (by
          have := FinitePadicExtension.charZero K p
          exact Nat.cast_ne_zero.mpr hn) =
      absoluteRamificationIndex K p * padicValNat p n := by
  rw [natCastValuation_eq_ramificationIndex_mul (K := ℚ_[p]) n (Nat.cast_ne_zero.mpr hn),
    Padic.natCastValuation_eq_padicValNat, absoluteRamificationIndex]

variable {K} in
/-- In a finite extension `K/ℚ_[p]`, the valuation of a nonzero natural number `n` is
`v(π) ^ (e * v_p(n))` for any uniformizer `π`, where `e` is the absolute ramification index. -/
theorem valuation_natCast_eq_pow_mul_padicValNat {π : 𝒪[K]} (hπ : Irreducible π)
    {n : ℕ} (hn : n ≠ 0) :
    valuation K (n : K) =
      valuation K (π : K) ^ (absoluteRamificationIndex K p * padicValNat p n) := by
  have := FinitePadicExtension.charZero K p
  rw [valuation_natCast_eq_pow hπ n (Nat.cast_ne_zero.mpr hn),
    natCastValuation_eq_absoluteRamificationIndex_mul_padicValNat K p n hn]

/-- In a finite extension `K/ℚ_[p]`, the quotient of `𝒪[K]` by a nonzero natural number `n` has
`p ^ ([K : ℚ_[p]] · v_p(n))` elements. With `e` and `f` the ramification index and residue degree
of `K/ℚ_[p]`, the ideal `n 𝒪[K]` is the `e · v_p(n)`-th power of the maximal ideal and the residue
field has `p ^ f` elements, and `e · f = [K : ℚ_[p]]`. -/
theorem natCard_quotient_span_natCast_eq_pow_finrank_mul_padicValNat (n : ℕ) (hn : n ≠ 0) :
    Nat.card (𝒪[K] ⧸ Ideal.span {(n : 𝒪[K])}) =
      p ^ (Module.finrank ℚ_[p] K * padicValNat p n) := by
  have := FinitePadicExtension.charZero K p
  rw [natCard_quotient_span_natCast K n (Nat.cast_ne_zero.mpr hn),
    natCastValuation_eq_absoluteRamificationIndex_mul_padicValNat K p n hn,
    natCard_residueField ℚ_[p] K, Padic.natCard_residueField, absoluteRamificationIndex,
    ← ramificationIndex_mul_inertiaDegree ℚ_[p] K, ← pow_mul]
  ring

/-- The absolute ramification index is the normalized valuation of the residue prime `p` in
`K`. -/
@[simp]
theorem absoluteRamificationIndex_eq_natCastValuation :
    absoluteRamificationIndex K p = natCastValuation K p
      (by
        have := FinitePadicExtension.charZero K p
        exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) := by
  have hpval : padicValNat p p = 1 := by
    simpa only [Padic.natCastValuation_eq_padicValNat] using
      (Padic.natCastValuation_self (p := p))
  rw [natCastValuation_eq_absoluteRamificationIndex_mul_padicValNat K p p
    (Fact.out : p.Prime).ne_zero, hpval, Nat.mul_one]

/-- The absolute ramification index of `ℚ_[p]` is one. -/
-- Not `@[simp]`: the preceding comparison and the p-adic valuation API already simplify this
-- statement, so `simpNF` rejects the redundant attribute.
theorem absoluteRamificationIndex_padic : absoluteRamificationIndex ℚ_[p] p = 1 := by
  rw [absoluteRamificationIndex_eq_natCastValuation, Padic.natCastValuation_self]

/-- The residue prime `p` lies in the maximal ideal of `𝒪[K]`. -/
theorem residuePrime_mem_maximalIdeal : (p : 𝒪[K]) ∈ 𝓂[K] := by
  have := FinitePadicExtension.charZero K p
  have h := absoluteRamificationIndex_pos K p
  rw [absoluteRamificationIndex_eq_natCastValuation] at h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← natCastValuation_eq_zero_iff K p
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
  exact h.ne'

/-- The residue prime `p` has valuation less than one in a finite extension of `ℚ_[p]`. -/
theorem valuation_residuePrime_lt_one : valuation K (p : K) < 1 := by
  have h := residuePrime_mem_maximalIdeal K p
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one] at h
  simpa using h

/-- The residue field of a finite compatible extension of `ℚ_[p]` has characteristic `p`: the
normalized valuation of `p`, the absolute ramification index, is positive. -/
theorem charP_residueField : CharP 𝓀[K] p := by
  have := FinitePadicExtension.charZero K p
  refine ringChar.of_eq ((natCastValuation_ne_zero_iff_ringChar_eq K (Fact.out : p.Prime)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mp ?_)
  rw [← absoluteRamificationIndex_eq_natCastValuation]
  exact (absoluteRamificationIndex_pos K p).ne'

variable {p} in
/-- A number prime to `p` is prime to the residue characteristic of a finite compatible extension
of `ℚ_[p]`. -/
theorem coprime_ringChar_residueField {m : ℕ} (hm : m.Coprime p) : m.Coprime (ringChar 𝓀[K]) := by
  have := charP_residueField K p
  rwa [ringChar.eq 𝓀[K] p]

/-- In a tower `L/K/ℚ_[p]`, the absolute ramification index of `L` is the product of the
relative ramification index of `L/K` and the absolute ramification index of `K`. -/
theorem absoluteRamificationIndex_tower (L : Type*) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [FinitePadicExtension L p] [Algebra K L]
    [IsScalarTower ℚ_[p] K L] :
    absoluteRamificationIndex L p =
      ramificationIndex K L * absoluteRamificationIndex K p := by
  have : ValuativeExtension K L := .of_isScalarTower (K := ℚ_[p])
  simpa only [absoluteRamificationIndex, Nat.mul_comm] using
    ramificationIndex_tower (K := ℚ_[p]) (L := K) L

end TauCeti
