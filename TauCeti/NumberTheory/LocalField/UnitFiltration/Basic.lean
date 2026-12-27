/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.RingTheory.LocalRing.UnitFiltration
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.IsOpenUnits

/-!
# The unit filtration of a nonarchimedean local field

For a nonarchimedean local field `K` this file defines the unit filtration

`TauCeti.unitFiltration K i : Subgroup Kˣ`,

the image inside `Kˣ` of the local-ring unit filtration `TauCeti.IsLocalRing.unitFiltration 𝒪[K] i`,
consisting of those units of `𝒪[K]` that are congruent to `1` modulo `𝓂[K] ^ i`.
The indexing is by natural numbers, and the depth-zero case is part of the definition rather
than a separate convention: `𝓂[K] ^ 0 = ⊤`, so `U(K,0)` is the whole image of `𝒪[K]ˣ` in `Kˣ`,
while `U(K,i) = 1 + 𝓂[K] ^ i` for `i ≥ 1`.

The filtration is the standard tool for resolving the multiplicative structure of `K` near `1`.
Its steps are a neighbourhood basis of `1` in `Kˣ`, so they carry the topology of the unit group
and reduce statements about `Kˣ` to statements about the finite quotients `𝒪[K]ˣ ⧸ U(K,i)`. Its
successive quotients are where ramification is measured: `U(K,0) ⧸ U(K,1)` is the multiplicative
group of the residue field and `U(K,i) ⧸ U(K,i+1)` is its additive group for `i ≥ 1`. Later work
uses the filtration in that role, through its graded pieces, its stability under the Galois
action on a finite extension, and its behaviour under a field embedding.

## Main definitions

* `TauCeti.unitFiltration`: the unit filtration `U(K,i)` of a nonarchimedean local field, as a
  subgroup of `Kˣ`.
* `TauCeti.unitFiltrationZeroEquivIntegerUnits`: the depth-zero step `U(K,0)` is the unit group
  of `𝒪[K]`; `TauCeti.unitFiltrationZeroContinuousMulEquivIntegerUnits` is the same identification
  as a topological isomorphism.
* `TauCeti.unitFiltrationToIntegerUnits`: a unit of `K` lying in `U(K,i)`, read as a unit of
  `𝒪[K]`.
* `TauCeti.unitFiltrationEquivInteger` and `TauCeti.unitFiltrationGradedEquivInteger`: the
  canonical identifications of `U(K,i)` and `U(K,i) / U(K,i+1)` with
  `TauCeti.IsLocalRing.unitFiltration 𝒪[K] i` and `TauCeti.IsLocalRing.UnitFiltrationGraded 𝒪[K] i`.

## Main results

* `TauCeti.mem_unitFiltration_iff_exists` and `TauCeti.mem_unitFiltration_succ_congr`: the
  congruence form of membership, `x ≡ 1 mod 𝓂[K] ^ i` inside `𝒪[K]`.
* `TauCeti.mem_unitFiltration_one_iff_residue_eq_one`: a unit of `𝒪[K]` lies in `U(K,1)`
  exactly when it reduces to `1`.
* `TauCeti.mem_unitFiltration_iff_valuation_le`, `TauCeti.mem_unitFiltration_succ_valuation`
  and `TauCeti.mem_unitFiltration_iff_valuation_sub_one_le`: the valuation form of membership, an
  inequality on `x - 1` measured against a uniformizer. At positive depth the inequality alone
  already forces `x` to be a unit of `𝒪[K]`.
* `TauCeti.mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one`: for `x ≠ 1` and
  `i ≠ 0`, membership in `U(K,i)` is the inequality `i ≤ v_K(x - 1)` on the normalized additive
  valuation.
* `TauCeti.unitFiltration_zero` and `TauCeti.unitFiltration_one`: the two shallow steps are
  Mathlib's `ValuationSubring.unitGroup` and `ValuationSubring.principalUnitGroup`.
* `TauCeti.unitFiltrationGradedZeroEquivResidueFieldUnits`: reduction identifies the
  depth-zero graded piece with the multiplicative group of the residue field.
* `TauCeti.unitFiltration_antitone` and `TauCeti.unitFiltration_succ_lt`: the filtration is
  decreasing, and strictly so from depth one on.
* `TauCeti.iInf_unitFiltration`: the filtration separates points, `⨅ i, U(K,i) = ⊥`.
* `TauCeti.isOpen_unitFiltration`, `TauCeti.isCompact_unitFiltration` and
  `TauCeti.hasBasis_nhds_one_unitFiltration`: every `U(K,i)` is an open compact subgroup of
  `Kˣ`, and the family is a neighbourhood basis of `1`.
* `TauCeti.isClopen_image_val_unitFiltration`: the image of every `U(K,i)` in `K` is clopen.
* `TauCeti.unitFiltration_le_sup_of_le_sup`: successive one-step approximations by a subgroup
  `S` give `U(K,i) ≤ S ⊔ U(K,j)`.
* `TauCeti.unitFiltration_le_of_isClosed_of_le_sup`: successive one-step approximations by a
  closed subgroup imply containment of the entire filtration step.

## Implementation notes

Two membership criteria are maintained. The congruence form is definitional and is the one used
for the algebraic statements; the valuation form is stated against an arbitrary uniformizer `π`
of `K`, which simultaneously records that the criterion does not depend on the choice of `π`.

The valuation appearing in the criteria is Mathlib's multiplicative `ValuativeRel.valuation K`,
for which greater depth means a smaller value and for which `0` is the smallest value; this is
what lets `1` belong to every step.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §§3–5.
-/

public section
noncomputable section

open Filter Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The unit filtration `U(K,i)` of a nonarchimedean local field `K`: the image in `Kˣ` of the
local-ring unit filtration `TauCeti.IsLocalRing.unitFiltration 𝒪[K] i`, consisting of the units of
`𝒪[K]` that are congruent to `1` modulo `𝓂[K] ^ i`. The depth-zero step is included in the
definition through `𝓂[K] ^ 0 = ⊤`, so that `U(K,0)` is the image of `𝒪[K]ˣ`, while
`U(K,i) = 1 + 𝓂[K] ^ i` for `i ≥ 1`. -/
def unitFiltration (i : ℕ) : Subgroup Kˣ :=
  (TauCeti.IsLocalRing.unitFiltration 𝒪[K] i).map
    (Units.map (Subring.subtype 𝒪[K]).toMonoidHom)

/-- Membership in the unit filtration, congruence form: `x` is the image of a unit `u` of `𝒪[K]`
with `u ≡ 1 mod 𝓂[K] ^ i`. -/
theorem mem_unitFiltration_iff_exists {i : ℕ} {x : Kˣ} :
    x ∈ unitFiltration K i ↔
      ∃ u : 𝒪[K]ˣ, (u : 𝒪[K]) - 1 ∈ 𝓂[K] ^ i ∧ ((u : 𝒪[K]) : K) = (x : K) := by
  simp [unitFiltration, Units.ext_iff]

/-- Membership in the unit filtration at positive depth for a unit of `𝒪[K]`: the congruence
`u ≡ 1 mod 𝓂[K] ^ (i + 1)`. The general-depth statement is `mem_unitFiltration_iff_exists`.
-/
theorem mem_unitFiltration_succ_congr (i : ℕ) (u : 𝒪[K]ˣ) :
    Units.map (Subring.subtype 𝒪[K]).toMonoidHom u ∈ unitFiltration K (i + 1) ↔
      (u : 𝒪[K]) - 1 ∈ 𝓂[K] ^ (i + 1) := by
  rw [mem_unitFiltration_iff_exists]
  refine ⟨?_, fun h ↦ ⟨u, h, rfl⟩⟩
  rintro ⟨w, hw, hwu⟩
  rwa [Units.ext (Subtype.coe_injective hwu : (w : 𝒪[K]) = (u : 𝒪[K]))] at hw

/-- The depth-zero step of the unit filtration is the image of `𝒪[K]ˣ` in `Kˣ`, that is, the set
of units of valuation one. -/
theorem mem_unitFiltration_zero (x : Kˣ) :
    x ∈ unitFiltration K 0 ↔ valuation K (x : K) = 1 := by
  rw [mem_unitFiltration_iff_exists]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨u, -, hu⟩
    rw [← hu]
    exact (Valuation.integer.integers (valuation K)).valuation_unit u
  · have hx' : (x : K) ∈ 𝒪[K] := (Valuation.mem_integer_iff (valuation K) (x : K)).mpr hx.le
    have hu : IsUnit (⟨(x : K), hx'⟩ : 𝒪[K]) :=
      (Valuation.integer.integers (valuation K)).isUnit_of_one' hx
    exact ⟨hu.unit, by simp, by rw [hu.unit_spec]⟩

/-- Every unit of `𝒪[K]` lies in the depth-zero step of the unit filtration. -/
theorem unitsMap_algebraMap_mem_unitFiltration_zero (u : 𝒪[K]ˣ) :
    Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u ∈ unitFiltration K 0 :=
  (mem_unitFiltration_zero _).2 ((Valuation.integer.integers (valuation K)).valuation_unit u)

/-- The depth-zero step of the unit filtration is Mathlib's unit group of the valuation subring
of `K`. -/
@[simp]
theorem unitFiltration_zero :
    unitFiltration K 0 = (valuation K).valuationSubring.unitGroup :=
  Subgroup.ext fun x ↦ (mem_unitFiltration_zero x).trans
    (Valuation.mem_unitGroup_iff (v := valuation K) (x := x)).symm

/-- Membership in the unit filtration, valuation form: an inequality on `x - 1` measured against
an arbitrary uniformizer `π` of `K`. The right-hand side is therefore independent of the choice
of `π`. -/
theorem mem_unitFiltration_iff_valuation_le {i : ℕ} {x : Kˣ} {π : 𝒪[K]} (hπ : Irreducible π) :
    x ∈ unitFiltration K i ↔
      valuation K (x : K) = 1 ∧ valuation K ((x : K) - 1) ≤ valuation K (π : K) ^ i := by
  have hmem : ∀ y : 𝒪[K], y ∈ 𝓂[K] ^ i ↔ valuation K (y : K) ≤ valuation K (π : K) ^ i :=
    fun y ↦ Set.ext_iff.mp (hπ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) i) y
  rw [mem_unitFiltration_iff_exists]
  constructor
  · rintro ⟨u, hu, hux⟩
    rw [← hux]
    exact ⟨(Valuation.integer.integers (valuation K)).valuation_unit u,
      by simpa using (hmem _).mp hu⟩
  · rintro ⟨hx, hx1⟩
    have hx' : (x : K) ∈ 𝒪[K] := (Valuation.mem_integer_iff (valuation K) (x : K)).mpr hx.le
    have hu : IsUnit (⟨(x : K), hx'⟩ : 𝒪[K]) :=
      (Valuation.integer.integers (valuation K)).isUnit_of_one' hx
    refine ⟨hu.unit, (hmem _).mpr ?_, by rw [hu.unit_spec]⟩
    simpa [hu.unit_spec] using hx1

/-- Membership in the unit filtration at positive depth, valuation form: the inequality on
`x - 1` already forces `x` to be a unit of `𝒪[K]`, so no further hypothesis is needed. -/
theorem mem_unitFiltration_succ_valuation (i : ℕ) (x : Kˣ) (π : 𝒪[K]) (hπ : Irreducible π) :
    x ∈ unitFiltration K (i + 1) ↔
      valuation K ((x : K) - 1) ≤ valuation K ((π : K) ^ (i + 1)) := by
  have hπ1 : valuation K (π : K) ^ (i + 1) < 1 :=
    pow_lt_one₀ zero_le (Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ)
      i.succ_ne_zero
  rw [mem_unitFiltration_iff_valuation_le hπ, map_pow, and_iff_right_iff_imp]
  intro hx1
  have h : valuation K ((x : K) - 1 + 1) = 1 := by
    rw [add_comm]
    exact (valuation K).map_one_add_of_lt (hx1.trans_lt hπ1)
  simpa using h

/-- Membership in a positive-depth step of the unit filtration, as an inequality on `x - 1`
measured against a power of the valuation of a uniformizer `π`. -/
theorem mem_unitFiltration_iff_valuation_sub_one_le {i : ℕ} (hi : i ≠ 0) {π : 𝒪[K]}
    (hπ : Irreducible π) {x : Kˣ} :
    x ∈ unitFiltration K i ↔ valuation K ((x : K) - 1) ≤ valuation K (π : K) ^ i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [mem_unitFiltration_succ_valuation j x π hπ, map_pow]

/-- For `x ≠ 1` and a positive depth `i`, membership of `x` in the unit filtration step `U(K,i)`
is the inequality `i ≤ v_K(x - 1)` on the normalized valuation of `x - 1`. -/
theorem mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one {i : ℕ} (hi : i ≠ 0)
    {x : Kˣ} (hx : x ≠ 1) :
    x ∈ unitFiltration K i ↔
      (i : ℤ) ≤ WithZero.log (normalizedValuationWithZero K ((x : K) - 1)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have h : (x : K) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (Units.ext h)
  have hϖ := normalizedValuation_irreducible hπ
  rw [mem_unitFiltration_iff_valuation_sub_one_le hi hπ,
    ← Units.val_mk0 h, normalizedValuationWithZero_coe,
    ← ofAdd_toAdd (normalizedValuation K _), ← WithZero.exp_eq_coe_ofAdd, WithZero.log_exp,
    le_toAdd_normalizedValuation_iff_valuation_le_zpow hϖ]
  simp

/-- The depth-one step of the unit filtration is Mathlib's principal unit group of the valuation
subring of `K`. -/
@[simp]
theorem unitFiltration_one :
    unitFiltration K 1 = (valuation K).valuationSubring.principalUnitGroup := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  -- Being divisible by `π` is having valuation less than one, which is Mathlib's criterion for
  -- the principal unit group, transported along the equivalence of the two valuations.
  have hdvd : ∀ y : K, valuation K y ≤ valuation K (π : K) ↔ valuation K y < 1 := by
    refine fun y ↦ ⟨fun h ↦
      h.trans_lt (Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ), fun h ↦ ?_⟩
    have hy : y ∈ 𝒪[K] := (Valuation.mem_integer_iff (valuation K) y).mpr h.le
    have hmem : (⟨y, hy⟩ : 𝒪[K]) ∈ 𝓂[K] := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr h
    have hset := Set.ext_iff.mp (hπ.maximalIdeal_eq_setOfPred_le_v_coe (valuation K)) ⟨y, hy⟩
    simpa using hset.mp hmem
  refine Subgroup.ext fun x ↦ ?_
  rw [mem_unitFiltration_succ_valuation 0 x π hπ, ValuationSubring.mem_principalUnitGroup_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring (valuation K)).lt_one_iff_lt_one, zero_add,
    pow_one]
  exact hdvd _

/-- The unit filtration is decreasing. -/
theorem unitFiltration_antitone : Antitone (unitFiltration K) :=
  fun _ _ h ↦ Subgroup.map_mono (TauCeti.IsLocalRing.unitFiltration_antitone 𝒪[K] h)

/-- The unit filtration is strictly decreasing from depth one on: `U(K,i+1) < U(K,i)` for
`i ≠ 0`, as witnessed by `1 + π ^ i` for a uniformizer `π`. At depth zero the inclusion
`U(K,1) ≤ U(K,0)` is an equality when the residue field is `𝔽₂`. -/
theorem unitFiltration_succ_lt {i : ℕ} (hi : i ≠ 0) :
    unitFiltration K (i + 1) < unitFiltration K i := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  have hπ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hπ0 : 0 < valuation K (π : K) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff, ne_eq, ZeroMemClass.coe_eq_zero]
    exact hπ.ne_zero
  have hv : valuation K (1 + (π : K) ^ i) = 1 := (valuation K).map_one_add_of_lt <| by
    rw [map_pow]
    exact pow_lt_one₀ zero_le hπ1 hi
  set x : Kˣ := Units.mk0 (1 + (π : K) ^ i) fun h ↦ by simp [h] at hv
  have hx : valuation K ((x : K) - 1) = valuation K (π : K) ^ i := by
    simp [x]
  refine lt_iff_le_and_exists_mem_notMem.2 ⟨unitFiltration_antitone i.le_succ, x, ?_, ?_⟩
  · rw [mem_unitFiltration_iff_valuation_sub_one_le hi hπ, hx]
  · rw [mem_unitFiltration_iff_valuation_sub_one_le i.succ_ne_zero hπ, hx, not_le]
    exact pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 i.lt_succ_self

/-! ### The filtration inside the units of `𝒪[K]`

Every step of the filtration consists of units of `𝒪[K]`, and at depth zero the step is exactly
the unit group of `𝒪[K]`. -/

-- Provenance: the identification of the depth-zero step with `𝒪[K]ˣ` is Mathlib's
-- `ValuationSubring.unitGroupMulEquiv`.
/-- The depth-zero step `U(K,0)` of the unit filtration, as the unit group of `𝒪[K]`. -/
def unitFiltrationZeroEquivIntegerUnits : unitFiltration K 0 ≃* 𝒪[K]ˣ :=
  (MulEquiv.subgroupCongr unitFiltration_zero).trans
    (valuation K).valuationSubring.unitGroupMulEquiv

/-- The identification of `U(K,0)` with `𝒪[K]ˣ` does not move the underlying element of `K`. -/
@[simp]
theorem coe_unitFiltrationZeroEquivIntegerUnits (x : unitFiltration K 0) :
    ((unitFiltrationZeroEquivIntegerUnits x : 𝒪[K]ˣ) : K) = ((x : Kˣ) : K) := (rfl)

/-- The inverse identification of `𝒪[K]ˣ` with `U(K,0)` does not move the underlying element of
`K`. -/
@[simp]
theorem coe_unitFiltrationZeroEquivIntegerUnits_symm (u : 𝒪[K]ˣ) :
    (((unitFiltrationZeroEquivIntegerUnits.symm u : unitFiltration K 0) : Kˣ) : K) =
      ((u : 𝒪[K]) : K) := (rfl)

/-- The identification `TauCeti.unitFiltrationZeroEquivIntegerUnits` of `U(K,0)` with `𝒪[K]ˣ`, as
an isomorphism of topological groups, for the topologies of the unit groups `Kˣ` and `𝒪[K]ˣ`. -/
def unitFiltrationZeroContinuousMulEquivIntegerUnits : unitFiltration K 0 ≃ₜ* 𝒪[K]ˣ :=
  have h : Continuous (unitFiltrationZeroEquivIntegerUnits (K := K)).symm := by
    apply continuous_induced_rng.mpr
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    simpa only [Function.comp_def, coe_unitFiltrationZeroEquivIntegerUnits_symm] using
      (continuous_subtypeVal.comp (Units.continuous_val (M := 𝒪[K])))
  { unitFiltrationZeroEquivIntegerUnits with
    continuous_toFun := h.continuous_symm_of_equiv_compact_to_t2
      (f := unitFiltrationZeroEquivIntegerUnits.symm.toEquiv)
    continuous_invFun := h }

/-- The topological identification of `U(K,0)` with `𝒪[K]ˣ` does not move the underlying element
of `K`. -/
@[simp]
theorem coe_unitFiltrationZeroContinuousMulEquivIntegerUnits (x : unitFiltration K 0) :
    ((unitFiltrationZeroContinuousMulEquivIntegerUnits x : 𝒪[K]ˣ) : K) = ((x : Kˣ) : K) := (rfl)

/-- The inverse topological identification of `𝒪[K]ˣ` with `U(K,0)` does not move the underlying
element of `K`. -/
@[simp]
theorem coe_unitFiltrationZeroContinuousMulEquivIntegerUnits_symm (u : 𝒪[K]ˣ) :
    (((unitFiltrationZeroContinuousMulEquivIntegerUnits.symm u : unitFiltration K 0) : Kˣ) : K) =
      ((u : 𝒪[K]) : K) := (rfl)

/-- Every step of the unit filtration consists of units of `𝒪[K]`; this is the resulting
homomorphism `U(K,i) →* 𝒪[K]ˣ`. -/
def unitFiltrationToIntegerUnits (i : ℕ) : unitFiltration K i →* 𝒪[K]ˣ :=
  unitFiltrationZeroEquivIntegerUnits.toMonoidHom.comp
    (Subgroup.inclusion (unitFiltration_antitone (Nat.zero_le i)))

/-- Reading a step of the unit filtration in `𝒪[K]ˣ` does not move the underlying element of
`K`. -/
@[simp]
theorem coe_unitFiltrationToIntegerUnits (i : ℕ) (x : unitFiltration K i) :
    (((unitFiltrationToIntegerUnits i x : 𝒪[K]ˣ) : 𝒪[K]) : K) = ((x : Kˣ) : K) := (rfl)

/-- Reading a step of the unit filtration in `𝒪[K]ˣ` and back into `Kˣ` is the identity. -/
@[simp]
theorem unitsMap_subtype_unitFiltrationToIntegerUnits (i : ℕ) (x : unitFiltration K i) :
    Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) (unitFiltrationToIntegerUnits i x) =
      (x : Kˣ) := Units.ext (rfl)

/-- Reading a step of the unit filtration in `𝒪[K]ˣ` is injective. -/
theorem unitFiltrationToIntegerUnits_injective (i : ℕ) :
    Function.Injective (unitFiltrationToIntegerUnits (K := K) i) :=
  unitFiltrationZeroEquivIntegerUnits.injective.comp (Subgroup.inclusion_injective _)

/-- The `i`-th step `U(K,i)` of the unit filtration of a local field `K`, identified with
`TauCeti.IsLocalRing.unitFiltration 𝒪[K] i` inside `𝒪[K]ˣ`. -/
def unitFiltrationEquivInteger (i : ℕ) :
    unitFiltration K i ≃* TauCeti.IsLocalRing.unitFiltration 𝒪[K] i :=
  (Subgroup.equivMapOfInjective (TauCeti.IsLocalRing.unitFiltration 𝒪[K] i)
    (Units.map (Subring.subtype 𝒪[K]).toMonoidHom)
    (Units.map_injective Subtype.val_injective)).symm

/-- Viewing `u ∈ TauCeti.IsLocalRing.unitFiltration 𝒪[K] i` in `U(K,i)` maps `u` along the
integer-ring inclusion `𝒪[K]ˣ →* Kˣ`. -/
@[simp]
theorem coe_unitFiltrationEquivInteger_symm (i : ℕ)
    (u : TauCeti.IsLocalRing.unitFiltration 𝒪[K] i) :
    ((unitFiltrationEquivInteger (K := K) i).symm u : Kˣ) =
      Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) (u : 𝒪[K]ˣ) :=
  Subgroup.coe_equivMapOfInjective_apply (TauCeti.IsLocalRing.unitFiltration 𝒪[K] i)
    (Units.map (Subring.subtype 𝒪[K]).toMonoidHom)
    (Units.map_injective Subtype.val_injective) u

/-- Viewing `x ∈ U(K,i)` in `TauCeti.IsLocalRing.unitFiltration 𝒪[K] i` gives the same unit of
`𝒪[K]` as `unitFiltrationToIntegerUnits`. -/
@[simp]
theorem coe_unitFiltrationEquivInteger (i : ℕ) (x : unitFiltration K i) :
    (unitFiltrationEquivInteger i x : 𝒪[K]ˣ) = unitFiltrationToIntegerUnits i x := by
  apply Units.map_injective (f := (Subring.subtype 𝒪[K] : 𝒪[K] →* K)) Subtype.val_injective
  rw [unitsMap_subtype_unitFiltrationToIntegerUnits, ← coe_unitFiltrationEquivInteger_symm]
  exact congrArg Subtype.val ((unitFiltrationEquivInteger i).symm_apply_apply x)

/-- The unit filtration separates points: an element lying in every step is `1`. -/
theorem iInf_unitFiltration : ⨅ i, unitFiltration K i = ⊥ := by
  simp only [unitFiltration]
  rw [← Subgroup.map_iInf _ (Units.map_injective Subtype.val_injective),
    TauCeti.IsLocalRing.iInf_unitFiltration_eq_bot, Subgroup.map_bot]

/-- A unit of `𝒪[K]` lies in the depth-one step `U(K,1)` of the unit filtration exactly when it
reduces to `1`: the principal units are the kernel of reduction. -/
theorem mem_unitFiltration_one_iff_residue_eq_one (u : 𝒪[K]ˣ) :
    Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u ∈ unitFiltration K 1 ↔
      residue 𝒪[K] (u : 𝒪[K]) = 1 := by
  rw [← TauCeti.IsLocalRing.mem_unitFiltration_one_iff_residue_eq_one]
  exact Subgroup.mem_map_iff_mem (Units.map_injective Subtype.val_injective)

/-- A principal unit reduces to `1`. -/
@[simp]
theorem unitsMap_residue_unitFiltrationToIntegerUnits_one (y : unitFiltration K 1) :
    Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) (unitFiltrationToIntegerUnits 1 y) = 1 := by
  refine Units.ext ?_
  rw [Units.coe_map]
  exact (mem_unitFiltration_one_iff_residue_eq_one _).mp
    (by rw [unitsMap_subtype_unitFiltrationToIntegerUnits]; exact y.property)

/-! ### Graded pieces and the depth-zero quotient

Reduction modulo `𝓂[K]` carries `U(K,0)`, the units of `𝒪[K]`, onto the multiplicative group
`𝓀[K]ˣ` of the residue field, and a unit reduces to `1` exactly when it lies in `U(K,1)`. So
reduction has kernel `U(K,1)` and identifies the depth-zero graded piece `U(K,0) / U(K,1)` with
`𝓀[K]ˣ`; in particular that quotient is finite of order `q - 1`, where `q = #𝓀[K]`. -/

/-- The successive quotient `U(K,i) / U(K,i+1)` of the unit filtration. -/
abbrev UnitFiltrationGraded (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (i : ℕ) :=
  unitFiltration K i ⧸ (unitFiltration K (i + 1)).subgroupOf (unitFiltration K i)

private theorem map_subgroupOf_unitFiltrationEquivInteger (i : ℕ) :
    ((unitFiltration K (i + 1)).subgroupOf (unitFiltration K i)).map
        (unitFiltrationEquivInteger i).toMonoidHom =
      (TauCeti.IsLocalRing.unitFiltration 𝒪[K] (i + 1)).subgroupOf
        (TauCeti.IsLocalRing.unitFiltration 𝒪[K] i) := by
  ext u
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨x, hx, hxu⟩
    obtain ⟨v, hv, hvx⟩ := Subgroup.mem_map.mp hx
    have hEq : (u : 𝒪[K]ˣ) = v :=
      Units.map_injective (f := (Subring.subtype 𝒪[K]).toMonoidHom)
        Subtype.val_injective (by simpa [← hxu] using hvx.symm)
    exact hEq ▸ hv
  · intro hu
    refine ⟨(unitFiltrationEquivInteger i).symm u, ?_,
      (unitFiltrationEquivInteger i).apply_symm_apply u⟩
    exact Subgroup.mem_map_of_mem _ hu

/-- The `i`-th graded piece `U(K,i) / U(K,i+1)` of the unit filtration of a local field `K`,
identified with `TauCeti.IsLocalRing.UnitFiltrationGraded 𝒪[K] i`. -/
def unitFiltrationGradedEquivInteger (i : ℕ) :
    UnitFiltrationGraded K i ≃* TauCeti.IsLocalRing.UnitFiltrationGraded 𝒪[K] i :=
  QuotientGroup.congr
    ((unitFiltration K (i + 1)).subgroupOf (unitFiltration K i))
    ((TauCeti.IsLocalRing.unitFiltration 𝒪[K] (i + 1)).subgroupOf
      (TauCeti.IsLocalRing.unitFiltration 𝒪[K] i))
    (unitFiltrationEquivInteger i)
    (map_subgroupOf_unitFiltrationEquivInteger i)

/-- Evaluates `unitFiltrationGradedEquivInteger` on the class of `x`. -/
@[simp]
theorem unitFiltrationGradedEquivInteger_mk (i : ℕ) (x : unitFiltration K i) :
    unitFiltrationGradedEquivInteger (K := K) i (QuotientGroup.mk x) =
      QuotientGroup.mk (unitFiltrationEquivInteger i x) :=
  QuotientGroup.congr_mk ..

/-- Evaluates the inverse of `unitFiltrationGradedEquivInteger` on the class of `u`. -/
@[simp]
theorem unitFiltrationGradedEquivInteger_symm_mk (i : ℕ)
    (u : TauCeti.IsLocalRing.unitFiltration 𝒪[K] i) :
    (unitFiltrationGradedEquivInteger (K := K) i).symm (QuotientGroup.mk u) =
      QuotientGroup.mk ((unitFiltrationEquivInteger (K := K) i).symm u) := by
  apply (unitFiltrationGradedEquivInteger (K := K) i).injective
  rw [MulEquiv.apply_symm_apply, unitFiltrationGradedEquivInteger_mk,
    MulEquiv.apply_symm_apply]

/-- The depth-zero graded piece `U(K,0) / U(K,1)` is the multiplicative group of the residue
field. The isomorphism is induced by reduction modulo the maximal ideal, transported from
`TauCeti.IsLocalRing.unitFiltrationGradedZeroEquivResidueFieldUnits`. -/
noncomputable def unitFiltrationGradedZeroEquivResidueFieldUnits :
    UnitFiltrationGraded K 0 ≃* (𝓀[K])ˣ :=
  (unitFiltrationGradedEquivInteger (K := K) 0).trans
    (TauCeti.IsLocalRing.unitFiltrationGradedZeroEquivResidueFieldUnits 𝒪[K])

/-- On a class represented by `x ∈ U(K,0)`, the depth-zero graded equivalence is reduction of
`x` modulo the maximal ideal. -/
@[simp]
theorem unitFiltrationGradedZeroEquivResidueFieldUnits_mk (x : unitFiltration K 0) :
    unitFiltrationGradedZeroEquivResidueFieldUnits (K := K) (QuotientGroup.mk x) =
      (valuation K).valuationSubring.unitGroupToResidueFieldUnits
        ⟨(x : Kˣ), (unitFiltration_zero (K := K)).le x.prop⟩ := by
  apply Units.ext
  rw [unitFiltrationGradedZeroEquivResidueFieldUnits, MulEquiv.trans_apply,
    unitFiltrationGradedEquivInteger_mk,
    TauCeti.IsLocalRing.coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk,
    coe_unitFiltrationEquivInteger, ValuationSubring.coe_unitGroupToResidueFieldUnits_apply]
  -- The valuation subring of `K` is built on `𝒪[K]`, `unitFiltrationToIntegerUnits 0 x` is
  -- definitionally the underlying unit of `𝒪[K]`, and both residue maps are the quotient by
  -- the same maximal ideal, so the two sides agree by unfolding.
  rfl

-- Not a `simp` lemma: `unitFiltrationGradedZeroEquivResidueFieldUnits_mk` rewrites its left-hand
-- side first.
/-- On a class represented by `x ∈ U(K,0)`, the depth-zero graded equivalence is the residue of
`x`, read as an element of `𝒪[K]`. -/
theorem coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk (x : unitFiltration K 0) :
    (unitFiltrationGradedZeroEquivResidueFieldUnits (QuotientGroup.mk x) : 𝓀[K]) =
      residue 𝒪[K] (unitFiltrationToIntegerUnits 0 x : 𝒪[K]) := by
  rw [unitFiltrationGradedZeroEquivResidueFieldUnits, MulEquiv.trans_apply,
    unitFiltrationGradedEquivInteger_mk,
    TauCeti.IsLocalRing.coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk,
    coe_unitFiltrationEquivInteger]

/-- The depth-zero graded piece is finite. -/
noncomputable instance finite_unitFiltrationGraded_zero :
    Finite (UnitFiltrationGraded K 0) :=
  Finite.of_equiv (𝓀[K])ˣ
    unitFiltrationGradedZeroEquivResidueFieldUnits.symm.toEquiv

/-- The first positive-depth step has finite relative index in the depth-zero step. -/
noncomputable instance unitFiltration_one_isFiniteRelIndex_zero :
    (unitFiltration K 1).IsFiniteRelIndex (unitFiltration K 0) := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.finiteIndex_iff_finite_quotient]
  infer_instance

-- The two cardinalities below are deliberately not `simp` lemmas: `simp` rewrites
-- `unitFiltration K 0` and `unitFiltration K 1` to Mathlib's unit and principal unit groups, so
-- neither left-hand side is in `simp` normal form.
/-- The depth-zero graded piece has `q - 1` elements, where `q` is the cardinality of the residue
field. -/
theorem natCard_unitFiltrationGraded_zero :
    Nat.card (UnitFiltrationGraded K 0) = Nat.card 𝓀[K] - 1 := by
  rw [← Nat.card_units]
  exact Nat.card_congr unitFiltrationGradedZeroEquivResidueFieldUnits.toEquiv

/-- The relative index `[U(K,0) : U(K,1)]` is one less than the cardinality of the residue
field. -/
theorem relIndex_unitFiltration_one_zero :
    (unitFiltration K 1).relIndex (unitFiltration K 0) = Nat.card 𝓀[K] - 1 := by
  rw [Subgroup.relIndex, Subgroup.index]
  simpa only [UnitFiltrationGraded, zero_add] using
    natCard_unitFiltrationGraded_zero (K := K)

/-- Successive one-step approximations by a subgroup `S`: if `U(K,n) ≤ S ⊔ U(K,n+1)` for every
`i ≤ n < j`, then `U(K,i) ≤ S ⊔ U(K,j)`. -/
theorem unitFiltration_le_sup_of_le_sup {S : Subgroup Kˣ} {i j : ℕ} (hij : i ≤ j)
    (hstep : ∀ n, i ≤ n → n < j → unitFiltration K n ≤ S ⊔ unitFiltration K (n + 1)) :
    unitFiltration K i ≤ S ⊔ unitFiltration K j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_sup_right
  | succ n hin ih =>
    exact (ih fun m him hmn ↦ hstep m him (by omega)).trans
      (sup_le le_sup_left (hstep n hin (Nat.lt_succ_self n)))

section Topology

/-- Each step of the unit filtration is a neighbourhood of `1` in `Kˣ`. -/
theorem unitFiltration_mem_nhds_one (i : ℕ) :
    (unitFiltration K i : Set Kˣ) ∈ 𝓝 (1 : Kˣ) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  have hπ0 : valuation K (π : K) ≠ 0 := by
    simpa using (Valuation.integer.v_irreducible_pos (v := valuation K) hπ).ne'
  have hball : {y : K | valuation K (y - 1) < valuation K (π : K) ^ (i + 1)} ∈ 𝓝 (1 : K) := by
    simpa using (IsValuativeTopology.hasBasis_nhds (1 : K)).mem_of_mem
      (i := (Units.mk0 _ hπ0) ^ (i + 1)) trivial
  -- Continuity of `Units.val` at `1`, read as a statement about filter membership.
  have hpre : (Units.val ⁻¹' {y : K | valuation K (y - 1) < valuation K (π : K) ^ (i + 1)})
      ∈ 𝓝 (1 : Kˣ) :=
    Units.continuous_val.continuousAt (by simpa using hball)
  refine mem_of_superset hpre fun x hx ↦ ?_
  exact unitFiltration_antitone i.le_succ
    ((mem_unitFiltration_succ_valuation i x π hπ).mpr (by simpa using hx.le))

/-- Each step of the unit filtration is an open subgroup of `Kˣ`. -/
theorem isOpen_unitFiltration (i : ℕ) : IsOpen (unitFiltration K i : Set Kˣ) :=
  (unitFiltration K i).isOpen_of_mem_nhds (unitFiltration_mem_nhds_one i)

/-- The image in `K` of the depth-zero step of the unit filtration is the set of elements of
valuation one. -/
theorem image_unitFiltration_zero :
    Units.val '' (unitFiltration K 0 : Set Kˣ) = {y : K | valuation K y = 1} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_unitFiltration_zero x).mp hx
  · intro hy
    have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
    exact ⟨Units.mk0 y hy0, (mem_unitFiltration_zero _).mpr (by simpa using hy), rfl⟩

/-- Each step of the unit filtration is a compact subset of `Kˣ`. -/
theorem isCompact_unitFiltration (i : ℕ) : IsCompact (unitFiltration K i : Set Kˣ) := by
  have hzero : IsCompact (unitFiltration K 0 : Set Kˣ) := by
    rw [Units.isEmbedding_val₀.isCompact_iff]
    have hdiff : {y : K | valuation K y = 1}
        = {y : K | valuation K y ≤ 1} \ {y : K | valuation K y < 1} := by
      ext y; simp [le_antisymm_iff, and_comm]
    have hset : {y : K | valuation K y < 1}
        = ((Valuation.ltAddSubgroup (valuation K) 1 : AddSubgroup K) : Set K) := by
      ext y; simp
    have hopen : IsOpen {y : K | valuation K y < 1} := by
      rw [hset]
      refine (Valuation.ltAddSubgroup (valuation K) 1).isOpen_of_mem_nhds (g := 0) ?_
      rw [← hset]
      simpa using (IsValuativeTopology.hasBasis_nhds_zero K).mem_of_mem (i := 1) trivial
    rw [image_unitFiltration_zero, hdiff]
    exact (isCompact_closedBall K 1).diff hopen
  exact hzero.of_isClosed_subset
    ((unitFiltration K i).isClosed_of_isOpen (isOpen_unitFiltration i))
    (unitFiltration_antitone (Nat.zero_le i))

/-- Each step of the unit filtration is compact with its subgroup topology. -/
instance instCompactSpaceUnitFiltration (i : ℕ) : CompactSpace (unitFiltration K i) :=
  isCompact_iff_compactSpace.mp (isCompact_unitFiltration i)

/-- The image of each step `U(K,i)` of the unit filtration in `K` is open and closed. -/
theorem isClopen_image_val_unitFiltration (i : ℕ) :
    IsClopen (Units.val '' (unitFiltration K i : Set Kˣ)) := by
  exact ⟨((isCompact_unitFiltration i).image Units.continuous_val).isClosed,
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ (isOpen_unitFiltration i)⟩

/-- The unit filtration is a neighbourhood basis of `1` in `Kˣ`. -/
theorem hasBasis_nhds_one_unitFiltration :
    (𝓝 (1 : Kˣ)).HasBasis (fun _ : ℕ ↦ True) fun i ↦ (unitFiltration K i : Set Kˣ) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds (1 : K)).mem_iff.mp
      (by simpa using ht)
    obtain ⟨i, hi⟩ :=
      exists_pow_lt₀ (Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ) γ
    refine ⟨i, trivial, fun x hx ↦ hts ?_⟩
    exact hγ (((mem_unitFiltration_iff_valuation_le hπ).mp hx).2.trans_lt hi)
  · rintro ⟨i, -, hi⟩
    exact mem_of_superset (unitFiltration_mem_nhds_one i) hi

/-- The multiplicative group of a local field has a basis of open subgroups at one. -/
instance instNonarchimedeanGroupLocalFieldUnits : NonarchimedeanGroup Kˣ where
  is_nonarchimedean s hs := by
    obtain ⟨i, -, hi⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hs
    exact ⟨⟨unitFiltration K i, isOpen_unitFiltration i⟩, hi⟩

/-- A closed subgroup containing each `U(K,n)` modulo `U(K,n+1)` for `i ≤ n` contains
`U(K,i)`. Successive approximation gives containment modulo every deeper step, and the
unit-filtration neighbourhood basis then gives containment in the subgroup's closure. -/
theorem unitFiltration_le_of_isClosed_of_le_sup {S : Subgroup Kˣ} {i : ℕ}
    (hS : IsClosed (S : Set Kˣ))
    (hstep : ∀ n, i ≤ n → unitFiltration K n ≤ S ⊔ unitFiltration K (n + 1)) :
    unitFiltration K i ≤ S := by
  intro x hx
  rw [← SetLike.mem_coe, ← hS.closure_eq,
    ← hasBasis_nhds_one_unitFiltration.iInter_mul_right_eq_closure, Set.mem_iInter₂]
  intro n _
  rw [← Subgroup.mul_normal]
  exact sup_le_sup_left (unitFiltration_antitone (Nat.le_add_left n i)) _
    (unitFiltration_le_sup_of_le_sup (Nat.le_add_right i n) (fun m hm _ ↦ hstep m hm) hx)

end Topology

end TauCeti
