/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.Combinatorics.PermutationTriple.GeometryType
public import TauCeti.GroupTheory.Subgroup.IsSubnormal
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.NumberTheory.Modular.CosetTriple
public import TauCeti.NumberTheory.Modular.Invariants
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GeometricLevel
import TauCeti.GroupTheory.GroupAction.Orbit.CycleType
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.NumberTheory.LcmUpto
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Obstructions
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Principal

/-!
# The general level of a subgroup of the modular group

For a subgroup `Γ' ≤ PSL(2, ℤ)` with a numbering `e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n` of its cosets, the
**general level** `TauCeti.ModularGroup.generalLevel Γ' e` is the order of the permutation
`σinf = permT Γ' e` by which `T` acts on the cosets. It is the least common multiple of the cycle
lengths of `σinf`, fixed points included, that is of the cusp widths of `Γ'`.

The kernel of the coset action is the normal core of `Γ'`, so a power `σinf ^ m` is trivial
exactly when every conjugate `σ Tᵐ σ⁻¹`, `σ ∈ SL(2, ℤ)`, lies in the full preimage `±Γ'` of `Γ'`
(`Subgroup.liftSL`). Hence the general level is the strict level of `±Γ'`: the least `N > 0` such
that the normal closure of `Tᴺ` in `SL(2, ℤ)` is contained in `±Γ'`. It does not depend on the
numbering and is a conjugacy invariant. It is also the geometric level of `±Γ'`, the least common
multiple of its signed cusp widths. Since `±(Γ'₁ ⊓ Γ'₂) = ±Γ'₁ ⊓ ±Γ'₂` and the normal core of
`±Γ'` is the lift of the normal core of `Γ'`, the laws for geometric levels of subgroups
containing `-1` give the general level of an intersection as the least common multiple of the
general levels, cusp by cusp as well as globally, and show that the normal core has the general
level of `Γ'`. For `Γ ≤ SL(2, ℤ)` the strict level of `Γ` is the general level of its image in
`PSL(2, ℤ)` or twice it, with equality when `-1 ∈ Γ`. The image of `Γ(N)` has general level `N`,
although for `N ≥ 3` it does not contain `-1`.

For a normal subgroup `Γ'`, `σinf` is the left-regular image of `T` in the quotient group
`PSL(2, ℤ) ⧸ Γ'`, so all its cycles have the same length, the general level: every cusp of `Γ'`
has width the general level `N`, and the cusps number `n / N`. In particular the `n` cosets of the
image of `Γ(N)` fall into `n / N` cusps, each of width `N`.

The general level is the modulus of Wohlfahrt's theorem for the full preimage: `±Γ'` is a
congruence subgroup exactly when it contains `Γ(N)` for `N` the general level. This yields the
**order obstruction** to congruence: if `±Γ'` is a congruence subgroup and `N` is the general
level of `Γ'`, then `GammaProjective N` lies in the normal core of `Γ'`, so both the index `n` of
`Γ'` and the order of its monodromy group divide the index of `GammaProjective N`. A subgroup
whose index does not divide that number is therefore not a congruence subgroup. It also yields the
**composition-factor obstruction**: when `±Γ'` (`Γ'.liftSL`) is a congruence subgroup, every
nonabelian simple composition factor of the monodromy group of `Γ'` is isomorphic to
`PSL(2, ZMod ℓ)` for some prime `ℓ ≥ 5` dividing `N`, ruling out `alternatingGroup α` and
`Equiv.Perm α` monodromy for `Nat.card α ≥ 6`.

## Main declarations

* `TauCeti.ModularGroup.generalLevel`: the general level `orderOf σinf`.
* `TauCeti.ModularGroup.generalLevel_dvd_iff`,
  `TauCeti.ModularGroup.generalLevel_dvd_iff_normalClosure_le`: the multiples of the general level
  are the `m` with every conjugate of `Tᵐ` in `±Γ'`.
* `TauCeti.ModularGroup.generalLevel_eq_strictLevel_liftSL`: the general level is the strict level
  of `±Γ'`.
* `TauCeti.ModularGroup.generalLevel_eq_lcm_fullCycleType`: the general level is the least common
  multiple of the cycle lengths of `σinf`.
* `TauCeti.ModularGroup.generalLevel_congr`, `TauCeti.ModularGroup.generalLevel_conjAct_smul`:
  independence of the numbering and conjugation invariance.
* `TauCeti.ModularGroup.generalLevel_eq_geometricLevel_liftSL`: the general level is the
  geometric level of `±Γ'`.
* `TauCeti.ModularGroup.generalLevel_inf`, `TauCeti.ModularGroup.minimalPeriod_permT_inf`,
  `TauCeti.ModularGroup.generalLevel_normalCore`, `TauCeti.ModularGroup.generalLevel_dvd_of_le`:
  the general level of an intersection is the least common multiple of the general levels, also
  cusp by cusp; the normal core has the same general level; a larger subgroup has a general level
  dividing that of a smaller one.
* `TauCeti.ModularGroup.strictLevel_eq_generalLevel_or_eq_two_mul`: the strict level of
  `Γ ≤ SL(2, ℤ)` is the general level of its image or twice it.
* `TauCeti.ModularGroup.minimalPeriod_permT_eq_generalLevel_of_normal`,
  `TauCeti.ModularGroup.cuspWidths_eq_replicate_of_normal`,
  `TauCeti.ModularGroup.generalLevel_mul_cuspCount_of_normal`: every cusp of a normal subgroup has
  width the general level `N`, and there are `n / N` cusps.
* `TauCeti.ModularGroup.generalLevel_GammaProjective`: `GammaProjective N` has general level `N`.
* `TauCeti.ModularGroup.cuspWidths_GammaProjective`,
  `TauCeti.ModularGroup.mul_cuspCount_GammaProjective`: `GammaProjective N` has `n / N` cusps, each
  of width `N`.
* `TauCeti.ModularGroup.isCongruenceSubgroup_liftSL_iff`,
  `TauCeti.ModularGroup.isCongruenceSubgroup_liftSL_iff_Gamma_le_of_dvd`: Wohlfahrt's theorem for
  `±Γ'`, at the general level and at any nonzero multiple of it.
* `TauCeti.ModularGroup.GammaProjective_generalLevel_le_normalCore`: for congruence `±Γ'`,
  `GammaProjective N` lies in the normal core of `Γ'`.
* `TauCeti.ModularGroup.dvd_GammaProjective_generalLevel_index`,
  `TauCeti.ModularGroup.natCard_monodromyGroup_dvd_GammaProjective_generalLevel_index`,
  `TauCeti.ModularGroup.not_isCongruenceSubgroup_liftSL_of_not_dvd`: the order obstruction.
* `TauCeti.ModularGroup.compositionFactor_of_isCongruenceSubgroup`, and the `alternatingGroup` /
  `Equiv.Perm` monodromy noncongruence corollaries
  `not_isCongruenceSubgroup_liftSL_of_hasSubnormalSection_monodromyGroup_alternatingGroup`,
  `not_isCongruenceSubgroup_liftSL_of_monodromyGroup_mulEquiv_alternatingGroup`,
  `not_isCongruenceSubgroup_liftSL_of_monodromyGroup_mulEquiv_perm`.

## References

* K. Wohlfahrt, *An extension of F. Klein's level concept*, Illinois J. Math. 8 (1964), 529–535.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §1.2 (the index of `Γ(N)` and of `±Γ(N)`).
-/

open scoped MatrixGroups Pointwise

public section

namespace TauCeti.ModularGroup

open _root_.ModularGroup _root_.CongruenceSubgroup _root_.Matrix.SpecialLinearGroup Equiv

variable {n : ℕ} (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n)

/-- The **general level** of `Γ' ≤ PSL(2, ℤ)`: the order of the permutation `σinf = permT Γ' e` by
which `T` acts on the cosets of `Γ'` numbered by `e`. It does not depend on `e`
(`generalLevel_congr`); it is the strict level of the full preimage `Γ'.liftSL`
(`generalLevel_eq_strictLevel_liftSL`) and the least common multiple of the cusp widths
(`generalLevel_eq_lcm_fullCycleType`). -/
noncomputable def generalLevel : ℕ :=
  orderOf (permT Γ' e)

/-- The general level is the order of `σinf`. -/
theorem generalLevel_def : generalLevel Γ' e = orderOf (permT Γ' e) := (rfl)

/-- `σinf ^ m` is the identity exactly when every conjugate `σ * T ^ m * σ⁻¹`, `σ ∈ SL(2, ℤ)`,
lies in the full preimage `Γ'.liftSL`: the kernel of the coset action is the normal core of
`Γ'`. -/
theorem permT_pow_eq_one_iff {m : ℕ} :
    permT Γ' e ^ m = 1 ↔ ∀ σ : SL(2, ℤ), σ * T ^ m * σ⁻¹ ∈ Γ'.liftSL := by
  rw [permT, modularTriple_σinf, ← map_pow, ← MonoidHom.mem_ker,
    Equiv.ker_permutationRepresentation, ← Subgroup.normalCore_eq_ker]
  -- membership in the normal core is, by definition, membership of every conjugate
  refine QuotientGroup.mk_surjective.forall.trans (forall_congr' fun σ ↦ ?_)
  simp only [Subgroup.mem_liftSL, QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv]

/-- The natural numbers `m` with `σ * T ^ m * σ⁻¹ ∈ Γ'.liftSL` for every `σ ∈ SL(2, ℤ)` are the
multiples of the general level. -/
theorem generalLevel_dvd_iff {m : ℕ} :
    generalLevel Γ' e ∣ m ↔ ∀ σ : SL(2, ℤ), σ * T ^ m * σ⁻¹ ∈ Γ'.liftSL := by
  rw [generalLevel, orderOf_dvd_iff_pow_eq_one, permT_pow_eq_one_iff]

/-- **The general level is the strict level of the full preimage** `±Γ' = Γ'.liftSL`. -/
theorem generalLevel_eq_strictLevel_liftSL : generalLevel Γ' e = Γ'.liftSL.strictLevel :=
  Nat.dvd_right_iff_eq.mp fun _ ↦ by
    rw [generalLevel_dvd_iff, Subgroup.strictLevel_dvd_iff]

/-- The general level does not depend on the numbering of the cosets. -/
theorem generalLevel_congr {n' : ℕ} (e' : PSL(2, ℤ) ⧸ Γ' ≃ Fin n') :
    generalLevel Γ' e = generalLevel Γ' e' := by
  rw [generalLevel_eq_strictLevel_liftSL, generalLevel_eq_strictLevel_liftSL]

/-- The general level is positive. -/
theorem generalLevel_pos : 0 < generalLevel Γ' e :=
  orderOf_pos _

/-- The general level is nonzero. -/
instance instNeZeroGeneralLevel : NeZero (generalLevel Γ' e) :=
  ⟨(generalLevel_pos Γ' e).ne'⟩

/-- Every conjugate of `T ^ generalLevel Γ' e` lies in the full preimage of `Γ'`. -/
theorem conj_T_pow_generalLevel_mem_liftSL (σ : SL(2, ℤ)) :
    σ * T ^ generalLevel Γ' e * σ⁻¹ ∈ Γ'.liftSL :=
  (generalLevel_dvd_iff Γ' e).mp dvd_rfl σ

/-- `T ^ generalLevel Γ' e` lies in the full preimage of `Γ'`. -/
theorem T_pow_generalLevel_mem_liftSL : T ^ generalLevel Γ' e ∈ Γ'.liftSL := by
  simpa using conj_T_pow_generalLevel_mem_liftSL Γ' e 1

/-- The general level is at most any positive `N` all of whose conjugates `σ * T ^ N * σ⁻¹` lie
in the full preimage of `Γ'`. -/
theorem generalLevel_le {N : ℕ} (hN : 0 < N)
    (h : ∀ σ : SL(2, ℤ), σ * T ^ N * σ⁻¹ ∈ Γ'.liftSL) : generalLevel Γ' e ≤ N :=
  Nat.le_of_dvd hN ((generalLevel_dvd_iff Γ' e).mpr h)

/-- The normal closure of `T ^ m` in `SL(2, ℤ)` lies in the full preimage of `Γ'` exactly when
`m` is a multiple of the general level. -/
theorem generalLevel_dvd_iff_normalClosure_le {m : ℕ} :
    generalLevel Γ' e ∣ m ↔ Subgroup.normalClosure {T ^ m} ≤ Γ'.liftSL := by
  rw [← Subgroup.normal_le_normalCore, generalLevel_eq_strictLevel_liftSL,
    Subgroup.strictLevel_dvd_iff_T_pow_mem_normalCore]
  exact Set.singleton_subset_iff.symm.trans Subgroup.normalClosure_subset_iff

/-- **The general level is the least positive `N` such that the normal closure of `T ^ N` in
`SL(2, ℤ)` lies in the full preimage of `Γ'`.** -/
theorem generalLevel_eq_sInf :
    generalLevel Γ' e = sInf {N : ℕ | 0 < N ∧ Subgroup.normalClosure {T ^ N} ≤ Γ'.liftSL} := by
  simp only [← generalLevel_dvd_iff_normalClosure_le Γ' e]
  refine le_antisymm (le_csInf ⟨_, generalLevel_pos Γ' e, dvd_rfl⟩ fun N hN ↦ ?_)
    (Nat.sInf_le ⟨generalLevel_pos Γ' e, dvd_rfl⟩)
  exact Nat.le_of_dvd hN.1 hN.2

/-- **The general level is the least common multiple of the cusp widths**, the cycle lengths of
`σinf` with its fixed points included. -/
theorem generalLevel_eq_lcm_fullCycleType :
    generalLevel Γ' e = (permT Γ' e).fullCycleType.lcm := by
  rw [Perm.fullCycleType_def, Perm.lcm_parts_partition, generalLevel]

/-- The general level divides `lcm(1, …, n)`, every cusp width being at most the index `n`. It need
not be at most `n`. -/
theorem generalLevel_dvd_lcmUpto : generalLevel Γ' e ∣ Nat.lcmUpto n := by
  rw [generalLevel_eq_lcm_fullCycleType, Multiset.lcm_dvd]
  exact fun w hw ↦ Nat.dvd_lcmUpto (Perm.pos_of_mem_fullCycleType hw)
    (by simpa [Perm.sum_fullCycleType] using Multiset.le_sum_of_mem hw)

/-- The general level is the order of `σ1 * σ0 = σinf⁻¹`. -/
theorem orderOf_σ1_mul_σ0 :
    orderOf ((modularTriple Γ' e).σ1 * (modularTriple Γ' e).σ0) = generalLevel Γ' e := by
  rw [PermutationTriple.σ1_mul_σ0_eq_σinf_inv, orderOf_inv, generalLevel, permT]

/-! ### Invariance -/

section Invariance

variable {Γ₁ Γ₂ : Subgroup PSL(2, ℤ)} {e₁ : PSL(2, ℤ) ⧸ Γ₁ ≃ Fin n} {e₂ : PSL(2, ℤ) ⧸ Γ₂ ≃ Fin n}

/-- Isomorphic modular triples have the same general level. -/
theorem generalLevel_eq_of_equivalent
    (h : (modularTriple Γ₁ e₁).Equivalent (modularTriple Γ₂ e₂)) :
    generalLevel Γ₁ e₁ = generalLevel Γ₂ e₂ := by
  rw [generalLevel, generalLevel, permT, permT, ← PermutationTriple.orderTriple_σinf,
    ← PermutationTriple.orderTriple_σinf, PermutationTriple.orderTriple_eq_of_equivalent h]

variable (g : ConjAct PSL(2, ℤ)) (e' : PSL(2, ℤ) ⧸ g • Γ' ≃ Fin n)

/-- Conjugate subgroups have the same general level, for any coset numberings. -/
theorem generalLevel_conjAct_smul : generalLevel (g • Γ') e' = generalLevel Γ' e :=
  generalLevel_eq_of_equivalent ((millington e' e).mpr ⟨g⁻¹, inv_smul_smul g Γ'⟩)

end Invariance

/-! ### Normal subgroups -/

section Normal

variable [Γ'.Normal]

/-- For normal `Γ'`, `σinf` is the left-regular image of `T` in the quotient group
`PSL(2, ℤ) ⧸ Γ'`. -/
private theorem permT_eq_permutationRepresentation_of_normal :
    permT Γ' e = permutationRepresentation e ((T : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ') := by
  ext i
  obtain ⟨q, rfl⟩ := e.surjective i
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  simp [permT, permutationRepresentation_apply, MulAction.Quotient.smul_mk]

/-- **The cusp widths of a normal subgroup**: `n / N` cusps, each of width the general level `N`. -/
theorem cuspWidths_eq_replicate_of_normal :
    cuspWidths Γ' e = Multiset.replicate (n / generalLevel Γ' e) (generalLevel Γ' e) := by
  rw [cuspWidths_def, generalLevel_def, permT_eq_permutationRepresentation_of_normal,
    fullCycleType_permutationRepresentation, Fintype.card_fin,
    orderOf_injective _ (permutationRepresentation_injective e)]

/-- **Every cusp of a normal subgroup has width the general level**: for normal `Γ'`, every cycle
of `σinf` has length `generalLevel Γ' e`. -/
theorem minimalPeriod_permT_eq_generalLevel_of_normal (i : Fin n) :
    Function.minimalPeriod (permT Γ' e) i = generalLevel Γ' e := by
  have h : Function.minimalPeriod (permT Γ' e) i ∈ cuspWidths Γ' e := by
    rw [cuspWidths_def]
    exact Perm.mem_fullCycleType_iff.mpr ⟨i, rfl⟩
  rw [cuspWidths_eq_replicate_of_normal] at h
  exact Multiset.eq_of_mem_replicate h

/-- A normal subgroup of index `n` and general level `N` has `n / N` cusps: `N ε∞ = n`. -/
theorem generalLevel_mul_cuspCount_of_normal : generalLevel Γ' e * cuspCount Γ' e = n := by
  have hs := sum_cuspWidths Γ' e
  rw [cuspWidths_eq_replicate_of_normal, Multiset.sum_replicate, smul_eq_mul] at hs
  rw [← card_cuspWidths, cuspWidths_eq_replicate_of_normal, Multiset.card_replicate, mul_comm, hs]

end Normal

/-! ### Intersections and normal cores -/

section InfNormalCore

/-- **The general level is the geometric level of the full preimage** `±Γ' = Γ'.liftSL`, the
least common multiple of its signed cusp widths. -/
theorem generalLevel_eq_geometricLevel_liftSL :
    generalLevel Γ' e = Γ'.liftSL.geometricLevel := by
  rw [generalLevel_eq_strictLevel_liftSL,
    Subgroup.geometricLevel_eq_strictLevel_of_neg_one_mem (Subgroup.neg_one_mem_liftSL Γ')]

/-- **The general level of the normal core**: passing to the normal core of `Γ'` does not change
the general level. -/
theorem generalLevel_normalCore {m : ℕ} (e' : PSL(2, ℤ) ⧸ Γ'.normalCore ≃ Fin m) :
    generalLevel Γ'.normalCore e' = generalLevel Γ' e := by
  rw [generalLevel_eq_geometricLevel_liftSL, generalLevel_eq_geometricLevel_liftSL,
    ← Subgroup.normalCore_liftSL,
    Subgroup.geometricLevel_normalCore (Subgroup.neg_one_mem_liftSL Γ')]

variable {Γ₁ Γ₂ : Subgroup PSL(2, ℤ)} {n₁ n₂ : ℕ}
  (e₁ : PSL(2, ℤ) ⧸ Γ₁ ≃ Fin n₁) (e₂ : PSL(2, ℤ) ⧸ Γ₂ ≃ Fin n₂)

/-- A larger subgroup has general level dividing that of a smaller one. -/
theorem generalLevel_dvd_of_le (h : Γ₁ ≤ Γ₂) : generalLevel Γ₂ e₂ ∣ generalLevel Γ₁ e₁ := by
  rw [generalLevel_eq_geometricLevel_liftSL, generalLevel_eq_geometricLevel_liftSL]
  exact Subgroup.geometricLevel_dvd_of_le (Subgroup.liftSL_le_liftSL_iff.mpr h)

/-- **The general level of an intersection** is the least common multiple of the general levels:
`N(Γ₁ ⊓ Γ₂) = lcm (N Γ₁) (N Γ₂)`. -/
theorem generalLevel_inf (e : PSL(2, ℤ) ⧸ (Γ₁ ⊓ Γ₂) ≃ Fin n) :
    generalLevel (Γ₁ ⊓ Γ₂) e = (generalLevel Γ₁ e₁).lcm (generalLevel Γ₂ e₂) := by
  rw [generalLevel_eq_geometricLevel_liftSL, generalLevel_eq_geometricLevel_liftSL,
    generalLevel_eq_geometricLevel_liftSL, Subgroup.liftSL_inf,
    Subgroup.geometricLevel_inf_of_neg_one_mem (Subgroup.neg_one_mem_liftSL Γ₁)]

/-- **The cusp widths of an intersection, cusp by cusp**: the cycle of `σinf` through the coset
of `g` has length, for `Γ₁ ⊓ Γ₂`, the least common multiple of its lengths for `Γ₁` and for `Γ₂`.
This length is the width of the cusp `g⁻¹ ∞`. -/
theorem minimalPeriod_permT_inf (e : PSL(2, ℤ) ⧸ (Γ₁ ⊓ Γ₂) ≃ Fin n) (g : PSL(2, ℤ)) :
    Function.minimalPeriod (permT (Γ₁ ⊓ Γ₂) e) (e g) =
      (Function.minimalPeriod (permT Γ₁ e₁) (e₁ g)).lcm
        (Function.minimalPeriod (permT Γ₂ e₂) (e₂ g)) :=
  Nat.dvd_right_iff_eq.mp fun j ↦ by
    simp only [Nat.lcm_dvd_iff, ← Function.isPeriodicPt_iff_minimalPeriod_dvd,
      Function.IsPeriodicPt, Function.IsFixedPt, Perm.iterate_eq_pow, permT_pow_apply_eq_iff,
      Subgroup.mem_inf]

end InfNormalCore

/-! ### Comparison with the strict level and examples -/

section Comparison

variable (Γ : Subgroup SL(2, ℤ))
  (e : PSL(2, ℤ) ⧸ Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) ≃ Fin n)

/-- The general level of the image of `Γ ≤ SL(2, ℤ)` in `PSL(2, ℤ)` is the geometric level of
`Γ`, the strict level of `Γ·{±1}`. -/
theorem generalLevel_map_eq_geometricLevel :
    generalLevel _ e = Γ.geometricLevel := by
  rw [generalLevel_eq_strictLevel_liftSL, Subgroup.liftSL_map,
    Subgroup.geometricLevel_eq_strictLevel_withCenter]

/-- The general level of the image of `Γ ≤ SL(2, ℤ)` in `PSL(2, ℤ)` divides the strict level of
`Γ`. -/
theorem generalLevel_map_dvd_strictLevel : generalLevel _ e ∣ Γ.strictLevel := by
  rw [generalLevel_map_eq_geometricLevel]
  exact Γ.geometricLevel_dvd_strictLevel

/-- **The strict level of `Γ ≤ SL(2, ℤ)` is the general level of its image in `PSL(2, ℤ)`, or
twice it.** -/
theorem strictLevel_eq_generalLevel_or_eq_two_mul :
    Γ.strictLevel = generalLevel _ e ∨ Γ.strictLevel = 2 * generalLevel _ e := by
  rw [generalLevel_map_eq_geometricLevel]
  exact Γ.strictLevel_eq_or_eq_two_mul_geometricLevel

/-- For `Γ ≤ SL(2, ℤ)` containing `-1`, the strict level of `Γ` is the general level of its image
in `PSL(2, ℤ)`. -/
theorem strictLevel_eq_generalLevel_of_neg_one_mem (h : (-1 : SL(2, ℤ)) ∈ Γ) :
    Γ.strictLevel = generalLevel _ e := by
  rw [generalLevel_eq_strictLevel_liftSL, liftSL_map_of_neg_one_mem h]

end Comparison

/-- The full modular group has general level `1`. -/
@[simp]
theorem generalLevel_top (e : PSL(2, ℤ) ⧸ (⊤ : Subgroup PSL(2, ℤ)) ≃ Fin n) :
    generalLevel ⊤ e = 1 := by
  rw [generalLevel_eq_strictLevel_liftSL, Subgroup.liftSL_top, Subgroup.strictLevel_top]

/-- The image of `Γ₀(N)` in `PSL(2, ℤ)` has general level `N`. -/
@[simp]
theorem generalLevel_Gamma0Projective (N : ℕ)
    (e : PSL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0Projective N ≃ Fin n) :
    generalLevel _ e = N := by
  rw [generalLevel_eq_strictLevel_liftSL, CongruenceSubgroup.liftSL_Gamma0Projective,
    strictLevel_Gamma0]

/-- `GammaProjective N`, the image of `Γ(N)` in `PSL(2, ℤ)`, has general level `N`. For `N ≥ 3`
the group `Γ(N)` does not contain `-1`, but neither `Tᵐ` nor `-Tᵐ` lies in `Γ(N)` unless
`N ∣ m`. -/
@[simp]
theorem generalLevel_GammaProjective (N : ℕ)
    (e : PSL(2, ℤ) ⧸ CongruenceSubgroup.GammaProjective N ≃ Fin n) :
    generalLevel _ e = N := by
  rw [generalLevel_eq_strictLevel_liftSL, CongruenceSubgroup.liftSL_GammaProjective,
    ← Subgroup.geometricLevel_eq_strictLevel_withCenter, geometricLevel_Gamma]

/-- **The cusp widths of `GammaProjective N`**: its `n` cosets fall into `n / N` cusps, each of
width `N`. -/
@[simp]
theorem cuspWidths_GammaProjective (N : ℕ)
    (e : PSL(2, ℤ) ⧸ CongruenceSubgroup.GammaProjective N ≃ Fin n) :
    cuspWidths _ e = Multiset.replicate (n / N) N := by
  rw [cuspWidths_eq_replicate_of_normal, generalLevel_GammaProjective]

/-- `GammaProjective N`, of index `n`, has `n / N` cusps: `N ε∞ = n`. -/
theorem mul_cuspCount_GammaProjective (N : ℕ)
    (e : PSL(2, ℤ) ⧸ CongruenceSubgroup.GammaProjective N ≃ Fin n) :
    N * cuspCount _ e = n := by
  simpa only [generalLevel_GammaProjective] using generalLevel_mul_cuspCount_of_normal _ e

/-! ### Wohlfahrt's theorem and the order obstruction -/

/-- **Wohlfahrt's theorem for the full preimage**: `±Γ'` is a congruence subgroup exactly when it
contains `Γ(N)` for `N` the general level of `Γ'`. -/
theorem isCongruenceSubgroup_liftSL_iff :
    IsCongruenceSubgroup Γ'.liftSL ↔ Gamma (generalLevel Γ' e) ≤ Γ'.liftSL := by
  have : NeZero Γ'.liftSL.strictLevel := by
    rw [← generalLevel_eq_strictLevel_liftSL Γ' e]
    infer_instance
  rw [generalLevel_eq_strictLevel_liftSL]
  exact isCongruenceSubgroup_iff_Gamma_strictLevel_le _

variable {Γ' e} in
/-- **Wohlfahrt's theorem for the full preimage, at a multiple of the level**: for `M ≠ 0` a
multiple of the general level of `Γ'`, `±Γ'` is a congruence subgroup exactly when it contains
`Γ(M)`. -/
theorem isCongruenceSubgroup_liftSL_iff_Gamma_le_of_dvd {M : ℕ} [NeZero M]
    (hM : generalLevel Γ' e ∣ M) : IsCongruenceSubgroup Γ'.liftSL ↔ Gamma M ≤ Γ'.liftSL :=
  isCongruenceSubgroup_iff_Gamma_le_of_dvd (generalLevel_eq_strictLevel_liftSL Γ' e ▸ hM)

/-- If `±Γ'` is a congruence subgroup, `GammaProjective (generalLevel Γ' e)` lies in the normal
core of `Γ'`. -/
theorem GammaProjective_generalLevel_le_normalCore
    (h : IsCongruenceSubgroup Γ'.liftSL) :
    CongruenceSubgroup.GammaProjective (generalLevel Γ' e) ≤ Γ'.normalCore :=
  Subgroup.normal_le_normalCore.mpr
    (CongruenceSubgroup.GammaProjective_le_iff.mpr ((isCongruenceSubgroup_liftSL_iff Γ' e).mp h))

/-- **The order obstruction**: if `±Γ'` is a congruence subgroup, the index `n` of `Γ'` divides
the index in `PSL(2, ℤ)` of `GammaProjective N`, for `N` the general level of `Γ'`. -/
theorem dvd_GammaProjective_generalLevel_index (h : IsCongruenceSubgroup Γ'.liftSL) :
    n ∣ (CongruenceSubgroup.GammaProjective (generalLevel Γ' e)).index := by
  have hdvd := Subgroup.index_dvd_of_le
    (CongruenceSubgroup.GammaProjective_le_iff.mpr ((isCongruenceSubgroup_liftSL_iff Γ' e).mp h))
  rwa [Subgroup.index_eq_card, Nat.card_eq_of_equiv_fin e] at hdvd

/-- **The order obstruction, group-theoretic form**: if `±Γ'` is a congruence subgroup, the order
of the monodromy group of `Γ'` divides the index in `PSL(2, ℤ)` of `GammaProjective N`, for `N`
the general level of `Γ'`. -/
theorem natCard_monodromyGroup_dvd_GammaProjective_generalLevel_index
    (h : IsCongruenceSubgroup Γ'.liftSL) :
    Nat.card (modularTriple Γ' e).monodromyGroup ∣
      (CongruenceSubgroup.GammaProjective (generalLevel Γ' e)).index := by
  rw [natCard_monodromyGroup_modularTriple, Subgroup.index_eq_card,
    CongruenceSubgroup.GammaProjective_index_eq_card]
  exact CongruenceSubgroup.card_quotient_normalCore_dvd_of_Gamma_le_liftSL
    ((isCongruenceSubgroup_liftSL_iff Γ' e).mp h)

/-- **Noncongruence from the order obstruction**: if the index `n` of `Γ'` does not divide the
index in `PSL(2, ℤ)` of `GammaProjective N`, for `N` the general level of `Γ'`, then `±Γ'` is not
a congruence subgroup. -/
theorem not_isCongruenceSubgroup_liftSL_of_not_dvd
    (h : ¬ n ∣ (CongruenceSubgroup.GammaProjective (generalLevel Γ' e)).index) :
    ¬ IsCongruenceSubgroup Γ'.liftSL :=
  mt (dvd_GammaProjective_generalLevel_index Γ' e) h

/-! ### Composition-factor obstructions for the monodromy group -/

/-- **The composition-factor obstruction**: if `±Γ'` is a congruence subgroup, every nonabelian
simple composition factor `H ⧸ K.subgroupOf H` of `(modularTriple Γ' e).monodromyGroup` (`H`
subnormal, `K ≤ H` normal in `H`) is isomorphic to `PSL(2, ZMod ℓ)` for some prime `ℓ ≥ 5`
dividing `generalLevel Γ' e`. -/
theorem compositionFactor_of_isCongruenceSubgroup
    (h : IsCongruenceSubgroup Γ'.liftSL)
    {H K : Subgroup (modularTriple Γ' e).monodromyGroup}
    (hH : H.IsSubnormal) (hKH : K ≤ H) [(K.subgroupOf H).Normal]
    [IsSimpleGroup (H ⧸ K.subgroupOf H)]
    (hnc : ¬ IsMulCommutative (H ⧸ K.subgroupOf H)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ generalLevel Γ' e ∧
      Nonempty ((H ⧸ K.subgroupOf H) ≃* PSL(2, ZMod ℓ)) :=
  TauCeti.CongruenceSubgroup.exists_prime_dvd_and_mulEquiv_of_Gamma_le_liftSL
    (NeZero.ne (generalLevel Γ' e)) ((isCongruenceSubgroup_liftSL_iff Γ' e).mp h) hnc
    ((TauCeti.HasSubnormalSection.mk_quotient hH hKH).congr_left
      (monodromyGroupModularTripleMulEquivQuotientNormalCore Γ' e))

/-- **Alternating-section noncongruence theorem for the monodromy group:** if
`(modularTriple Γ' e).monodromyGroup` admits `alternatingGroup α` (`6 ≤ Nat.card α`) as a
subnormal section, then `±Γ'` is not a congruence subgroup. -/
theorem not_isCongruenceSubgroup_liftSL_of_hasSubnormalSection_monodromyGroup_alternatingGroup
    {α : Type*} [Fintype α] [DecidableEq α] (hα : 6 ≤ Nat.card α)
    (hsec : TauCeti.HasSubnormalSection (modularTriple Γ' e).monodromyGroup (alternatingGroup α)) :
    ¬ IsCongruenceSubgroup Γ'.liftSL :=
  TauCeti.CongruenceSubgroup.not_isCongruenceSubgroup_liftSL_of_hasSubnormalSection_alternatingGroup
    hα (hsec.congr_left (monodromyGroupModularTripleMulEquivQuotientNormalCore Γ' e))

/-- **Alternating monodromy noncongruence theorem (`A_n`, `n ≥ 6`):** if
`(modularTriple Γ' e).monodromyGroup ≃* alternatingGroup α` with `6 ≤ Nat.card α`, then `±Γ'` is
not a congruence subgroup. -/
theorem not_isCongruenceSubgroup_liftSL_of_monodromyGroup_mulEquiv_alternatingGroup
    {α : Type*} [Fintype α] [DecidableEq α] (hα : 6 ≤ Nat.card α)
    (hiso : (modularTriple Γ' e).monodromyGroup ≃* alternatingGroup α) :
    ¬ IsCongruenceSubgroup Γ'.liftSL :=
  open TauCeti.CongruenceSubgroup in
  not_isCongruenceSubgroup_liftSL_of_quotient_normalCore_mulEquiv_alternatingGroup hα
    ((monodromyGroupModularTripleMulEquivQuotientNormalCore Γ' e).symm.trans hiso)

/-- **Symmetric monodromy noncongruence theorem (`S_n`, `n ≥ 6`):** if
`(modularTriple Γ' e).monodromyGroup ≃* Equiv.Perm α` with `6 ≤ Nat.card α`, then `±Γ'` is not a
congruence subgroup. -/
theorem not_isCongruenceSubgroup_liftSL_of_monodromyGroup_mulEquiv_perm
    {α : Type*} [Finite α] (hα : 6 ≤ Nat.card α)
    (hiso : (modularTriple Γ' e).monodromyGroup ≃* Equiv.Perm α) :
    ¬ IsCongruenceSubgroup Γ'.liftSL :=
  open TauCeti.CongruenceSubgroup in
  not_isCongruenceSubgroup_liftSL_of_quotient_normalCore_mulEquiv_perm hα
    ((monodromyGroupModularTripleMulEquivQuotientNormalCore Γ' e).symm.trans hiso)

end TauCeti.ModularGroup
