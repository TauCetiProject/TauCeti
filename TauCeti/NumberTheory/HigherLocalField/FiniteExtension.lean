/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.NumberTheory.HigherLocalField.ResidueChain
public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
public import TauCeti.RingTheory.Valuation.ValuativeRel.FiniteExtension

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Valuation.IsTrivialOn
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
import TauCeti.RingTheory.Valuation.ValuativeRel.Finite
import TauCeti.RingTheory.Valuation.ValuativeRel.Henselian
import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup
import TauCeti.Topology.Algebra.ValuativeRel.FiniteExtension

/-!
# Finite extensions of higher local fields

Every field extension `L / F` between higher local fields of dimensions `m` and `n` satisfies
`m ≤ n` (`TauCeti.IsHigherLocalField.le_of_algebra`) and preserves the last residue characteristic
(`TauCeti.IsHigherLocalField.lastResidueChar_eq`). When `m = n`, any field extension `L / F`
between `n`-dimensional local fields automatically respects the valuative relations
(`TauCeti.IsHigherLocalField.valuativeExtension`) and is automatically finite-dimensional
(`TauCeti.IsHigherLocalField.finiteDimensional`), with no algebraicity assumption. More generally,
every algebraic extension between higher local fields of arbitrary dimensions `m` and `n` respects
their valuative relations (`TauCeti.IsHigherLocalField.valuativeExtension_of_isAlgebraic`),
preserves the dimension (`TauCeti.IsHigherLocalField.eq_of_isAlgebraic`), and is finite-dimensional
(`TauCeti.IsHigherLocalField.finiteDimensional_of_isAlgebraic`). Moreover, the valuative relation
of an `n`-dimensional local field `F` prolongs uniquely to any algebraic extension `L / F`
(`TauCeti.IsHigherLocalField.existsUnique_valuativeExtension`).

When `L / F` is a finite extension — separable or not — this unique prolonged valuative relation
makes `L` an `n`-dimensional local field (`TauCeti.IsHigherLocalField.of_finiteDimensional`,
`TauCeti.exists_valuativeRel_isHigherLocalField_of_finiteDimensional`). The residue-field
extension `𝓀[L] / 𝓀[F]` is again finite, so the canonical residue chains of `F` and `L` form a
sequence of finite compatible extensions of higher local fields `F^{(k)} ↪ L^{(k)}` for
`0 ≤ k ≤ n` (`TauCeti.IsHigherLocalField.iteratedResidueAlgebra`), compatible with the step
equivalences (`TauCeti.IsHigherLocalField.iteratedResidueFieldStepEquiv_algebraMap`).

Defining the `k`-th ramification index `e_k(L / F)` (`ramificationIdxAt`) as the ramification
index of `L^{(k)} / F^{(k)}` for `k : Fin n` (with `k = 0` at the top field `L / F` and
`k = n - 1` at `L_1 / K_1`) and the last residue degree `f(L / F) = [L_0 : K_0]`
(`lastResidueDegree`), we prove:

* the fundamental degree identity `[L : F] = f(L / F) ∏_{k : Fin n} e_k(L / F)`
  (`TauCeti.IsHigherLocalField.finrank_eq_lastResidueDegree_mul_prod_ramificationIdxAt`),
* tower multiplicativity for `F ⊆ E ⊆ L` (`ramificationIdxAt_tower`, `lastResidueDegree_tower`),
* invariance under `F`-algebra isomorphisms `L ≃ₐ[F] L'` (`ramificationIdxAt_congr`,
  `lastResidueDegree_congr`), and
* `|L_0| = |K_0|^{f(L / F)}` (`lastResidueCard_eq_pow`).

None of the results assume separability of `L / F` or of any intermediate residue extension.

## Main definitions

* `TauCeti.IsHigherLocalField.iteratedResidueAlgebra`: the canonical algebra structure
  `Algebra (hF.iteratedResidueField k hk) (hL.iteratedResidueField k hk)` for `k ≤ n`.
* `TauCeti.IsHigherLocalField.iteratedResidueFieldAlgEquiv`: the algebra isomorphism induced on
  step `k` by `L ≃ₐ[F] L'`.
* `TauCeti.IsHigherLocalField.ramificationIdxAt`: the ramification index at step `k : Fin n` of
  the residue chain.
* `TauCeti.IsHigherLocalField.lastResidueDegree`: the degree `[L_0 : K_0]` of the finite last
  residue fields.

## Main results

* `TauCeti.IsHigherLocalField.le_of_algebra` and `TauCeti.IsHigherLocalField.lastResidueChar_eq`:
  any field extension between higher local fields satisfies `m ≤ n` and preserves `char K_0`.
* `TauCeti.IsHigherLocalField.valuativeExtension` and
  `TauCeti.IsHigherLocalField.finiteDimensional`: any extension between `n`-dimensional local
  fields is automatically a finite `ValuativeExtension`.
* `TauCeti.IsHigherLocalField.valuativeExtension_of_isAlgebraic`,
  `TauCeti.IsHigherLocalField.isAlgebraic_residueField`,
  `TauCeti.IsHigherLocalField.eq_of_isAlgebraic`, and
  `TauCeti.IsHigherLocalField.finiteDimensional_of_isAlgebraic`: algebraic extensions between
  higher local fields preserve the valuation and dimension and are finite-dimensional.
* `TauCeti.IsHigherLocalField.existsUnique_valuativeExtension`: unique prolongation of the
  valuative relation to any algebraic extension.
* `TauCeti.IsHigherLocalField.of_finiteDimensional` and
  `TauCeti.exists_valuativeRel_isHigherLocalField_of_finiteDimensional`: a finite extension of an
  `n`-dimensional local field carries a unique extending valuative relation, for which it is an
  `n`-dimensional local field.
* `TauCeti.IsHigherLocalField.finrank_eq_lastResidueDegree_mul_prod_ramificationIdxAt`:
  `[L : F] = f(L / F) ∏_k e_k(L / F)`.
* `TauCeti.IsHigherLocalField.ramificationIdxAt_tower` and
  `TauCeti.IsHigherLocalField.lastResidueDegree_tower`: multiplicativity in towers.
* `TauCeti.IsHigherLocalField.ramificationIdxAt_congr` and
  `TauCeti.IsHigherLocalField.lastResidueDegree_congr`: invariance under `F`-algebra
  isomorphisms.

## References

* I. Zhukov, *Higher dimensional local fields*, in *Invitation to higher local fields*, Geometry &
  Topology Monographs 3 (2000), 5–18, §1.2.
* J.-P. Serre, *Local Fields*, Chapter II, §2, Proposition 3.
-/

public section

open ValuativeRel IsLocalRing

universe u v w

namespace TauCeti

namespace IsHigherLocalField

/-! ### Arbitrary extensions: dimension inequality, last residue characteristic, and rigidity -/

section General

/-- If the pullback of `valuation L` along `algebraMap F L` is trivial, then `algebraMap F L`
factors through `𝒪[L]` and induces a ring homomorphism `F →+* 𝓀[L]`. -/
private noncomputable def ringHomResidueFieldOfNotIsNontrivial
    {F : Type u} [Field F] {L : Type v} [Field L] [ValuativeRel L] [Algebra F L]
    (hnt : ¬ ((valuation L).comap (algebraMap F L)).IsNontrivial) : F →+* 𝓀[L] :=
  let hmem : ∀ x : F, algebraMap F L x ∈ 𝒪[L] := fun x ↦ by
    rw [Valuation.mem_integer_iff]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · by_contra! hgt
      apply hnt
      refine ⟨x, ?_, hgt.ne'⟩
      simpa only [Valuation.comap_apply, (valuation L).ne_zero_iff] using
        (map_ne_zero (algebraMap F L)).2 hx
  (IsLocalRing.residue 𝒪[L]).comp ((algebraMap F L).codRestrict 𝒪[L] hmem)

/-- **Monotonicity of dimension along field extensions**: if `F` is an `m`-dimensional local field
and `L` is an `n`-dimensional local field admitting an `F`-algebra structure, then `m ≤ n`. -/
theorem le_of_algebra {m n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] (hF : IsHigherLocalField m F) (hL : IsHigherLocalField n L) : m ≤ n := by
  suffices ∀ s m n {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
      [Algebra F L], m + n ≤ s → IsHigherLocalField m F → IsHigherLocalField n L → m ≤ n from
    this (m + n) m n le_rfl hF hL
  intro s
  induction s with
  | zero =>
    intro m n _ _ _ _ _ _ _ hs _ _
    omega
  | succ s ih =>
    intro m n F _ _ L _ _ _ hs hF hL
    cases m with
    | zero => exact Nat.zero_le n
    | succ m =>
      cases n with
      | zero =>
        have : Finite L := isHigherLocalField_zero_iff.1 hL
        have : Finite F := .of_injective _ (algebraMap F L).injective
        exact absurd hF.isNontrivial (not_isNontrivial_of_finite F)
      | succ n =>
        have := hF.henselianRing_integer
        have := hF.isNontrivial
        have := hF.isRankLeOne
        have := hL.isDiscrete
        have := hL.isRankLeOne
        let _ := hF.residueValuativeRel
        let _ := hL.residueValuativeRel
        by_cases hnt : ((valuation L).comap (algebraMap F L)).IsNontrivial
        · have : ValuativeExtension F L :=
            .of_isEquiv_comap ((algebraMap F L).isEquiv_comap_valuation_iff_isNontrivial.2 hnt)
          exact Nat.succ_le_succ (ih m n (by omega)
            hF.isHigherLocalField_residue hL.isHigherLocalField_residue)
        · let _ : Algebra F 𝓀[L] := (ringHomResidueFieldOfNotIsNontrivial hnt).toAlgebra
          exact (ih (m + 1) n (by omega) hF hL.isHigherLocalField_residue).trans (Nat.le_succ n)

/-- **Automatic valuation compatibility in equal dimension**: any field extension between two
`n`-dimensional local fields is automatically a `ValuativeExtension`, without assuming
algebraicity. -/
theorem valuativeExtension {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) :
    ValuativeExtension F L := by
  cases n with
  | zero =>
    have : Finite F := isHigherLocalField_zero_iff.1 hF
    exact ⟨fun {x y} ↦ (algebraMap F L).map_vle_map_iff_of_finite x y⟩
  | succ n =>
    have := hF.henselianRing_integer
    have := hF.isNontrivial
    have := hF.isRankLeOne
    have := hL.isDiscrete
    have := hL.isRankLeOne
    have hnt : ((valuation L).comap (algebraMap F L)).IsNontrivial := by
      by_contra htriv
      let _ := hL.residueValuativeRel
      let _ : Algebra F 𝓀[L] := (ringHomResidueFieldOfNotIsNontrivial htriv).toAlgebra
      exact Nat.not_succ_le_self n (hF.le_of_algebra hL.isHigherLocalField_residue)
    exact .of_isEquiv_comap ((algebraMap F L).isEquiv_comap_valuation_iff_isNontrivial.2 hnt)

/-- **Any field extension between higher local fields preserves the last residue characteristic**,
without assuming equal dimensions or algebraicity. -/
theorem lastResidueChar_eq {m n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] (hF : IsHigherLocalField m F) (hL : IsHigherLocalField n L) :
    hL.lastResidueChar = hF.lastResidueChar := by
  suffices ∀ s m n {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
      [Algebra F L], m + n = s → (hF : IsHigherLocalField m F) → (hL : IsHigherLocalField n L) →
      hL.lastResidueChar = hF.lastResidueChar from
    this (m + n) m n rfl hF hL
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m n F _ _ L _ _ _ hs hF hL
    cases n with
    | zero =>
      cases m with
      | zero =>
        rw [hL.lastResidueChar_zero, hF.lastResidueChar_zero]
        exact (Algebra.ringChar_eq F L).symm
      | succ m => exact absurd (hF.le_of_algebra hL) (Nat.not_succ_le_zero _)
    | succ n =>
      let _ := hL.residueValuativeRel
      rw [hL.lastResidueChar_succ]
      by_cases hnt : ((valuation L).comap (algebraMap F L)).IsNontrivial
      · cases m with
        | zero =>
          have : Finite F := isHigherLocalField_zero_iff.1 hF
          obtain ⟨x, hx0, hx1⟩ := hnt.exists_val_nontrivial
          have hx : x ≠ 0 := by rintro rfl; simp at hx0
          exact absurd (FiniteField.valuation_algebraMap_eq_one (valuation L) x hx) hx1
        | succ m =>
          have := hF.henselianRing_integer
          have := hF.isNontrivial
          have := hF.isRankLeOne
          have := hL.isDiscrete
          have := hL.isRankLeOne
          have : ValuativeExtension F L :=
            .of_isEquiv_comap ((algebraMap F L).isEquiv_comap_valuation_iff_isNontrivial.2 hnt)
          let _ := hF.residueValuativeRel
          rw [hF.lastResidueChar_succ]
          exact ih (m + n) (by omega) m n rfl
            hF.isHigherLocalField_residue hL.isHigherLocalField_residue
      · let _ : Algebra F 𝓀[L] := (ringHomResidueFieldOfNotIsNontrivial hnt).toAlgebra
        exact ih (m + n) (by omega) m n rfl hF hL.isHigherLocalField_residue

/-- **Automatic finiteness in equal dimension**: any field extension between two `n`-dimensional
local fields is automatically finite-dimensional, without assuming algebraicity. -/
theorem finiteDimensional {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) :
    FiniteDimensional F L := by
  induction n generalizing F L with
  | zero =>
    have : Finite L := isHigherLocalField_zero_iff.1 hL
    exact Module.Finite.of_finite
  | succ n ih =>
    have := hF.valuativeExtension hL
    have := hF.isNontrivial
    have := hF.isAdicComplete_maximalIdeal
    have := hL.isDiscreteValuationRing_integer
    let _ := hF.residueValuativeRel
    let _ := hL.residueValuativeRel
    have : FiniteDimensional 𝓀[F] 𝓀[L] :=
      ih hF.isHigherLocalField_residue hL.isHigherLocalField_residue
    exact ValuativeExtension.finiteDimensional_of_finite_residueField

end General

/-! ### Algebraic extensions: automatic compatibility, dimension, and unique prolongation -/

section Algebraic

/-- **Automatic valuation compatibility along algebraic extensions of higher local fields.**
The dimensions are not assumed equal; they are by `TauCeti.IsHigherLocalField.eq_of_isAlgebraic`. -/
theorem valuativeExtension_of_isAlgebraic {m n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] [Algebra.IsAlgebraic F L]
    (hF : IsHigherLocalField m F) (hL : IsHigherLocalField n L) :
    ValuativeExtension F L := by
  match m, n, hF, hL with
  | 0, _, hF, _ =>
    have : Finite F := isHigherLocalField_zero_iff.1 hF
    exact ⟨fun {x y} ↦ (algebraMap F L).map_vle_map_iff_of_finite x y⟩
  | _ + 1, 0, hF, hL =>
    have : Finite L := isHigherLocalField_zero_iff.1 hL
    have : Finite F := .of_injective _ (algebraMap F L).injective
    exact absurd hF.isNontrivial (not_isNontrivial_of_finite F)
  | _ + 1, _ + 1, hF, hL =>
    have := hF.henselianRing_integer
    have := hF.isNontrivial
    have := hF.isRankLeOne
    have := hL.isDiscrete
    have := hL.isNontrivial
    have := hL.isRankLeOne
    exact ValuativeExtension.of_isIntegral F L

/-- Along an algebraic extension of higher local fields, the induced residue-field extension
`𝓀[L] / 𝓀[F]` is algebraic. -/
theorem isAlgebraic_residueField {m n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] [Algebra.IsAlgebraic F L]
    (hF : IsHigherLocalField m F) (hL : IsHigherLocalField n L) :
    haveI := hF.valuativeExtension_of_isAlgebraic hL
    Algebra.IsAlgebraic 𝓀[F] 𝓀[L] := by
  have := hF.valuativeExtension_of_isAlgebraic hL
  exact Valuation.HasExtension.isAlgebraic_residueField (valuation F) (valuation L)

/-- **Algebraic extensions between higher local fields preserve the dimension.** -/
theorem eq_of_isAlgebraic {m n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] [Algebra.IsAlgebraic F L]
    (hF : IsHigherLocalField m F) (hL : IsHigherLocalField n L) : m = n := by
  induction m generalizing n F L with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      have : Finite F := isHigherLocalField_zero_iff.1 hF
      obtain ⟨x, hx0, hx1⟩ :=
        ((isNontrivial_iff_isNontrivial (valuation L)).1 hL.isNontrivial).exists_val_nontrivial
      exact ((valuation L).transcendental_of_ne_one F x ((valuation L).ne_zero_iff.1 hx0) hx1
        (Algebra.IsAlgebraic.isAlgebraic x)).elim
  | succ m ih =>
    cases n with
    | zero =>
      have : Finite L := isHigherLocalField_zero_iff.1 hL
      have : Finite F := .of_injective _ (algebraMap F L).injective
      exact absurd hF.isNontrivial (not_isNontrivial_of_finite F)
    | succ n =>
      have := hF.valuativeExtension_of_isAlgebraic hL
      have := hF.isAlgebraic_residueField hL
      let _ := hF.residueValuativeRel
      let _ := hL.residueValuativeRel
      rw [ih hF.isHigherLocalField_residue hL.isHigherLocalField_residue]

/-- **Unique prolongation of the valuative relation to any algebraic extension** of a higher local
field. -/
theorem existsUnique_valuativeExtension {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] (hF : IsHigherLocalField n F)
    (L : Type v) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] :
    ∃! _ : ValuativeRel L, ValuativeExtension F L := by
  have := hF.henselianRing_integer
  exact TauCeti.existsUnique_valuativeRel_valuativeExtension (K := F) (L := L)

/-- **Automatic finiteness of algebraic extensions between higher local fields.** Any algebraic
extension `L / F` between higher local fields is automatically finite-dimensional. -/
theorem finiteDimensional_of_isAlgebraic {m n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] [Algebra.IsAlgebraic F L]
    (hF : IsHigherLocalField m F) (hL : IsHigherLocalField n L) :
    FiniteDimensional F L := by
  obtain rfl := hF.eq_of_isAlgebraic hL
  exact hF.finiteDimensional hL

end Algebraic

/-! ### Finite extensions of higher local fields -/

section FiniteExtension

/-- **A finite compatible extension of an `n`-dimensional local field is an `n`-dimensional local
field**, without any separability hypothesis. -/
theorem of_finiteDimensional {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] [FiniteDimensional F L] [ValuativeExtension F L]
    (hF : IsHigherLocalField n F) : IsHigherLocalField n L := by
  induction n generalizing F L with
  | zero =>
    have : Finite F := isHigherLocalField_zero_iff.1 hF
    exact isHigherLocalField_zero_iff.2 (Module.finite_of_finite F)
  | succ n ih =>
    have := hF.isDiscrete
    have := hF.isNontrivial
    have := hF.isRankLeOne
    have := hF.isAdicComplete_maximalIdeal
    have : IsDiscrete L := ValuativeExtension.isDiscrete F
    have : IsNontrivial L := .of_valuativeExtension F
    have : IsRankLeOne L := ValuativeExtension.isRankLeOne F
    have hcomp : @CompleteSpace L (ValuativeRel.uniformSpace L) := by
      let _ := ValuativeRel.uniformSpace L
      have := ValuativeRel.isUniformAddGroup L
      exact ValuativeExtension.completeSpace_of_isAdicComplete F
    have : Module.Finite 𝓀[F] 𝓀[L] :=
      Valuation.HasExtension.finite_residueField (valuation F) (valuation L)
    let _ := hF.residueValuativeRel
    obtain ⟨v, hv⟩ := TauCeti.exists_valuativeRel_valuativeExtension (K := 𝓀[F]) (L := 𝓀[L])
    exact isHigherLocalField_succ_iff.2 ⟨‹_›, ‹_›, ‹_›, hcomp, v, ih hF.isHigherLocalField_residue⟩

/-- **Existence and uniqueness of the higher-local-field valuative relation on a finite
extension**, without any separability hypothesis. -/
theorem existsUnique_valuativeRel_of_finiteDimensional {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] (hF : IsHigherLocalField n F)
    (L : Type v) [Field L] [Algebra F L] [FiniteDimensional F L] :
    ∃! _ : ValuativeRel L, ValuativeExtension F L ∧ IsHigherLocalField n L := by
  obtain ⟨v, hv, huniq⟩ := hF.existsUnique_valuativeExtension L
  exact ⟨v, ⟨hv, @of_finiteDimensional n F _ _ L _ v _ _ hv hF⟩, fun w hw ↦ huniq w hw.1⟩

end FiniteExtension

/-! ### Functoriality of the residue chain along extensions -/

section ChainExtension

/-- The canonical algebra structure `Algebra F^{(k)} L^{(k)}` on step `k` of the residue chain
induced by an extension `L / F` of `n`-dimensional local fields. -/
@[implicit_reducible]
noncomputable def iteratedResidueAlgebra {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L)
    (k : ℕ) (hk : k ≤ n) :
    Algebra (hF.iteratedResidueField k hk) (hL.iteratedResidueField k hk) :=
  Nat.rec
    (motive := fun k ↦ ∀ {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
      {L : Type v} [Field L] [ValuativeRel L] [Algebra F L]
      (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) (hk : k ≤ n),
      Algebra (hF.iteratedResidueField k hk) (hL.iteratedResidueField k hk))
    (fun {_ _ _ _ _ _ _ inst} _ _ _ ↦ inst)
    (fun _ ih {n _ _ _ _ _ _ _} hF hL hk ↦
      match n, hF, hL, hk with
      | 0, _, _, hk => absurd hk (Nat.not_succ_le_zero _)
      | _ + 1, hF, hL, hk =>
        haveI := hF.valuativeExtension hL
        letI := hF.residueValuativeRel
        letI := hL.residueValuativeRel
        ih hF.isHigherLocalField_residue hL.isHigherLocalField_residue (Nat.le_of_succ_le_succ hk))
    k hF hL hk

/-- At `k = 0`, `iteratedResidueAlgebra` is the original algebra structure `Algebra F L`. -/
theorem iteratedResidueAlgebra_zero {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) :
    hF.iteratedResidueAlgebra hL 0 (Nat.zero_le n) = ‹Algebra F L› := (rfl)

/-- At `k + 1`, `iteratedResidueAlgebra` agrees with `iteratedResidueAlgebra` on the residue
fields `𝓀[F] → 𝓀[L]`. -/
theorem iteratedResidueAlgebra_succ {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] (hF : IsHigherLocalField (n + 1) F) (hL : IsHigherLocalField (n + 1) L)
    (k : ℕ) (hk : k + 1 ≤ n + 1) :
    haveI := hF.valuativeExtension hL
    letI := hF.residueValuativeRel
    letI := hL.residueValuativeRel
    hF.iteratedResidueAlgebra hL (k + 1) hk =
      hF.isHigherLocalField_residue.iteratedResidueAlgebra hL.isHigherLocalField_residue k
        (Nat.le_of_succ_le_succ hk) := (rfl)

/-- Every step `L^{(k)} / F^{(k)}` of the residue chain of an extension of `n`-dimensional local
fields is finite-dimensional. -/
theorem finiteDimensional_iteratedResidueField {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L)
    (k : ℕ) (hk : k ≤ n) :
    letI := hF.iteratedResidueAlgebra hL k hk
    FiniteDimensional (hF.iteratedResidueField k hk) (hL.iteratedResidueField k hk) := by
  let _ := hF.iteratedResidueAlgebra hL k hk
  exact (hF.isHigherLocalField_iteratedResidueField k hk).finiteDimensional
    (hL.isHigherLocalField_iteratedResidueField k hk)

/-- Every step `L^{(k)} / F^{(k)}` of the residue chain of an extension of `n`-dimensional local
fields is a `ValuativeExtension`. -/
theorem valuativeExtension_iteratedResidueField {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L)
    (k : ℕ) (hk : k ≤ n) :
    letI := hF.iteratedResidueAlgebra hL k hk
    ValuativeExtension (hF.iteratedResidueField k hk) (hL.iteratedResidueField k hk) := by
  let _ := hF.iteratedResidueAlgebra hL k hk
  exact (hF.isHigherLocalField_iteratedResidueField k hk).valuativeExtension
    (hL.isHigherLocalField_iteratedResidueField k hk)

/-- The step equivalences `iteratedResidueFieldStepEquiv` intertwine the residue-field algebra map
at step `k` with the induced algebra map at step `k + 1`. -/
theorem iteratedResidueFieldStepEquiv_algebraMap {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] {L : Type v} [Field L] [ValuativeRel L]
    [Algebra F L] (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L)
    (k : ℕ) (hk : k + 1 ≤ n)
    (x : 𝓀[hF.iteratedResidueField k (Nat.le_of_succ_le hk)]) :
    letI := hF.iteratedResidueAlgebra hL k (Nat.le_of_succ_le hk)
    haveI := hF.valuativeExtension_iteratedResidueField hL k (Nat.le_of_succ_le hk)
    letI := hF.iteratedResidueAlgebra hL (k + 1) hk
    hL.iteratedResidueFieldStepEquiv k hk
        (algebraMap 𝓀[hF.iteratedResidueField k (Nat.le_of_succ_le hk)]
          𝓀[hL.iteratedResidueField k (Nat.le_of_succ_le hk)] x) =
      algebraMap (hF.iteratedResidueField (k + 1) hk) (hL.iteratedResidueField (k + 1) hk)
        (hF.iteratedResidueFieldStepEquiv k hk x) := by
  induction k generalizing n F L with
  | zero =>
    cases n with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ n =>
      rw [hL.iteratedResidueFieldStepEquiv_zero, hF.iteratedResidueFieldStepEquiv_zero]
      rfl
  | succ k ih =>
    cases n with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ n =>
      have := hF.valuativeExtension hL
      let _ := hF.residueValuativeRel
      let _ := hL.residueValuativeRel
      rw [hL.iteratedResidueFieldStepEquiv_succ k hk, hF.iteratedResidueFieldStepEquiv_succ k hk]
      exact ih hF.isHigherLocalField_residue hL.isHigherLocalField_residue
        (Nat.le_of_succ_le_succ hk) x

/-- The induced algebra structure on step `k` of a self-extension `F / F` is `Algebra.id`. -/
theorem iteratedResidueAlgebra_self {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] (hF : IsHigherLocalField n F) (k : ℕ) (hk : k ≤ n) :
    hF.iteratedResidueAlgebra hF k hk = Algebra.id (hF.iteratedResidueField k hk) := by
  induction k generalizing n F with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ n =>
      have := hF.valuativeExtension hF
      have halg : (TauCeti.residueFieldAlgebra (K := F) (L := F)) = Algebra.id 𝓀[F] := by
        apply Algebra.algebra_ext
        intro x
        obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
        exact (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
          (valuation F) (valuation F) y).trans
          (congrArg (residue 𝒪[F]) (Subtype.ext
            ((Valuation.HasExtension.val_algebraMap y).trans
              (Algebra.algebraMap_self_apply (y : F)))))
      have hstep : ∀ (alg : Algebra 𝓀[F] 𝓀[F]), alg = Algebra.id 𝓀[F] →
          @iteratedResidueAlgebra n 𝓀[F] _ hF.residueValuativeRel 𝓀[F] _ hF.residueValuativeRel
            alg hF.isHigherLocalField_residue hF.isHigherLocalField_residue k
            (Nat.le_of_succ_le_succ hk) =
          Algebra.id (@iteratedResidueField n 𝓀[F] _ hF.residueValuativeRel
            hF.isHigherLocalField_residue k (Nat.le_of_succ_le_succ hk)) := by
        rintro _ rfl
        exact @ih n 𝓀[F] _ hF.residueValuativeRel hF.isHigherLocalField_residue
          (Nat.le_of_succ_le_succ hk)
      exact (hF.iteratedResidueAlgebra_succ hF k hk).trans (hstep _ halg)

/-- In a tower `F ⊆ E ⊆ L` of `n`-dimensional local fields, the induced algebras at step `k` form
a scalar tower. -/
theorem isScalarTower_iteratedResidueField {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F]
    {E : Type v} [Field E] [ValuativeRel E]
    {L : Type w} [Field L] [ValuativeRel L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (hF : IsHigherLocalField n F) (hE : IsHigherLocalField n E) (hL : IsHigherLocalField n L)
    (k : ℕ) (hk : k ≤ n) :
    letI := hF.iteratedResidueAlgebra hE k hk
    letI := hE.iteratedResidueAlgebra hL k hk
    letI := hF.iteratedResidueAlgebra hL k hk
    IsScalarTower (hF.iteratedResidueField k hk) (hE.iteratedResidueField k hk)
      (hL.iteratedResidueField k hk) := by
  induction k generalizing n F E L with
  | zero => exact ‹IsScalarTower F E L›
  | succ k ih =>
    cases n with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ n =>
      have := hF.valuativeExtension hE
      have := hE.valuativeExtension hL
      have := hF.valuativeExtension hL
      have := TauCeti.isScalarTower_integerRing F E L
      exact @ih n 𝓀[F] _ hF.residueValuativeRel 𝓀[E] _ hE.residueValuativeRel
        𝓀[L] _ hL.residueValuativeRel _ _ _ _
        hF.isHigherLocalField_residue hE.isHigherLocalField_residue
        hL.isHigherLocalField_residue (Nat.le_of_succ_le_succ hk)

private theorem iteratedResidueFieldEquivOfRingEquiv_algebraMap {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F]
    {L : Type v} [Field L] [ValuativeRel L] [Algebra F L]
    {L' : Type w} [Field L'] [ValuativeRel L'] [Algebra F L']
    (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) (hL' : IsHigherLocalField n L')
    (e : L ≃ₐ[F] L') (k : ℕ) (hk : k ≤ n) :
    letI := hF.iteratedResidueAlgebra hL k hk
    letI := hF.iteratedResidueAlgebra hL' k hk
    ∀ r : hF.iteratedResidueField k hk,
      hL.iteratedResidueFieldEquivOfRingEquiv hL' e.toRingEquiv k hk
          (algebraMap (hF.iteratedResidueField k hk) (hL.iteratedResidueField k hk) r) =
        algebraMap (hF.iteratedResidueField k hk) (hL'.iteratedResidueField k hk) r := by
  induction k generalizing n F L L' with
  | zero =>
    intro r
    rw [hL.iteratedResidueFieldEquivOfRingEquiv_zero hL' e.toRingEquiv]
    exact e.commutes r
  | succ k ih =>
    cases n with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ n =>
      have := hF.valuativeExtension hL
      have := hF.valuativeExtension hL'
      let eres : 𝓀[L] ≃ₐ[𝓀[F]] 𝓀[L'] := AlgEquiv.ofCommutes
        (e.toRingEquiv.residueFieldEquivOfVleIff (hL.map_vle_map_iff hL' e.toRingEquiv))
        fun x ↦ by
          obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
          rw [ValuativeExtension.residueField_algebraMap_residue,
            ValuativeExtension.residueField_algebraMap_residue,
            RingEquiv.residueFieldEquivOfVleIff_residue]
          exact congrArg (residue 𝒪[L'])
            (Subtype.ext (by simp [Valuation.HasExtension.val_algebraMap]))
      intro r
      rw [hL.iteratedResidueFieldEquivOfRingEquiv_succ hL' e.toRingEquiv k hk]
      exact @ih n 𝓀[F] _ hF.residueValuativeRel 𝓀[L] _ hL.residueValuativeRel _
        𝓀[L'] _ hL'.residueValuativeRel _
        hF.isHigherLocalField_residue hL.isHigherLocalField_residue
        hL'.isHigherLocalField_residue eres (Nat.le_of_succ_le_succ hk) r

/-- An `F`-algebra isomorphism `L ≃ₐ[F] L'` between `n`-dimensional local fields extending `F`
induces a canonical `F^{(k)}`-algebra isomorphism at every step `k ≤ n` of the residue chain. -/
noncomputable def iteratedResidueFieldAlgEquiv {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F]
    {L : Type v} [Field L] [ValuativeRel L] [Algebra F L]
    {L' : Type w} [Field L'] [ValuativeRel L'] [Algebra F L']
    (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) (hL' : IsHigherLocalField n L')
    (e : L ≃ₐ[F] L') (k : ℕ) (hk : k ≤ n) :
    letI := hF.iteratedResidueAlgebra hL k hk
    letI := hF.iteratedResidueAlgebra hL' k hk
    hL.iteratedResidueField k hk ≃ₐ[hF.iteratedResidueField k hk] hL'.iteratedResidueField k hk :=
  letI := hF.iteratedResidueAlgebra hL k hk
  letI := hF.iteratedResidueAlgebra hL' k hk
  AlgEquiv.ofCommutes (hL.iteratedResidueFieldEquivOfRingEquiv hL' e.toRingEquiv k hk)
    (hF.iteratedResidueFieldEquivOfRingEquiv_algebraMap hL hL' e k hk)

/-- The underlying ring equivalence of `iteratedResidueFieldAlgEquiv` is
`iteratedResidueFieldEquivOfRingEquiv`. -/
@[simp]
theorem iteratedResidueFieldAlgEquiv_toRingEquiv {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F]
    {L : Type v} [Field L] [ValuativeRel L] [Algebra F L]
    {L' : Type w} [Field L'] [ValuativeRel L'] [Algebra F L']
    (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) (hL' : IsHigherLocalField n L')
    (e : L ≃ₐ[F] L') (k : ℕ) (hk : k ≤ n) :
    letI := hF.iteratedResidueAlgebra hL k hk
    letI := hF.iteratedResidueAlgebra hL' k hk
    (hF.iteratedResidueFieldAlgEquiv hL hL' e k hk).toRingEquiv =
      hL.iteratedResidueFieldEquivOfRingEquiv hL' e.toRingEquiv k hk :=
  (rfl)

/-- Applying `iteratedResidueFieldAlgEquiv` agrees with `iteratedResidueFieldEquivOfRingEquiv`. -/
@[simp]
theorem iteratedResidueFieldAlgEquiv_apply {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F]
    {L : Type v} [Field L] [ValuativeRel L] [Algebra F L]
    {L' : Type w} [Field L'] [ValuativeRel L'] [Algebra F L']
    (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) (hL' : IsHigherLocalField n L')
    (e : L ≃ₐ[F] L') (k : ℕ) (hk : k ≤ n) (x : hL.iteratedResidueField k hk) :
    letI := hF.iteratedResidueAlgebra hL k hk
    letI := hF.iteratedResidueAlgebra hL' k hk
    hF.iteratedResidueFieldAlgEquiv hL hL' e k hk x =
      hL.iteratedResidueFieldEquivOfRingEquiv hL' e.toRingEquiv k hk x :=
  (rfl)

end ChainExtension

/-! ### Ramification indices, last residue degree, and `[L : F] = f ∏ e_i` -/

section DegreeFormula

variable {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
  {L : Type v} [Field L] [ValuativeRel L] [Algebra F L]

/-- The ramification index at step `k : Fin n` of the residue chain of an extension `L / F` of
`n`-dimensional local fields: `k = 0` is the top ramification index `e(L / F)`, and in general
step `k` is `e(L_{n - k} / K_{n - k})`. It is defined canonically from the field extension, with
no choice of local parameters. -/
noncomputable def ramificationIdxAt (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L)
    (k : Fin n) : ℕ :=
  letI := hF.iteratedResidueAlgebra hL k.val (Nat.le_of_lt k.isLt)
  (valuation (hL.iteratedResidueField k.val (Nat.le_of_lt k.isLt))).ramificationIdx
    (hF.iteratedResidueField k.val (Nat.le_of_lt k.isLt))

/-- The defining equation of `ramificationIdxAt`. -/
theorem ramificationIdxAt_def (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L)
    (k : Fin n) :
    letI := hF.iteratedResidueAlgebra hL k.val (Nat.le_of_lt k.isLt)
    hF.ramificationIdxAt hL k =
      (valuation (hL.iteratedResidueField k.val (Nat.le_of_lt k.isLt))).ramificationIdx
        (hF.iteratedResidueField k.val (Nat.le_of_lt k.isLt)) := (rfl)

/-- The last residue degree `f(L / F) = [L_0 : K_0]` of an extension `L / F` of `n`-dimensional
local fields. -/
noncomputable def lastResidueDegree (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) :
    ℕ :=
  letI := hF.iteratedResidueAlgebra hL n le_rfl
  Module.finrank hF.lastResidueField hL.lastResidueField

/-- The defining equation of `lastResidueDegree`. -/
theorem lastResidueDegree_def (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) :
    letI := hF.iteratedResidueAlgebra hL n le_rfl
    hF.lastResidueDegree hL = Module.finrank hF.lastResidueField hL.lastResidueField := (rfl)

/-- At `k = 0`, `ramificationIdxAt` is the valuation ramification index of `L / F`. -/
theorem ramificationIdxAt_zero (hF : IsHigherLocalField (n + 1) F)
    (hL : IsHigherLocalField (n + 1) L) :
    hF.ramificationIdxAt hL 0 = (valuation L).ramificationIdx F := (rfl)

/-- At `k.succ`, `ramificationIdxAt` equals `ramificationIdxAt` for the residue-field extension
`𝓀[L] / 𝓀[F]` at `k`. -/
theorem ramificationIdxAt_succ (hF : IsHigherLocalField (n + 1) F)
    (hL : IsHigherLocalField (n + 1) L) (k : Fin n) :
    haveI := hF.valuativeExtension hL
    letI := hF.residueValuativeRel
    letI := hL.residueValuativeRel
    hF.ramificationIdxAt hL k.succ =
      hF.isHigherLocalField_residue.ramificationIdxAt hL.isHigherLocalField_residue k := (rfl)

/-- At every step `k : Fin n`, `ramificationIdxAt` agrees with the ideal-theoretic ramification
index `Ideal.ramificationIdx 𝓂[L^{(k)}] 𝒪[F^{(k)}]`. -/
theorem ramificationIdxAt_eq_ideal_ramificationIdx (hF : IsHigherLocalField n F)
    (hL : IsHigherLocalField n L) (k : Fin n) :
    letI := hF.iteratedResidueAlgebra hL k.val (Nat.le_of_lt k.isLt)
    haveI := hF.valuativeExtension_iteratedResidueField hL k.val (Nat.le_of_lt k.isLt)
    hF.ramificationIdxAt hL k =
      Ideal.ramificationIdx 𝓂[hL.iteratedResidueField k.val (Nat.le_of_lt k.isLt)]
        𝒪[hF.iteratedResidueField k.val (Nat.le_of_lt k.isLt)] := by
  let _ := hF.iteratedResidueAlgebra hL k.val (Nat.le_of_lt k.isLt)
  have := hF.valuativeExtension_iteratedResidueField hL k.val (Nat.le_of_lt k.isLt)
  have := (hF.isHigherLocalField_iteratedResidueField_of_succ_le k.val
    k.isLt).isDiscreteValuationRing_integer
  have := (hL.isHigherLocalField_iteratedResidueField_of_succ_le k.val
    k.isLt).isDiscreteValuationRing_integer
  exact Valuation.ramificationIdx_eq_ideal_ramificationIdx
    (valuation (hF.iteratedResidueField k.val (Nat.le_of_lt k.isLt)))
    (valuation (hL.iteratedResidueField k.val (Nat.le_of_lt k.isLt)))

/-- At `k = 0`, `ramificationIdxAt` equals `Ideal.ramificationIdx 𝓂[L] 𝒪[F]`. -/
theorem ramificationIdxAt_zero_eq_ideal_ramificationIdx (hF : IsHigherLocalField (n + 1) F)
    (hL : IsHigherLocalField (n + 1) L) :
    haveI := hF.valuativeExtension hL
    hF.ramificationIdxAt hL 0 = Ideal.ramificationIdx 𝓂[L] 𝒪[F] :=
  hF.ramificationIdxAt_eq_ideal_ramificationIdx hL 0

/-- Every ramification index along the residue chain is positive. -/
theorem ramificationIdxAt_pos (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L)
    (k : Fin n) : 0 < hF.ramificationIdxAt hL k := by
  let _ := hF.iteratedResidueAlgebra hL k.val (Nat.le_of_lt k.isLt)
  have := hF.valuativeExtension_iteratedResidueField hL k.val (Nat.le_of_lt k.isLt)
  have := (hF.isHigherLocalField_iteratedResidueField_of_succ_le k.val
    k.isLt).isDiscreteValuationRing_integer
  have := (hL.isHigherLocalField_iteratedResidueField_of_succ_le k.val
    k.isLt).isDiscreteValuationRing_integer
  exact Valuation.HasExtension.ramificationIdx_pos
    (valuation (hF.iteratedResidueField k.val (Nat.le_of_lt k.isLt)))
    (valuation (hL.iteratedResidueField k.val (Nat.le_of_lt k.isLt)))

/-- The last residue degree of an extension of `0`-dimensional local fields is `[L : F]`. -/
@[simp]
theorem lastResidueDegree_zero (hF : IsHigherLocalField 0 F) (hL : IsHigherLocalField 0 L) :
    hF.lastResidueDegree hL = Module.finrank F L := (rfl)

/-- The last residue degree of an extension of `(n + 1)`-dimensional local fields equals that of
its residue-field extension `𝓀[L] / 𝓀[F]`. -/
theorem lastResidueDegree_succ (hF : IsHigherLocalField (n + 1) F)
    (hL : IsHigherLocalField (n + 1) L) :
    haveI := hF.valuativeExtension hL
    letI := hF.residueValuativeRel
    letI := hL.residueValuativeRel
    hF.lastResidueDegree hL =
      hF.isHigherLocalField_residue.lastResidueDegree hL.isHigherLocalField_residue := (rfl)

/-- The last residue degree of an extension of `n`-dimensional local fields is positive. -/
theorem lastResidueDegree_pos (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) :
    0 < hF.lastResidueDegree hL := by
  let _ := hF.iteratedResidueAlgebra hL n le_rfl
  have := hF.finiteDimensional_iteratedResidueField hL n le_rfl
  exact Module.finrank_pos

/-- **The fundamental degree identity for an extension of `n`-dimensional local fields**:
`[L : F] = f(L / F) ∏_{k : Fin n} e_k(L / F)`, without any separability hypothesis. -/
theorem finrank_eq_lastResidueDegree_mul_prod_ramificationIdxAt (hF : IsHigherLocalField n F)
    (hL : IsHigherLocalField n L) :
    Module.finrank F L = hF.lastResidueDegree hL * ∏ k : Fin n, hF.ramificationIdxAt hL k := by
  induction n generalizing F L with
  | zero => simp
  | succ n ih =>
    have := hF.valuativeExtension hL
    have := hF.isAdicComplete_maximalIdeal
    let _ := hF.residueValuativeRel
    let _ := hL.residueValuativeRel
    rw [Fin.prod_univ_succ, ramificationIdxAt_zero, lastResidueDegree_succ]
    simp_rw [ramificationIdxAt_succ]
    rw [← ValuativeExtension.ramificationIdx_mul_finrank_residueField (K := F) (L := L),
      ih hF.isHigherLocalField_residue hL.isHigherLocalField_residue]
    ring

/-- Each ramification index `e_k(L / F)` divides `[L : F]`. -/
theorem ramificationIdxAt_dvd_finrank (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L)
    (k : Fin n) : hF.ramificationIdxAt hL k ∣ Module.finrank F L := by
  rw [hF.finrank_eq_lastResidueDegree_mul_prod_ramificationIdxAt hL]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) _

/-- The last residue degree `f(L / F)` divides `[L : F]`. -/
theorem lastResidueDegree_dvd_finrank (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) :
    hF.lastResidueDegree hL ∣ Module.finrank F L := by
  rw [hF.finrank_eq_lastResidueDegree_mul_prod_ramificationIdxAt hL]
  exact dvd_mul_right _ _

/-- **Isomorphism invariance of the ramification indices**: isomorphic extensions of `F` have the
same ramification index at every step of the residue chain. -/
theorem ramificationIdxAt_congr
    {L' : Type w} [Field L'] [ValuativeRel L'] [Algebra F L']
    (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) (hL' : IsHigherLocalField n L')
    (e : L ≃ₐ[F] L') (k : Fin n) :
    hF.ramificationIdxAt hL k = hF.ramificationIdxAt hL' k := by
  let _ := hF.iteratedResidueAlgebra hL k.val (Nat.le_of_lt k.isLt)
  let _ := hF.iteratedResidueAlgebra hL' k.val (Nat.le_of_lt k.isLt)
  let ek := hF.iteratedResidueFieldAlgEquiv hL hL' e k.val (Nat.le_of_lt k.isLt)
  have heq : (valuation (hL.iteratedResidueField k.val (Nat.le_of_lt k.isLt))).IsEquiv
      ((valuation (hL'.iteratedResidueField k.val (Nat.le_of_lt k.isLt))).comap
        (ek : _ →+* _)) := by
    intro x y
    simp only [Valuation.comap_apply, ← (valuation _).vle_iff_le]
    exact (hL.iteratedResidueFieldEquivOfRingEquiv_vle_iff hL' e.toRingEquiv k.val
      (Nat.le_of_lt k.isLt) x y).symm
  exact heq.ramificationIdx_eq.trans
    (Valuation.ramificationIdx_comap_algEquiv
      (valuation (hL'.iteratedResidueField k.val (Nat.le_of_lt k.isLt))) ek)

/-- **Isomorphism invariance of the last residue degree.** -/
theorem lastResidueDegree_congr
    {L' : Type w} [Field L'] [ValuativeRel L'] [Algebra F L']
    (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) (hL' : IsHigherLocalField n L')
    (e : L ≃ₐ[F] L') :
    hF.lastResidueDegree hL = hF.lastResidueDegree hL' := by
  let _ := hF.iteratedResidueAlgebra hL n le_rfl
  let _ := hF.iteratedResidueAlgebra hL' n le_rfl
  exact (hF.iteratedResidueFieldAlgEquiv hL hL' e n le_rfl).toLinearEquiv.finrank_eq

/-- The cardinality of the last residue field of `L` is `|K_0|^{f(L / F)}`. -/
theorem lastResidueCard_eq_pow (hF : IsHigherLocalField n F) (hL : IsHigherLocalField n L) :
    hL.lastResidueCard = hF.lastResidueCard ^ hF.lastResidueDegree hL := by
  let _ := hF.iteratedResidueAlgebra hL n le_rfl
  have := hF.finiteDimensional_iteratedResidueField hL n le_rfl
  rw [lastResidueCard_def, lastResidueCard_def]
  exact Module.natCard_eq_pow_finrank (K := hF.lastResidueField) (V := hL.lastResidueField)

end DegreeFormula

section SelfAndTower

/-- Every ramification index of a self-extension `F / F` equals `1`. -/
@[simp]
theorem ramificationIdxAt_self {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
    (hF : IsHigherLocalField n F) (k : Fin n) :
    hF.ramificationIdxAt hF k = 1 := by
  have hstep : ∀ (alg : Algebra (hF.iteratedResidueField k.val (Nat.le_of_lt k.isLt))
        (hF.iteratedResidueField k.val (Nat.le_of_lt k.isLt))),
      alg = Algebra.id _ →
      @Valuation.ramificationIdx _ _ _ _
        (valuation (hF.iteratedResidueField k.val (Nat.le_of_lt k.isLt)))
        (hF.iteratedResidueField k.val (Nat.le_of_lt k.isLt)) _ alg = 1 := by
    rintro _ rfl
    exact Valuation.ramificationIdx_self _
  exact hstep _ (hF.iteratedResidueAlgebra_self k.val (Nat.le_of_lt k.isLt))

/-- The last residue degree of a self-extension `F / F` equals `1`. -/
@[simp]
theorem lastResidueDegree_self {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
    (hF : IsHigherLocalField n F) :
    hF.lastResidueDegree hF = 1 := by
  have hstep : ∀ (alg : Algebra hF.lastResidueField hF.lastResidueField),
      alg = Algebra.id _ →
      @Module.finrank hF.lastResidueField hF.lastResidueField _ _ alg.toModule = 1 := by
    rintro _ rfl
    exact Module.finrank_self _
  exact hstep _ (hF.iteratedResidueAlgebra_self n le_rfl)

/-- **Multiplicativity of ramification indices in a tower** `F ⊆ E ⊆ L` of `n`-dimensional local
fields. -/
theorem ramificationIdxAt_tower {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F]
    {E : Type v} [Field E] [ValuativeRel E]
    {L : Type w} [Field L] [ValuativeRel L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (hF : IsHigherLocalField n F) (hE : IsHigherLocalField n E) (hL : IsHigherLocalField n L)
    (k : Fin n) :
    hF.ramificationIdxAt hL k = hF.ramificationIdxAt hE k * hE.ramificationIdxAt hL k := by
  let _ := hF.iteratedResidueAlgebra hE k.val (Nat.le_of_lt k.isLt)
  let _ := hE.iteratedResidueAlgebra hL k.val (Nat.le_of_lt k.isLt)
  let _ := hF.iteratedResidueAlgebra hL k.val (Nat.le_of_lt k.isLt)
  have := hF.isScalarTower_iteratedResidueField hE hL k.val (Nat.le_of_lt k.isLt)
  have := hE.valuativeExtension_iteratedResidueField hL k.val (Nat.le_of_lt k.isLt)
  exact Valuation.ramificationIdx_tower (hF.iteratedResidueField k.val (Nat.le_of_lt k.isLt))
    (valuation (hE.iteratedResidueField k.val (Nat.le_of_lt k.isLt)))
    (valuation (hL.iteratedResidueField k.val (Nat.le_of_lt k.isLt)))

/-- **Multiplicativity of the last residue degree in a tower** `F ⊆ E ⊆ L` of `n`-dimensional
local fields. -/
theorem lastResidueDegree_tower {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F]
    {E : Type v} [Field E] [ValuativeRel E]
    {L : Type w} [Field L] [ValuativeRel L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (hF : IsHigherLocalField n F) (hE : IsHigherLocalField n E) (hL : IsHigherLocalField n L) :
    hF.lastResidueDegree hE * hE.lastResidueDegree hL = hF.lastResidueDegree hL := by
  let _ := hF.iteratedResidueAlgebra hE n le_rfl
  let _ := hE.iteratedResidueAlgebra hL n le_rfl
  let _ := hF.iteratedResidueAlgebra hL n le_rfl
  have := hF.isScalarTower_iteratedResidueField hE hL n le_rfl
  have := hF.finiteDimensional_iteratedResidueField hE n le_rfl
  have := hE.finiteDimensional_iteratedResidueField hL n le_rfl
  exact Module.finrank_mul_finrank hF.lastResidueField hE.lastResidueField hL.lastResidueField

end SelfAndTower

end IsHigherLocalField

/-- **Finite extensions of higher local fields.** A finite extension `L` of an `n`-dimensional
local field `F`, separable or not, carries a valuative relation extending that of `F` for which
it is an `n`-dimensional local field. -/
theorem exists_valuativeRel_isHigherLocalField_of_finiteDimensional {n : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] (h : IsHigherLocalField n F)
    (L : Type v) [Field L] [Algebra F L] [FiniteDimensional F L] :
    ∃ _ : ValuativeRel L, ValuativeExtension F L ∧ IsHigherLocalField n L :=
  (h.existsUnique_valuativeRel_of_finiteDimensional L).exists

end TauCeti
