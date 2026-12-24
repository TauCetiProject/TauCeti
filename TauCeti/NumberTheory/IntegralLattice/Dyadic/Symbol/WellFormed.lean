/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Canonical
import TauCeti.NumberTheory.Padics.BilinearForm.Classification.Compartment

/-!
# Well-formed `2`-adic symbols

A `2`-adic symbol `TauCeti.TwoAdicSymbol` is arbitrary combinatorial data: ranks, types, signs and
oddities. The symbol of a Jordan splitting of a symmetric form over `ℤ_[2]` satisfies three local
conditions on each constituent `q_t^{ε n}` of type I (Conway–Sloane, SPLAG Chapter 15, §7.6):

* the oddity `t` has the parity of the rank `n`;
* in rank one, the sign is `χ₈(t)`, so the constituent is `q_{±1}^{+1}` or `q_{±3}^{-1}`
  (`TauCeti.TwoAdicSymbol.IsRankOneCompatible`);
* in rank two, the oddity is not `4` when `ε = +1`, and not `0` when `ε = -1`.

These are the conditions of `TauCeti.TwoAdicSymbol.IsWellFormed`, and they are decidable. A
constituent of type I has an orthogonal basis of units `u₁, …, uₙ`, whose sum is the oddity and
whose product has `χ₈` equal to the sign. A sum of `n` odd residues has the parity of `n`; in rank
one the oddity and the determinant are the same unit; and in rank two the ten pairs of odd
residues modulo `8` give the oddities `0, 2, 6` for the sign `+1` and `2, 4, 6` for the sign `-1`.
The conditions on a single constituent are
`LinearMap.BilinForm.IsJordanSplitting.castHom_constituentOddity`,
`LinearMap.BilinForm.IsJordanSplitting.isRankOneCompatible_twoAdicSymbol` and
`LinearMap.BilinForm.IsJordanSplitting.constituentOddity_ne_of_finrank_eq_two`.

For example `⟨1⟩` is `1_1^{+1}` and `⟨3⟩` is `1_3^{-1}`, while `1_3^{+1}` and `1_1^{-1}` are the
symbols of no form.

## Main definitions

* `TauCeti.TwoAdicSymbol.IsWellFormed`: the local conditions on the constituents of type I.

## Main results

* `LinearMap.BilinForm.IsJordanSplitting.isWellFormed_twoAdicSymbol`: the `2`-adic symbol of a
  Jordan splitting of a symmetric form over `ℤ_[2]` is well formed.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.6.
* D. Allcock, I. Gal and A. Mark, *The Conway–Sloane calculus for 2-adic lattices*,
  L'Enseignement Math. 66 (2020), §5.
-/

public section

open Module ZMod

namespace TauCeti.TwoAdicSymbol

/-- **Well-formed `2`-adic symbol.** Every constituent of type I, of rank `n`, sign `ε` and
oddity `t`, satisfies the local conditions of Conway–Sloane: `t ≡ n (mod 2)`; if `n = 1`, then
`ε = χ₈(t)`; and if `n = 2`, then `t ≠ 4` when `ε = +1` and `t ≠ 0` when `ε = -1`. The symbol of
every Jordan splitting is well formed
(`LinearMap.BilinForm.IsJordanSplitting.isWellFormed_twoAdicSymbol`). The sign is encoded as a
boolean, `true` for `-1`. -/
structure IsWellFormed (S : TwoAdicSymbol) : Prop where
  /-- The oddity of a constituent of type I has the parity of its rank. -/
  castHom_oddity : ∀ i ∈ S.typeI,
    ZMod.castHom (by decide : 2 ∣ 2 ^ 3) (ZMod 2) (S.oddity i) = S.ranks i
  /-- A constituent of rank one, necessarily of type I, has the sign `χ₈` of its oddity. -/
  isRankOneCompatible : S.IsRankOneCompatible
  /-- A constituent of type I and rank two has oddity other than `4` if its sign is `+1`, and
  other than `0` if its sign is `-1`. -/
  oddity_ne : ∀ i ∈ S.typeI, S.ranks i = 2 → S.oddity i ≠ if S.sign i then 0 else 4

/-- Well-formedness as a conjunction of finitely many checks: a constituent of rank one is of
type I, so `TauCeti.TwoAdicSymbol.IsRankOneCompatible` is checked on the finite set `S.typeI`. -/
theorem isWellFormed_iff (S : TwoAdicSymbol) :
    S.IsWellFormed ↔
      (∀ i ∈ S.typeI, ZMod.castHom (by decide : 2 ∣ 2 ^ 3) (ZMod 2) (S.oddity i) = S.ranks i) ∧
      (∀ i ∈ S.typeI, S.ranks i = 1 → χ₈ (S.oddity i) = if S.sign i then -1 else 1) ∧
      (∀ i ∈ S.typeI, S.ranks i = 2 → S.oddity i ≠ if S.sign i then 0 else 4) :=
  ⟨fun h ↦ ⟨h.castHom_oddity, fun i _ ↦ isRankOneCompatible_iff.mp h.isRankOneCompatible i,
      h.oddity_ne⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, isRankOneCompatible_iff.mpr fun i hi ↦ h₂ i (by_contra fun hI ↦ by
      simpa [hi] using S.even_rank_of_notMem_typeI i hI) hi, h₃⟩⟩

/-- Well-formedness of a `2`-adic symbol is decidable: it quantifies over the finite set of
constituents of type I. -/
instance : DecidablePred IsWellFormed :=
  fun S ↦ decidable_of_iff _ (isWellFormed_iff S).symm

end TauCeti.TwoAdicSymbol

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] [Module.Free ℤ_[2] M]
  [Module.Finite ℤ_[2] M] {B : BilinForm ℤ_[2] M} {N : ℕ → Submodule ℤ_[2] M}

/-- **The `2`-adic symbol of a Jordan splitting is well formed.** For a Jordan splitting of a
symmetric form over `ℤ_[2]`, every constituent of type I has oddity of the parity of its rank,
sign `χ₈` of its oddity in rank one, and in rank two an oddity other than `4` for the sign `+1`
and other than `0` for the sign `-1`. -/
theorem IsJordanSplitting.isWellFormed_twoAdicSymbol (h : B.IsJordanSplitting 2 N)
    (hB : B.IsSymm) : (h.twoAdicSymbol hB).IsWellFormed where
  castHom_oddity i _ := by
    rw [twoAdicSymbol_oddity, h.castHom_constituentOddity hB, twoAdicSymbol_toDyadicJordanProfile,
      dyadicJordanProfile_ranks, ranks_apply]
  isRankOneCompatible := h.isRankOneCompatible_twoAdicSymbol hB
  oddity_ne i hi hi2 := by
    rw [twoAdicSymbol_toDyadicJordanProfile] at hi hi2
    rw [dyadicJordanProfile_ranks, ranks_apply] at hi2
    rw [twoAdicSymbol_oddity, twoAdicSymbol_sign]
    refine h.constituentOddity_ne_of_finrank_eq_two hB ?_ hi2
    simpa only [pow_succ'] using
      mt (h.notMem_dyadicJordanProfile_typeI_iff hB two_ne_zero PadicInt.not_isUnit_two).mpr
        (not_not.mpr hi)

end LinearMap.BilinForm
