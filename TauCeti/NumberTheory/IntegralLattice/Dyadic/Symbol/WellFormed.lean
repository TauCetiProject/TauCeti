/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.JordanSplitting
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Odd.LocalRing
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.NumberTheory.Padics.BilinearForm.OddUnimodular
import TauCeti.NumberTheory.Padics.BilinearForm.Unimodular
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Well-formed `2`-adic symbols

A `2`-adic symbol `TauCeti.TwoAdicSymbol` is arbitrary combinatorial data: ranks, types, signs and
oddities. The symbol of a Jordan splitting of a symmetric form over `ℤ_[2]` satisfies three local
conditions on each constituent `q_t^{ε n}` of type I (Conway–Sloane, SPLAG Chapter 15, §7.6):

* the oddity `t` has the parity of the rank `n`;
* in rank one, the sign is `χ₈(t)`, so the constituent is `q_{±1}^{+1}` or `q_{±3}^{-1}`;
* in rank two, the oddity is not `4` when `ε = +1`, and not `0` when `ε = -1`.

These are the conditions of `TauCeti.TwoAdicSymbol.IsWellFormed`, and they are decidable. A
constituent of type I has an orthogonal basis of units `u₁, …, uₙ`
(`LinearMap.BilinForm.IsSymm.exists_orthogonal_basis_isUnit_of_exists_isUnit_apply_self`), whose
sum is the oddity and whose product has `χ₈` equal to the sign. A sum of `n` odd residues has the
parity of `n`; in rank one the oddity and the determinant are the same unit; and in rank two
the ten pairs of odd residues modulo `8` give the oddities `0, 2, 6` for the sign `+1` and
`2, 4, 6` for the sign `-1`. For example `⟨1⟩` is `1_1^{+1}` and `⟨3⟩` is `1_3^{-1}`, while
`1_3^{+1}` and `1_1^{-1}` are the symbols of no form.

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
  /-- A constituent of type I and rank one has the sign `χ₈` of its oddity. -/
  χ₈_oddity : ∀ i ∈ S.typeI, S.ranks i = 1 → χ₈ (S.oddity i) = if S.sign i then -1 else 1
  /-- A constituent of type I and rank two has oddity other than `4` if its sign is `+1`, and
  other than `0` if its sign is `-1`. -/
  oddity_ne : ∀ i ∈ S.typeI, S.ranks i = 2 → S.oddity i ≠ if S.sign i then 0 else 4

/-- Well-formedness as a conjunction of finitely many checks. -/
theorem isWellFormed_iff (S : TwoAdicSymbol) :
    S.IsWellFormed ↔
      (∀ i ∈ S.typeI, ZMod.castHom (by decide : 2 ∣ 2 ^ 3) (ZMod 2) (S.oddity i) = S.ranks i) ∧
      (∀ i ∈ S.typeI, S.ranks i = 1 → χ₈ (S.oddity i) = if S.sign i then -1 else 1) ∧
      (∀ i ∈ S.typeI, S.ranks i = 2 → S.oddity i ≠ if S.sign i then 0 else 4) :=
  ⟨fun h ↦ ⟨h.castHom_oddity, h.χ₈_oddity, h.oddity_ne⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Well-formedness of a `2`-adic symbol is decidable: it quantifies over the finite set of
constituents of type I. -/
instance : DecidablePred IsWellFormed :=
  fun S ↦ decidable_of_iff _ (isWellFormed_iff S).symm

end TauCeti.TwoAdicSymbol

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] [Module.Free ℤ_[2] M]
  [Module.Finite ℤ_[2] M] {B : BilinForm ℤ_[2] M} {N : ℕ → Submodule ℤ_[2] M}

/-- A constituent of type I has a unit diagonalization: there are odd residues `r j` modulo `8`,
one for each element of a basis, whose sum is the oddity and whose product has `χ₈` equal to the
sign of the constituent. -/
private theorem IsJordanSplitting.exists_constituentOddity_eq_sum (h : B.IsJordanSplitting 2 N)
    (hB : B.IsSymm) {i : ℕ} (hi : i ∈ (h.twoAdicSymbol hB).typeI) :
    ∃ r : Fin (finrank ℤ_[2] (N i)) → ZMod (2 ^ 3), (∀ j, r j * r j = 1) ∧
      h.constituentOddity hB i = ∑ j, r j ∧ h.constituentSign i = χ₈ (∏ j, r j) := by
  have := h.free i; have := h.finite i; have := h.isPerfPair_constituentForm i
  -- The rescaled constituent is odd, so it represents a unit.
  have hodd : ∃ x, IsUnit (h.constituentForm i x x) := by
    refine exists_isUnit_apply_self_of_not_forall_two_dvd fun hall ↦ ?_
    rw [twoAdicSymbol_toDyadicJordanProfile] at hi
    refine (h.notMem_dyadicJordanProfile_typeI_iff hB two_ne_zero PadicInt.not_isUnit_two).mpr
      ?_ hi
    simpa only [pow_succ', Nat.cast_ofNat] using (forall_dvd_restrict_iff_of_smul_eq
      (PadicInt.isLeftRegular_p_pow i) (h.pow_smul_constituentForm i) 2).mp hall
  let b := Module.finBasis ℤ_[2] (N i)
  have hdet : IsUnit ((h.constituentForm i).toMatrix b).det := by
    have := Basis.isUnit_det_of_isPerfPair b b (h.constituentForm i) ‹_›
    rwa [← LinearMap.BilinForm.toMatrix_eq_toMatrix₂] at this
  obtain ⟨e, he, heu⟩ :=
    (h.isSymm_constituentForm hB i).exists_orthogonal_basis_isUnit_of_exists_isUnit_apply_self
      b hdet hodd
  refine ⟨fun j ↦ PadicInt.toZModPow 3 (h.constituentForm i (e j) (e j)),
    fun j ↦ PadicInt.isUnit_iff_toZModPow_three_mul_self.mp (heu j), ?_, ?_⟩
  · rw [h.constituentOddity_eq hB (h.pow_smul_constituentForm i)
      (h.isCharacteristic_constituentCharVec hB i)]
    exact he.toZModPow_three_apply_self_eq_sum heu (h.isCharacteristic_constituentCharVec hB i)
  · rw [h.constituentSign_eq (h.pow_smul_constituentForm i) e, he.det_toMatrix, map_prod]

/-- A sum of `n` odd residues modulo `8` has the parity of `n`. -/
private theorem castHom_sum_eq_card {ι : Type*} [Fintype ι] {r : ι → ZMod (2 ^ 3)}
    (hr : ∀ j, r j * r j = 1) :
    ZMod.castHom (by decide : 2 ∣ 2 ^ 3) (ZMod 2) (∑ j, r j) = Fintype.card ι := by
  have h1 (j : ι) : ZMod.castHom (by decide : 2 ∣ 2 ^ 3) (ZMod 2) (r j) = 1 :=
    (by decide : ∀ x : ZMod 2, x * x = 1 → x = 1) _ (by rw [← map_mul, hr j, map_one])
  simp [map_sum, h1]

/-- **The `2`-adic symbol of a Jordan splitting is well formed.** For a Jordan splitting of a
symmetric form over `ℤ_[2]`, every constituent of type I has oddity of the parity of its rank,
sign `χ₈` of its oddity in rank one, and in rank two an oddity other than `4` for the sign `+1`
and other than `0` for the sign `-1`. -/
theorem IsJordanSplitting.isWellFormed_twoAdicSymbol (h : B.IsJordanSplitting 2 N)
    (hB : B.IsSymm) : (h.twoAdicSymbol hB).IsWellFormed where
  castHom_oddity i hi := by
    obtain ⟨r, hr, hodd, -⟩ := h.exists_constituentOddity_eq_sum hB hi
    rw [twoAdicSymbol_oddity, hodd, castHom_sum_eq_card hr, Fintype.card_fin,
      twoAdicSymbol_toDyadicJordanProfile, dyadicJordanProfile_ranks, ranks_apply]
  χ₈_oddity i _ hi1 := by
    rw [twoAdicSymbol_toDyadicJordanProfile, dyadicJordanProfile_ranks, ranks_apply] at hi1
    rw [twoAdicSymbol_oddity, twoAdicSymbol_sign,
      ← h.constituentSign_eq_χ₈_constituentOddity hB hi1]
    rcases h.constituentSign_eq_one_or_neg_one i with hs | hs <;>
      simp [hs]
  oddity_ne i hi hi2 := by
    obtain ⟨r, hr, hodd, hsign⟩ := h.exists_constituentOddity_eq_sum hB hi
    rw [twoAdicSymbol_toDyadicJordanProfile, dyadicJordanProfile_ranks, ranks_apply] at hi2
    obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp
      ((Finset.card_univ.trans (Fintype.card_fin _)).trans hi2)
    have hsb : h.constituentSignBool i = decide (h.constituentSign i = -1) := by
      rw [Bool.eq_iff_iff, h.constituentSignBool_eq_true_iff, decide_eq_true_iff]
    rw [twoAdicSymbol_oddity, twoAdicSymbol_sign, hsb, hodd, hsign, huniv,
      Finset.sum_pair hab, Finset.prod_pair hab]
    have key : ∀ x y : ZMod (2 ^ 3), x * x = 1 → y * y = 1 →
        x + y ≠ if decide (χ₈ (x * y) = -1) then 0 else 4 := by decide
    exact key _ _ (hr a) (hr b)

end LinearMap.BilinForm
