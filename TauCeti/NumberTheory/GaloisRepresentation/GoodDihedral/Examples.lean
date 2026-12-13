/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GoodDihedral.Solvable
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Character
public import TauCeti.RepresentationTheory.Dihedral
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Data.ZMod.Pow
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Examples of good-dihedral primes

Concrete checks of `MonoidHom.IsGoodDihedralAt` and `MonoidHom.IsLocallyGoodDihedral`.

* For a unit `u` of order `7` in a commutative semiring `K`, the dihedral group `D₇` acts on
  `K²` through `AddChar.dihedralRep` of the character `i ↦ uⁱ`, sending the rotation `r i` to
  `diag(uⁱ, u⁻ⁱ)` and the reflection `sr i` to the swap composed with it. With inertia the
  rotation subgroup `TauCeti.dihedralRotations 7`, characteristic `p = 2` and conductor
  `N = 41²`, the prime `41` is good-dihedral, with `t = 7`: the character
  `TauCeti.dihedralRotationChar` sending `r i` to `uⁱ` has exact order `7`, `u⁴¹ = u⁻¹`,
  `7 ∣ 42`, `7 > max(Q(1), 5, 2)`, and `41 ≡ 1` modulo `8` and `2`. Over `𝔽₈ = GaloisField 2 3`
  such a unit exists, so this representation is locally good-dihedral. This is an algebraic
  example; it does not assert a Galois realization.
* In this example the reflection `sr 0` plays the part of a Frobenius element at `41`: it acts on
  the rotations through the `41`-st power, since `41 ≡ -1 (mod 7)`, so the irreducibility
  theorem for good-dihedral primes applies to it. The image of `D₇` is solvable, so the theorem
  on solvable images gives a quadratic character of `D₇`, trivial on the kernel of the
  representation and nontrivial on `sr 0`: in the Galois picture `41` would be inert in the
  quadratic field it cuts out.
* `13` is never good-dihedral, since `13 ≢ 1 (mod 8)`.
* For `p = 7`, `q = 241` and `N = 9 · 241²`, the congruences modulo `8`, `2`, `3` and `5` hold
  but `241 ≢ 1 (mod 7)`, so `241` is not good-dihedral: the range of the congruence conditions
  includes `s = p`.
* The trivial representation is good-dihedral at no prime, so it is not locally good-dihedral.
-/

public section

namespace TauCeti.GoodDihedralExamples

open Matrix DihedralGroup AddChar

variable {K : Type*} [CommSemiring K]

section Dihedral

/-- For a unit `u` of order `7`, the prime `41` is good-dihedral for the dihedral
representation `AddChar.dihedralRep` of the character `i ↦ uⁱ` (`AddChar.zmodChar`), with
inertia the rotation subgroup, characteristic `2` and conductor `41²`; the witnesses are
`t = 7`, `a = 1`, the character `TauCeti.dihedralRotationChar : r i ↦ uⁱ` and `B = 1`. -/
theorem isGoodDihedralAt_dihedralRep (u : Kˣ) (hu : orderOf u = 7) :
    ((Units.coeHom K).compAddChar
        (zmodChar 7 (hu ▸ pow_orderOf_eq_one u))).dihedralRep.IsGoodDihedralAt
      (fun _ ↦ (dihedralRotations 7).subtype) 2 (41 ^ 2) 41 := by
  have hu7 : u ^ 7 = 1 := hu ▸ pow_orderOf_eq_one u
  -- `ψ⁴¹ = ψ⁻¹` pointwise, since `41 ≡ -1 (mod 7)`.
  have hpow := pow_val_neg_eq_pow_val_pow (k := 41) hu7 (by decide)
  refine ⟨by norm_num, by norm_num, ⟨7, 1, dihedralRotationChar hu7, by norm_num, by norm_num,
    ?_, one_pos, ?_, 1, fun ⟨x, hx⟩ ↦ ?_⟩, by norm_num, fun s hs hs2 ↦ ?_⟩
  · norm_num
  · -- `dihedralRotationChar` is `zmodChar` composed with the rotation coordinate.
    have hψ : dihedralRotationChar hu7 = MulEquiv.monoidHomCongrLeft
        (dihedralRotationsMulEquiv 7).symm (zmodChar 7 hu7).toMonoidHom :=
      MonoidHom.ext fun x ↦ by simp [zmodChar_apply]
    rw [pow_one, hψ, MulEquiv.orderOf_eq, orderOf_toMonoidHom_zmodChar, hu]
  · obtain ⟨i, rfl⟩ := mem_dihedralRotations_iff.mp hx
    rw [inv_one, one_mul, mul_one, diagonal_fin_two]
    simp only [Subgroup.coe_subtype, coe_dihedralRep_r, MonoidHom.coe_compAddChar,
      Function.comp_apply, Units.coeHom_apply, dihedralRotationChar_r, zmodChar_apply, hpow]
    simp
  · norm_num at hs2
    obtain rfl : s = 2 := le_antisymm hs2 hs.two_le
    norm_num

/-- Over `𝔽₈ = GaloisField 2 3`, some representation of the dihedral group `D₇` is locally
good-dihedral, with inertia the rotation subgroup, characteristic `2` and conductor `41²`. -/
theorem exists_isLocallyGoodDihedral_galoisField :
    ∃ ρ : DihedralGroup 7 →* GL (Fin 2) (GaloisField 2 3),
      ρ.IsLocallyGoodDihedral (fun _ ↦ (dihedralRotations 7).subtype) 2 (41 ^ 2) := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 3)ˣ)
  have hu : orderOf u = 7 := by
    rw [hu, Nat.card_units, GaloisField.card 2 3 (by norm_num)]
    norm_num
  exact ⟨_, (isGoodDihedralAt_dihedralRep u hu).isLocallyGoodDihedral⟩

/-- In `D₇` the reflection `sr 0` acts on the rotations through the `41`-st power, as a
Frobenius element at `41` acts on tame inertia: `sr 0 * r i * (sr 0)⁻¹ = r (-i) = (r i) ^ 41`,
since `41 ≡ -1 (mod 7)`. -/
theorem sr_zero_mul_mul_inv_eq_pow (x : dihedralRotations 7) :
    sr 0 * (x : DihedralGroup 7) * (sr 0)⁻¹ = (x : DihedralGroup 7) ^ 41 := by
  obtain ⟨_, hx⟩ := x
  obtain ⟨i, rfl⟩ := mem_dihedralRotations_iff.mp hx
  rw [sr_mul_r, inv_sr, sr_mul_sr, r_pow]
  congr 1
  have : ((41 : ℕ) : ZMod 7) = -1 := by decide
  rw [this]
  ring

/-- Over a field with a unit `u` of order `7`, the irreducibility theorem for good-dihedral primes
applies to the dihedral representation of `D₇` attached to `i ↦ uⁱ`, with the reflection `sr 0` as
Frobenius element at `41`; it recovers the irreducibility over `F` that
`AddChar.isIrreducible_ofGL_dihedralRep` proves directly. -/
example {F : Type*} [Field F] (u : Fˣ) (hu : orderOf u = 7) :
    (Representation.ofGL ((GeneralLinearGroup.map (RingHom.id F)).comp
      ((Units.coeHom F).compAddChar
        (zmodChar 7 (hu ▸ pow_orderOf_eq_one u))).dihedralRep)).IsIrreducible :=
  (isGoodDihedralAt_dihedralRep u hu).isIrreducible_ofGL_map (φ := sr 0)
    (fun x ↦ by rw [Subgroup.coe_subtype, sr_zero_mul_mul_inv_eq_pow, map_pow]) _

/-- The image of the dihedral representation of `D₇` is solvable, so over a field with a unit `u`
of order `7` the good-dihedral prime `41` yields a quadratic character `ε` of `D₇` with
`ker ρ ≤ ker ε` that is nontrivial on the reflection `sr 0`, the Frobenius element at `41` of this
example. In the Galois picture, `41` is inert in the quadratic field cut out by `ε`; this is why
Khare and Wintenberger impose congruences making `q` split in every such field. -/
example {F : Type*} [Field F] (u : Fˣ) (hu : orderOf u = 7) :
    ∃ ε : DihedralGroup 7 →* ℤˣ, ((Units.coeHom F).compAddChar
        (zmodChar 7 (hu ▸ pow_orderOf_eq_one u))).dihedralRep.ker ≤ ε.ker ∧ ε (sr 0) ≠ 1 := by
  have : Group.IsSolvable (DihedralGroup 7) := isSolvable_of_derivedLength_ne_zero <| by
    rw [derivedLength_dihedralGroup (by decide) (by decide)]
    decide
  have : Group.IsSolvable ((Units.coeHom F).compAddChar
      (zmodChar 7 (hu ▸ pow_orderOf_eq_one u))).dihedralRep.range :=
    Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective _)
  exact (isGoodDihedralAt_dihedralRep u hu).exists_ker_le_ker_of_isSolvable_range (φ := sr 0)
    fun x ↦ by rw [Subgroup.coe_subtype, sr_zero_mul_mul_inv_eq_pow, map_pow]

end Dihedral

variable {G : Type*} [Group G] {I : ℕ → Type*} [∀ q, Group (I q)] {ρ : G →* GL (Fin 2) K}
  {ι : ∀ q, I q →* G} {p N : ℕ}

/-- `13` is never a good-dihedral prime, since `13 ≢ 1 (mod 8)`. -/
theorem not_isGoodDihedralAt_thirteen : ¬ ρ.IsGoodDihedralAt ι p N 13 :=
  fun h ↦ absurd h.mod_eight_eq_one (by norm_num)

/-- For `p = 7` and `N = 9 · 241²`, the prime `241` satisfies the congruences modulo `8`, `2`,
`3` and `5` but is not good-dihedral, because `241 ≢ 1 (mod 7)`. -/
theorem not_isGoodDihedralAt_two_hundred_forty_one :
    ¬ ρ.IsGoodDihedralAt ι 7 (9 * 241 ^ 2) 241 :=
  fun h ↦ absurd (h.mod_eq_one (by norm_num)) (by norm_num)

/-- The trivial representation is not locally good-dihedral. -/
theorem not_isLocallyGoodDihedral_one :
    ¬ (1 : G →* GL (Fin 2) K).IsLocallyGoodDihedral ι p N :=
  MonoidHom.not_isLocallyGoodDihedral_of_forall_eq_one fun _ _ ↦ rfl

end TauCeti.GoodDihedralExamples
