/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.GroupTheory.GraphOfGroups.Cyclic
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# The abelianization of the Baumslag–Solitar groups

Let `m` and `n` be integers. The Baumslag–Solitar group has two generators `a` and `t` and the one
relation `t * a ^ n * t⁻¹ = a ^ m`. In a commutative group this relation says that the power of `a`
with the exponent `m - n` is one, and there is no condition on `t`. So the homomorphisms to a
commutative group `M` are the pairs of an element of `M` that is killed by `m - n` and an arbitrary
element of `M`. The abelianization is the product of the cyclic group `ℤ/|m - n|` and an infinite
cyclic group. The first factor has order `|m - n|` for `m ≠ n`, and it is infinite cyclic for
`m = n`.

## Main declarations

* `TauCeti.GraphOfGroups.baumslagSolitarRelatorHomEquiv`: homomorphisms to a commutative group.
* `TauCeti.GraphOfGroups.baumslagSolitarRelatorAbelianizationEquiv`: the abelianization.
-/

public section

namespace TauCeti.GraphOfGroups

variable (m n : ℤ) (M : Type*) [CommGroup M]

/-- **Homomorphisms from the Baumslag–Solitar group to a commutative group.** They are the pairs
`(x, y)` with `x ^ (m - n) = 1`, where `x` is the image of `a` and `y` is the image of `t`. -/
def baumslagSolitarRelatorHomEquiv : (PresentedGroup {baumslagSolitarRelator m n} →* M) ≃*
    (zpowGroupHom (α := M) (m - n)).ker × M where
  toFun f := (⟨f (.of false), MonoidHom.mem_ker_zpowGroupHom.mpr <|
    conj_zpow_eq_zpow_iff.mp <| by
      simpa only [map_mul, map_inv, map_zpow] using
        congrArg f (baumslagSolitarRelator_relation m n)⟩, f (.of true))
  invFun z := PresentedGroup.toGroup (f := fun x ↦ cond x z.2 z.1.val) (by
    rintro _ rfl
    rw [lift_baumslagSolitarRelator, mul_inv_eq_one]
    exact conj_zpow_eq_zpow_iff.mpr (MonoidHom.mem_ker_zpowGroupHom.mp z.1.property))
  left_inv f := PresentedGroup.ext fun x ↦ by cases x <;> simp
  right_inv z := by ext <;> simp
  map_mul' f g := rfl

@[simp]
theorem baumslagSolitarRelatorHomEquiv_apply_fst
    (f : PresentedGroup {baumslagSolitarRelator m n} →* M) :
    ((baumslagSolitarRelatorHomEquiv m n M f).1 : M) = f (.of false) :=
  (rfl)

@[simp]
theorem baumslagSolitarRelatorHomEquiv_apply_snd
    (f : PresentedGroup {baumslagSolitarRelator m n} →* M) :
    (baumslagSolitarRelatorHomEquiv m n M f).2 = f (.of true) :=
  (rfl)

@[simp]
theorem baumslagSolitarRelatorHomEquiv_symm_apply_of_false
    (z : (zpowGroupHom (α := M) (m - n)).ker × M) :
    (baumslagSolitarRelatorHomEquiv m n M).symm z (.of false) = z.1 := by
  simp [baumslagSolitarRelatorHomEquiv]

@[simp]
theorem baumslagSolitarRelatorHomEquiv_symm_apply_of_true
    (z : (zpowGroupHom (α := M) (m - n)).ker × M) :
    (baumslagSolitarRelatorHomEquiv m n M).symm z (.of true) = z.2 := by
  simp [baumslagSolitarRelatorHomEquiv]

/-- The Baumslag–Solitar group, made abelian. -/
private abbrev Ab : Type := Group.Abelianization (PresentedGroup {baumslagSolitarRelator m n})

/-- The map from the abelianization: `a` goes to the generator of the first factor and `t` to the
generator of the second factor. -/
private def toProd : Ab m n →* Multiplicative (ZMod (m - n).natAbs) × Multiplicative ℤ :=
  have h : ((m - n : ℤ) : ZMod (m - n).natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr dvd_rfl)
  Group.Abelianization.lift ((baumslagSolitarRelatorHomEquiv m n _).symm
    (⟨(.ofAdd 1, 1), MonoidHom.mem_ker_zpowGroupHom.mpr <| Prod.ext
      (by rw [Prod.pow_fst, ← ofAdd_zsmul, zsmul_one, h, ofAdd_zero, Prod.fst_one])
      (by rw [Prod.pow_snd, one_zpow, Prod.snd_one])⟩, (1, .ofAdd 1)))

/-- The map from the first factor to the abelianization. -/
private def firstFactor : ZMod (m - n).natAbs →+ Additive (Ab m n) :=
  ZMod.lift _ ⟨zmultiplesHom _ (Additive.ofMul (Group.Abelianization.of (.of false))), by
    have h := MonoidHom.mem_ker_zpowGroupHom.mp
      (baumslagSolitarRelatorHomEquiv m n (Ab m n) Group.Abelianization.of).1.property
    rw [baumslagSolitarRelatorHomEquiv_apply_fst] at h
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, pow_natAbs_eq_one.mpr h, ofMul_one]⟩

private theorem firstFactor_intCast (j : ℤ) : firstFactor m n (j : ZMod (m - n).natAbs) =
    j • Additive.ofMul (Group.Abelianization.of (.of false)) := by
  rw [firstFactor, ZMod.lift_coe, zmultiplesHom_apply]

/-- The map to the abelianization. -/
private def ofProd : Multiplicative (ZMod (m - n).natAbs) × Multiplicative ℤ →* Ab m n :=
  (AddMonoidHom.toMultiplicativeLeft (firstFactor m n)).coprod
    (zpowersHom _ (Group.Abelianization.of (.of true)))

private theorem ofProd_apply (j k : ℤ) :
    ofProd m n (.ofAdd (j : ZMod (m - n).natAbs), .ofAdd k) =
      Group.Abelianization.of (.of false) ^ j * Group.Abelianization.of (.of true) ^ k := by
  simp [ofProd, firstFactor_intCast]

private theorem ofProd_ofAdd_one_one :
    ofProd m n (.ofAdd 1, 1) = Group.Abelianization.of (.of false) := by
  simpa using ofProd_apply m n 1 0

private theorem ofProd_one_ofAdd_one :
    ofProd m n (1, .ofAdd 1) = Group.Abelianization.of (.of true) := by
  simpa using ofProd_apply m n 0 1

private theorem toProd_of (x : Bool) :
    toProd m n (Group.Abelianization.of (.of x)) = cond x (1, .ofAdd 1) (.ofAdd 1, 1) := by
  cases x <;> simp [toProd]

/-- **The abelianization of the Baumslag–Solitar group.** It is the product of the cyclic group
`ℤ/|m - n|`, generated by the class of `a`, and an infinite cyclic group, generated by the class of
`t`. For `m = n` the first factor is infinite cyclic also. -/
def baumslagSolitarRelatorAbelianizationEquiv :
    Group.Abelianization (PresentedGroup {baumslagSolitarRelator m n}) ≃*
      Multiplicative (ZMod (m - n).natAbs) × Multiplicative ℤ :=
  MonoidHom.toMulEquiv (toProd m n) (ofProd m n)
    (by
      refine Group.Abelianization.hom_ext _ _ (PresentedGroup.ext fun x ↦ ?_)
      cases x <;> simp [toProd_of, ofProd_ofAdd_one_one, ofProd_one_ofAdd_one])
    (by
      refine MonoidHom.ext fun ⟨a, k⟩ ↦ ?_
      obtain ⟨j, hj⟩ := ZMod.intCast_surjective a.toAdd
      rw [← ofAdd_toAdd a, ← hj, ← ofAdd_toAdd k, MonoidHom.comp_apply, ofProd_apply]
      ext <;> simp [toProd_of, ← ofAdd_zsmul])

@[simp]
theorem baumslagSolitarRelatorAbelianizationEquiv_of_false :
    baumslagSolitarRelatorAbelianizationEquiv m n (Group.Abelianization.of (.of false)) =
      (.ofAdd 1, 1) :=
  toProd_of m n false

@[simp]
theorem baumslagSolitarRelatorAbelianizationEquiv_of_true :
    baumslagSolitarRelatorAbelianizationEquiv m n (Group.Abelianization.of (.of true)) =
      (1, .ofAdd 1) :=
  toProd_of m n true

/-- The inverse sends the generator of the first factor to the class of `a`. -/
@[simp]
theorem baumslagSolitarRelatorAbelianizationEquiv_symm_ofAdd_one_one :
    (baumslagSolitarRelatorAbelianizationEquiv m n).symm (.ofAdd 1, 1) =
      Group.Abelianization.of (.of false) :=
  ofProd_ofAdd_one_one m n

/-- The inverse sends the generator of the second factor to the class of `t`. -/
@[simp]
theorem baumslagSolitarRelatorAbelianizationEquiv_symm_one_ofAdd_one :
    (baumslagSolitarRelatorAbelianizationEquiv m n).symm (1, .ofAdd 1) =
      Group.Abelianization.of (.of true) :=
  ofProd_one_ofAdd_one m n

/-- The inverse sends the pair of the classes of `j` and `k` to the class of `a ^ j * t ^ k`. -/
@[simp]
theorem baumslagSolitarRelatorAbelianizationEquiv_symm_apply (j k : ℤ) :
    (baumslagSolitarRelatorAbelianizationEquiv m n).symm
        (.ofAdd (j : ZMod (m - n).natAbs), .ofAdd k) =
      Group.Abelianization.of (.of false) ^ j * Group.Abelianization.of (.of true) ^ k :=
  ofProd_apply m n j k

end TauCeti.GraphOfGroups
