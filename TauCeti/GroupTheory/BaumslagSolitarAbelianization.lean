/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.GroupTheory.GraphOfGroups.Cyclic

/-!
# Abelian quotients of the Baumslag–Solitar groups and tame characters

Let `m` and `n` be integers. The Baumslag–Solitar group has two generators `τ` and `F` and the one
relation `F * τ ^ n * F⁻¹ = τ ^ m`. In a commutative group this relation says that the power of `τ`
with the exponent `m - n` is one, and there is no condition on `F`. So the homomorphisms to a
commutative group `M` are the pairs of an element of `M` that is killed by `m - n` and an arbitrary
element of `M`. The abelianization is the product of a cyclic group of order `|m - n|` and an
infinite cyclic group.

The case `m = q` and `n = 1` is the tame group of a local field with residue field of order `q`. Its
characters with values in a commutative ring `R` are the pairs of a root of unity of order dividing
`q - 1` and a unit of `R`. These are the points of `μ_{q - 1} × G_m`, the space of Langlands
parameters of a split torus of rank one.

## Main declarations

* `TauCeti.BaumslagSolitar.homMulEquiv`: homomorphisms to a commutative group.
* `TauCeti.BaumslagSolitar.abelianizationEquivProd`: the abelianization.
* `TauCeti.BaumslagSolitar.tameCharacterMulEquiv`: the characters of the tame group.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open TauCeti.GraphOfGroups

namespace TauCeti.BaumslagSolitar

variable (m n : ℤ) (M : Type*) [CommGroup M]

/-- **Homomorphisms to a commutative group.** They are the pairs `(x, y)` with `x ^ (m - n) = 1`,
where `x` is the image of `τ` and `y` is the image of `F`. -/
def homMulEquiv : (PresentedGroup {baumslagSolitarRelator m n} →* M) ≃*
    (zpowGroupHom (α := M) (m - n)).ker × M where
  toFun f := (⟨f (.of false), by
    have h := congrArg f (baumslagSolitarRelator_relation m n)
    rw [map_mul, map_mul, map_inv, map_zpow, map_zpow, mul_right_comm, mul_inv_cancel,
      one_mul] at h
    rw [MonoidHom.mem_ker, zpowGroupHom_apply, zpow_sub, ← h, mul_inv_cancel]⟩, f (.of true))
  invFun z := PresentedGroup.toGroup (f := fun x ↦ cond x z.2 z.1.val) (by
    rintro _ rfl
    have h := z.1.property
    rw [MonoidHom.mem_ker, zpowGroupHom_apply, zpow_sub] at h
    rw [lift_baumslagSolitarRelator, Bool.cond_true, Bool.cond_false, mul_right_comm z.2,
      mul_inv_cancel, one_mul, ← inv_eq_one, mul_inv_rev, inv_inv]
    exact h)
  left_inv f := PresentedGroup.ext fun x ↦ by cases x <;> simp
  right_inv z := by ext <;> simp
  map_mul' f g := rfl

@[simp]
theorem homMulEquiv_apply_fst (f : PresentedGroup {baumslagSolitarRelator m n} →* M) :
    ((homMulEquiv m n M f).1 : M) = f (.of false) :=
  (rfl)

@[simp]
theorem homMulEquiv_apply_snd (f : PresentedGroup {baumslagSolitarRelator m n} →* M) :
    (homMulEquiv m n M f).2 = f (.of true) :=
  (rfl)

@[simp]
theorem homMulEquiv_symm_apply_of_false (z : (zpowGroupHom (α := M) (m - n)).ker × M) :
    (homMulEquiv m n M).symm z (.of false) = z.1 := by
  simp [homMulEquiv]

@[simp]
theorem homMulEquiv_symm_apply_of_true (z : (zpowGroupHom (α := M) (m - n)).ker × M) :
    (homMulEquiv m n M).symm z (.of true) = z.2 := by
  simp [homMulEquiv]

/-- The group with the relator of the Baumslag–Solitar group, made abelian. -/
private abbrev Ab : Type := Group.Abelianization (PresentedGroup {baumslagSolitarRelator m n})

/-- The map from the abelianization: `τ` goes to the generator of the finite factor and `F` to the
generator of the infinite factor. -/
private def toProd : Ab m n →* Multiplicative (ZMod (m - n).natAbs) × Multiplicative ℤ :=
  Group.Abelianization.lift ((homMulEquiv m n _).symm
    (⟨(.ofAdd 1, 1), by
      rw [MonoidHom.mem_ker, zpowGroupHom_apply, Prod.pow_mk, one_zpow, ← ofAdd_zsmul]
      refine Prod.ext ?_ rfl
      change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
      rw [zsmul_one, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr dvd_rfl)]⟩,
      (1, .ofAdd 1)))

/-- The map from the finite factor to the abelianization. -/
private def finiteFactor : ZMod (m - n).natAbs →+ Additive (Ab m n) :=
  ZMod.lift _ ⟨zmultiplesHom _ (Additive.ofMul (Group.Abelianization.of (.of false))), by
    have h := (homMulEquiv m n (Ab m n) Group.Abelianization.of).1.property
    rw [MonoidHom.mem_ker, zpowGroupHom_apply, homMulEquiv_apply_fst] at h
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, pow_natAbs_eq_one.mpr h, ofMul_one]⟩

/-- The map to the abelianization. -/
private def ofProd : Multiplicative (ZMod (m - n).natAbs) × Multiplicative ℤ →* Ab m n :=
  (AddMonoidHom.toMultiplicativeLeft (finiteFactor m n)).coprod
    (zpowersHom _ (Group.Abelianization.of (.of true)))

private theorem ofProd_apply (j k : ℤ) :
    ofProd m n (.ofAdd (j : ZMod (m - n).natAbs), .ofAdd k) =
      Group.Abelianization.of (.of false) ^ j * Group.Abelianization.of (.of true) ^ k := by
  have h : finiteFactor m n (j : ZMod (m - n).natAbs) =
      j • Additive.ofMul (Group.Abelianization.of (.of false)) := ZMod.lift_coe _ _ j
  rw [ofProd, MonoidHom.coprod_apply, zpowersHom_apply]
  exact congrArg (· * _) (congrArg Additive.toMul h)

private theorem toProd_of (x : Bool) :
    toProd m n (Group.Abelianization.of (.of x)) = cond x (1, .ofAdd 1) (.ofAdd 1, 1) := by
  cases x <;> simp [toProd]

/-- **The abelianization of the Baumslag–Solitar group.** It is the product of a cyclic group of
order `|m - n|`, generated by the class of `τ`, and an infinite cyclic group, generated by the class
of `F`. For `m = n` the first factor is infinite also. -/
def abelianizationEquivProd :
    Group.Abelianization (PresentedGroup {baumslagSolitarRelator m n}) ≃*
      Multiplicative (ZMod (m - n).natAbs) × Multiplicative ℤ :=
  MonoidHom.toMulEquiv (toProd m n) (ofProd m n)
    (by
      refine Group.Abelianization.hom_ext _ _ (PresentedGroup.ext fun x ↦ ?_)
      have h₁ := ofProd_apply m n 1 0
      have h₂ := ofProd_apply m n 0 1
      cases x
      · simpa [toProd_of] using h₁
      · simpa [toProd_of] using h₂)
    (by
      refine MonoidHom.ext fun ⟨a, k⟩ ↦ ?_
      obtain ⟨j, hj⟩ := ZMod.intCast_surjective a.toAdd
      obtain rfl : a = .ofAdd (j : ZMod (m - n).natAbs) := hj.symm
      change toProd m n (ofProd m n (_, .ofAdd k.toAdd)) = _
      rw [ofProd_apply, map_mul, map_zpow, map_zpow, toProd_of, toProd_of]
      ext
      · simp [← ofAdd_zsmul]
      · simp [← ofAdd_zsmul])

@[simp]
theorem abelianizationEquivProd_of_false :
    abelianizationEquivProd m n (Group.Abelianization.of (.of false)) = (.ofAdd 1, 1) :=
  toProd_of m n false

@[simp]
theorem abelianizationEquivProd_of_true :
    abelianizationEquivProd m n (Group.Abelianization.of (.of true)) = (1, .ofAdd 1) :=
  toProd_of m n true

/-- **Characters of the tame group.** For `q ≠ 0`, the homomorphisms from the tame group to the
units of a commutative ring `R` are the pairs of a root of unity of order dividing `q - 1`, the
image of `τ`, and a unit, the image of `F`. -/
def tameCharacterMulEquiv (q : ℕ) (hq : q ≠ 0) (R : Type*) [CommRing R] :
    (PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* Rˣ) ≃* rootsOfUnity (q - 1) R × Rˣ :=
  (homMulEquiv q 1 Rˣ).trans (MulEquiv.prodCongr (MulEquiv.subgroupCongr (by
    ext x
    rw [MonoidHom.mem_ker, zpowGroupHom_apply, mem_rootsOfUnity, ← zpow_natCast,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hq), Nat.cast_one])) (MulEquiv.refl _))

end TauCeti.BaumslagSolitar
