/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Torsion in additive subgroups

Every additive subgroup `H` of a `ℤ`-torsion-free abelian group `G` inherits
`ℤ`-torsion-freeness along `H.subtype` (`AddSubgroup.instIsTorsionFree`), matching
`Submodule.instIsTorsionFree`.

If an additive subgroup `D` contains all the `n`-torsion of `A`, then its own `n`-torsion is
linearly equivalent to the ambient `n`-torsion over `ZMod n`, for any module structures on
these groups (`AddSubgroup.torsionByEquivOfLE`). This includes `n = 0`.

Every homomorphism from an additive monoid killed by `n` to an abelian group factors uniquely
through the `n`-torsion subgroup of the target (`AddMonoidHom.torsionByEquiv`).

Finiteness of torsion pulls back along injective homomorphisms: if `f : A →+ B` is injective and
`B[n]` is finite, so is `A[n]` (`AddMonoidHom.finite_torsionBy_of_injective`).
-/

public section

namespace AddSubgroup

/-- An additive subgroup of a torsion-free abelian group is torsion-free over `ℤ`. -/
instance instIsTorsionFree {G : Type*} [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    (H : AddSubgroup G) : Module.IsTorsionFree ℤ H :=
  H.subtype_injective.moduleIsTorsionFree H.subtype fun _ _ ↦ rfl

/-- If `D` contains the ambient `n`-torsion, it has the same `n`-torsion as the ambient group.
The equivalence respects any supplied `ZMod n`-module structures, including when `n = 0`. -/
noncomputable def torsionByEquivOfLE {A : Type*} [AddCommGroup A] (D : AddSubgroup A)
    (n : ℕ) [Module (ZMod n) A[n]] [Module (ZMod n) D[n]]
    (hD : A[n] ≤ D) : A[n] ≃ₗ[ZMod n] D[n] :=
  let e : A[n] ≃+ D[n] :=
    { toFun := fun x ↦ ⟨⟨x, hD x.property⟩, torsionBy.nsmul_iff.mpr <|
        Subtype.ext (torsionBy.nsmul_iff.mp x.property)⟩
      invFun := fun y ↦ ⟨y.val.val, torsionBy.nsmul_iff.mpr <|
        congrArg Subtype.val (torsionBy.nsmul_iff.mp y.property)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  { e with map_smul' := (e.toAddMonoidHom.toZModLinearMap n).map_smul }

/-- The equivalence with torsion inside a subgroup preserves the underlying ambient element. -/
@[simp↓]
theorem torsionByEquivOfLE_apply_coe {A : Type*} [AddCommGroup A] (D : AddSubgroup A)
    (n : ℕ) [Module (ZMod n) A[n]] [Module (ZMod n) D[n]]
    (hD : A[n] ≤ D) (x : A[n]) : ((D.torsionByEquivOfLE n hD x : D) : A) = x := by
  -- The linear equivalence uses `e`'s forward map, whose two subtype projections recover `x`.
  rfl

/-- The inverse equivalence with torsion inside a subgroup preserves the ambient element. -/
@[simp↓]
theorem torsionByEquivOfLE_symm_apply_coe {A : Type*} [AddCommGroup A] (D : AddSubgroup A)
    (n : ℕ) [Module (ZMod n) A[n]] [Module (ZMod n) D[n]]
    (hD : A[n] ≤ D) (x : D[n]) : ((D.torsionByEquivOfLE n hD).symm x : A) = (x : D) := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (D.torsionByEquivOfLE_apply_coe n hD ((D.torsionByEquivOfLE n hD).symm x)).symm

section Finite

variable {A : Type*} [AddCommGroup A]

/-- Torsion subgroups are finite along injective homomorphisms into a group with finite
torsion. -/
theorem _root_.AddMonoidHom.finite_torsionBy_of_injective {B : Type*} [AddCommGroup B] {n : ℕ}
    (f : A →+ B) (hf : Function.Injective f) [Finite B[n]] : Finite A[n] :=
  Finite.of_injective (fun x : A[n] ↦ (⟨f x, torsionBy.nsmul_iff.2 <| by
    rw [← map_nsmul, torsionBy.nsmul_iff.1 x.property, map_zero]⟩ : B[n]))
    fun x y hxy ↦ Subtype.ext <| hf (congrArg Subtype.val hxy :)

end Finite

end AddSubgroup

namespace AddMonoidHom

open scoped AddSubgroup

variable {A B : Type*} [AddMonoid A] [AddCommGroup B] {n : ℕ}

/-- Homomorphisms from a monoid killed by `n` take values in the `n`-torsion of the target. -/
def torsionByEquiv (h : ∀ x : A, n • x = 0) : (A →+ B[n]) ≃ (A →+ B) where
  toFun f := (AddSubgroup.torsionBy B (n : ℤ)).subtype.comp f
  invFun f := f.codRestrict _ fun x ↦ AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [← map_nsmul, h, map_zero])
  -- Restriction and inclusion preserve values and change only the membership proof.
  left_inv _ := rfl
  right_inv _ := rfl

variable (h : ∀ x : A, n • x = 0)

/-- Forgetting the torsion condition includes each value into the ambient group. -/
@[simp↓]
theorem torsionByEquiv_apply (f : A →+ B[n]) (x : A) :
    torsionByEquiv h f x = (f x : B) := (rfl)

/-- Restricting the codomain to torsion leaves each underlying value unchanged. -/
@[simp↓]
theorem torsionByEquiv_symm_apply (f : A →+ B) (x : A) :
    ((torsionByEquiv h).symm f x : B) = f x := (rfl)

end AddMonoidHom
