/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Module.Torsion.Powers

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

Finiteness of torsion subgroups propagates: if `A[m]` and `A[n]` are finite, so is `A[m * n]`,
with `#A[m * n] ≤ #A[m] * #A[n]` (`AddSubgroup.finite_torsionBy_mul`,
`AddSubgroup.natCard_torsionBy_mul_le`), since multiplication by `m` maps `A[m * n]` to `A[n]` with
fibres the cosets of `A[m]`. In particular a finite `A[p]` gives finite `A[p ^ k]` of order at most
`#A[p] ^ k`.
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

/-- If `A[n]` is finite, each equation `n • y = x` has finitely many solutions. -/
theorem finite_setOf_nsmul_eq {n : ℕ} [Finite A[n]] (x : A) : {y : A | n • y = x}.Finite := by
  rcases Set.eq_empty_or_nonempty {y : A | n • y = x} with h | ⟨y₀, hy₀⟩
  · simp [h]
  -- The solutions form a coset of `A[n]`.
  refine Set.Finite.of_finite_image (f := fun y ↦ y - y₀) ?_ sub_left_injective.injOn
  refine (Set.finite_range fun z : A[n] ↦ (z : A)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨⟨y - y₀, torsionBy.nsmul_iff.mpr ?_⟩, rfl⟩
  simp only [Set.mem_ofPred_eq] at hy hy₀
  rw [nsmul_sub, hy, hy₀, sub_self]

/-- Torsion subgroups grow along divisibility: `A[m] ≤ A[n]` when `m ∣ n`. -/
theorem torsionBy_le_torsionBy_of_dvd {m n : ℕ} (h : m ∣ n) : A[m] ≤ A[n] :=
  Submodule.toAddSubgroup_mono
    (Submodule.torsionBy_le_torsionBy_of_dvd _ _ (Int.natCast_dvd_natCast.2 h))

/-- Torsion subgroups are finite along injective homomorphisms into a group with finite
torsion. -/
theorem _root_.AddMonoidHom.finite_torsionBy_of_injective {B : Type*} [AddCommGroup B] {n : ℕ}
    (f : A →+ B) (hf : Function.Injective f) [Finite B[n]] : Finite A[n] :=
  Finite.of_injective (fun x : A[n] ↦ (⟨f x, torsionBy.nsmul_iff.2 <| by
    rw [← map_nsmul, torsionBy.nsmul_iff.1 x.property, map_zero]⟩ : B[n]))
    fun x y hxy ↦ Subtype.ext <| hf (congrArg Subtype.val hxy :)

/-- Finiteness of the torsion subgroups `A[m]` and `A[n]` gives finiteness of `A[m * n]`. -/
theorem finite_torsionBy_mul {m n : ℕ} [Finite A[m]] [Finite A[n]] : Finite A[(m * n : ℕ)] := by
  -- Multiplication by `m` maps `A[m * n]` to `A[n]` with fibres the cosets of `A[m]`.
  have h : ((A[(m * n : ℕ)] : AddSubgroup A) : Set A) =
      (fun y ↦ m • y) ⁻¹' ((A[n] : AddSubgroup A) : Set A) := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_preimage, torsionBy.nsmul_iff]
    rw [mul_nsmul, smul_comm]
  have hfin : ((A[(m * n : ℕ)] : AddSubgroup A) : Set A).Finite :=
    h ▸ (Set.toFinite _).preimage' fun b _ ↦ finite_setOf_nsmul_eq b
  exact hfin.to_subtype

/-- Finiteness of `A[p]` gives finiteness of `A[p ^ k]` for every `k`: the case `I = (p)` of
`Ideal.FG.finite_torsionBySet_pow`. -/
theorem finite_torsionBy_pow {p : ℕ} [Finite A[p]] (k : ℕ) : Finite A[(p ^ k : ℕ)] := by
  have : Finite (Submodule.torsionBySet ℤ A (Ideal.span {(p : ℤ)})) := by
    rw [Submodule.torsionBySet_ideal_span_singleton_eq]
    exact ‹Finite A[p]›
  have := Ideal.FG.finite_torsionBySet_pow (M := A) (Submodule.fg_span_singleton (p : ℤ)) k
  rw [Ideal.span_singleton_pow, Submodule.torsionBySet_ideal_span_singleton_eq] at this
  rw [Nat.cast_pow]
  exact this

/-- `#A[m * n] ≤ #A[m] * #A[n]`, where `#` is `Nat.card`, so an infinite group counts as `0`. -/
theorem natCard_torsionBy_mul_le (m n : ℕ) :
    Nat.card A[(m * n : ℕ)] ≤ Nat.card A[m] * Nat.card A[n] := by
  by_cases hfin : Finite A[m] ∧ Finite A[n]
  · -- Multiplication by `m` on `A[m * n]` has kernel in `A[m]` and image in `A[n]`.
    obtain ⟨_, _⟩ := hfin
    have := finite_torsionBy_mul (A := A) (m := m) (n := n)
    let φ := (nsmulAddMonoidHom (α := A) m).comp (A[(m * n : ℕ)]).subtype
    rw [← AddSubgroup.card_ker_mul_card_range φ]
    gcongr
    · exact Nat.card_le_card_of_injective
        (fun x : φ.ker ↦ (⟨x.val.val, torsionBy.nsmul_iff.2 x.property⟩ : A[m]))
        fun x y hxy ↦ Subtype.ext <| Subtype.ext (congrArg Subtype.val hxy :)
    · refine AddSubgroup.card_le_of_le ?_
      rintro _ ⟨x, rfl⟩
      refine torsionBy.nsmul_iff.2 ?_
      have hx := torsionBy.nsmul_iff.1 x.property
      simp only [φ, AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
        nsmulAddMonoidHom_apply]
      rw [smul_comm, ← mul_nsmul, mul_comm, hx]
  · -- Otherwise `A[m * n]` contains an infinite torsion subgroup.
    have : Infinite A[(m * n : ℕ)] := by
      rcases not_and_or.1 hfin with h | h <;> rw [not_finite_iff_infinite] at h
      · exact Infinite.of_injective _ (inclusion_injective (torsionBy_le_torsionBy_of_dvd
          (dvd_mul_right m n)))
      · exact Infinite.of_injective _ (inclusion_injective (torsionBy_le_torsionBy_of_dvd
          (dvd_mul_left n m)))
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

/-- `#A[p ^ k] ≤ #A[p] ^ k`, where `#` is `Nat.card`. -/
theorem natCard_torsionBy_pow_le (p k : ℕ) : Nat.card A[(p ^ k : ℕ)] ≤ Nat.card A[p] ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, AddSubgroup.torsionBy, Nat.cast_one, Submodule.torsionBy_one,
      Submodule.bot_toAddSubgroup, AddSubgroup.card_bot, le_refl]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (natCard_torsionBy_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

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
