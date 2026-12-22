/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import TauCeti.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Elementary automorphisms of free groups

Inverting every generator and multiplying one generator by an integral power of another both give
automorphisms of a free group. These transformations supply bases used to construct primitive
elements.

The **elementary Nielsen automorphisms** of `F(α)` are the permutations of the basis
(`TauCeti.FreeGroup.permAut`), the inversion of a single basis element
(`TauCeti.FreeGroup.invertAut`) and the transvections `x_a ↦ x_a x_b ^ n`
(`TauCeti.FreeGroup.nielsenMul`). Conjugating an inversion or a transvection by a permutation
automorphism moves it to the permuted basis elements, and the transvections along a fixed pair
`(a, b)` form a homomorphic image of `ℤ`.

Under `FreeGroup.lift`, precomposition with these automorphisms is the corresponding operation on
tuples of group elements: a permutation reindexes the tuple, the inversion inverts one entry and
the transvection replaces `t a` by `t a * t b ^ n`.

## Main definitions

* `TauCeti.FreeGroup.generatorInversion`: the automorphism inverting every basis element.
* `TauCeti.FreeGroup.nielsenMul a b hab n`: the transvection `x_a ↦ x_a x_b ^ n`.
* `TauCeti.FreeGroup.permAut`: the permutation automorphisms, as a homomorphism from
  `Equiv.Perm α`.
* `TauCeti.FreeGroup.invertAut a`: the automorphism inverting the basis element `x_a`.
* `TauCeti.FreeGroup.nielsenMulLeft a b hab n`: the left multiplication `x_a ↦ x_b ^ n x_a`.

## Main results

* `TauCeti.FreeGroup.permAut_mul_invertAut_mul_inv`,
  `TauCeti.FreeGroup.permAut_mul_nielsenMul_mul_inv`,
  `TauCeti.FreeGroup.permAut_mul_nielsenMulLeft_mul_inv`: conjugation by a permutation
  automorphism.
* `TauCeti.FreeGroup.commute_permAut_generatorInversion`: permutation automorphisms commute with
  the inversion of all basis elements.
* `TauCeti.FreeGroup.nielsenMul_eq_zpow`: `nielsenMul a b hab n = (nielsenMul a b hab 1) ^ n`.
* `TauCeti.FreeGroup.nielsenMulLeft_eq_zpow`: the same for left multiplications.
* `TauCeti.FreeGroup.not_commute_nielsenMul_nielsenMul`: the transvections `x_a ↦ x_a x_b` and
  `x_b ↦ x_b x_a` do not commute.
* `nielsenMulLeft_eq_invertAut_mul_invertAut_mul_nielsenMul_mul_invertAut_mul_invertAut`:
  a left multiplication is the conjugate of a transvection by two inversions.
* `TauCeti.FreeGroup.invertAut_mul_nielsenMul_mul_invertAut_eq_nielsenMulLeft_neg`: conjugating a
  transvection by the inversion of the multiplied basis element alone gives the left
  multiplication with the opposite exponent.
* `TauCeti.FreeGroup.noncommProd_invertAut_of`,
  `TauCeti.FreeGroup.generatorInversion_eq_noncommProd`: products of inversions of single basis
  elements.
* `TauCeti.FreeGroup.lift_comp_permAut`, `TauCeti.FreeGroup.lift_comp_invertAut`,
  `TauCeti.FreeGroup.lift_comp_nielsenMul`, `TauCeti.FreeGroup.lift_comp_nielsenMulLeft`:
  precomposition as operations on tuples. For inner
  automorphisms, see `FreeGroup.lift_comp_conj`.
-/

public section

namespace TauCeti.FreeGroup

universe u

/-- The automorphism that inverts every free generator. -/
def generatorInversion {α : Type u} : FreeGroup α ≃* FreeGroup α :=
  MonoidHom.toMulEquiv (FreeGroup.lift fun c ↦ (FreeGroup.of c)⁻¹)
    (FreeGroup.lift fun c ↦ (FreeGroup.of c)⁻¹)
    (FreeGroup.ext_hom _ _ fun c ↦ by simp) (FreeGroup.ext_hom _ _ fun c ↦ by simp)

/-- Generator inversion sends each generator to its inverse. -/
@[simp] theorem generatorInversion_of {α : Type u} (a : α) :
    generatorInversion (FreeGroup.of a) = (FreeGroup.of a)⁻¹ := by
  simp [generatorInversion]

/-- Generator inversion is its own inverse. -/
@[simp] theorem generatorInversion_symm {α : Type u} :
    (generatorInversion : FreeGroup α ≃* FreeGroup α).symm = generatorInversion := by
  ext c
  simp [generatorInversion]

/-- The Nielsen automorphism sending `a` to `a b ^ n` and fixing the other free generators. -/
noncomputable def nielsenMul {α : Type u} (a b : α) (hab : a ≠ b) (n : ℤ) :
    FreeGroup α ≃* FreeGroup α := by
  classical
  refine MonoidHom.toMulEquiv
    (FreeGroup.lift fun c => if c = a then FreeGroup.of a * FreeGroup.of b ^ n else FreeGroup.of c)
    (FreeGroup.lift fun c =>
      if c = a then FreeGroup.of a * FreeGroup.of b ^ (-n) else FreeGroup.of c)
    ?_ ?_
  all_goals
    apply FreeGroup.ext_hom
    intro c
    by_cases hca : c = a
    · subst c
      simp [hab.symm, mul_assoc]
    · simp [hca]

/-- The Nielsen transformation multiplies the selected generator by a power of the other. -/
@[simp] theorem nielsenMul_of_left {α : Type u} (a b : α) (hab : a ≠ b) (n : ℤ) :
    nielsenMul a b hab n (FreeGroup.of a) = FreeGroup.of a * FreeGroup.of b ^ n := by
  classical
  simp [nielsenMul]

/-- The Nielsen transformation fixes every other generator. -/
@[simp] theorem nielsenMul_of_ne {α : Type u} (a b i : α) (hab : a ≠ b) (n : ℤ)
    (hi : i ≠ a) :
    nielsenMul a b hab n (FreeGroup.of i) = FreeGroup.of i := by
  classical
  simp [nielsenMul, hi]

/-- The inverse Nielsen transformation uses the opposite exponent. -/
theorem nielsenMul_symm_of_left {α : Type u} (a b : α) (hab : a ≠ b) (n : ℤ) :
    (nielsenMul a b hab n).symm (FreeGroup.of a) =
      FreeGroup.of a * FreeGroup.of b ^ (-n) := by
  classical
  simp [nielsenMul]

/-- The inverse Nielsen transformation fixes every other generator. -/
theorem nielsenMul_symm_of_ne {α : Type u} (a b i : α) (hab : a ≠ b) (n : ℤ)
    (hi : i ≠ a) :
    (nielsenMul a b hab n).symm (FreeGroup.of i) = FreeGroup.of i := by
  classical
  simp [nielsenMul, hi]

/-- The inverse Nielsen transformation is the move with the opposite exponent. -/
@[simp] theorem nielsenMul_symm {α : Type u} (a b : α) (hab : a ≠ b) (n : ℤ) :
    (nielsenMul a b hab n).symm = nielsenMul a b hab (-n) := by
  ext c
  by_cases hca : c = a
  · subst c
    simp [nielsenMul_symm_of_left, zpow_neg]
  · simp [hca, nielsenMul_symm_of_ne]

section Elementary

open _root_.FreeGroup

variable {α : Type u}

/-- The transvection with exponent zero is the identity. -/
@[simp] theorem nielsenMul_zero {a b : α} (hab : a ≠ b) : nielsenMul a b hab 0 = 1 := by
  ext c
  by_cases hc : c = a
  · subst hc
    simp
  · simp [hc]

/-- Transvections along the same pair of basis elements add their exponents. -/
theorem nielsenMul_add {a b : α} (hab : a ≠ b) (m k : ℤ) :
    nielsenMul a b hab (m + k) = nielsenMul a b hab m * nielsenMul a b hab k := by
  ext c
  by_cases hc : c = a
  · subst hc
    simp [zpow_add, mul_assoc, hab.symm]
  · simp [hc]

/-- A transvection with exponent `n` is the `n`-th power of the transvection with exponent one. -/
theorem nielsenMul_eq_zpow {a b : α} (hab : a ≠ b) (n : ℤ) :
    nielsenMul a b hab n = nielsenMul a b hab 1 ^ n := by
  induction n using Int.induction_on with
  | zero => rw [nielsenMul_zero, zpow_zero]
  | succ k ih => rw [nielsenMul_add, ih, zpow_add_one]
  | pred k ih =>
    rw [zpow_sub_one, ← ih, eq_mul_inv_iff_mul_eq, ← nielsenMul_add, sub_add_cancel]

/-- **Transvections along opposite pairs do not commute**: on `x_a`, the two products of
`x_a ↦ x_a x_b` and `x_b ↦ x_b x_a` give `x_a x_b` and `x_a x_b x_a`. -/
theorem not_commute_nielsenMul_nielsenMul {a b : α} (hab : a ≠ b) :
    ¬Commute (nielsenMul a b hab 1) (nielsenMul b a hab.symm 1) := by
  intro h
  have h' := congrArg (fun φ : MulAut (FreeGroup α) => φ (of a)) h.eq
  simp only [MulAut.mul_apply, nielsenMul_of_ne b a a hab.symm 1 hab, nielsenMul_of_left,
    zpow_one, _root_.map_mul] at h'
  exact _root_.FreeGroup.of_ne_one a (by simpa [mul_assoc] using h'.symm)

/-- The permutation automorphisms `x_a ↦ x_{σ a}` of a free group. -/
def permAut : Equiv.Perm α →* MulAut (FreeGroup α) where
  toFun σ := freeGroupCongr σ
  map_one' := freeGroupCongr_refl
  map_mul' σ τ := (freeGroupCongr_trans τ σ).symm

/-- The permutation automorphism of `σ` is `FreeGroup.freeGroupCongr σ`, by definition of
`permAut`. -/
theorem permAut_apply (σ : Equiv.Perm α) : permAut σ = freeGroupCongr σ :=
  (rfl)

/-- A permutation automorphism permutes the basis. -/
@[simp]
theorem permAut_of (σ : Equiv.Perm α) (a : α) : permAut σ (of a) = of (σ a) := by
  rw [permAut_apply, freeGroupCongr_apply, map.of]

/-- The inverse of a permutation automorphism permutes the basis by the inverse permutation. -/
@[simp]
theorem permAut_symm_of (σ : Equiv.Perm α) (a : α) : (permAut σ).symm (of a) = of (σ.symm a) := by
  rw [permAut_apply, freeGroupCongr_symm, freeGroupCongr_apply, map.of]

/-- Conjugating a transvection by a permutation automorphism permutes its two basis elements. -/
theorem permAut_mul_nielsenMul_mul_inv (σ : Equiv.Perm α) {a b : α} (hab : a ≠ b) (n : ℤ) :
    permAut σ * nielsenMul a b hab n * (permAut σ)⁻¹ =
      nielsenMul (σ a) (σ b) (σ.injective.ne hab) n := by
  ext c
  simp only [MulAut.mul_apply, MulAut.inv_apply, permAut_symm_of]
  by_cases hc : c = σ a
  · subst hc
    simp
  · have : σ.symm c ≠ a := fun h ↦ hc (by rw [← h]; simp)
    simp [nielsenMul_of_ne _ _ _ hab n this, nielsenMul_of_ne _ _ _ _ n hc]

/-- The left multiplication `x_a ↦ x_b ^ n x_a` fixing the other basis elements, for `a ≠ b`. It
is the conjugate of the transvection `x_a ↦ x_a x_b ^ n` by the inversion of all basis
elements. -/
noncomputable def nielsenMulLeft (a b : α) (hab : a ≠ b) (n : ℤ) : MulAut (FreeGroup α) :=
  MulAut.conj (generatorInversion : MulAut (FreeGroup α)) (nielsenMul a b hab n)

/-- The left multiplication multiplies `x_a` on the left by `x_b ^ n`. -/
@[simp]
theorem nielsenMulLeft_of_left (a b : α) (hab : a ≠ b) (n : ℤ) :
    nielsenMulLeft a b hab n (of a) = of b ^ n * of a := by
  simp [nielsenMulLeft]

/-- The left multiplication fixes the other basis elements. -/
@[simp]
theorem nielsenMulLeft_of_ne (a b c : α) (hab : a ≠ b) (n : ℤ) (hc : c ≠ a) :
    nielsenMulLeft a b hab n (of c) = of c := by
  simp [nielsenMulLeft, hc]

/-- The inverse left multiplication is the left multiplication with the opposite exponent. -/
@[simp]
theorem nielsenMulLeft_symm (a b : α) (hab : a ≠ b) (n : ℤ) :
    (nielsenMulLeft a b hab n).symm = nielsenMulLeft a b hab (-n) := by
  rw [nielsenMulLeft, nielsenMulLeft, ← nielsenMul_symm, ← MulAut.inv_def, ← MulAut.inv_def,
    _root_.map_inv]

/-- The left multiplication with exponent zero is the identity. -/
@[simp]
theorem nielsenMulLeft_zero {a b : α} (hab : a ≠ b) : nielsenMulLeft a b hab 0 = 1 := by
  rw [nielsenMulLeft, nielsenMul_zero, _root_.map_one]

/-- Left multiplications along the same pair of basis elements add their exponents. -/
theorem nielsenMulLeft_add {a b : α} (hab : a ≠ b) (m k : ℤ) :
    nielsenMulLeft a b hab (m + k) = nielsenMulLeft a b hab m * nielsenMulLeft a b hab k := by
  rw [nielsenMulLeft, nielsenMulLeft, nielsenMulLeft, nielsenMul_add, _root_.map_mul]

/-- A left multiplication with exponent `n` is the `n`-th power of the left multiplication with
exponent one. -/
theorem nielsenMulLeft_eq_zpow {a b : α} (hab : a ≠ b) (n : ℤ) :
    nielsenMulLeft a b hab n = nielsenMulLeft a b hab 1 ^ n := by
  rw [nielsenMulLeft, nielsenMulLeft, nielsenMul_eq_zpow, _root_.map_zpow]

/-- Permutation automorphisms commute with the inversion of all basis elements. -/
theorem commute_permAut_generatorInversion (σ : Equiv.Perm α) :
    Commute (permAut σ) (generatorInversion : MulAut (FreeGroup α)) := by
  ext c
  simp [MulAut.mul_apply, permAut_of]

/-- Conjugating a left multiplication by a permutation automorphism permutes its two basis
elements. -/
theorem permAut_mul_nielsenMulLeft_mul_inv (σ : Equiv.Perm α) {a b : α} (hab : a ≠ b) (n : ℤ) :
    permAut σ * nielsenMulLeft a b hab n * (permAut σ)⁻¹ =
      nielsenMulLeft (σ a) (σ b) (σ.injective.ne hab) n := by
  let g : MulAut (FreeGroup α) := generatorInversion
  calc permAut σ * MulAut.conj g (nielsenMul a b hab n) * (permAut σ)⁻¹
      = MulAut.conj (permAut σ * g) (nielsenMul a b hab n) := by
        rw [_root_.map_mul, MulAut.mul_apply, MulAut.conj_apply (permAut σ)]
    _ = MulAut.conj (g * permAut σ) (nielsenMul a b hab n) := by
        rw [(commute_permAut_generatorInversion σ).eq]
    _ = MulAut.conj g (permAut σ * nielsenMul a b hab n * (permAut σ)⁻¹) := by
        rw [_root_.map_mul, MulAut.mul_apply, MulAut.conj_apply (permAut σ)]
    _ = nielsenMulLeft (σ a) (σ b) (σ.injective.ne hab) n := by
        rw [permAut_mul_nielsenMul_mul_inv]; rfl

section Invert

variable [DecidableEq α]

/-- The automorphism inverting the basis element `x_a` and fixing the others. -/
def invertAut (a : α) : MulAut (FreeGroup α) :=
  MonoidHom.toMulEquiv (FreeGroup.lift fun c ↦ if c = a then (of a)⁻¹ else of c)
    (FreeGroup.lift fun c ↦ if c = a then (of a)⁻¹ else of c)
    (FreeGroup.ext_hom _ _ fun c ↦ by by_cases hc : c = a <;> simp [hc])
    (FreeGroup.ext_hom _ _ fun c ↦ by by_cases hc : c = a <;> simp [hc])

/-- The inversion automorphism inverts its basis element. -/
@[simp]
theorem invertAut_of_self (a : α) : invertAut a (of a) = (of a)⁻¹ := by
  simp [invertAut]

/-- The inversion automorphism fixes the other basis elements. -/
@[simp]
theorem invertAut_of_ne {a c : α} (hc : c ≠ a) : invertAut a (of c) = of c := by
  simp [invertAut, hc]

/-- The inversion automorphism on a basis element. -/
theorem invertAut_of (a c : α) : invertAut a (of c) = if c = a then (of a)⁻¹ else of c := by
  simp [invertAut]

/-- An inversion automorphism is an involution. -/
@[simp]
theorem invertAut_mul_self (a : α) : invertAut a * invertAut a = 1 := by
  ext c
  by_cases hc : c = a
  · subst hc
    simp
  · simp [hc]

/-- An inversion automorphism is its own inverse. -/
@[simp]
theorem invertAut_symm (a : α) : (invertAut a).symm = invertAut a := by
  rw [← MulAut.inv_def, inv_eq_of_mul_eq_one_right (invertAut_mul_self a)]

/-- Conjugating an inversion by a permutation automorphism inverts the permuted basis element. -/
theorem permAut_mul_invertAut_mul_inv (σ : Equiv.Perm α) (a : α) :
    permAut σ * invertAut a * (permAut σ)⁻¹ = invertAut (σ a) := by
  ext c
  simp only [MulAut.mul_apply, MulAut.inv_apply, permAut_symm_of, invertAut_of]
  by_cases hc : c = σ a
  · subst hc
    simp
  · have : σ.symm c ≠ a := fun h ↦ hc (by rw [← h]; simp)
    simp [this, hc]

/-- Inversions of two basis elements commute. -/
theorem commute_invertAut (a b : α) : Commute (invertAut a) (invertAut b) := by
  ext c
  simp only [MulAut.mul_apply]
  by_cases hca : c = a
  · subst hca
    by_cases hcb : c = b
    · subst hcb; rfl
    · simp [hcb]
  · by_cases hcb : c = b
    · subst hcb; simp [hca]
    · simp [hca, hcb]

/-- **Left multiplications from right multiplications.** `x_a ↦ x_b ^ n x_a` is the conjugate of
the transvection `x_a ↦ x_a x_b ^ n` by the inversion of `x_a` and `x_b`. -/
theorem nielsenMulLeft_eq_invertAut_mul_invertAut_mul_nielsenMul_mul_invertAut_mul_invertAut
    {a b : α} (hab : a ≠ b) (n : ℤ) :
    nielsenMulLeft a b hab n =
      (invertAut a * invertAut b) * nielsenMul a b hab n * (invertAut a * invertAut b) := by
  ext c
  simp only [MulAut.mul_apply]
  by_cases hca : c = a
  · subst hca
    simp [hab, hab.symm]
  · by_cases hcb : c = b
    · subst hcb
      simp [hab.symm]
    · simp [hca, hcb]

/-- Conjugating the transvection `x_a ↦ x_a x_b ^ n` by the inversion of `x_a` alone gives the
left multiplication `x_a ↦ x_b ^ (-n) x_a`, with the opposite exponent. -/
theorem invertAut_mul_nielsenMul_mul_invertAut_eq_nielsenMulLeft_neg {a b : α} (hab : a ≠ b)
    (n : ℤ) :
    invertAut a * nielsenMul a b hab n * invertAut a = nielsenMulLeft a b hab (-n) := by
  ext c
  simp only [MulAut.mul_apply]
  by_cases hca : c = a
  · subst hca
    simp [hab.symm, zpow_neg]
  · simp [hca]

/-- A product of inversions of the basis elements indexed by a finite set `s` inverts exactly
these basis elements. -/
theorem noncommProd_invertAut_of (s : Finset α) (c : α) :
    (s.noncommProd invertAut (Set.pairwise_of_forall _ _ commute_invertAut)) (of c) =
      if c ∈ s then (of c)⁻¹ else of c := by
  induction s using Finset.induction_on with
  | empty => simp [Finset.noncommProd_empty]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, MulAut.mul_apply, ih]
    by_cases hc : c = a
    · subst hc; simp [ha]
    · by_cases hcs : c ∈ s <;> simp [hc, hcs]

/-- For a finite basis, inverting every basis element is the product, over all basis indices, of
the inversions of the single basis elements, which commute with each other. -/
theorem generatorInversion_eq_noncommProd [Fintype α] :
    (generatorInversion : MulAut (FreeGroup α)) =
      Finset.univ.noncommProd invertAut (Set.pairwise_of_forall _ _ commute_invertAut) := by
  ext c
  simp [noncommProd_invertAut_of]

end Invert

/-! ### Precomposition as operations on tuples -/

section Tuples

variable {G : Type*} [Group G] (t : α → G)

/-- Precomposition with a permutation automorphism reindexes the tuple. -/
theorem lift_comp_permAut (σ : Equiv.Perm α) :
    (FreeGroup.lift t).comp (permAut σ).toMonoidHom = FreeGroup.lift (t ∘ σ) := by
  rw [permAut_apply, show (freeGroupCongr σ).toMonoidHom = map σ from
    MonoidHom.ext (freeGroupCongr_apply σ), lift_comp_map]

/-- Precomposition with an inversion inverts one entry of the tuple. -/
theorem lift_comp_invertAut [DecidableEq α] (a : α) :
    (FreeGroup.lift t).comp (invertAut a).toMonoidHom =
      FreeGroup.lift (Function.update t a (t a)⁻¹) :=
  FreeGroup.lift_comp_eq_lift_update t _ (by simp) fun _ hc ↦ invertAut_of_ne hc

/-- Precomposition with a transvection replaces `t a` by `t a * t b ^ n`. -/
theorem lift_comp_nielsenMul [DecidableEq α] {a b : α} (hab : a ≠ b) (n : ℤ) :
    (FreeGroup.lift t).comp (nielsenMul a b hab n).toMonoidHom =
      FreeGroup.lift (Function.update t a (t a * t b ^ n)) :=
  FreeGroup.lift_comp_eq_lift_update t _ (by simp) fun c hc ↦ nielsenMul_of_ne a b c hab n hc

/-- Precomposition with a left multiplication replaces `t a` by `t b ^ n * t a`. -/
theorem lift_comp_nielsenMulLeft [DecidableEq α] {a b : α} (hab : a ≠ b) (n : ℤ) :
    (FreeGroup.lift t).comp (nielsenMulLeft a b hab n).toMonoidHom =
      FreeGroup.lift (Function.update t a (t b ^ n * t a)) :=
  FreeGroup.lift_comp_eq_lift_update t _ (by simp) fun c hc ↦ nielsenMulLeft_of_ne a b c hab n hc

end Tuples

end Elementary

end TauCeti.FreeGroup
