/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.GenericClass.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.Fundamental
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# The generic class of `x t_λ` and of `w₀ t_λ y` for `GL_n`

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, let `σ` be a lift of a nontrivial power of the Frobenius which
fixes a uniformizer `π`, and let `I` be the Iwahori subgroup of `GL_n(L)`, the matrices over `O`
which are upper triangular modulo `π`. For a decreasing integral vector `λ` let `t_λ` be the
translation by `λ` in the Iwahori–Weyl group `ℤ ^ n ⋊ S_n`; its lift is the diagonal matrix with the
increasing exponents `-λ`. This file determines the greatest `σ`-conjugacy class which meets
`I w I`, the generic class of `w`, for two families of elements `w`:

* for `w = x t_λ` with any permutation `x`;
* for `w = w₀ t_λ y`, where `w₀` is the longest permutation and `y` is a permutation such that no
  inversion of `y⁻¹` is orthogonal to `λ`. These are the elements of the dominant chamber.

In both cases it is the class of `t_λ`.

Every class which meets `I w I` is at most that of `t_λ`
(`TauCeti.ADLV.occurringClasses_iwahoriWeylLift_subset`), so it is enough to find an element of
`I w I` which is `σ`-conjugate to `t_λ`. Let `B` be the group of upper triangular matrices in
`GL_n(O)`.

* If `l ∈ GL_n(O)` is lower triangular, then `l t_λ` is `σ`-conjugate to `t_λ`. Indeed `w₀ l w₀`
  lies in `I`, and `w₀ t_λ w₀` is a translation, so this is Lang's theorem for the Iwahori double
  coset of a translation, which is a fundamental element.
* Suppose that `l = y b₁ x b₂` with `b₁, b₂ ∈ B`. Then the conjugate
  `y⁻¹ (l t_λ) y = b₁ (x t_λ y) (y⁻¹ t_λ⁻¹ b₂ t_λ y)` lies in `I x t_λ y I`, since conjugation by
  `y⁻¹ t_λ⁻¹` maps `B` into `I`.
* Such an `l` exists if `y = 1` or `x = w₀`, because every double coset `B τ B` contains a lower
  triangular matrix
  (`TauCeti.exists_mem_blockTriangularGroup_mem_doubleCoset_permutationGL`).

This replaces the argument with closures of Iwahori double cosets in the reference. It does not use
that the length is additive.

The results are also stated for the fraction field of the Witt vectors of an algebraically closed
field, and for the completion `Breve E` of the maximal unramified extension of a nonarchimedean
local field `E` of any characteristic.

## Main results

* `TauCeti.ADLV.iwahoriWeylLift_mul_map_mul_inv_mem_map_iwahori`: when conjugation by the lift of an
  element of the Iwahori–Weyl group maps an integral matrix into the Iwahori subgroup.
* `TauCeti.ADLV.mk_iwahoriWeylLift_inl_mem_occurringClasses`: the class of `t_λ` occurs for
  `x t_λ y` if a product `y b₁ x b₂` is lower triangular.
* `TauCeti.ADLV.isGenericClass_inr_mul_inl`: the generic class of `x t_λ`.
* `TauCeti.ADLV.isGenericClass_revPerm_mul_inl_mul_inr`: the generic class of `w₀ t_λ y`.
* `TauCeti.ADLV.isGenericClass_wittVector_inr_mul_inl`,
  `TauCeti.ADLV.isGenericClass_wittVector_revPerm_mul_inl_mul_inr`,
  `TauCeti.ADLV.isGenericClass_breve_inr_mul_inl` and
  `TauCeti.ADLV.isGenericClass_breve_revPerm_mul_inl_mul_inr`: the same over the fraction field of
  the Witt vectors, and over `Breve E`.

## References

* [He21] X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math.
  Pi 9 (2021), e9, Theorem 4.2 and §4.4.
* E. Milićević and E. Viehmann, *Generic Newton points and the Newton poset in Iwahori-double
  cosets*, Forum Math. Sigma 8 (2020), e50.
-/

public section

open Equiv Function IsLocalRing Matrix MonoidHom TauCeti.GeneralLinear
open scoped Isocrystal MatrixGroups

namespace TauCeti.ADLV

variable {n : ℕ}

/-- **Conjugation of an integral matrix into the Iwahori subgroup.** Let `u` be the image in the
field `L` of an element `π` of the maximal ideal of the local ring `O`, and let `w = (a, s)` be an
element of the Iwahori–Weyl group. If `a (s j) - a (s i)` is at least `0` at each nonzero entry
`(i, j)` of `g ∈ GL_n(O)`, and at least `1` if moreover `s j < s i`, then conjugation by the lift of
`w` maps `g` into the Iwahori subgroup of `GL_n(L)`. -/
theorem iwahoriWeylLift_mul_map_mul_inv_mem_map_iwahori {O L : Type*} [CommRing O] [IsLocalRing O]
    [Field L] [Algebra O L] [FaithfulSMul O L] {u : Lˣ} {π : O} (hπ : π ∈ maximalIdeal O)
    (hu : (u : L) = algebraMap O L π)
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)} {g : GL (Fin n) O}
    (hg : ∀ i j, g i j ≠ 0 → (if w.right j < w.right i then 1 else 0) ≤
      (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd) :
    iwahoriWeylLift u w * GeneralLinearGroup.map (algebraMap O L) g * (iwahoriWeylLift u w)⁻¹ ∈
      (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)) := by
  let e (i j : Fin n) : ℤ := (w.left j).toAdd - (w.left i).toAdd
  have he {i j : Fin n} (h : g (w.right⁻¹ i) (w.right⁻¹ j) ≠ 0) :
      (if j < i then 1 else 0) ≤ e i j := by
    simpa [e] using hg _ _ h
  -- the conjugate has entries in `O`
  let C : Matrix (Fin n) (Fin n) O := .of fun i j ↦
    π ^ (e i j).toNat * g (w.right⁻¹ i) (w.right⁻¹ j)
  have hCe (i j : Fin n) : C i j = π ^ (e i j).toNat * g (w.right⁻¹ i) (w.right⁻¹ j) :=
    of_apply _ i j
  have hC : C.map (algebraMap O L) = (iwahoriWeylLift u w *
      GeneralLinearGroup.map (algebraMap O L) g * (iwahoriWeylLift u w)⁻¹).val := by
    ext i j
    rw [Units.val_mul, Units.val_mul, coe_iwahoriWeylLift_mul_mul_inv_apply, map_apply, hCe,
      GeneralLinearGroup.map_apply, map_mul, map_pow, ← hu]
    by_cases h : g (w.right⁻¹ i) (w.right⁻¹ j) = 0
    · rw [h, map_zero, mul_zero, mul_zero]
    · have : 0 ≤ e i j := le_trans (by split_ifs <;> simp) (he h)
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg this]
  have hdet : C.det = g.val.det := FaithfulSMul.algebraMap_injective O L <| by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hC, Units.val_mul, Units.val_mul, det_mul,
      det_mul, mul_right_comm, ← det_mul, Units.mul_inv, det_one, one_mul,
      GeneralLinearGroup.val_map_apply, RingHom.map_det, RingHom.mapMatrix_apply]
  refine ⟨.mk'' C (hdet ▸ g.isUnit.map detMonoidHom),
    mem_upperTriangularCongruenceSubgroup_iff.2 fun i j hij ↦ ?_, Units.ext hC⟩
  rw [GeneralLinearGroup.val_mk'', hCe]
  by_cases h : g (w.right⁻¹ i) (w.right⁻¹ j) = 0
  · rw [h, mul_zero]
    exact zero_mem _
  · have := he h
    rw [ite_eq_left hij] at this
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega))

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
  {u : Lˣ} (hu : (u : L) = algebraMap O L π) {a : Fin n → Multiplicative ℤ}

/-- The Iwahori subgroup of `GL_n(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin n) O)

include hσ hf hφ hπ hφπ hu

variable (a) in
/-- **Lang's theorem for a translation and the opposite Borel subgroup**: if `l ∈ GL_n(O)` is lower
triangular, then the product of `l` and the lift of the translation by `a` is `σ`-conjugate to this
lift. Here `a` is any integral vector. -/
theorem mk_map_mul_iwahoriWeylLift_inl {l : GL (Fin n) O}
    (hl : l ∈ blockTriangularGroup O (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ)) :
    TwistedConjClasses.mk (GeneralLinearGroup.map σ)
        (GeneralLinearGroup.map (algebraMap O L) l * iwahoriWeylLift u (.inl a)) =
      .mk _ (iwahoriWeylLift u (.inl a)) := by
  -- conjugation by the longest permutation `r` maps `l` into the Iwahori subgroup
  let r : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) := .inr Fin.revPerm
  have hr (b : GL (Fin n) L) : TwistedConjClasses.mk (GeneralLinearGroup.map σ)
      (iwahoriWeylLift u r * b * (iwahoriWeylLift u r)⁻¹) = .mk _ b := by
    simpa [r] using TwistedConjClasses.mk_mul_mul_inv (σ := GeneralLinearGroup.map σ)
      (iwahoriWeylLift u r) b
  have ha : iwahoriWeylLift u r * iwahoriWeylLift u (.inl a) * (iwahoriWeylLift u r)⁻¹ =
      iwahoriWeylLift u (.inl (a ∘ Fin.revPerm)) := by
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 1
    ext i <;> simp [r]
  have hlr := iwahoriWeylLift_mul_map_mul_inv_mem_map_iwahori (w := r) (g := l)
    (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) hu fun i j hij ↦ by
      have h : j ≤ i := by
        by_contra! h
        exact hij (mem_blockTriangularGroup_iff.1 hl (OrderDual.toDual_lt_toDual.2 h))
      simp [r, h.not_gt]
  -- a translation is fundamental for the labelling of the indices by its own coordinates
  obtain ⟨g, -, hg⟩ := exists_twistedConjugate_eq_iwahoriWeylLift_of_forall_ite_le hσ hf hφ hπ hφπ
    (w := .inl (a ∘ Fin.revPerm)) (ν := fun i ↦ (a (Fin.revPerm i)).toAdd) hu (fun i j ↦ by simp)
    (fun i j h ↦ by
      have : (a i.rev).toAdd ≤ (a j.rev).toAdd := by simpa using h
      simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl]
      rw [add_sub_assoc]
      exact le_add_of_nonneg_right (sub_nonneg.2 this))
    (DoubleCoset.mem_doubleCoset.2 ⟨_, hlr, 1, one_mem _, rfl⟩)
  rw [← hr, ← hr (iwahoriWeylLift u (.inl a)), ha, ← hg, twistedConjugate_apply,
    TwistedConjClasses.mk_inv_mul_mul, ← ha]
  congr 1
  group

/-- **The class of `t_λ` occurs for `x t_λ y`**, if `λ` is decreasing, no inversion of `y⁻¹` is
orthogonal to `λ`, and there are upper triangular matrices `b₁, b₂ ∈ GL_n(O)` such that `y b₁ x b₂`
is lower triangular. -/
theorem mk_iwahoriWeylLift_inl_mem_occurringClasses (ha : Antitone a) {x y : Perm (Fin n)}
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j) {b₁ b₂ : GL (Fin n) O}
    (hb₁ : b₁ ∈ upperTriangularGroup (Fin n) O) (hb₂ : b₂ ∈ upperTriangularGroup (Fin n) O)
    (h : permutationGL y * b₁ * permutationGL x * b₂ ∈
      blockTriangularGroup O (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ)) :
    TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u (.inl a)) ∈
      occurringClasses (GeneralLinearGroup.map σ) I
        (iwahoriWeylLift u (.inr x * .inl a * .inr y)) := by
  have hb₁' : GeneralLinearGroup.map (algebraMap O L) b₁ ∈ I :=
    Subgroup.mem_map_of_mem _ (mem_upperTriangularCongruenceSubgroup_iff.2 fun i j hij ↦ by
      rw [UpperTriangularGroup.mem_iff.1 hb₁ hij]
      exact zero_mem _)
  -- conjugation by `(t_λ y)⁻¹` maps `b₂` into the Iwahori subgroup
  have hb₂' := iwahoriWeylLift_mul_map_mul_inv_mem_map_iwahori (w := (.inl a * .inr y)⁻¹) (g := b₂)
    (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) hu fun i j hij ↦ by
      have hle : i ≤ j := by
        by_contra! h
        exact hij (UpperTriangularGroup.mem_iff.1 hb₂ h)
      have h1 : (a j).toAdd ≤ (a i).toAdd := ha hle
      have h2 (h : y.symm j < y.symm i) : (a i).toAdd ≠ (a j).toAdd := fun h' ↦
        hy i j (hle.lt_of_ne (by rintro rfl; exact h.false)) h (Multiplicative.toAdd.injective h')
      simp only [SemidirectProduct.inv_right, SemidirectProduct.mul_right]
      simp only [SemidirectProduct.right_inl, SemidirectProduct.right_inr, one_mul, Perm.coe_inv,
        _root_.mul_inv_rev, PermutationWreathProduct.mul_left, PermutationWreathProduct.inv_left,
        Perm.smul_def, apply_symm_apply, SemidirectProduct.left_inr, Pi.one_apply, inv_one,
        SemidirectProduct.inv_right, inv_inv, one_smul, SemidirectProduct.left_inl, toAdd_inv,
        sub_neg_eq_add, le_neg_add_iff_add_le]
      split_ifs with h
      · have := h2 h
        omega
      · omega
  refine mem_occurringClasses_iff.2 ⟨_, DoubleCoset.mem_doubleCoset.2 ⟨_, hb₁', _, hb₂', rfl⟩, ?_⟩
  -- the element is the conjugate of `l t_λ` by `y`, where `l = y b₁ x b₂`
  rw [← mk_map_mul_iwahoriWeylLift_inl hσ hf hφ hπ hφπ hu a h]
  conv_rhs => rw [← TwistedConjClasses.mk_inv_mul_mul (permutationGL y)]
  congr 1
  simp only [map_mul, map_inv, iwahoriWeylLift_inr, map_permutationGL]
  group

/-- If the class of `t_a` occurs for an element `w` of the Iwahori–Weyl group whose translation part
is a permutation of `a`, then it is the generic class of `w`. Here `a` is any integral vector. -/
theorem isGenericClass_mk_iwahoriWeylLift_inl
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)} {τ : Perm (Fin n)}
    (hw : w.left = a ∘ τ)
    (h : TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u (.inl a)) ∈
      occurringClasses (GeneralLinearGroup.map σ) I (iwahoriWeylLift u w)) :
    IsGenericClass σ (u : L) I (iwahoriWeylLift u w) (.mk _ (iwahoriWeylLift u (.inl a))) := by
  have ha : iwahoriWeylLift u (.inl a) =
      GeneralLinearGroup.diagonal fun i ↦ u ^ (-(a i).toAdd) := by
    simp [iwahoriWeylLift_inl]
  rw [ha] at h ⊢
  refine isGenericClass_mk_diagonal_zpow (IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ
    (hφπ.symm ▸ hπ : Irreducible (φ π)))
    (by simp [hu, IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ]) ?_ h
  rw [← acceptableClasses_comp_perm τ]
  simpa [hw, comp_def] using occurringClasses_iwahoriWeylLift_subset hσ hf hφ hπ hφπ hu w

/-- **The generic class of `x t_λ`** is the class of `t_λ`, for every decreasing vector `λ` and
every permutation `x`. Here the generic class is formed for the Iwahori subgroup. -/
theorem isGenericClass_inr_mul_inl (ha : Antitone a) (x : Perm (Fin n)) :
    IsGenericClass σ (u : L) I (iwahoriWeylLift u (.inr x * .inl a))
      (.mk _ (iwahoriWeylLift u (.inl a))) := by
  obtain ⟨l, hl, h⟩ :=
    exists_mem_blockTriangularGroup_mem_doubleCoset_permutationGL (R := O) x
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.1 h
  refine isGenericClass_mk_iwahoriWeylLift_inl hσ hf hφ hπ hφπ hu (τ := x⁻¹) (by ext; simp) ?_
  simpa using mk_iwahoriWeylLift_inl_mem_occurringClasses hσ hf hφ hπ hφπ hu ha (x := x) (y := 1)
    (fun i j hij h ↦ absurd h (by simpa using hij.le)) hb₁ hb₂ (by simpa using hl)

/-- **The generic class of `w₀ t_λ y`** is the class of `t_λ`, where `w₀` is the longest
permutation, `λ` is a decreasing vector and `y` is a permutation such that no inversion of `y⁻¹` is
orthogonal to `λ`. Here the generic class is formed for the Iwahori subgroup. -/
theorem isGenericClass_revPerm_mul_inl_mul_inr (ha : Antitone a) {y : Perm (Fin n)}
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j) :
    IsGenericClass σ (u : L) I (iwahoriWeylLift u (.inr Fin.revPerm * .inl a * .inr y))
      (.mk _ (iwahoriWeylLift u (.inl a))) := by
  obtain ⟨l, hl, h⟩ := exists_mem_blockTriangularGroup_mem_doubleCoset_permutationGL
    (R := O) (Fin.revPerm * y)
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.1 h
  -- conjugation by `w₀` exchanges the upper and the lower triangular matrices
  let r : GL (Fin n) O := permutationGL Fin.revPerm
  refine isGenericClass_mk_iwahoriWeylLift_inl hσ hf hφ hπ hφπ hu (τ := Fin.revPerm)
    (by ext; simp) <| mk_iwahoriWeylLift_inl_mem_occurringClasses hσ hf hφ hπ hφπ hu ha hy
    hb₂ (b₂ := r⁻¹ * (b₁ * permutationGL (Fin.revPerm * y) * b₂)⁻¹ * r) ?_ ?_
  · refine (UpperTriangularGroup.permutationGL_inv_mul_mul_permutationGL_mem_iff _ _).2
      fun i j hij ↦ mem_blockTriangularGroup_iff.1 (inv_mem hl) ?_
    simpa using hij
  · have : permutationGL y * b₂ * r * (r⁻¹ * (b₁ * permutationGL (Fin.revPerm * y) * b₂)⁻¹ * r) =
        r⁻¹ * b₁⁻¹ * r := by
      rw [map_mul]
      simp only [r]
      group
    rw [this]
    refine mem_blockTriangularGroup_iff.2 fun i j hij ↦ ?_
    rw [coe_permutationGL_inv_mul_mul_permutationGL_apply]
    exact UpperTriangularGroup.mem_iff.1 (inv_mem hb₁) (by simpa using hij)

end DiscreteValuationRing

section WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]
  {u : K(p, k)ˣ} (hu : (u : K(p, k)) = p) {a : Fin n → Multiplicative ℤ} (ha : Antitone a)

/-- The Iwahori subgroup of `GL_n(K(p, k))`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k)))
    (iwahori (Fin n) (_root_.WittVector p k))

include hu ha

/-- **The generic class of `x t_λ` over the Witt vectors** of an algebraically closed field of
characteristic `p`: it is the class of `t_λ`, for every decreasing vector `λ` and every permutation
`x`. Here `t_λ` is the lift for the uniformizer `p`, and the classes are those of the conjugation
twisted by the Frobenius of `K(p, k)`. -/
theorem isGenericClass_wittVector_inr_mul_inl (x : Perm (Fin n)) :
    IsGenericClass φ(p, k) (u : K(p, k)) I (iwahoriWeylLift u (.inr x * .inl a))
      (.mk _ (iwahoriWeylLift u (.inl a))) :=
  isGenericClass_inr_mul_inl (O := _root_.WittVector p k) (φ := _root_.WittVector.frobenius)
    (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) ha x

/-- **The generic class of `w₀ t_λ y` over the Witt vectors** of an algebraically closed field of
characteristic `p`: it is the class of `t_λ`, where `w₀` is the longest permutation, `λ` is a
decreasing vector and `y` is a permutation such that no inversion of `y⁻¹` is orthogonal to `λ`.
Here `t_λ` is the lift for the uniformizer `p`. -/
theorem isGenericClass_wittVector_revPerm_mul_inl_mul_inr {y : Perm (Fin n)}
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j) :
    IsGenericClass φ(p, k) (u : K(p, k)) I
      (iwahoriWeylLift u (.inr Fin.revPerm * .inl a * .inr y))
      (.mk _ (iwahoriWeylLift u (.inl a))) :=
  isGenericClass_revPerm_mul_inl_mul_inr (O := _root_.WittVector p k)
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) ha hy

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} (hπ : Irreducible π)
  {u : (Breve E)ˣ} (hu : (u : Breve E) = algebraMap E (Breve E) π) {a : Fin n → Multiplicative ℤ}
  (ha : Antitone a)

/-- The Iwahori subgroup of `GL_n(Breve E)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)))
    (iwahori (Fin n) 𝒪[Breve E])

include hπ hu ha

/-- **The generic class of `x t_λ` over `Breve E`** is the class of `t_λ`, for every decreasing
vector `λ` and every permutation `x`. Here `t_λ` is the lift for a uniformizer of the nonarchimedean
local field `E`, and the classes are those for the arithmetic Frobenius of `Breve E`. -/
theorem isGenericClass_breve_inr_mul_inl (x : Perm (Fin n)) :
    IsGenericClass (frobenius E : Breve E →+* Breve E) (u : Breve E) I
      (iwahoriWeylLift u (.inr x * .inl a)) (.mk _ (iwahoriWeylLift u (.inl a))) := by
  obtain ⟨p, f, _, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Algebra.algebraMap_ofSubsemiring_apply] at hu
  exact isGenericClass_inr_mul_inl (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ hπ.algebraMap_integer_breve (by simp)
    hu ha x

/-- **The generic class of `w₀ t_λ y` over `Breve E`** is the class of `t_λ`, where `w₀` is the
longest permutation, `λ` is a decreasing vector and `y` is a permutation such that no inversion of
`y⁻¹` is orthogonal to `λ`. Here `t_λ` is the lift for a uniformizer of the nonarchimedean local
field `E`, and the classes are those for the arithmetic Frobenius of `Breve E`. -/
theorem isGenericClass_breve_revPerm_mul_inl_mul_inr {y : Perm (Fin n)}
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j) :
    IsGenericClass (frobenius E : Breve E →+* Breve E) (u : Breve E) I
      (iwahoriWeylLift u (.inr Fin.revPerm * .inl a * .inr y))
      (.mk _ (iwahoriWeylLift u (.inl a))) := by
  obtain ⟨p, f, _, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Algebra.algebraMap_ofSubsemiring_apply] at hu
  exact isGenericClass_revPerm_mul_inl_mul_inr (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ hπ.algebraMap_integer_breve (by simp)
    hu ha hy

end LocalField

end TauCeti.ADLV
