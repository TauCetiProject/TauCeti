/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat

/-!
# Iwahori double cosets and adjacent transpositions

Let `O` be a commutative ring with an ideal `J`, let `L` be an `O`-algebra, and let `I` be the image
in `GL_n(L)` of the subgroup of the matrices in `GL_n(O)` that are upper triangular modulo `J`. If
`O` is a local ring and `J` its maximal ideal, this is the Iwahori subgroup. Let `u` be a unit of
`L` which is the image of an element of `J`. For `w` in `ℤ ^ n ⋊ S_n` let
`m_w` be its monomial lift for `u` (`TauCeti.GeneralLinear.iwahoriWeylLift`), and let `s` be an
adjacent transposition. This file proves the rule for products of double cosets

`I s I m_w I = I s m_w I` if `ℓ(s w) = ℓ(w) + 1`,

in the form that `s g m_w` lies in `I s m_w I` for every `g ∈ I`, and its mirror image for `w s`. It
also shows that `s I s` meets `I s I`, so that `(I s I)²` contains `I s I`.

## Main results

* `TauCeti.exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup_of_covBy`: a
  matrix that is upper triangular modulo `J` is `y x`, where `y` and `s y s` are upper triangular
  modulo `J` and `x` is a transvection for the simple root of `s`.
* `TauCeti.permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap_mem_doubleCoset`: for
  `c` a unit modulo `J`, the conjugate by `s` of the transvection with entry `c` lies in `I s I`.
* `TauCeti.permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_ite_le`: the rule for
  `s w`, with the length condition as an inequality between coordinates of `w`.
* `TauCeti.permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_lt` and
  `TauCeti.iwahoriWeylLift_mul_mul_permutationGL_swap_mem_doubleCoset_of_lt`: the rules for `s w`
  and `w s`, with the condition on lengths.
* `TauCeti.mem_of_iwahoriWeylLift_mul_transvectionUnit_mem_doubleCoset`: if `O → L` is injective
  and `ℓ(w s) > ℓ(w)`, then a transvection `x` over `O` for the negative of the simple root of `s`
  lies in `I` if `m_w x` lies in `I m_w I`.
* `TauCeti.exists_mem_upperTriangularCongruenceSubgroup_permutationGL_swap_mul_mul_mem_doubleCoset`:
  `s I s` meets `I s I`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
-/

public section

open DoubleCoset Equiv _root_.Matrix SemidirectProduct

namespace TauCeti

universe v

open TauCeti.GeneralLinear

section Coordinates

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {O : Type*} [CommRing O] {J : Ideal O}

/-- For adjacent indices `a ⋖ b` with transposition `s`, every invertible matrix which is upper
triangular modulo an ideal `J` is the product of a matrix `y` such that `y` and `s y s` are upper
triangular modulo `J` and of a transvection `1 + c E_ab`. -/
theorem exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup_of_covBy {a b : ι}
    (hab : a ⋖ b) {g : GL ι O} (hg : g ∈ upperTriangularCongruenceSubgroup ι J) :
    ∃ y ∈ upperTriangularCongruenceSubgroup ι J, permutationGL (swap a b) * y *
      permutationGL (swap a b) ∈ upperTriangularCongruenceSubgroup ι J ∧
        ∃ c, g = y * transvectionUnit hab.ne c := by
  -- Modulo `J`, this is the statement for upper triangular matrices. Lift the transvection.
  obtain ⟨y, hy, hy0, c, h⟩ := UpperTriangularGroup.exists_eq_mul_transvectionUnit hab.ne
    (map_mem_upperTriangularGroup_iff.2 hg)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hgy :
      GeneralLinearGroup.map (Ideal.Quotient.mk J) (g * transvectionUnit hab.ne (-c)) = y := by
    rw [map_mul, map_transvectionUnit, map_neg, ← transvectionUnit_inv, h, mul_inv_cancel_right]
  refine ⟨_, map_mem_upperTriangularGroup_iff.1 (hgy ▸ hy), ?_, c, ?_⟩
  · rw [← map_mem_upperTriangularGroup_iff, map_mul, map_mul, map_permutationGL, hgy]
    exact UpperTriangularGroup.conj_swap_mem_of_apply_eq_zero hab hy hy0
  · rw [← transvectionUnit_inv, inv_mul_cancel_right]

/-- For `a < b` with transposition `s` and `c` a unit modulo an ideal `J`, the conjugate
`1 + c E_ba` of the transvection `1 + c E_ab` by `s` lies in the double coset `I s I`, for the
subgroup `I` of the matrices that are upper triangular modulo `J`. -/
theorem permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap_mem_doubleCoset {a b : ι}
    (hab : a < b) {c : O} (hc : IsUnit (Ideal.Quotient.mk J c)) :
    permutationGL (swap a b) * transvectionUnit hab.ne c * permutationGL (swap a b) ∈
      doubleCoset (permutationGL (swap a b))
        (upperTriangularCongruenceSubgroup ι J : Set (GL ι O))
        (upperTriangularCongruenceSubgroup ι J) := by
  obtain ⟨γ, hγ⟩ := hc
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (-(γ⁻¹ : (O ⧸ J)ˣ) : O ⧸ J)
  have hs : permutationGL (swap a b) * permutationGL (swap a b) = (1 : GL ι O) :=
    permutationGL_swap_mul_self
  -- The matrix `y = (1 + d E_ba) (1 + c E_ab) s` is upper triangular modulo `J`, and `s T s` is
  -- `(1 - d E_ab) s y` for `T = 1 + c E_ab`.
  refine mem_doubleCoset.2 ⟨transvectionUnit hab.ne (-d),
    (transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2 (.inl hab),
    transvectionUnit hab.ne' d * transvectionUnit hab.ne c * permutationGL (swap a b), ?_, ?_⟩
  · rw [SetLike.mem_coe, ← map_mem_upperTriangularGroup_iff]
    simpa [hd, hγ] using transvectionUnit_mul_transvectionUnit_mul_permutationGL_mem hab (-γ⁻¹)
  · rw [← permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap hab.ne d,
      ← transvectionUnit_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (permutationGL _) (permutationGL _), hs, one_mul, inv_mul_cancel_left]

variable (J) in
/-- For the transposition `s` of two indices, the conjugate `s I s` of the subgroup `I` of the
matrices that are upper triangular modulo an ideal `J` meets the double coset `I s I`. -/
theorem exists_mem_upperTriangularCongruenceSubgroup_permutationGL_swap_mul_mul_mem_doubleCoset
    (a b : ι) :
    ∃ g ∈ upperTriangularCongruenceSubgroup ι J,
      permutationGL (swap a b) * g * permutationGL (swap a b) ∈
        doubleCoset (permutationGL (swap a b))
          (upperTriangularCongruenceSubgroup ι J : Set (GL ι O))
          (upperTriangularCongruenceSubgroup ι J) := by
  wlog hab : a ≤ b generalizing a b
  · rw [Equiv.swap_comm]
    exact this b a (le_of_not_ge hab)
  obtain rfl | hab := hab.eq_or_lt
  · refine ⟨1, one_mem _, ?_⟩
    simpa only [swap_self, ← Perm.one_def, map_one, mul_one] using mem_doubleCoset_self
      (upperTriangularCongruenceSubgroup ι J) (upperTriangularCongruenceSubgroup ι J) 1
  · exact ⟨transvectionUnit hab.ne 1,
      (transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2 (.inl hab),
      permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap_mem_doubleCoset hab
        (isUnit_one.map _)⟩

variable {L : Type*} [CommRing L] [Algebra O L]

/-- The image in `GL_n(L)` of the matrices that are upper triangular modulo `J`. -/
local notation "I" => Subgroup.map (GeneralLinearGroup.map (algebraMap O L))
  (upperTriangularCongruenceSubgroup ι J)

/-- **The product `I s I m_w I` for an adjacent transposition `s` that lengthens `w`.** Let `s` be
the transposition of the adjacent indices `a ⋖ b`, and let `w = (x, r)` satisfy `x a - x b ≥ 0`, and
`x a - x b ≥ 1` if `r⁻¹` reverses the order of `a` and `b`. Then `s g m_w` lies in `I s m_w I` for
every `g ∈ I`. Here `I` consists of the matrices that are upper triangular modulo an ideal
containing the element `ϖ` used for the lift `m_w`, for example the Iwahori subgroup. -/
theorem permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_ite_le {a b : ι}
    (hab : a ⋖ b) {ϖ : O} (hϖ : ϖ ∈ J) {u : Lˣ} (hu : u = algebraMap O L ϖ)
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι}
    (hw : (if w.right⁻¹ a < w.right⁻¹ b then 0 else 1) ≤ (w.left a).toAdd - (w.left b).toAdd)
    {g : GL ι L} (hg : g ∈ I) :
    permutationGL (swap a b) * g * iwahoriWeylLift u w ∈
      doubleCoset (permutationGL (swap a b) * iwahoriWeylLift u w) (I : Set (GL ι L)) I := by
  obtain ⟨g, hg, rfl⟩ := hg
  obtain ⟨y, -, hy, c, rfl⟩ :=
    exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup_of_covBy hab hg
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_trans (by split_ifs <;> decide) hw)
  have ht : transvectionUnit (w.right⁻¹.injective.ne hab.ne) (ϖ ^ m * c) ∈
      upperTriangularCongruenceSubgroup ι J := by
    refine (transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2 ?_
    split_ifs at hw with h
    · exact .inl h
    · exact .inr (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hϖ _ (by omega)))
  refine mem_doubleCoset.2 ⟨_, Subgroup.mem_map_of_mem _ hy, _, Subgroup.mem_map_of_mem _ ht, ?_⟩
  have h := iwahoriWeylLift_inv_mul_transvectionUnit_mul_iwahoriWeylLift u w hab.ne
    (algebraMap O L c)
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, hm, zpow_natCast, Units.val_pow_eq_pow_val, hu, ← map_pow,
    ← map_mul] at h
  simp only [map_mul, map_transvectionUnit, map_permutationGL, mul_assoc, h]
  rw [← mul_assoc (permutationGL (swap a b)) (permutationGL (swap a b)),
    permutationGL_swap_mul_self, one_mul]

end Coordinates

section Length

variable {n : ℕ} [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {O : Type*} [CommRing O] {J : Ideal O} {L : Type*} [CommRing L] [Algebra O L]
  {ϖ : O} (hϖ : ϖ ∈ J) {u : Lˣ} (hu : u = algebraMap O L ϖ)
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))} {k : Fin n}

/-- The image in `GL_(n+1)(L)` of the matrices that are upper triangular modulo `J`. -/
local notation "I" => Subgroup.map (GeneralLinearGroup.map (algebraMap O L))
  (upperTriangularCongruenceSubgroup (Fin (n + 1)) J)

include hϖ hu

/-- **The product `I s I m_w I` for an adjacent transposition `s` with `ℓ(s w) > ℓ(w)`**: `s g m_w`
lies in the double coset of `s w` for every `g ∈ I`. Here `I` consists of the matrices that are
upper triangular modulo an ideal containing the element `ϖ` used for the lift `m_w`. -/
theorem permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_lt
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr (swap k.castSucc k.succ) * w)))
    {g : GL (Fin (n + 1)) L} (hg : g ∈ I) :
    permutationGL (swap k.castSucc k.succ) * g * iwahoriWeylLift u w ∈
      doubleCoset (iwahoriWeylLift u (inr (swap k.castSucc k.succ) * w))
        (I : Set (GL (Fin (n + 1)) L)) I := by
  rw [map_mul, iwahoriWeylLift_inr]
  exact permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_ite_le
    k.castSucc_covBy_succ hϖ hu (ite_le_toAdd_left_sub_of_iwahoriWeylLength_lt hw) hg

/-- **The product `I m_w I s I` for an adjacent transposition `s` with `ℓ(w s) > ℓ(w)`**: `m_w g s`
lies in the double coset of `w s` for every `g ∈ I`. Here `I` consists of the matrices that are
upper triangular modulo an ideal containing the element `ϖ` used for the lift `m_w`. -/
theorem iwahoriWeylLift_mul_mul_permutationGL_swap_mem_doubleCoset_of_lt
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (w * inr (swap k.castSucc k.succ))))
    {g : GL (Fin (n + 1)) L} (hg : g ∈ I) :
    iwahoriWeylLift u w * g * permutationGL (swap k.castSucc k.succ) ∈
      doubleCoset (iwahoriWeylLift u (w * inr (swap k.castSucc k.succ)))
        (I : Set (GL (Fin (n + 1)) L)) I := by
  have hinv : inr (swap k.castSucc k.succ) * w⁻¹ = (w * inr (swap k.castSucc k.succ))⁻¹ := by
    rw [_root_.mul_inv_rev, ← map_inv, swap_inv]
  have h := permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_lt (w := w⁻¹) (k := k)
    hϖ hu (by simpa only [hinv, map_inv, RootPairing.Base.iwahoriWeylLength_inv] using hw)
    (inv_mem hg)
  rw [hinv, map_inv, map_inv] at h
  refine inv_mem_doubleCoset_inv_iff.1 ?_
  rwa [_root_.mul_inv_rev, _root_.mul_inv_rev, permutationGL_swap_inv, ← mul_assoc]

/-- Let `O → L` be injective, and let `c ∈ O`. If multiplication by the transposition `s` of the
indices `k` and `k + 1` on the right lengthens `w`, and `m_w (1 + c E)` lies in the double coset of
`m_w`, where the only nonzero entry of the matrix `E` is `1` at the position `(k + 1, k)`, then `c`
lies in `J`. Here the double coset is for the matrices that are upper triangular modulo an ideal `J`
containing the element `ϖ` used for the lift `m_w`. -/
theorem mem_of_iwahoriWeylLift_mul_transvectionUnit_mem_doubleCoset [FaithfulSMul O L]
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (w * inr (swap k.castSucc k.succ))))
    {c : O} (h : iwahoriWeylLift u w *
        transvectionUnit k.castSucc_lt_succ.ne' (algebraMap O L c) ∈
      doubleCoset (iwahoriWeylLift u w) (I : Set (GL (Fin (n + 1)) L)) I) : c ∈ J := by
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ := mem_doubleCoset.1 h
  -- Compare the entries of `m_w⁻¹ x m_w = (1 + c E) y⁻¹` at the position of `c`.
  have h : iwahoriWeylLift u w⁻¹ * GeneralLinearGroup.map (algebraMap O L) x *
      (iwahoriWeylLift u w⁻¹)⁻¹ = GeneralLinearGroup.map (algebraMap O L)
        (transvectionUnit k.castSucc_lt_succ.ne' c * y⁻¹) := by
    simp only [map_mul, map_inv, map_transvectionUnit, inv_inv]
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, ← mul_assoc _ _ (GeneralLinearGroup.map _ y),
      ← h, inv_mul_cancel_left]
  have h := congrArg (fun g : GL (Fin (n + 1)) L ↦ g.val k.succ k.castSucc) h
  simp only [GeneralLinearGroup.map_apply] at h
  rw [Units.val_mul, Units.val_mul, coe_iwahoriWeylLift_mul_mul_inv_apply,
    GeneralLinearGroup.map_apply] at h
  have hinv : inr (swap k.castSucc k.succ) * w⁻¹ = (w * inr (swap k.castSucc k.succ))⁻¹ := by
    rw [_root_.mul_inv_rev, ← map_inv, swap_inv]
  have hle := ite_le_toAdd_left_sub_of_iwahoriWeylLength_lt.{v} (w := w⁻¹) (k := k)
    (by simpa only [hinv, map_inv, RootPairing.Base.iwahoriWeylLength_inv] using hw)
  simp only [SemidirectProduct.inv_right, inv_inv] at h hle
  -- The left side lies in `J`.
  rw [← map_pow_toNat_eq_val_zpow (algebraMap O L) hu.symm
    (le_trans (by split_ifs <;> decide) hle), ← map_mul] at h
  have hJ : ϖ ^ ((w⁻¹.left k.castSucc).toAdd - (w⁻¹.left k.succ).toAdd).toNat *
      x (w.right k.succ) (w.right k.castSucc) ∈ J := by
    split_ifs at hle with hlt
    · exact Ideal.mul_mem_left _ _ (mem_upperTriangularCongruenceSubgroup_iff.1 hx hlt)
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hϖ _ (by omega))
  -- The right side is the sum of an element of `J` and the product of `c` and a unit modulo `J`.
  have hy := inv_mem hy
  rw [FaithfulSMul.algebraMap_injective O L h, Units.val_mul,
    coe_transvectionUnit_eq_one_add_single, add_mul, one_mul, Matrix.add_apply,
    single_mul_apply_same, Ideal.add_mem_iff_right _
      (mem_upperTriangularCongruenceSubgroup_iff.1 hy k.castSucc_lt_succ)] at hJ
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hJ ⊢
  rwa [map_mul, ← UpperTriangularCongruenceSubgroup.diag_apply_val ⟨_, hy⟩, Units.mul_left_eq_zero]
    at hJ

end Length

end TauCeti
