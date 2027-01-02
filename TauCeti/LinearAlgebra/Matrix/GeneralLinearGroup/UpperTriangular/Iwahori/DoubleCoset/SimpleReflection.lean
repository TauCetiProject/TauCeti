/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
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

Let now `O` be a local ring and `J` its maximal ideal. For all simple reflections `s` of the affine
Weyl group, with lift `m_s`, the file also shows that `m_s I m_s` meets `I m_s I`, and that it is
contained in `I ∪ I m_s I` if `u` is the image of a generator of `J`.

## Main results

* `TauCeti.exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup_of_covBy`: a
  matrix that is upper triangular modulo `J` is `y x`, where `y` and `s y s` are upper triangular
  modulo `J` and `x` is a transvection for the simple root of `s`.
  `TauCeti.exists_eq_mul_transvectionUnit_of_mem_upperUnitriangularCongruenceSubgroup_of_covBy` is
  the same for the matrices that are upper unitriangular modulo `J`.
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
* `TauCeti.exists_mem_iwahori_affineSimpleReflection_mul_mul_mem_doubleCoset`: `m_s I m_s` meets
  `I m_s I`, for all simple reflections `s` of the affine Weyl group.
* `TauCeti.iwahoriWeylLift_affineSimpleReflection_mul_mul_mem_or_mem_doubleCoset`: `m_s I m_s` is
  contained in `I ∪ I m_s I`.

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

/-- For adjacent indices `a ⋖ b` with transposition `s`, every invertible matrix which is upper
unitriangular modulo an ideal `J` is the product of a matrix `y` such that `y` and `s y s` are upper
unitriangular modulo `J` and of a transvection `1 + c E_ab`. -/
theorem exists_eq_mul_transvectionUnit_of_mem_upperUnitriangularCongruenceSubgroup_of_covBy
    {a b : ι} (hab : a ⋖ b) {g : GL ι O} (hg : g ∈ upperUnitriangularCongruenceSubgroup ι J) :
    ∃ y ∈ upperUnitriangularCongruenceSubgroup ι J, permutationGL (swap a b) * y *
      permutationGL (swap a b) ∈ upperUnitriangularCongruenceSubgroup ι J ∧
        ∃ c, g = y * transvectionUnit hab.ne c := by
  obtain ⟨y, -, hys, c, rfl⟩ :=
    exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup_of_covBy hab
      (upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup hg)
  have hy : y ∈ upperUnitriangularCongruenceSubgroup ι J := (Subgroup.mul_mem_cancel_right _
    ((transvectionUnit_mem_upperUnitriangularCongruenceSubgroup_iff _ c).2 (.inl hab.1))).1 hg
  refine ⟨y, hy, mem_upperUnitriangularCongruenceSubgroup_iff.2
    ⟨fun _ _ h ↦ mem_upperTriangularCongruenceSubgroup_iff.1 hys h, fun i ↦ ?_⟩, c, rfl⟩
  have h := coe_permutationGL_inv_mul_mul_permutationGL_apply (swap a b) y i i
  rw [permutationGL_swap_inv] at h
  rw [h]
  exact (mem_upperUnitriangularCongruenceSubgroup_iff.1 hy).2 _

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

section AffineSimpleReflection

open IsLocalRing

variable {n : ℕ} {O : Type*} [CommRing O] [IsLocalRing O] {L : Type*} [CommRing L] [Algebra O L]
  {ϖ : O} {u : Lˣ}

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

/-- The image of a transvection `x_ab(c₀ y)` lies in the Iwahori subgroup if `a < b` or `c₀` lies in
the maximal ideal. -/
private theorem map_transvectionUnit_mem_map_iwahori {a b : Fin (n + 1)} (hab : a ≠ b) {c₀ : O}
    (hc₀ : a < b ∨ c₀ ∈ maximalIdeal O) (y : O) :
    transvectionUnit hab (algebraMap O L (c₀ * y)) ∈ I :=
  ⟨transvectionUnit hab (c₀ * y), (transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2
    (hc₀.imp_right (Ideal.mul_mem_right y _)), map_transvectionUnit _ _ _⟩

/-- The relation in rank one for the Iwahori subgroup: if `r` is a unit of `O`, then `m x_ab(c r) m`
lies in `I m I`. -/
private theorem mul_transvectionUnit_mul_mem_doubleCoset {a b : Fin (n + 1)} (hab : a ≠ b)
    {c₀ : O} {c : Lˣ} (hc : algebraMap O L c₀ = c) (hc₀ : a < b ∨ c₀ ∈ maximalIdeal O)
    {m : GL (Fin (n + 1)) L}
    (hm : m = GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
      permutationGL (swap a b)) (r : Oˣ) :
    m * transvectionUnit hab (algebraMap O L (c₀ * r)) * m ∈
      doubleCoset m (I : Set (GL (Fin (n + 1)) L)) I := by
  let r' := Units.map (algebraMap O L : O →* L) r
  have hD : GeneralLinearGroup.diagonal (Pi.mulSingle a (-r') * Pi.mulSingle b r'⁻¹) ∈ I := by
    refine ⟨GeneralLinearGroup.diagonal (Pi.mulSingle a (-r) * Pi.mulSingle b r⁻¹),
      diagGL_mem_upperTriangularCongruenceSubgroup _, ?_⟩
    rw [map_diagGL]
    congr 1
    ext i
    simp only [Pi.mul_apply, Pi.mulSingle_apply]
    split_ifs <;> simp [r']
  have h₁ : algebraMap O L (c₀ * r) = ((c * r' : Lˣ) : L) := by simp [hc, r']
  have h₂ : algebraMap O L (c₀ * ↑r⁻¹) = ((c * (c * r')⁻¹ * c : Lˣ) : L) := by
    simp [hc, r', mul_comm]
  have h₃ : -(c * r' * c⁻¹) = -r' := by simp [mul_comm]
  have h₄ : (c * r')⁻¹ * c = r'⁻¹ := by simp [mul_comm]
  refine mem_doubleCoset.2
    ⟨_, inv_mem (mul_mem (map_transvectionUnit_mem_map_iwahori hab hc₀ r) hD),
      _, map_transvectionUnit_mem_map_iwahori hab hc₀ ↑r⁻¹, ?_⟩
  rw [h₁, h₂, hm, ← h₃, ← h₄]
  exact diagGL_mulSingle_mul_permutationGL_swap_mul_transvectionUnit_mul_eq_inv_mul_mul hab c _

/-- The lift of a simple reflection is an involution. -/
private theorem inv_iwahoriWeylLift_affineSimpleReflection (u : Lˣ) (s : Option (Fin n)) :
    (iwahoriWeylLift u (affineSimpleReflection n s))⁻¹ =
      iwahoriWeylLift u (affineSimpleReflection n s) := by
  rw [← map_inv, inv_affineSimpleReflection]

omit [IsLocalRing O] in
/-- Let `(a, b)` be the position of the affine root of a simple reflection. Its lift is
`diag(c, c⁻¹) (a b)`, where `c` is `1` if `a < b`, and `u` if `b < a`. -/
private theorem exists_iwahoriWeylLift_affineSimpleReflection_eq (hn : n ≠ 0)
    (hu : (u : L) = algebraMap O L ϖ) (s : Option (Fin n)) :
    let a := (affineSimpleRootIndex n s).1
    let b := (affineSimpleRootIndex n s).2
    ∃ (c₀ : O) (c : Lˣ), algebraMap O L c₀ = c ∧ (a < b ∧ c₀ = 1 ∨ b < a ∧ c₀ = ϖ) ∧
      iwahoriWeylLift u (affineSimpleReflection n s) = GeneralLinearGroup.diagonal
        (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) * permutationGL (swap a b) := by
  intro a b
  rw [iwahoriWeylLift_apply, affineSimpleReflection_right]
  obtain h | h := (affineSimpleRootIndex_fst_ne_snd hn s).lt_or_gt
  · refine ⟨1, 1, by simp, .inl ⟨h, rfl⟩, ?_⟩
    simp [toAdd_affineSimpleReflection_left, h.not_gt, a, b]
  · refine ⟨ϖ, u, hu.symm, .inr ⟨h, rfl⟩, ?_⟩
    congr 2
    ext i
    simp only [toAdd_affineSimpleReflection_left, ite_eq_left h, Pi.mul_apply, Pi.mulSingle_apply,
      a, b]
    split_ifs <;> simp_all

/-- Let `m` be the lift of a simple reflection of the affine Weyl group, possibly the affine one,
for a unit `u` of `L` which is the image of an element of `O`. Then `m I m` meets the double coset
`I m I` of the Iwahori subgroup `I` of `GL_(n+1)(L)`. -/
theorem exists_mem_iwahori_affineSimpleReflection_mul_mul_mem_doubleCoset
    (hu : (u : L) = algebraMap O L ϖ) (s : Option (Fin n)) :
    ∃ g ∈ I, iwahoriWeylLift u (affineSimpleReflection n s) * g *
        iwahoriWeylLift u (affineSimpleReflection n s) ∈
      doubleCoset (iwahoriWeylLift u (affineSimpleReflection n s)) I I := by
  obtain rfl | hn := eq_or_ne n 0
  · refine ⟨1, one_mem _, ?_⟩
    rw [affineSimpleReflection_zero, map_one, mul_one, mul_one]
    exact mem_doubleCoset_self _ _ 1
  have hab := affineSimpleRootIndex_fst_ne_snd hn s
  obtain ⟨c₀, c, hc, hc₀, hm⟩ := exists_iwahoriWeylLift_affineSimpleReflection_eq hn hu s
  by_cases hI : (affineSimpleRootIndex n s).1 < (affineSimpleRootIndex n s).2 ∨ c₀ ∈ maximalIdeal O
  · exact ⟨_, map_transvectionUnit_mem_map_iwahori hab hI _,
      mul_transvectionUnit_mul_mem_doubleCoset hab hc hI hm 1⟩
  · -- If `c₀` is a unit, then the opposite position `(b, a)` and `c⁻¹` can be used.
    rw [not_or, notMem_maximalIdeal] at hI
    obtain ⟨hba, c₀, rfl⟩ := hI
    have hba := hab.lt_or_gt.resolve_left hba
    obtain rfl : Units.map (algebraMap O L : O →* L) c₀ = c := Units.ext hc
    refine ⟨_, map_transvectionUnit_mem_map_iwahori hab.symm (.inl hba) _,
      mul_transvectionUnit_mul_mem_doubleCoset hab.symm (c₀ := ↑c₀⁻¹)
        (Units.coe_map_inv (algebraMap O L : O →* L) c₀).symm (.inl hba) ?_ 1⟩
    rw [hm, inv_inv, mul_comm (Pi.mulSingle _ _), Equiv.swap_comm]

/-- Let `m` be the lift of a simple reflection. If the entry of `z` at the position of the affine
root is zero, then `m z m` lies in the Iwahori subgroup. -/
private theorem iwahoriWeylLift_affineSimpleReflection_mul_map_mul_mem
    (hϖ : maximalIdeal O = Ideal.span {ϖ}) (hu : (u : L) = algebraMap O L ϖ) (s : Option (Fin n))
    {z : GL (Fin (n + 1)) O} (hz : z ∈ iwahori (Fin (n + 1)) O)
    (hz0 : z (affineSimpleRootIndex n s).1 (affineSimpleRootIndex n s).2 = 0) :
    iwahoriWeylLift u (affineSimpleReflection n s) * GeneralLinearGroup.map (algebraMap O L) z *
      iwahoriWeylLift u (affineSimpleReflection n s) ∈ I := by
  nth_rw 2 [← inv_iwahoriWeylLift_affineSimpleReflection]
  rw [iwahori, hϖ] at hz ⊢
  refine iwahoriWeylLift_mul_map_mul_inv_mem_map_upperTriangularCongruenceSubgroup_of_ite_le hu hz
    fun i j hij ↦ ?_
  have h := toAdd_affineSimpleReflection_left_sub s ((affineSimpleReflection n s).right i)
    ((affineSimpleReflection n s).right j)
  have hne : ((affineSimpleReflection n s).right i, (affineSimpleReflection n s).right j) ≠
      (affineSimpleRootIndex n s).swap := fun h ↦ hij <| by
    rw [affineSimpleReflection_right, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap,
      swap_apply_eq_iff, swap_apply_eq_iff, swap_apply_right, swap_apply_left] at h
    rw [h.1, h.2, hz0]
  rw [ite_eq_right hne, symm_apply_apply, symm_apply_apply] at h
  obtain rfl | hij := eq_or_ne i j
  · simp
  have := (affineSimpleReflection n s).right.injective.ne hij
  split_ifs at h ⊢ <;> first | order | omega

/-- Let `m` be the lift of a simple reflection with affine root at the position `(a, b)`. If
`x_ab(y)` lies in the Iwahori subgroup, then `m x_ab(y) m` lies in `I` or in `I m I`. -/
private theorem iwahoriWeylLift_affineSimpleReflection_mul_transvectionUnit_mul_mem_or
    (hϖ : maximalIdeal O = Ideal.span {ϖ}) (hu : (u : L) = algebraMap O L ϖ) (hn : n ≠ 0)
    (s : Option (Fin n)) {y : O}
    (hy : (affineSimpleRootIndex n s).1 < (affineSimpleRootIndex n s).2 ∨ y ∈ maximalIdeal O) :
    iwahoriWeylLift u (affineSimpleReflection n s) *
          transvectionUnit (affineSimpleRootIndex_fst_ne_snd hn s) (algebraMap O L y) *
          iwahoriWeylLift u (affineSimpleReflection n s) ∈ I ∨
      iwahoriWeylLift u (affineSimpleReflection n s) *
          transvectionUnit (affineSimpleRootIndex_fst_ne_snd hn s) (algebraMap O L y) *
          iwahoriWeylLift u (affineSimpleReflection n s) ∈
        doubleCoset (iwahoriWeylLift u (affineSimpleReflection n s))
          (I : Set (GL (Fin (n + 1)) L)) I := by
  have hab := affineSimpleRootIndex_fst_ne_snd hn s
  obtain ⟨c₀, c, hc, hc₀, hm⟩ := exists_iwahoriWeylLift_affineSimpleReflection_eq hn hu s
  obtain ⟨r, rfl⟩ : c₀ ∣ y := by
    obtain ⟨-, rfl⟩ | ⟨h, rfl⟩ := hc₀
    · exact one_dvd y
    · rw [← Ideal.mem_span_singleton, ← hϖ]
      exact hy.resolve_left h.not_gt
  by_cases hr : r ∈ maximalIdeal O
  · -- If `r` is not a unit, then `m x_ab(c r) m = x_ba(c⁻¹ r)` lies in `I`.
    refine .inl ?_
    rw [hm, diagGL_mulSingle_mul_permutationGL_swap_mul_transvectionUnit_mul, map_mul, hc,
      Units.inv_mul_cancel_left]
    obtain ⟨-, rfl⟩ | ⟨h, rfl⟩ := hc₀
    · obtain rfl : c = 1 := Units.ext (by rw [← hc, map_one, Units.val_one])
      simpa using map_transvectionUnit_mem_map_iwahori hab.symm (.inr hr) 1
    · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 (hϖ ▸ hr)
      simpa [hc, mul_right_comm] using
        map_transvectionUnit_mem_map_iwahori hab.symm (c₀ := q) (.inl h) 1
  · obtain ⟨r, rfl⟩ := notMem_maximalIdeal.1 hr
    exact .inr (mul_transvectionUnit_mul_mem_doubleCoset hab hc
      (hc₀.imp And.left fun h ↦ h.2 ▸ hϖ ▸ Ideal.mem_span_singleton_self ϖ) hm r)

/-- **The product `I s I s I` for a simple reflection `s` of the affine Weyl group.** Let `O` be a
local ring whose maximal ideal is generated by `ϖ`, let `u` be the image of `ϖ` in the `O`-algebra
`L`, and let `m` be the lift of a simple reflection for `u`. Then `m I m` is contained in the union
of `I` and `I m I`, for the Iwahori subgroup `I` of `GL_(n+1)(L)`. -/
theorem iwahoriWeylLift_affineSimpleReflection_mul_mul_mem_or_mem_doubleCoset
    (hϖ : maximalIdeal O = Ideal.span {ϖ}) (hu : (u : L) = algebraMap O L ϖ) (s : Option (Fin n))
    {g : GL (Fin (n + 1)) L} (hg : g ∈ I) :
    iwahoriWeylLift u (affineSimpleReflection n s) * g *
          iwahoriWeylLift u (affineSimpleReflection n s) ∈ I ∨
      iwahoriWeylLift u (affineSimpleReflection n s) * g *
          iwahoriWeylLift u (affineSimpleReflection n s) ∈
        doubleCoset (iwahoriWeylLift u (affineSimpleReflection n s))
          (I : Set (GL (Fin (n + 1)) L)) I := by
  obtain rfl | hn := eq_or_ne n 0
  · exact .inl (by simpa using hg)
  -- Write `g = z x_ab(y)` for the position `(a, b)` of the affine root, such that the entry of `z`
  -- at `(a, b)` is zero. Then `m g m = (m z m) (m x_ab(y) m)`, and `m z m` lies in `I`.
  have hab := affineSimpleRootIndex_fst_ne_snd hn s
  obtain ⟨g, hg, rfl⟩ := hg
  obtain ⟨z, hz, hz0, y, rfl⟩ :=
    exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup
      (ringJacobson_eq_maximalIdeal O).ge hab hg
  have hzI := iwahoriWeylLift_affineSimpleReflection_mul_map_mul_mem hϖ hu s hz hz0
  have hy := iwahoriWeylLift_affineSimpleReflection_mul_transvectionUnit_mul_mem_or hϖ hu hn s
    ((transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff hab y).1
      ((mul_mem_cancel_left hz).1 hg))
  have hinv := inv_iwahoriWeylLift_affineSimpleReflection u s
  rw [map_mul, map_transvectionUnit]
  generalize iwahoriWeylLift u (affineSimpleReflection n s) = m at *
  have heq (x t : GL (Fin (n + 1)) L) : m * (x * t) * m = m * x * m * (m * t * m) := by
    simp only [mul_assoc]
    rw [← mul_assoc m m, mul_eq_one_iff_inv_eq.2 hinv, one_mul]
  rw [heq]
  exact hy.imp (mul_mem hzI) fun h ↦ by simpa using mul_mul_mem_doubleCoset hzI h (one_mem _)

end AffineSimpleReflection

end TauCeti
