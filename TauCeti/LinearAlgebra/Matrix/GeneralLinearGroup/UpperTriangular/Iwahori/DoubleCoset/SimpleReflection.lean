/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat

/-!
# Iwahori double cosets and adjacent transpositions

Let `O` be a local ring with maximal ideal `m`, let `L` be an `O`-algebra, and let `I` be the image
in `GL_n(L)` of the Iwahori subgroup of `GL_n(O)`, the matrices that are upper triangular modulo
`m`. Let `u` be a unit of `L` which is the image of an element of `m`. For `w` in `ℤ ^ n ⋊ S_n` let
`m_w` be its monomial lift for `u` (`TauCeti.GeneralLinear.iwahoriWeylLift`), and let `s` be an
adjacent transposition. This file proves the rule for products of double cosets

`I s I m_w I = I s m_w I` if `ℓ(s w) = ℓ(w) + 1`,

in the form that `s g m_w` lies in `I s m_w I` for every `g ∈ I`, and its mirror image for `w s`. It
also shows that `s I s` meets `I s I`, so that `(I s I)²` contains `I s I`.

## Main results

* `TauCeti.exists_eq_mul_transvectionUnit_of_mem_iwahori`: every element of the Iwahori subgroup is
  `y x`, where `y` and `s y s` lie in the Iwahori subgroup and `x` is a transvection for the
  simple root of `s`.
* `TauCeti.permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_ite_le`: the rule for
  `s w`, with the length condition as an inequality between coordinates of `w`.
* `TauCeti.permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_lt` and
  `TauCeti.iwahoriWeylLift_mul_mul_permutationGL_swap_mem_doubleCoset_of_lt`: the rules for `s w`
  and `w s`, with the condition on lengths.
* `TauCeti.exists_mem_iwahori_permutationGL_swap_mul_mul_mem_doubleCoset`: `s I s` meets `I s I`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
-/

public section

open DoubleCoset Equiv IsLocalRing _root_.Matrix SemidirectProduct

namespace TauCeti

universe v

open TauCeti.GeneralLinear

section Coordinates

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {O : Type*} [CommRing O] [IsLocalRing O]

/-- For adjacent indices `a ⋖ b` with transposition `s`, every element of the Iwahori subgroup is
the product of an element `y` such that `s y s` also lies in the Iwahori subgroup and of a
transvection `1 + c E_ab`. -/
theorem exists_eq_mul_transvectionUnit_of_mem_iwahori {a b : ι} (hab : a ⋖ b) {g : GL ι O}
    (hg : g ∈ iwahori ι O) :
    ∃ y ∈ iwahori ι O, permutationGL (swap a b) * y * permutationGL (swap a b) ∈ iwahori ι O ∧
      ∃ c, g = y * transvectionUnit hab.ne c := by
  obtain ⟨e, he⟩ := isUnit_diag_of_mem_upperTriangularCongruenceSubgroup
    (ringJacobson_eq_maximalIdeal O).ge hg a
  -- Clearing the entry at `(a, b)` leaves an element `y` for which `s y s` is in the subgroup.
  have hy : g * transvectionUnit hab.ne (-(↑e⁻¹ * g.val a b)) ∈ iwahori ι O := mul_mem hg
    ((transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff hab.ne _).2 (.inl hab.lt))
  refine ⟨_, hy, ?_, ↑e⁻¹ * g.val a b, ?_⟩
  · rw [← comap_generalLinearGroupMap_residue_upperTriangularGroup, Subgroup.mem_comap] at hy ⊢
    rw [map_mul, map_mul, map_permutationGL]
    refine UpperTriangularGroup.conj_swap_mem_of_apply_eq_zero hab hy ?_
    rw [GeneralLinearGroup.map_apply, coe_mul_transvectionUnit_apply, ite_eq_left rfl, ← he]
    simp
  · rw [← transvectionUnit_inv, inv_mul_cancel_right]

/-- For `a < b` with transposition `s`, the conjugate `s I s` of the Iwahori subgroup `I` meets the
double coset `I s I`. -/
theorem exists_mem_iwahori_permutationGL_swap_mul_mul_mem_doubleCoset {a b : ι} (hab : a < b) :
    ∃ g ∈ iwahori ι O, permutationGL (swap a b) * g * permutationGL (swap a b) ∈
      doubleCoset (permutationGL (swap a b)) (iwahori ι O : Set (GL ι O)) (iwahori ι O) := by
  have ht (c : O) : transvectionUnit hab.ne c ∈ iwahori ι O :=
    (transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2 (.inl hab)
  refine ⟨transvectionUnit hab.ne (-1), ht _, ?_⟩
  rw [permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap, mem_doubleCoset]
  -- `s` is up to a sign the product `x₁₂(1) x₂₁(-1) x₁₂(1)`.
  have h := transvectionWeylElement_def (A := O) hab.ne
  rw [transvectionWeylElement_eq_diagGL_mul_permutationGL] at h
  refine ⟨transvectionUnit hab.ne (-1) * GeneralLinearGroup.diagonal (Pi.mulSingle b (-1)),
    mul_mem (ht _) (diagGL_mem_upperTriangularCongruenceSubgroup _),
    transvectionUnit hab.ne (-1), ht _, ?_⟩
  rw [mul_assoc (transvectionUnit _ _) (GeneralLinearGroup.diagonal _), h,
    ← transvectionUnit_inv hab.ne]
  group

variable {L : Type*} [CommRing L] [Algebra O L]

/-- The Iwahori subgroup of `GL_n(L)`. -/
local notation "I" => Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori ι O)

/-- **The product `I s I m_w I` for an adjacent transposition `s` that lengthens `w`.** Let `s` be
the transposition of the adjacent indices `a ⋖ b`, and let `w = (x, r)` satisfy `x a - x b ≥ 0`, and
`x a - x b ≥ 1` if `r⁻¹` reverses the order of `a` and `b`. Then `s g m_w` lies in `I s m_w I` for
every `g ∈ I`. -/
theorem permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_ite_le {a b : ι}
    (hab : a ⋖ b) {ϖ : O} (hϖ : ϖ ∈ maximalIdeal O) {u : Lˣ} (hu : u = algebraMap O L ϖ)
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι}
    (hw : (if w.right⁻¹ a < w.right⁻¹ b then 0 else 1) ≤ (w.left a).toAdd - (w.left b).toAdd)
    {g : GL ι L} (hg : g ∈ I) :
    permutationGL (swap a b) * g * iwahoriWeylLift u w ∈
      doubleCoset (permutationGL (swap a b) * iwahoriWeylLift u w) (I : Set (GL ι L)) I := by
  obtain ⟨g, hg, rfl⟩ := hg
  obtain ⟨y, -, hy, c, rfl⟩ := exists_eq_mul_transvectionUnit_of_mem_iwahori hab hg
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_trans (by split_ifs <;> decide) hw)
  have ht : transvectionUnit (w.right⁻¹.injective.ne hab.ne) (ϖ ^ m * c) ∈ iwahori ι O := by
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
  {O : Type*} [CommRing O] [IsLocalRing O] {L : Type*} [CommRing L] [Algebra O L]
  {ϖ : O} (hϖ : ϖ ∈ maximalIdeal O) {u : Lˣ} (hu : u = algebraMap O L ϖ)
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))} {k : Fin n}

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

include hϖ hu

/-- **The product `I s I m_w I` for an adjacent transposition `s` with `ℓ(s w) > ℓ(w)`**: `s g m_w`
lies in the double coset of `s w` for every `g` in the Iwahori subgroup `I`. -/
theorem permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_lt
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr (swap k.castSucc k.succ) * w)))
    {g : GL (Fin (n + 1)) L} (hg : g ∈ I) :
    permutationGL (swap k.castSucc k.succ) * g * iwahoriWeylLift u w ∈
      doubleCoset (iwahoriWeylLift u (inr (swap k.castSucc k.succ) * w))
        (I : Set (GL (Fin (n + 1)) L)) I := by
  have h : 0 ≤ (diagonalRootBase.{v} n).alcoveShift
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) (diagonalSimpleRootIndex n k) := by
    have h := (diagonalRootBase.{v} n).iwahoriWeylLength_ofIdx_mul
      ((mem_diagonalRootBase_support n _).2 ⟨k, rfl⟩) (diagonalExtendedAffineWeylGroupMulEquiv _ w)
    rw [← diagonalExtendedAffineWeylGroupMulEquiv_inr_swap_castSucc_succ, ← map_mul] at h
    by_contra hneg
    rw [ite_eq_right hneg] at h
    omega
  simp only [alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv, diagonalSimpleRootIndex_fst,
    diagonalSimpleRootIndex_snd, k.castSucc_lt_succ, ite_true, ← Perm.inv_def] at h
  rw [map_mul, iwahoriWeylLift_inr]
  refine permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_ite_le
    k.castSucc_covBy_succ hϖ hu ?_ hg
  split_ifs at h ⊢ <;> omega

/-- **The product `I m_w I s I` for an adjacent transposition `s` with `ℓ(w s) > ℓ(w)`**: `m_w g s`
lies in the double coset of `w s` for every `g` in the Iwahori subgroup `I`. -/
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

end Length

end TauCeti
