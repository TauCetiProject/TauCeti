/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.Logic.Equiv.Basic

/-!
# Iwahori double cosets and adjacent transpositions

Let `O` be a local ring with maximal ideal `m`, let `L` be an `O`-algebra, and let `I` be the image
in `GL_n(L)` of the Iwahori subgroup of `GL_n(O)`, the matrices that are upper triangular modulo
`m`. Let `u` be a unit of `L` which is the image of an element of `m`. For `w` in `ℤ ^ n ⋊ S_n` let
`m_w` be its monomial lift for `u` (`TauCeti.GeneralLinear.iwahoriWeylLift`), and let `s` be an
adjacent transposition. This file proves the rule for products of double cosets

`I s I m_w I = I s m_w I` if `ℓ(s w) = ℓ(w) + 1`,

in the form that `s g m_w` lies in `I s m_w I` for every `g ∈ I`, and its mirror image for `w s`. It
also shows that `s I s` meets `I s I`, so that `(I s I)²` contains `I s I`, for all simple
reflections `s` of the affine Weyl group.

## Main results

* `TauCeti.permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_ite_le`: the rule for
  `s w`, with the length condition as an inequality between coordinates of `w`.
* `TauCeti.permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_lt` and
  `TauCeti.iwahoriWeylLift_mul_mul_permutationGL_swap_mem_doubleCoset_of_lt`: the rules for `s w`
  and `w s`, with the condition on lengths.
* `TauCeti.exists_mem_iwahori_permutationGL_swap_mul_mul_mem_doubleCoset`: `s I s` meets `I s I`.
* `TauCeti.exists_mem_iwahori_affineSimpleReflection_mul_mul_mem_doubleCoset`: the same for the
  lifts of all simple reflections of the affine Weyl group.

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
  rw [← iwahoriWeylLift_inr u, ← map_mul]
  -- `s` reverses the order of `a` and `b` only, and `a` comes before `b` in the labelling
  refine iwahoriWeylLift_mul_mul_iwahoriWeylLift_mem_doubleCoset hϖ hu
    (fun i ↦ toLex (OrderDual.toDual (w.left i), w.right⁻¹ i))
    (fun i j hν ↦ ⟨by simp, fun hij hs ↦ ?_⟩) (fun i j hν ↦ ?_) hg
  · obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := by
      by_contra hne
      exact (swap_apply_lt_swap_apply hab hij hne).not_gt (by simpa using hs)
    rw [Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj,
      ← Multiplicative.toAdd_lt, ← Multiplicative.toAdd.injective.eq_iff] at hν
    rcases hν with hν | ⟨hν, hν'⟩
    · split_ifs at hw <;> omega
    · rw [ite_eq_right hν'.not_gt] at hw
      omega
  · rw [Prod.Lex.toLex_le_toLex, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj] at hν
    rcases hν with h | ⟨h, h'⟩
    exacts [⟨h.le, fun _ _ ↦ h⟩, ⟨h.ge, fun _ hr ↦ absurd h' hr.not_ge⟩]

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

section AffineSimpleReflection

variable {L : Type*} [CommRing L]

/-- Let `m = diag(c, c⁻¹) (a b)`, with `c` at the index `a` and `c⁻¹` at `b`. Then
`m x_ab(c) m = x_ba(c⁻¹)`, and `m x_ab(c) = x_ab(c) d x_ba(c⁻¹)`, where `d` is the diagonal matrix
with the entry `-1` at `a`. Therefore `m x_ab(c) m = (x_ab(c) d)⁻¹ m x_ab(c)`. -/
private theorem mul_transvectionUnit_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι}
    (hab : a ≠ b) (c : Lˣ) {m : GL ι L}
    (hm : m = GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
      permutationGL (swap a b)) :
    m * transvectionUnit hab (c : L) * m = (transvectionUnit hab (c : L) *
      GeneralLinearGroup.diagonal (Pi.mulSingle a (-1)))⁻¹ * m * transvectionUnit hab (c : L) := by
  have hdiag {i j : ι} (hij : i ≠ j) (x : L) := (mul_inv_eq_iff_eq_mul.1
    (diagGL_mul_transvectionUnit_mul_inv hij (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) x))
  have hconj : m * transvectionUnit hab (c : L) * m =
      transvectionUnit hab.symm ((c⁻¹ : Lˣ) : L) := by
    have hmm : m = permutationGL (swap a b) *
        (GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹))⁻¹ := by
      rw [hm, diagGL_mul_permutationGL, ← map_inv]
      congr 2
      ext i
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_apply, swap_apply_eq_iff,
        swap_apply_left, swap_apply_right]
      split_ifs <;> simp_all
    nth_rw 2 [hmm]
    rw [hm, ← mul_assoc, mul_inv_eq_iff_eq_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (permutationGL _),
      permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap, hdiag]
    simp [hab, hab.symm]
  have hrel : m * transvectionUnit hab (c : L) = transvectionUnit hab (c : L) *
      GeneralLinearGroup.diagonal (Pi.mulSingle a (-1)) *
        transvectionUnit hab.symm ((c⁻¹ : Lˣ) : L) := by
    have hD : (Pi.mulSingle a c * Pi.mulSingle b c⁻¹ * (Pi.mulSingle a (-c⁻¹) * Pi.mulSingle b c) :
        ι → Lˣ) = Pi.mulSingle a (-1) := by
      ext i
      simp only [Pi.mul_apply, Pi.mulSingle_apply]
      split_ifs <;> simp_all
    rw [hm, mul_assoc, permutationGL_swap_mul_transvectionUnit hab c, ← mul_assoc, ← mul_assoc,
      hdiag, mul_assoc (transvectionUnit _ _) (GeneralLinearGroup.diagonal _), ← map_mul, hD]
    simp [hab, hab.symm]
  rw [hconj, mul_assoc, hrel, inv_mul_cancel_left]

variable {n : ℕ} {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O L]

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

/-- Let `m` be the lift of a simple reflection of the affine Weyl group, possibly the affine one,
for a unit `u` of `L` which is the image of an element of `O`. Then `m I m` meets the double coset
`I m I` of the Iwahori subgroup `I` of `GL_(n+1)(L)`. -/
theorem exists_mem_iwahori_affineSimpleReflection_mul_mul_mem_doubleCoset {ϖ : O} {u : Lˣ}
    (hu : (u : L) = algebraMap O L ϖ) (s : Option (Fin n)) :
    ∃ g ∈ I, iwahoriWeylLift u (affineSimpleReflection n s) * g *
        iwahoriWeylLift u (affineSimpleReflection n s) ∈
      doubleCoset (iwahoriWeylLift u (affineSimpleReflection n s)) I I := by
  obtain rfl | hn := eq_or_ne n 0
  · refine ⟨1, one_mem _, ?_⟩
    rw [affineSimpleReflection_zero, map_one, mul_one, mul_one]
    exact mem_doubleCoset_self _ _ 1
  -- Choose a transvection `x_ab(c)` in `I` such that `m = diag(c, c⁻¹) (a b)`.
  obtain ⟨a, b, hab, c₀, c, hc, hcI, hm⟩ : ∃ (a b : Fin (n + 1)) (hab : a ≠ b) (c₀ : O) (c : Lˣ),
      algebraMap O L c₀ = c ∧ (a < b ∨ c₀ ∈ maximalIdeal O) ∧
      iwahoriWeylLift u (affineSimpleReflection n s) = GeneralLinearGroup.diagonal
        (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) * permutationGL (swap a b) := by
    have h0 : (0 : Fin (n + 1)) < Fin.last n := Fin.lt_def.2 (by simpa using Nat.pos_of_ne_zero hn)
    cases s with
    | some k => exact ⟨k.castSucc, k.succ, k.castSucc_lt_succ.ne, 1, 1, by simp,
        .inl k.castSucc_lt_succ, by simp⟩
    | none =>
      have ht : (fun i ↦ u ^ (-((affineSimpleReflection n none).left i).toAdd)) =
          Pi.mulSingle (Fin.last n) u * Pi.mulSingle 0 u⁻¹ := by
        ext i
        simp only [affineSimpleReflection_none, toAdd_ofAdd, Pi.mul_apply, Pi.mulSingle_apply]
        split_ifs <;> simp_all
      by_cases hϖ : ϖ ∈ maximalIdeal O
      · exact ⟨Fin.last n, 0, h0.ne', ϖ, u, hu.symm, .inr hϖ, by
          rw [iwahoriWeylLift_apply, ht, affineSimpleReflection_none, Equiv.swap_comm]⟩
      · obtain ⟨ϖ, rfl⟩ := notMem_maximalIdeal.1 hϖ
        have hu' : Units.map (algebraMap O L : O →* L) ϖ = u := Units.ext hu.symm
        exact ⟨0, Fin.last n, h0.ne, ↑ϖ⁻¹, u⁻¹, by simp [← hu'], .inl h0, by
          rw [iwahoriWeylLift_apply, ht, affineSimpleReflection_none, inv_inv, mul_comm]⟩
  have hX : transvectionUnit hab (c : L) ∈ I :=
    ⟨transvectionUnit hab c₀,
      (transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2 hcI,
      by rw [map_transvectionUnit, hc]⟩
  have hD : GeneralLinearGroup.diagonal (Pi.mulSingle a (-1)) ∈ I := by
    refine ⟨GeneralLinearGroup.diagonal (Pi.mulSingle a (-1)),
      diagGL_mem_upperTriangularCongruenceSubgroup _, ?_⟩
    rw [map_diagGL]
    congr 1
    ext i
    simp only [Pi.mulSingle_apply]
    split_ifs <;> simp
  exact ⟨_, hX, mem_doubleCoset.2 ⟨_, inv_mem (mul_mem hX hD), _, hX,
    mul_transvectionUnit_mul_eq hab c hm⟩⟩

end AffineSimpleReflection

end TauCeti
