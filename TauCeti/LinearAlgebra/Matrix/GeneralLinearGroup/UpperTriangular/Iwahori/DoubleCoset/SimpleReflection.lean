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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.LengthAdditive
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

in the form that `s g m_w` lies in `I s m_w I` for every `g ∈ I`, and its mirror image for `w s`.
For all simple reflections `s` of the affine Weyl group, with lift `m_s`, it also shows that
`m_s I m_s` meets `I m_s I`, and that it is contained in `I ∪ I m_s I` if `u` is the image of a
generator of `m`.

## Main results

* `TauCeti.permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_ite_le`: the rule for
  `s w`, with the length condition as an inequality between coordinates of `w`.
* `TauCeti.permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_lt` and
  `TauCeti.iwahoriWeylLift_mul_mul_permutationGL_swap_mem_doubleCoset_of_lt`: the rules for `s w`
  and `w s`, with the condition on lengths.
* `TauCeti.exists_mem_iwahori_affineSimpleReflection_mul_mul_mem_doubleCoset`: `m_s I m_s` meets
  `I m_s I`, for all simple reflections `s` of the affine Weyl group.
* `TauCeti.iwahoriWeylLift_affineSimpleReflection_mul_mul_mem_or_mem_doubleCoset`: `m_s I m_s` is
  contained in `I ∪ I m_s I`.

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

section RankOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Type*} [CommRing L] {a b : ι} (hab : a ≠ b)
  (c : Lˣ) {m : GL ι L}
  (hm : m = GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
    permutationGL (swap a b)) (hinv : m⁻¹ = m)

include hm hinv

/-- Let `m = diag(c, c⁻¹) (a b)`, with `c` at the index `a` and `c⁻¹` at `b`. Then `m` is an
involution, and `m x_ab(y) m` is the opposite transvection `x_ba(c⁻¹ y c⁻¹)`. -/
private theorem mul_transvectionUnit_mul_eq_transvectionUnit (y : L) :
    m * transvectionUnit hab y * m =
      transvectionUnit hab.symm ((c⁻¹ : Lˣ) * y * (c⁻¹ : Lˣ) : L) := by
  nth_rw 1 [← hinv]
  rw [hm, diagGL_mul_permutationGL_inv_mul_transvectionUnit_mul]
  simp [hab, hab.symm]

/-- **The relation in rank one.** Let `m = diag(c, c⁻¹) (a b)`, with `c` at the index `a` and `c⁻¹`
at `b`, and let `r` be a unit. Then `m x_ab(c r) m = (x_ab(c r) d)⁻¹ m x_ab(c r⁻¹)`, where `d` is
the diagonal matrix with the entries `-r` at `a` and `r⁻¹` at `b`. -/
private theorem mul_transvectionUnit_mul_eq (r : Lˣ) :
    m * transvectionUnit hab ((c * r : Lˣ) : L) * m = (transvectionUnit hab ((c * r : Lˣ) : L) *
      GeneralLinearGroup.diagonal (Pi.mulSingle a (-r) * Pi.mulSingle b r⁻¹))⁻¹ * m *
        transvectionUnit hab ((c * r⁻¹ : Lˣ) : L) := by
  have hdiag : GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
      transvectionUnit hab (((c * r⁻¹)⁻¹ : Lˣ) : L) = transvectionUnit hab ((c * r : Lˣ) : L) *
        GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) := by
    have hcr : c * (c * r⁻¹)⁻¹ * c = c * r := by simp [mul_comm]
    rw [← mul_inv_eq_iff_eq_mul, diagGL_mul_transvectionUnit_mul_inv, ← hcr, Units.val_mul,
      Units.val_mul]
    simp [hab, hab.symm]
  have hD : (Pi.mulSingle a c * Pi.mulSingle b c⁻¹ * (Pi.mulSingle a (-(c * r⁻¹)⁻¹) *
      Pi.mulSingle b (c * r⁻¹)) : ι → Lˣ) = Pi.mulSingle a (-r) * Pi.mulSingle b r⁻¹ := by
    ext i
    simp only [Pi.mul_apply, Pi.mulSingle_apply]
    split_ifs <;> simp_all
  have hrel : m * transvectionUnit hab ((c * r⁻¹ : Lˣ) : L) =
      transvectionUnit hab ((c * r : Lˣ) : L) *
        GeneralLinearGroup.diagonal (Pi.mulSingle a (-r) * Pi.mulSingle b r⁻¹) *
          transvectionUnit hab.symm ((c⁻¹ * (c * r) * c⁻¹ : Lˣ) : L) := by
    rw [hm, mul_assoc, permutationGL_swap_mul_transvectionUnit hab, ← mul_assoc, ← mul_assoc,
      hdiag, mul_assoc (transvectionUnit _ _) (GeneralLinearGroup.diagonal _), ← map_mul, hD]
    simp
  rw [mul_transvectionUnit_mul_eq_transvectionUnit hab c hm hinv, mul_assoc _ m, hrel,
    ← Units.val_mul, ← Units.val_mul]
  exact (inv_mul_cancel_left _ _).symm

end RankOne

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
      permutationGL (swap a b)) (hinv : m⁻¹ = m) (r : Oˣ) :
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
  have h (y : Oˣ) : algebraMap O L (c₀ * y) =
      ((c * Units.map (algebraMap O L : O →* L) y : Lˣ) : L) := by simp [hc]
  refine mem_doubleCoset.2
    ⟨_, inv_mem (mul_mem (map_transvectionUnit_mem_map_iwahori hab hc₀ r) hD),
      _, map_transvectionUnit_mem_map_iwahori hab hc₀ ↑r⁻¹, ?_⟩
  rw [h, h, map_inv]
  exact mul_transvectionUnit_mul_eq hab c hm hinv r'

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
  have hinv := inv_iwahoriWeylLift_affineSimpleReflection u s
  by_cases hI : (affineSimpleRootIndex n s).1 < (affineSimpleRootIndex n s).2 ∨ c₀ ∈ maximalIdeal O
  · exact ⟨_, map_transvectionUnit_mem_map_iwahori hab hI _,
      mul_transvectionUnit_mul_mem_doubleCoset hab hc hI hm hinv 1⟩
  · -- If `c₀` is a unit, then the opposite position `(b, a)` and `c⁻¹` can be used.
    rw [not_or, notMem_maximalIdeal] at hI
    obtain ⟨hba, c₀, rfl⟩ := hI
    have hba := hab.lt_or_gt.resolve_left hba
    obtain rfl : Units.map (algebraMap O L : O →* L) c₀ = c := Units.ext hc
    refine ⟨_, map_transvectionUnit_mem_map_iwahori hab.symm (.inl hba) _,
      mul_transvectionUnit_mul_mem_doubleCoset hab.symm (c₀ := ↑c₀⁻¹)
        (Units.coe_map_inv (algebraMap O L : O →* L) c₀).symm (.inl hba) ?_ hinv 1⟩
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
  refine iwahoriWeylLift_mul_map_mul_inv_mem_map_iwahori_of_forall_ite_le hϖ hu hz fun i j hij ↦ ?_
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
  have hinv := inv_iwahoriWeylLift_affineSimpleReflection u s
  obtain ⟨c₀, c, hc, hc₀, hm⟩ := exists_iwahoriWeylLift_affineSimpleReflection_eq hn hu s
  obtain ⟨r, rfl⟩ : c₀ ∣ y := by
    obtain ⟨-, rfl⟩ | ⟨h, rfl⟩ := hc₀
    · exact one_dvd y
    · rw [← Ideal.mem_span_singleton, ← hϖ]
      exact hy.resolve_left h.not_gt
  by_cases hr : r ∈ maximalIdeal O
  · -- If `r` is not a unit, then `m x_ab(c r) m = x_ba(c⁻¹ r)` lies in `I`.
    refine .inl ?_
    rw [mul_transvectionUnit_mul_eq_transvectionUnit hab c hm hinv, map_mul, hc,
      Units.inv_mul_cancel_left]
    obtain ⟨-, rfl⟩ | ⟨h, rfl⟩ := hc₀
    · obtain rfl : c = 1 := Units.ext (by rw [← hc, map_one, Units.val_one])
      simpa using map_transvectionUnit_mem_map_iwahori hab.symm (.inr hr) 1
    · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 (hϖ ▸ hr)
      simpa [hc, mul_right_comm] using
        map_transvectionUnit_mem_map_iwahori hab.symm (c₀ := q) (.inl h) 1
  · obtain ⟨r, rfl⟩ := notMem_maximalIdeal.1 hr
    exact .inr (mul_transvectionUnit_mul_mem_doubleCoset hab hc
      (hc₀.imp And.left fun h ↦ h.2 ▸ hϖ ▸ Ideal.mem_span_singleton_self ϖ) hm hinv r)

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
