/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.ExtendedAffine
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Straight
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.AlcoveShift
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NewtonPoint
public import TauCeti.RingTheory.Valuation.Discrete.Order

import TauCeti.Algebra.Group.Units.Hom
import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Basic

/-!
# Coordinates on the extended affine Weyl group of GL

The extended affine Weyl group of the diagonal root datum of `GL_n` is the semidirect
product of the entire integer coordinate lattice and the permutation group. The pair
`(a, w)` acts by `x_i ↦ x_(w⁻¹ i) + a_i`. In these coordinates an affine reflection
for the root `e_i - e_j` at level `c` has translation `c (e_i - e_j)` and permutation
`swap i j`.

The Iwahori–Matsumoto length formula in these coordinates counts the affine root
hyperplanes separating the standard alcove from its image. In particular the constant
translations, which come from scalar cocharacters, have length zero.

The coordinates also give:

* the action on roots and on root indices
  (`TauCeti.GeneralLinear.root'_linear_diagonalExtendedAffineWeylGroupMulEquiv`,
  `TauCeti.GeneralLinear.weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_symm_apply`);
* the shift of the standard alcove along a root
  (`TauCeti.GeneralLinear.alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv`);
* the criterion for straight elements
  (`TauCeti.GeneralLinear.isStraight_diagonalExtendedAffineWeylGroupMulEquiv_iff`);
* the lift of the group to monomial matrices (`TauCeti.GeneralLinear.iwahoriWeylLift`), the orders
  of the determinants of its diagonal blocks
  (`TauCeti.GeneralLinear.ord_det_toBlock_iwahoriWeylLift`) and of the whole matrix
  (`TauCeti.GeneralLinear.ord_det_iwahoriWeylLift`), and its action on transvections by conjugation
  (`TauCeti.GeneralLinear.iwahoriWeylLift_inv_mul_transvectionUnit_mul_iwahoriWeylLift`);
* the Iwahori–Bruhat decomposition: over a discretely valued field, the values of this lift
  represent all double cosets of the Iwahori subgroup
  (`TauCeti.GeneralLinear.exists_mem_doubleCoset_iwahoriWeylLift`).

See I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials* (2003), Chapters 1–2,
for the affine root hyperplanes and the extended affine Weyl group.
-/

public section

open Function Equiv
open scoped WithZero

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ}

/-- The extended affine Weyl group of the diagonal root datum of `GL_n`, in the coordinates
`ℤ^n ⋊ S_n`. The symmetric group permutes the coordinates of the full cocharacter lattice. -/
noncomputable def diagonalExtendedAffineWeylGroupMulEquiv (n : ℕ) :
    PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) ≃*
      (diagonalRootDatum.{u} n).extendedAffineWeylGroup :=
  ((WreathProduct.congr (D := Multiplicative ℤ) Equiv.ulift.symm).trans
    SplitTorus.coordinateExtendedAffineWeylGroupMulEquiv).trans
    (MulEquiv.subgroupCongr (by rw [diagonalRootDatum_eq_coordinateRootDatum]))

private theorem coe_diagonalExtendedAffineWeylGroupMulEquiv
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    (diagonalExtendedAffineWeylGroupMulEquiv.{u} n g).val =
      (SplitTorus.coordinateExtendedAffineWeylGroupMulEquiv
        (WreathProduct.congr (Equiv.ulift.{u}.symm) g)).val :=
  rfl

/-- In affine Weyl coordinates, the action on cocharacters is permutation followed by
translation. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_apply_apply
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))
    (x : ULift.{u} (Fin n) → ℤ) (i : ULift.{u} (Fin n)) :
    (diagonalExtendedAffineWeylGroupMulEquiv n g).val x i =
      x (.up (g.right.symm i.down)) + (g.left i.down).toAdd := by
  rw [coe_diagonalExtendedAffineWeylGroupMulEquiv,
    SplitTorus.coordinateExtendedAffineWeylGroupMulEquiv_apply_apply, WreathProduct.congr_left,
    WreathProduct.congr_right, Equiv.symm_permCongr_apply, Equiv.symm_symm]
  rfl

/-- The translation coordinate of an affine automorphism is its value at the origin. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_symm_apply_left_apply
    (f : (diagonalRootDatum.{u} n).extendedAffineWeylGroup) (i : Fin n) :
    (((diagonalExtendedAffineWeylGroupMulEquiv n).symm f).left i).toAdd = f.val 0 (.up i) := by
  obtain ⟨g, rfl⟩ := (diagonalExtendedAffineWeylGroupMulEquiv n).surjective f
  simp

/-- The subgroup of cocharacter translations corresponds to the left factor. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_inl (a : Fin n → Multiplicative ℤ) :
    diagonalExtendedAffineWeylGroupMulEquiv.{u} n (SemidirectProduct.inl a) =
      (diagonalRootDatum n).cocharacterTranslation (.ofAdd fun i ↦ (a i.down).toAdd) := by
  apply Subtype.ext
  ext x i
  simp [add_comm, Equiv.Perm.one_def]

/-- The finite Weyl subgroup of the diagonal root datum corresponds to the permutation factor. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_inr (w : Perm (Fin n)) :
    diagonalExtendedAffineWeylGroupMulEquiv.{u} n (SemidirectProduct.inr w) =
      (diagonalRootDatum n).weylGroupToExtendedAffine
        ((diagonalWeylGroupMulEquivCoordinateWeylGroup n).symm
          (SplitTorus.coordinatePermMulEquivWeylGroup (Equiv.ulift.symm.permCongrHom w))) := by
  apply Subtype.ext
  ext x i
  obtain ⟨y, rfl⟩ := ((diagonalWeylGroupMulEquivCoordinateWeylGroup n).symm
    (SplitTorus.coordinatePermMulEquivWeylGroup
      (Equiv.ulift.symm.permCongrHom w))).val.coweightEquiv.surjective x
  simp [RootPairing.coweightAffineHom_apply, Equiv.permCongr_apply]

/-- The affine reflection at level `c` for the root indexed by `p = (i, j)` has
coordinates `(c (e_i - e_j), swap i j)`. Taking level zero gives the finite simple
reflections for consecutive coordinates. The highest root, from the first to the last
coordinate, at level one gives the remaining simple affine reflection when `n ≥ 2`. -/
theorem coe_diagonalExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection
    (p : DiagonalRootIndex.{u} n) (c : ℤ) :
    (diagonalExtendedAffineWeylGroupMulEquiv n
      ⟨fun i ↦ .ofAdd (c * diagonalCoroot.{u} p.val.1.down p.val.2.down (.up i)),
        swap p.val.1.down p.val.2.down⟩).val =
      (diagonalRootDatum n).affineCoreflection p c := by
  rw [coe_diagonalExtendedAffineWeylGroupMulEquiv, diagonalRootDatum_eq_coordinateRootDatum,
    ← SplitTorus.coe_coordinateExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection]
  congr 2
  refine SemidirectProduct.ext ?_ ?_
  · funext i
    rw [WreathProduct.congr_left, diagonalCoroot_eq_coordinateCoroot]
    rfl
  · rw [WreathProduct.congr_right]
    exact Equiv.symm_trans_swap_trans _ _ Equiv.ulift.symm

/-- The inverse coordinate equivalence sends an affine reflection to its translation and swap. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_symm_apply_affineCoreflection
    (p : DiagonalRootIndex.{u} n) (c : ℤ)
    (h : (diagonalRootDatum n).affineCoreflection p c ∈
      (diagonalRootDatum n).extendedAffineWeylGroup) :
    (diagonalExtendedAffineWeylGroupMulEquiv n).symm
        ⟨(diagonalRootDatum n).affineCoreflection p c, h⟩ =
      ⟨fun i ↦ .ofAdd (c * diagonalCoroot.{u} p.val.1.down p.val.2.down (.up i)),
        swap p.val.1.down p.val.2.down⟩ := by
  apply (diagonalExtendedAffineWeylGroupMulEquiv n).symm_apply_eq.mpr
  exact Subtype.ext (coe_diagonalExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection p c).symm

/-- The transposition of the two coordinates of a root corresponds to the reflection in that root.
This is not a simp lemma, because `diagonalExtendedAffineWeylGroupMulEquiv_inr` computes the image
of every permutation. -/
theorem diagonalExtendedAffineWeylGroupMulEquiv_inr_swap (p : DiagonalRootIndex.{u} n) :
    diagonalExtendedAffineWeylGroupMulEquiv n
        (SemidirectProduct.inr (swap p.val.1.down p.val.2.down)) =
      (diagonalRootDatum n).weylGroupToExtendedAffine (RootPairing.weylGroup.ofIdx _ p) := by
  refine Subtype.ext (.trans ?_
    ((coe_diagonalExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection p 0).trans ?_))
  · congr 2
    ext i <;> simp
  · rw [RootPairing.affineCoreflection_zero, RootPairing.coe_weylGroupToExtendedAffine,
      RootPairing.weylGroup.coe_ofIdx]
    ext x
    simp

/-- The transposition of the coordinates `k` and `k + 1` corresponds to the reflection in the
`k`-th simple root. -/
theorem diagonalExtendedAffineWeylGroupMulEquiv_inr_swap_castSucc_succ (k : Fin n) :
    diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1)
        (SemidirectProduct.inr (swap k.castSucc k.succ)) =
      (diagonalRootDatum (n + 1)).weylGroupToExtendedAffine
        (RootPairing.weylGroup.ofIdx _ (diagonalSimpleRootIndex n k)) := by
  simpa only [diagonalSimpleRootIndex_fst, diagonalSimpleRootIndex_snd] using
    diagonalExtendedAffineWeylGroupMulEquiv_inr_swap (diagonalSimpleRootIndex.{u} n k)

/-- The linear part of an extended affine Weyl element acts by permuting coordinates. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_linear_apply
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))
    (x : ULift.{u} (Fin n) → ℤ) (i : ULift.{u} (Fin n)) :
    (diagonalExtendedAffineWeylGroupMulEquiv n g).val.linear x i =
      x (.up (g.right.symm i.down)) := by
  rw [coe_diagonalExtendedAffineWeylGroupMulEquiv,
    SplitTorus.coordinateExtendedAffineWeylGroupMulEquiv_linear_apply,
    WreathProduct.congr_right, Equiv.symm_permCongr_apply, Equiv.symm_symm]
  rfl

/-- The permutation coordinate of an affine automorphism gives the reindexing of its
linear part. -/
theorem diagonalExtendedAffineWeylGroupMulEquiv_symm_apply_right_symm_apply
    (f : (diagonalRootDatum.{u} n).extendedAffineWeylGroup)
    (x : ULift.{u} (Fin n) → ℤ) (i : Fin n) :
    x (.up (((diagonalExtendedAffineWeylGroupMulEquiv n).symm f).right.symm i)) =
      f.val.linear x (.up i) := by
  obtain ⟨g, rfl⟩ := (diagonalExtendedAffineWeylGroupMulEquiv n).surjective f
  simp

/-- The root indexed by `p`, composed with the linear part of `g`, is the root whose two coordinates
are moved by the inverse of the permutation of `g`. -/
theorem root'_linear_diagonalExtendedAffineWeylGroupMulEquiv
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))
    (p : DiagonalRootIndex.{u} n) (x : ULift.{u} (Fin n) → ℤ) :
    (diagonalRootDatum.{u} n).root' p ((diagonalExtendedAffineWeylGroupMulEquiv n g).val.linear x) =
      (diagonalRootDatum.{u} n).root'
        (SplitTorus.coordinatePermRootIndex (Equiv.ulift.symm.permCongrHom g.right.symm) p) x := by
  simp [diagonalRootDatum_root'_apply, SplitTorus.coordinatePermRootIndex_coe,
    Equiv.permCongr_apply]

/-- The inverse of the finite Weyl part of `g` moves the two coordinates of a root index by the
inverse of the permutation of `g`. -/
theorem weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_symm_apply
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))
    (p : DiagonalRootIndex.{u} n) :
    ((diagonalRootDatum.{u} n).weylGroupToPerm
      ((diagonalRootDatum.{u} n).extendedAffineWeylGroupToWeylGroup
        (diagonalExtendedAffineWeylGroupMulEquiv n g))).symm p =
      SplitTorus.coordinatePermRootIndex (Equiv.ulift.symm.permCongrHom g.right.symm) p := by
  -- A root is determined by its values on the cocharacters.
  refine (diagonalRootDatum.{u} n).root.injective
    ((LinearMap.IsPerfPair.bijective_left (diagonalRootDatum.{u} n).toLinearMap).injective
      (LinearMap.ext fun x ↦ ?_))
  exact (RootPairing.root'_linear_extendedAffineWeylGroup _ _ _ _).symm.trans
    (root'_linear_diagonalExtendedAffineWeylGroupMulEquiv g p x)

/-- The Iwahori–Matsumoto length in permutation and translation coordinates. For the ordered
root `(i, j)`, the two indicators give the integer parts of the root on the standard alcove
and on the permuted alcove. The remaining terms account for the change under translation. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv (n : ℕ)
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ g) =
      ∑ p : DiagonalRootIndex.{u} (n + 1),
        ((if p.val.1.down < p.val.2.down then 0 else -1) -
          (if g.right.symm p.val.1.down < g.right.symm p.val.2.down then 0 else -1) -
          ((g.left p.val.1.down).toAdd - (g.left p.val.2.down).toAdd)).toNat := by
  classical
  rw [RootPairing.Base.iwahoriWeylLength_eq_sum_toNat _ _
    (root'_linear_diagonalExtendedAffineWeylGroupMulEquiv g)]
  simp [diagonalRootBase_isPos_iff, diagonalRootDatum_root'_apply,
    SplitTorus.coordinatePermRootIndex_coe, Equiv.permCongr_apply]

/-- **The shift of the fundamental alcove in permutation and translation coordinates.** The two
indicators give the integer parts of the root `(i, j)` on the permuted alcove and on the standard
one. -/
theorem alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv (n : ℕ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))
    (p : DiagonalRootIndex.{u} (n + 1)) :
    (diagonalRootBase n).alcoveShift (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ g) p =
      (g.left p.val.1.down).toAdd - (g.left p.val.2.down).toAdd +
        (if g.right.symm p.val.1.down < g.right.symm p.val.2.down then 0 else -1) -
          if p.val.1.down < p.val.2.down then 0 else -1 := by
  classical
  rw [RootPairing.Base.alcoveShift_def,
    weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_symm_apply]
  simp [diagonalRootBase_isPos_iff, diagonalRootDatum_root'_apply,
    SplitTorus.coordinatePermRootIndex_coe, Equiv.permCongr_apply]

/-- If a power of `g` is the translation by `x`, then `x` is invariant under the permutation of `g`,
since `g` commutes with its powers. -/
theorem apply_up_right_apply_eq_of_isNormTranslation {n m : ℕ}
    {g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}
    {x : ULift.{u} (Fin n) → ℤ}
    (h : (diagonalRootDatum.{u} n).extendedAffineWeylGroup.subtype.IsNormTranslation
      (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n g) m x) (i : Fin n) :
    x (.up (g.right i)) = x (.up i) := by
  -- The identity endomorphism fixes `g`, so the linear part of `g` fixes the translation vector.
  have h' := (MonoidHom.isNormTranslation_apply_iff h.isPeriodicPt).1 h
  have hx := congrFun (congr($(h.map_twistedNorm_eq.symm.trans h'.map_twistedNorm_eq) 0))
    (.up (g.right i))
  simpa using hx

/-- **Straight elements in permutation and translation coordinates.** Let a power of `g` be the
translation by `x`, so that `x` is a positive multiple of the Newton point of `g`. Then `g` is
straight if and only if it is fundamental for `x`: for all `i` and `j` with `x i ≤ x j`, conjugation
by a monomial lift of `g` (`TauCeti.GeneralLinear.iwahoriWeylLift`) for a uniformizer maps the
entries which the Iwahori subgroup allows at `(i, j)` to entries which it allows at
`(g.right i, g.right j)`. The two indicators are the least valuations of these entries. -/
theorem isStraight_diagonalExtendedAffineWeylGroupMulEquiv_iff {n m : ℕ}
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    {g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    {x : ULift.{u} (Fin (n + 1)) → ℤ}
    (h : (diagonalRootDatum.{u} (n + 1)).extendedAffineWeylGroup.subtype.IsNormTranslation
      (.id _) (diagonalExtendedAffineWeylGroupMulEquiv _ g) m x) :
    (MonoidHom.id _).IsStraight (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ g) ↔
      ∀ i j, x (.up i) ≤ x (.up j) →
        (if g.right j < g.right i then 1 else 0) ≤ (if j < i then 1 else 0) +
          (g.left (g.right j)).toAdd - (g.left (g.right i)).toAdd := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero h.ne_zero
  have hν (p : DiagonalRootIndex.{u} (n + 1)) :
      0 ≤ ((diagonalRootDatum.{u} (n + 1)).baseChange ℚ).root' p
        ((diagonalRootDatum.{u} (n + 1)).extendedAffineWeylGroup.subtype.newtonPoint (.id _)
          (diagonalExtendedAffineWeylGroupMulEquiv _ g)) ↔ x p.val.2 ≤ x p.val.1 := by
    rw [RootPairing.root'_newtonPoint_nonneg_iff h, diagonalRootDatum_root'_apply, sub_nonneg]
  rw [RootPairing.Base.isStraight_iff_forall_alcoveShift_nonneg (one_mem _) (fun f ↦ by simp)
    (mk_mem_periodicPts hm h.isPeriodicPt)]
  simp only [hν, alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv]
  have hx := apply_up_right_apply_eq_of_isNormTranslation h
  have hx' (i : Fin (n + 1)) : x (.up (g.right.symm i)) = x (.up i) := by
    rw [← hx, apply_symm_apply]
  refine ⟨fun hs i j hij ↦ ?_, fun hs p hp ↦ ?_⟩
  · obtain rfl | hne := eq_or_ne i j
    · simp
    have := hs ⟨(.up (g.right j), .up (g.right i)), by simpa using hne.symm⟩ (by simpa [hx])
    simp only [symm_apply_apply] at this
    split_ifs at this ⊢ <;> omega
  · have := hs (g.right.symm p.val.2.down) (g.right.symm p.val.1.down) (by simpa [hx'])
    simp only [apply_symm_apply] at this
    split_ifs at this ⊢ <;> omega

/-- For any base of the diagonal root datum, a translation has length zero exactly when its
cocharacter is scalar. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inl_eq_zero_iff
    (b : (diagonalRootDatum.{u} n).Base)
    [DecidableEq (diagonalRootDatum.{u} n).rationalRootSystem.Component]
    (a : Fin n → Multiplicative ℤ) :
    b.iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (SemidirectProduct.inl a)) = 0 ↔
        ∀ i j, a i = a j := by
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inl,
    RootPairing.Base.iwahoriWeylLength_cocharacterTranslation_eq_zero_iff]
  -- `P.flip.coroot'` is `P.root'` by definition.
  exact RootPairing.mem_corootKer.symm.trans <| mem_corootKer_flip_diagonalRootDatum_iff.trans <| by
    simp [ULift.forall]

/-! ### Monomial matrices -/

section Lift

variable {ι k k' : Type*} [Fintype ι] [DecidableEq ι] [CommRing k] [CommRing k']

/-- The lift of the extended affine Weyl group to monomial matrices over `k`, for a unit `u` of
`k`. The translation by `a` is sent to the diagonal matrix with entries `u ^ (-a i)`, and a
permutation to its permutation matrix. So conjugation by the lift of the translation by `a`
multiplies the entry `(i, j)` of a matrix by `u ^ (a j - a i)`. For a uniformizer `u` of a
discretely valued field this lifts the Iwahori–Weyl group. -/
def iwahoriWeylLift (u : kˣ) :
    PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι →* GL ι k :=
  SemidirectProduct.lift
    (Matrix.GeneralLinearGroup.diagonal.comp ((zpowersHom kˣ u⁻¹).compLeft ι)) permutationGL
    fun σ ↦ MonoidHom.ext fun a ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        permutationGL_mul_diagGL, mul_inv_cancel_right]
      exact congrArg _ (funext fun i ↦ by simp)

/-- The lift of the translation by `a` is the diagonal matrix with entries `u ^ (-a i)`. -/
@[simp]
theorem iwahoriWeylLift_inl (u : kˣ) (a : ι → Multiplicative ℤ) :
    iwahoriWeylLift u (SemidirectProduct.inl a) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ u ^ (-(a i).toAdd) := by
  rw [iwahoriWeylLift, SemidirectProduct.lift_inl, MonoidHom.comp_apply]
  exact congrArg _ (funext fun i ↦ by simp)

/-- The lift of a permutation is its permutation matrix. -/
@[simp]
theorem iwahoriWeylLift_inr (u : kˣ) (σ : Perm ι) :
    iwahoriWeylLift u (SemidirectProduct.inr σ) = permutationGL σ :=
  SemidirectProduct.lift_inr _ _ _ σ

/-- The lift of `(a, σ)` is the product of the diagonal matrix with entries `u ^ (-a i)` and the
permutation matrix of `σ`. -/
theorem iwahoriWeylLift_apply (u : kˣ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) :
    iwahoriWeylLift u g =
      Matrix.GeneralLinearGroup.diagonal (fun i ↦ u ^ (-(g.left i).toAdd)) *
        permutationGL g.right := by
  rw [← iwahoriWeylLift_inl, ← iwahoriWeylLift_inr u, ← map_mul,
    SemidirectProduct.inl_left_mul_inr_right]

/-- The standard lift of an Iwahori–Weyl element is a monomial matrix. -/
@[simp]
theorem _root_.Units.iwahoriWeylLift_mem_monomialGL {n : ℕ} (u : kˣ)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    iwahoriWeylLift u w ∈ monomialGL k n := by
  rw [iwahoriWeylLift_apply]
  exact diagGL_mul_permutationGL_mem_monomialGL _ _

/-- Conjugation by the lift of `(a, σ)` moves the entry of a matrix at `(σ⁻¹ i, σ⁻¹ j)` to the
position `(i, j)` and multiplies it by `u ^ (a j - a i)`. -/
theorem coe_iwahoriWeylLift_mul_mul_inv_apply (u : kˣ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) (x : Matrix ι ι k) (i j : ι) :
    ((iwahoriWeylLift u g).val * x * (iwahoriWeylLift u g)⁻¹.val) i j =
      (u ^ ((g.left j).toAdd - (g.left i).toAdd) : kˣ) * x (g.right⁻¹ i) (g.right⁻¹ j) := by
  rw [iwahoriWeylLift_apply, coe_diagGL_mul_permutationGL_mul_mul_inv_apply, mul_right_comm,
    ← Units.val_mul, ← zpow_neg, neg_neg, ← zpow_add, neg_add_eq_sub]

/-- **The orders of the diagonal blocks of the lift.** Let the set of indices with `P` be stable
under `σ`. Then the determinant of the block of the lift of `(a, σ)` at these indices has the order
`∑ i, -a i`, over the indices `i` with `P i`, times the order of `u`. -/
theorem ord_det_toBlock_iwahoriWeylLift (v : Valuation k ℤᵐ⁰) (u : kˣ)
    {g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} {P : ι → Prop} [DecidablePred P]
    (hP : ∀ i, P (g.right i) ↔ P i) :
    v.ord ((iwahoriWeylLift u g).val.toBlock P P).det =
      (∑ i with P i, -(g.left i).toAdd) * v.ord (u : k) := by
  -- the block is again a diagonal matrix times a permutation matrix
  have hblock : (iwahoriWeylLift u g).val.toBlock P P =
      (Matrix.GeneralLinearGroup.diagonal (fun i : {i // P i} ↦ u ^ (-(g.left i).toAdd)) *
        permutationGL (g.right.subtypePerm hP)).val := by
    ext i j
    rw [Matrix.toBlock_apply, iwahoriWeylLift_apply, coe_mul_permutationGL_apply,
      coe_mul_permutationGL_apply]
    simp [Subtype.ext_iff]
  have hsign (τ : Perm {i // P i}) :
      v.ord (Matrix.GeneralLinearGroup.det (permutationGL (k := k) τ) : k) = 0 := by
    rw [det_permutationGL]
    obtain h | h := Int.units_eq_one_or (Perm.sign τ) <;> simp [h]
  have hdiag : v.ord (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.diagonal
      (fun i : {i // P i} ↦ u ^ (-(g.left i).toAdd))) : k) =
      (∑ i with P i, -(g.left i).toAdd) * v.ord (u : k) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.coe_diagonal_apply,
      Matrix.det_diagonal, v.ord_prod _ fun i _ ↦ ((Units.isUnit _).map v).ne_zero, Finset.sum_mul,
      ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    simp [Valuation.ord_def, map_units_zpow]
  rw [hblock, ← Matrix.GeneralLinearGroup.val_det_apply, map_mul, Units.val_mul, v.ord_units_mul,
    hdiag, hsign, add_zero]

/-- The order of the determinant of the lift of `(a, σ)` is `-(∑ a i) ord u`. -/
theorem ord_det_iwahoriWeylLift (v : Valuation k ℤᵐ⁰) (u : kˣ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) :
    v.ord (iwahoriWeylLift u g).val.det = -(∑ i, (g.left i).toAdd) * v.ord (u : k) := by
  -- the whole matrix is the block at all indices
  have h := ord_det_toBlock_iwahoriWeylLift v u (g := g) (P := fun _ ↦ True) fun _ ↦ Iff.rfl
  have hdet : ((iwahoriWeylLift u g).val.toBlock (fun _ ↦ True) fun _ ↦ True).det =
      (iwahoriWeylLift u g).val.det :=
    Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun _ ↦ trivial) _
  simpa [hdet] using h

/-- Conjugation by the inverse of the lift of `(a, σ)` sends the transvection `1 + c E_ij` to
`1 + u ^ (a i - a j) c E_(σ⁻¹ i, σ⁻¹ j)`. -/
theorem iwahoriWeylLift_inv_mul_transvectionUnit_mul_iwahoriWeylLift (u : kˣ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) {i j : ι} (hij : i ≠ j) (c : k) :
    (iwahoriWeylLift u g)⁻¹ * transvectionUnit hij c * iwahoriWeylLift u g =
      transvectionUnit (g.right⁻¹.injective.ne hij)
        ((u ^ ((g.left i).toAdd - (g.left j).toAdd) : kˣ) * c) := by
  have h := diagGL_mul_transvectionUnit_mul_inv hij (fun i ↦ u ^ (g.left i).toAdd) c
  rw [mul_right_comm, ← Units.val_mul, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg] at h
  rw [iwahoriWeylLift_apply, ← permutationGL_inv_mul_transvectionUnit_mul_permutationGL _ hij, ← h,
    mul_inv_rev, ← map_inv Matrix.GeneralLinearGroup.diagonal,
    ← map_inv Matrix.GeneralLinearGroup.diagonal]
  simp only [Pi.inv_def, zpow_neg, inv_inv, mul_assoc]

/-- A ring homomorphism sends the lift for `u` to the lift for the image of `u`. -/
@[simp]
theorem map_iwahoriWeylLift (f : k →+* k') (u : kˣ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) :
    Matrix.GeneralLinearGroup.map f (iwahoriWeylLift u g) =
      iwahoriWeylLift (Units.map (f : k →* k') u) g := by
  rw [iwahoriWeylLift_apply, iwahoriWeylLift_apply, map_mul, map_permutationGL]
  congr 1
  ext i j
  simp [← map_zpow]

end Lift

/-! ### The Iwahori–Bruhat decomposition -/

section IwahoriBruhat

open _root_.Matrix DoubleCoset

variable {R K ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Fintype ι] [LinearOrder ι]

/-- **The Iwahori–Bruhat decomposition over a discretely valued field.** If `u ∈ Kˣ` is the image of
a uniformizer of the discrete valuation ring `R`, every element of `GL_ι(K)` lies in the double
coset `I m_w I` of the lift `m_w` of some element `w` of the Iwahori–Weyl group, where `I` is the
Iwahori subgroup of `GL_ι(R)`. -/
theorem exists_mem_doubleCoset_iwahoriWeylLift {ϖ : R} (hϖ : Irreducible ϖ) {u : Kˣ}
    (hu : (u : K) = algebraMap R K ϖ) (g : GL ι K) :
    ∃ w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι,
      g ∈ doubleCoset (iwahoriWeylLift u w)
        ((iwahori ι R).map (GeneralLinearGroup.map (algebraMap R K)))
        ((iwahori ι R).map (GeneralLinearGroup.map (algebraMap R K))) := by
  -- Pass to the valuation subring of `K` isomorphic to `R`.
  let A : ValuationSubring K := (ValuationRing.valuation R K).valuationSubring
  have hA : (iwahori ι A).map (GeneralLinearGroup.map (algebraMap A K)) =
      (iwahori ι R).map (GeneralLinearGroup.map (algebraMap R K)) := by
    simpa using (map_map_algebraMap_iwahori_of_surjective (m := ι) (K := K) (L := K)
      (f := ((ValuationRing.equivInteger R K : R ≃+* A) : R →+* A)) (g := RingHom.id K)
      (fun x ↦ (ValuationRing.coe_equivInteger_apply R K x).symm)
      (ValuationRing.equivInteger R K).surjective).symm
  have hle : (iwahoriOne ι A).map (GeneralLinearGroup.map (algebraMap A K)) ≤
      (iwahori ι R).map (GeneralLinearGroup.map (algebraMap R K)) :=
    hA ▸ Subgroup.map_mono iwahoriOne_le_iwahori
  obtain ⟨x, hx, t, σ, y, hy, rfl⟩ :=
    exists_eq_mul_diagGL_mul_permutationGL_mul_mem_map_iwahoriOne A g
  -- Split the entries of `t` into units of `R` and powers of `ϖ`.
  have ht (i : ι) : ∃ (e : ℤ) (v : Rˣ), t i = Units.map (algebraMap R K) v * u ^ e := by
    obtain ⟨e, v, h⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ
      (t i).ne_zero
    exact ⟨e, v, Units.ext (by simp [h, hu, Units.smul_def, Algebra.smul_def])⟩
  choose e v hv using ht
  refine ⟨⟨fun i ↦ .ofAdd (-e i), σ⟩, mem_doubleCoset.mpr
    ⟨x * GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.diagonal v),
      mul_mem (hle hx) (Subgroup.mem_map_of_mem _ (diagGL_mem_upperTriangularCongruenceSubgroup v)),
      y, hle hy, ?_⟩⟩
  have : t = (fun i ↦ Units.map (algebraMap R K : R →* K) (v i)) * fun i ↦ u ^ e i := funext hv
  simp [iwahoriWeylLift_apply, this, map_diagGL, mul_assoc]

end IwahoriBruhat

end TauCeti.GeneralLinear
