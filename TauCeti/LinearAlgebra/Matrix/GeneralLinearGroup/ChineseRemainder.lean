/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# General linear groups over coprime quotients

Entrywise reduction identifies the general linear group over a quotient by a product
of coprime ideals with the product of the two general linear groups. In particular,
reduction modulo `J` parametrizes the invertible matrices over `R/(IJ)` that are
congruent to the identity modulo `I`. The decomposition also lets one compute the
index of a level with identity reduction at the first factor and an arbitrary subgroup
condition at the second.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] (n : Type*) [Fintype n] [DecidableEq n]
  {I J : Ideal R} (hIJ : IsCoprime I J)

/-- The Chinese remainder isomorphism on invertible matrices. -/
noncomputable def quotientMulEquivProd : GL n (R ⧸ I * J) ≃* GL n (R ⧸ I) × GL n (R ⧸ J) :=
  (mapEquiv n (Ideal.quotientMulEquivQuotientProd I J hIJ)).trans (prodEquiv n (R ⧸ I) (R ⧸ J))

/-- The first component of the Chinese remainder map reduces the entries modulo `I`. -/
@[simp] theorem quotientMulEquivProd_apply_fst (g : GL n (R ⧸ I * J)) :
    (quotientMulEquivProd n hIJ g).1 = map (Ideal.Quotient.factor Ideal.mul_le_left) g := by
  apply Units.ext
  ext i j
  simp [quotientMulEquivProd, prodEquiv_apply, GeneralLinearGroup.map_apply]

/-- The second component of the Chinese remainder map reduces the entries modulo `J`. -/
@[simp] theorem quotientMulEquivProd_apply_snd (g : GL n (R ⧸ I * J)) :
    (quotientMulEquivProd n hIJ g).2 = map (Ideal.Quotient.factor Ideal.mul_le_right) g := by
  apply Units.ext
  ext i j
  simp [quotientMulEquivProd, prodEquiv_apply, GeneralLinearGroup.map_apply]

include hIJ in
/-- The order of the general linear group is multiplicative in coprime moduli. -/
theorem natCard_quotient_mul :
    Nat.card (GL n (R ⧸ I * J)) = Nat.card (GL n (R ⧸ I)) * Nat.card (GL n (R ⧸ J)) :=
  (Nat.card_congr (quotientMulEquivProd n hIJ).toEquiv).trans (Nat.card_prod _ _)

section CongruenceKernel

variable {n}

/-- If `I` and `J` are comaximal, reduction modulo `J` identifies the kernel of reduction modulo
`I` in `GL n (R/(IJ))` with the full general linear group over `R/J`. -/
noncomputable def kerMapQuotientMulEquivOfIsCoprime (h : IsCoprime I J) :
    (map (n := n) (Ideal.Quotient.factor (Ideal.mul_le_left : I * J ≤ I))).ker ≃*
      GL n (R ⧸ J) where
  toFun g := (quotientMulEquivProd n h g).2
  invFun u := ⟨(quotientMulEquivProd n h).symm (1, u), MonoidHom.mem_ker.mpr (by
    rw [← quotientMulEquivProd_apply_fst n h, MulEquiv.apply_symm_apply])⟩
  left_inv g := Subtype.ext <| (quotientMulEquivProd n h).injective <| by
    rw [MulEquiv.apply_symm_apply]
    refine Prod.ext ?_ rfl
    rw [quotientMulEquivProd_apply_fst]
    exact (MonoidHom.mem_ker.mp g.property).symm
  right_inv u := congrArg Prod.snd ((quotientMulEquivProd n h).apply_symm_apply (1, u))
  map_mul' g g' := congrArg Prod.snd (map_mul (quotientMulEquivProd n h) g.val g'.val)

/-- The kernel equivalence acts by the ordinary reduction modulo `J`. -/
@[simp] theorem kerMapQuotientMulEquivOfIsCoprime_apply (h : IsCoprime I J)
    (g : (map (n := n) (Ideal.Quotient.factor (Ideal.mul_le_left : I * J ≤ I))).ker) :
    kerMapQuotientMulEquivOfIsCoprime h g = map (Ideal.Quotient.factor Ideal.mul_le_right) g.val :=
  quotientMulEquivProd_apply_snd n h g.val

/-- Reducing the inverse lift modulo `I` gives the identity matrix. -/
@[simp] theorem map_factor_left_kerMapQuotientMulEquivOfIsCoprime_symm
    (h : IsCoprime I J) (g : GL n (R ⧸ J)) :
    map (Ideal.Quotient.factor Ideal.mul_le_left)
      ((kerMapQuotientMulEquivOfIsCoprime h).symm g).val = 1 :=
  MonoidHom.mem_ker.mp ((kerMapQuotientMulEquivOfIsCoprime h).symm g).property

/-- Reducing the inverse lift modulo `J` recovers the original matrix. -/
@[simp] theorem map_factor_right_kerMapQuotientMulEquivOfIsCoprime_symm
    (h : IsCoprime I J) (g : GL n (R ⧸ J)) :
    map (Ideal.Quotient.factor Ideal.mul_le_right)
      ((kerMapQuotientMulEquivOfIsCoprime h).symm g).val = g := by
  rw [← kerMapQuotientMulEquivOfIsCoprime_apply h, MulEquiv.apply_symm_apply]

end CongruenceKernel

end Matrix.GeneralLinearGroup

namespace Subgroup

open Matrix Matrix.GeneralLinearGroup

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {J : Ideal R}

/-- The subgroup of `GLₙ(R / (IJ))` reducing to the identity modulo `I` and into `H` modulo `J`. -/
def comapWithPrincipalLevel (H : Subgroup (GL n (R ⧸ J))) (I : Ideal R) :
    Subgroup (GL n (R ⧸ I * J)) :=
  (GeneralLinearGroup.map (Ideal.Quotient.factor Ideal.mul_le_left)).ker ⊓
    H.comap (GeneralLinearGroup.map (Ideal.Quotient.factor Ideal.mul_le_right))

/-- Membership in the mixed level is tested by the two reductions separately. -/
@[simp] theorem mem_comapWithPrincipalLevel_iff (H : Subgroup (GL n (R ⧸ J))) (I : Ideal R)
    (g : GL n (R ⧸ I * J)) :
    g ∈ H.comapWithPrincipalLevel I ↔
      GeneralLinearGroup.map (Ideal.Quotient.factor Ideal.mul_le_left) g = 1 ∧
        GeneralLinearGroup.map (Ideal.Quotient.factor Ideal.mul_le_right) g ∈ H := by
  simp only [comapWithPrincipalLevel, Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_comap]

/-- At coprime moduli the mixed level has index the order of the general linear group
modulo `I` times the index of `H` in the general linear group modulo `J`. -/
theorem index_comapWithPrincipalLevel (H : Subgroup (GL n (R ⧸ J))) {I : Ideal R}
    (hIJ : IsCoprime I J) :
    (H.comapWithPrincipalLevel I).index = Nat.card (GL n (R ⧸ I)) * H.index := by
  let e := quotientMulEquivProd n hIJ
  let K := (⊥ : Subgroup (GL n (R ⧸ I))).prod H
  have h : K.comap e.toMonoidHom = H.comapWithPrincipalLevel I := by
    ext g
    simp only [K, e, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Subgroup.mem_prod,
      Subgroup.mem_bot, quotientMulEquivProd_apply_fst, quotientMulEquivProd_apply_snd,
      mem_comapWithPrincipalLevel_iff]
  rw [← h, K.index_comap_of_surjective e.surjective, Subgroup.index_prod, Subgroup.index_bot]

/-- For coprime ideals `I` and `J`, the kernel of reduction modulo `I` from the general linear
group over `R / (I * J)` has index the order of the general linear group over `R / I`. -/
theorem index_ker_map_quotient_factor_left {I : Ideal R} (hIJ : IsCoprime I J) :
    (GeneralLinearGroup.map (n := n)
      (Ideal.Quotient.factor (Ideal.mul_le_left : I * J ≤ I))).ker.index =
      Nat.card (GL n (R ⧸ I)) := by
  simpa only [comapWithPrincipalLevel, comap_top, inf_top_eq, index_top, mul_one] using
    index_comapWithPrincipalLevel (⊤ : Subgroup (GL n (R ⧸ J))) hIJ

end Subgroup
