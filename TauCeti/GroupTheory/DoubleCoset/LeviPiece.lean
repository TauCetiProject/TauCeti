/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.Group.Subgroup.Normalizer
public import TauCeti.Algebra.GroupAction.CosetRepresentation
public import TauCeti.GroupTheory.GroupAction.BisetProduct
import Mathlib.Tactic.Group

/-!
# The pieces of the double coset space of two Levi decompositions

Let `L` and `U` be subgroups of a group `G` with `L` normalizing `U`, and likewise `M` and `V`, so
that `P = U ⊔ L = UL` and `Q = V ⊔ M = VM` are subgroups. In the application `P = L ⋉ U` and
`Q = M ⋉ V` are parabolic subgroups of a finite group of Lie type with their Levi decompositions,
and the set `U \ G / V` of double cosets, with `L` acting on the left and `M` on the right, is the
biset whose permutation bimodule computes Harish-Chandra restriction to `L` of a module
Harish-Chandra induced from `M`. The Mackey formula decomposes this biset along the double cosets
`P x Q`. This file identifies the piece `U \ P Q / V` of the trivial double coset. The subgroups
`M` and `V` are arbitrary, so the results apply to the conjugates `x M x⁻¹` and `x V x⁻¹`; right
translation by `x` (`DoubleCoset.quotientConjRight`) carries the double cosets `U g (x V x⁻¹)`
with `g ∈ P (x Q x⁻¹)` to the double cosets `U g x V` in the piece of `P x Q`.

The two coset spaces

* `L / (L ∩ V)`, the left cosets of `V.subgroupOf L` in `L`, and
* `(U ∩ M) \ M`, the right cosets of `U.subgroupOf M` in `M`,

carry a right and a left action of `L ⊓ M` by multiplication, because `M` normalizes `V` and `L`
normalizes `U`. These hypotheses are the instance arguments `(V.subgroupOf (V ⊔ M)).Normal` and
`(U.subgroupOf (U ⊔ L)).Normal`, which `Subgroup.normal_subgroupOf_sup_iff_le_normalizer` supplies
from `M ≤ normalizer V` and `L ≤ normalizer U`. The balanced product of the two coset spaces over
`L ⊓ M` maps to `U \ G / V` by `(l (L ∩ V), (U ∩ M) m) ↦ U l m V` (`Subgroup.leviPieceMap`). The
image of this map is the set of double cosets of the elements of `P Q`
(`Subgroup.range_leviPieceMap`), and, when `L ∩ U` and `M ∩ V` are trivial, the map is injective
exactly when the intersection `P ∩ Q` factorizes as

`P ∩ Q = (L ∩ M) (L ∩ V) (M ∩ U) (U ∩ V)`

(`Subgroup.leviPieceMap_injective_iff`). For parabolic subgroups whose Levi complements share a
maximal torus this factorization is a theorem (Digne–Michel, Proposition 2.1; Dudas–Michel,
Proposition 8.9), and the resulting bijection (`Subgroup.leviPieceEquiv`) is the one used in the
proof of the Mackey formula for Harish-Chandra induction and restriction (Digne–Michel,
Theorem 5.1; Dudas–Michel, Theorem 9.6).

The map intertwines the left action of `L` and the right action of `M` on the balanced product with
left and right translation of double cosets (`Subgroup.leviPieceMap_smul`,
`Subgroup.leviPieceMap_op_smul`).

## Main definitions

* `Subgroup.leviPieceMap L U M V`: the map
  `L / (L ∩ V) ×_{L ∩ M} (U ∩ M) \ M → U \ G / V`, `(l, m) ↦ U l m V`.
* `Subgroup.leviPieceEquiv`: when `P ∩ Q` factorizes, the bijection from the balanced product to
  the double cosets of the elements of `P Q`.

## Main statements

* `Subgroup.doubleCosetMk_mul_eq_doubleCosetMk_mul`: the double coset `U l m V` depends only on
  the cosets `l (L ∩ V)` and `(U ∩ M) m`.
* `Subgroup.exists_mem_inf_of_mul_mem_doubleCoset`: if `P ∩ Q` factorizes, two products `l m` and
  `l' m'` in the same double coset satisfy `l ∈ l' t (L ∩ V)` and `m' ∈ (U ∩ M) t m` for some
  `t ∈ L ∩ M`.
* `Subgroup.range_leviPieceMap`: the image is the set of double cosets of the elements of `P Q`.
* `Subgroup.leviPieceMap_injective_iff`: injectivity is equivalent to the factorization of `P ∩ Q`.

## References

* F. Digne and J. Michel, *Representations of finite groups of Lie type*, London Math. Soc. Student
  Texts 21, Cambridge Univ. Press, 1991, Proposition 2.1 and Theorem 5.1.
* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*,
  Proposition 8.9 and Section 9 (the Mackey formula, Theorem 9.6).
-/

public section

open MulOpposite QuotientGroup
open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] (L U M V : Subgroup G)

/-! ### The actions of `L ⊓ M` on the two coset spaces -/

section Actions

/-- The right action of `L ⊓ M` on the left cosets `L / (L ∩ V)` by right multiplication, written
as a left action of the opposite group. It is well defined because `M` normalizes `V`. -/
instance instSMulOpInfQuotientSubgroupOf [(V.subgroupOf (V ⊔ M)).Normal] :
    SMul (↥(L ⊓ M))ᵐᵒᵖ (↥L ⧸ V.subgroupOf L) where
  smul t := Quotient.map' (· * inclusion inf_le_left t.unop) fun a b hab ↦ by
    rw [leftRel_apply, mem_subgroupOf] at hab ⊢
    have h := le_normalizer_iff.mp (normal_subgroupOf_sup_iff_le_normalizer.mp ‹_›) _
      (inv_mem (mem_inf.mp t.unop.property).2) _ hab
    simpa [mul_assoc] using h

variable {L M V} in
/-- The right action of `L ⊓ M` on `L / (L ∩ V)` sends `l (L ∩ V)` to `l t (L ∩ V)`. -/
@[simp]
theorem op_smul_quotientSubgroupOf_mk [(V.subgroupOf (V ⊔ M)).Normal] (t : ↥(L ⊓ M)) (l : L) :
    op t • (l : ↥L ⧸ V.subgroupOf L) = ((l * inclusion inf_le_left t : L) : ↥L ⧸ V.subgroupOf L) :=
  (rfl)

/-- Right multiplication by `L ⊓ M` on `L / (L ∩ V)` is an action of the opposite group. -/
instance instMulActionOpInfQuotientSubgroupOf [(V.subgroupOf (V ⊔ M)).Normal] :
    MulAction (↥(L ⊓ M))ᵐᵒᵖ (↥L ⧸ V.subgroupOf L) where
  one_smul q := QuotientGroup.induction_on q fun a ↦ by
    rw [← op_one, op_smul_quotientSubgroupOf_mk, map_one, mul_one]
  mul_smul s t q := QuotientGroup.induction_on q fun a ↦ by
    induction s using MulOpposite.rec' with
    | h s =>
      induction t using MulOpposite.rec' with
      | h t =>
        rw [← op_mul, op_smul_quotientSubgroupOf_mk, op_smul_quotientSubgroupOf_mk,
          op_smul_quotientSubgroupOf_mk, map_mul, mul_assoc]

/-- Left multiplication by `L` and right multiplication by `L ⊓ M` on `L / (L ∩ V)` commute. -/
instance [(V.subgroupOf (V ⊔ M)).Normal] :
    SMulCommClass ↥L (↥(L ⊓ M))ᵐᵒᵖ (↥L ⧸ V.subgroupOf L) where
  smul_comm l t q := QuotientGroup.induction_on q fun a ↦ by
    induction t using MulOpposite.rec' with
    | h t =>
      rw [op_smul_quotientSubgroupOf_mk, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk,
        op_smul_quotientSubgroupOf_mk, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The left action of `L ⊓ M` on the right cosets `(U ∩ M) \ M` by left multiplication. It is well
defined because `L` normalizes `U`. -/
instance instSMulInfQuotientRightRelSubgroupOf [(U.subgroupOf (U ⊔ L)).Normal] :
    SMul ↥(L ⊓ M) (Quotient (rightRel (U.subgroupOf M))) where
  smul t := Quotient.map' (inclusion inf_le_right t * ·) fun a b hab ↦ by
    rw [rightRel_apply, mem_subgroupOf] at hab ⊢
    have h := le_normalizer_iff.mp (normal_subgroupOf_sup_iff_le_normalizer.mp ‹_›) _
      (mem_inf.mp t.property).1 _ hab
    simpa [mul_assoc] using h

variable {L U M} in
/-- The left action of `L ⊓ M` on `(U ∩ M) \ M` sends `(U ∩ M) m` to `(U ∩ M) t m`. -/
@[simp]
theorem smul_quotientRightRelSubgroupOf_mk [(U.subgroupOf (U ⊔ L)).Normal] (t : ↥(L ⊓ M))
    (m : M) :
    t • (Quotient.mk'' m : Quotient (rightRel (U.subgroupOf M))) =
      Quotient.mk'' (inclusion inf_le_right t * m) :=
  (rfl)

/-- Left multiplication by `L ⊓ M` on `(U ∩ M) \ M` is an action. -/
instance instMulActionInfQuotientRightRelSubgroupOf [(U.subgroupOf (U ⊔ L)).Normal] :
    MulAction ↥(L ⊓ M) (Quotient (rightRel (U.subgroupOf M))) where
  one_smul q := Quotient.inductionOn q fun a ↦ by
    rw [← Quotient.mk''_eq_mk, smul_quotientRightRelSubgroupOf_mk, map_one, one_mul]
  mul_smul s t q := Quotient.inductionOn q fun a ↦ by
    rw [← Quotient.mk''_eq_mk, smul_quotientRightRelSubgroupOf_mk,
      smul_quotientRightRelSubgroupOf_mk, smul_quotientRightRelSubgroupOf_mk, map_mul, mul_assoc]

/-- Left multiplication by `L ⊓ M` and right multiplication by `M` on `(U ∩ M) \ M` commute. -/
instance [(U.subgroupOf (U ⊔ L)).Normal] :
    SMulCommClass ↥(L ⊓ M) (↥M)ᵐᵒᵖ (Quotient (rightRel (U.subgroupOf M))) where
  smul_comm t m q := Quotient.inductionOn q fun a ↦ by
    induction m using MulOpposite.rec' with
    | h m =>
      rw [← Quotient.mk''_eq_mk, op_smul_quotientRightRel_mk, smul_quotientRightRelSubgroupOf_mk,
        smul_quotientRightRelSubgroupOf_mk, op_smul_quotientRightRel_mk, mul_assoc]

end Actions

/-! ### Products `l m` in one double coset -/

section Elements

variable {L U M V}

/-- Changing `l` on the right by an element of `L ∩ V` and `m` on the left by an element of
`U ∩ M` does not change the double coset `U l m V`, when `L` normalizes `U` and `M` normalizes
`V`. -/
theorem doubleCosetMk_mul_eq_doubleCosetMk_mul (hL : L ≤ normalizer U) (hM : M ≤ normalizer V)
    {l l' m m' : G} (hl : l ∈ L) (hm : m ∈ M) (hm' : m' ∈ M) (hlV : l⁻¹ * l' ∈ V)
    (hmU : m' * m⁻¹ ∈ U) : DoubleCoset.mk U V (l * m) = DoubleCoset.mk U V (l' * m') := by
  have hb : m' * m⁻¹ ∈ M := mul_mem hm' (inv_mem hm)
  refine DoubleCoset.eq.mpr ⟨l * (m' * m⁻¹) * l⁻¹, le_normalizer_iff.mp hL l hl _ hmU,
    m⁻¹ * ((m' * m⁻¹)⁻¹ * (l⁻¹ * l') * (m' * m⁻¹)⁻¹⁻¹) * m⁻¹⁻¹,
    le_normalizer_iff.mp hM _ (inv_mem hm) _ (le_normalizer_iff.mp hM _ (inv_mem hb) _ hlV), ?_⟩
  group

/-- If `L ∩ U` and `M ∩ V` are trivial and `P ∩ Q = (L ∩ M) (L ∩ V) (M ∩ U) (U ∩ V)` for
`P = U ⊔ L` and `Q = V ⊔ M`, then two products `l m` and `l' m'` in the same `(U, V)`-double coset
differ by an element `t` of `L ∩ M`: `l ∈ l' t (L ∩ V)` and `m' ∈ (U ∩ M) t m`. -/
theorem exists_mem_inf_of_mul_mem_doubleCoset (hL : L ≤ normalizer U) (hM : M ≤ normalizer V)
    (hLU : Disjoint L U) (hMV : Disjoint M V)
    (hPQ : (↑((U ⊔ L) ⊓ (V ⊔ M)) : Set G) ⊆
      (↑(L ⊓ M) : Set G) * ↑(L ⊓ V) * ↑(M ⊓ U) * ↑(U ⊓ V))
    {l l' m m' : G} (hl : l ∈ L) (hl' : l' ∈ L) (hm : m ∈ M) (hm' : m' ∈ M)
    (h : l' * m' ∈ DoubleCoset.doubleCoset (l * m) U V) :
    ∃ t ∈ L ⊓ M, (l' * t)⁻¹ * l ∈ V ∧ t * m * m'⁻¹ ∈ U := by
  obtain ⟨u, hu, v, hv, h⟩ := DoubleCoset.mem_doubleCoset.mp h
  -- The element `g = (l'⁻¹ l) (l⁻¹ u l) = (m' m⁻¹) (m v⁻¹ m⁻¹)` lies in `P ∩ Q`.
  have hg : l'⁻¹ * l * (l⁻¹ * u * l⁻¹⁻¹) = m' * m⁻¹ * (m * v⁻¹ * m⁻¹) := by
    have hu' : u = l' * m' * v⁻¹ * (l * m)⁻¹ := by
      rw [h]
      group
    rw [hu']
    group
  have hl₁ : l'⁻¹ * l ∈ L := mul_mem (inv_mem hl') hl
  have hu₁ : l⁻¹ * u * l⁻¹⁻¹ ∈ U := le_normalizer_iff.mp hL _ (inv_mem hl) u hu
  have hm₁ : m' * m⁻¹ ∈ M := mul_mem hm' (inv_mem hm)
  have hv₁ : m * v⁻¹ * m⁻¹ ∈ V := le_normalizer_iff.mp hM m hm _ (inv_mem hv)
  -- Factorize it as `t a b c`, and compare its components in `L` and `U`, and in `M` and `V`.
  obtain ⟨_, ⟨_, ⟨t, ht, a, ha, rfl⟩, b, hb, rfl⟩, c, hc, hfac⟩ :=
    hPQ ⟨mul_mem (mem_sup_right hl₁) (mem_sup_left hu₁),
      hg ▸ mul_mem (mem_sup_right hm₁) (mem_sup_left hv₁)⟩
  rw [SetLike.mem_coe, mem_inf] at ht ha hb hc
  dsimp only at hfac
  have hfacL : t * a * (b * c) = l'⁻¹ * l * (l⁻¹ * u * l⁻¹⁻¹) := by
    rw [← hfac, mul_assoc (t * a)]
  have hfacM : t * b * (b⁻¹ * a * b⁻¹⁻¹ * c) = m' * m⁻¹ * (m * v⁻¹ * m⁻¹) := by
    rw [← hg, ← hfac]
    group
  have h₁ : t * a = l'⁻¹ * l := congrArg (fun p : L × U ↦ (p.1 : G))
    (mul_injective_of_disjoint hLU
      (a₁ := (⟨t * a, mul_mem ht.1 ha.1⟩, ⟨b * c, mul_mem hb.2 hc.1⟩))
      (a₂ := (⟨l'⁻¹ * l, hl₁⟩, ⟨_, hu₁⟩)) hfacL)
  have h₂ : t * b = m' * m⁻¹ := congrArg (fun p : M × V ↦ (p.1 : G))
    (mul_injective_of_disjoint hMV
      (a₁ := (⟨t * b, mul_mem ht.2 hb.1⟩, ⟨b⁻¹ * a * b⁻¹⁻¹ * c,
        mul_mem (le_normalizer_iff.mp hM _ (inv_mem hb.1) a ha.2) hc.2⟩))
      (a₂ := (⟨m' * m⁻¹, hm₁⟩, ⟨_, hv₁⟩)) hfacM)
  refine ⟨t, mem_inf.mpr ht, ?_, ?_⟩
  · have h₃ : (l' * t)⁻¹ * l = a := by
      rw [mul_inv_rev, mul_assoc, ← h₁, inv_mul_cancel_left]
    exact h₃ ▸ ha.2
  · have h₄ : t * m * m'⁻¹ = t * b⁻¹ * t⁻¹ := by
      have hmm : m * m'⁻¹ = (t * b)⁻¹ := by
        rw [h₂]
        group
      rw [mul_assoc, hmm]
      group
    exact h₄ ▸ le_normalizer_iff.mp hL t ht.1 _ (inv_mem hb.2)

end Elements

/-! ### The piece map -/

section Map

variable [hU : (U.subgroupOf (U ⊔ L)).Normal] [hV : (V.subgroupOf (V ⊔ M)).Normal]

/-- The double coset `U l m V` of the product of representatives of a left coset `l (L ∩ V)` and
of a right coset `(U ∩ M) m`. -/
private def cosetMulMk (x : ↥L ⧸ V.subgroupOf L) (y : Quotient (rightRel (U.subgroupOf M))) :
    DoubleCoset.Quotient (U : Set G) V :=
  Quotient.liftOn₂' x y (fun l m ↦ DoubleCoset.mk U V (l * m)) fun l m l' m' hl hm ↦
    doubleCosetMk_mul_eq_doubleCosetMk_mul (normal_subgroupOf_sup_iff_le_normalizer.mp hU)
      (normal_subgroupOf_sup_iff_le_normalizer.mp hV) l.property m.property m'.property
      (by simpa [mem_subgroupOf] using leftRel_apply.mp hl)
      (by simpa [mem_subgroupOf] using rightRel_apply.mp hm)

private theorem cosetMulMk_mk (l : L) (m : M) :
    cosetMulMk L U M V (l : ↥L ⧸ V.subgroupOf L) (Quotient.mk'' m) = DoubleCoset.mk U V (l * m) :=
  (rfl)

/-- The **piece map** `L / (L ∩ V) ×_{L ∩ M} (U ∩ M) \ M → U \ G / V` sending the class of
`(l (L ∩ V), (U ∩ M) m)` to the double coset `U l m V`. -/
def leviPieceMap :
    TauCeti.BisetProduct ↥(L ⊓ M) (↥L ⧸ V.subgroupOf L) (Quotient (rightRel (U.subgroupOf M))) →
      DoubleCoset.Quotient (U : Set G) V :=
  TauCeti.BisetProduct.lift (cosetMulMk L U M V) fun t x y ↦
    QuotientGroup.induction_on x fun l ↦ Quotient.inductionOn y fun m ↦ by
      rw [← Quotient.mk''_eq_mk, op_smul_quotientSubgroupOf_mk,
        smul_quotientRightRelSubgroupOf_mk, cosetMulMk_mk, cosetMulMk_mk]
      simp [mul_assoc]

variable {L U M V} in
/-- Every element of the balanced product is the class of a pair `(l (L ∩ V), (U ∩ M) m)`. -/
@[elab_as_elim]
private theorem bisetProduct_ind
    {motive : TauCeti.BisetProduct ↥(L ⊓ M) (↥L ⧸ V.subgroupOf L)
      (Quotient (rightRel (U.subgroupOf M))) → Prop}
    (h : ∀ (l : L) (m : M),
      motive (TauCeti.BisetProduct.mk _ (l : ↥L ⧸ V.subgroupOf L) (Quotient.mk'' m)))
    (z : TauCeti.BisetProduct ↥(L ⊓ M) (↥L ⧸ V.subgroupOf L)
      (Quotient (rightRel (U.subgroupOf M)))) : motive z :=
  TauCeti.BisetProduct.ind
    (fun x y ↦ QuotientGroup.induction_on x fun l ↦ Quotient.inductionOn y fun m ↦ h l m) z

variable {L M} in
/-- The piece map sends the class of `(l (L ∩ V), (U ∩ M) m)` to `U l m V`. -/
@[simp]
theorem leviPieceMap_mk (l : L) (m : M) :
    leviPieceMap L U M V
        (TauCeti.BisetProduct.mk _ (l : ↥L ⧸ V.subgroupOf L) (Quotient.mk'' m)) =
      DoubleCoset.mk U V (l * m) :=
  (TauCeti.BisetProduct.lift_mk _ _ _ _).trans (cosetMulMk_mk L U M V l m)

/-- The image of the piece map is the set of double cosets `U g V` with `g` in the product `P Q`
of `P = U ⊔ L` and `Q = V ⊔ M`. -/
theorem range_leviPieceMap :
    Set.range (leviPieceMap L U M V) =
      DoubleCoset.mk U V '' ((↑(U ⊔ L) : Set G) * (↑(V ⊔ M) : Set G)) := by
  have hL : L ≤ normalizer U := normal_subgroupOf_sup_iff_le_normalizer.mp hU
  have hM : M ≤ normalizer V := normal_subgroupOf_sup_iff_le_normalizer.mp hV
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    induction z using bisetProduct_ind with
    | h l m =>
      exact ⟨l * m, Set.mul_mem_mul (mem_sup_right l.property) (mem_sup_right m.property),
        (leviPieceMap_mk U V l m).symm⟩
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    -- Write `p = u l` and `q = m v`; then `U p q V = U l m V`.
    rw [SetLike.mem_coe, ← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left U L hL] at hp
    rw [SetLike.mem_coe, sup_comm, ← SetLike.mem_coe,
      coe_mul_of_left_le_normalizer_right M V hM] at hq
    obtain ⟨u, hu, l, hl, rfl⟩ := hp
    obtain ⟨m, hm, v, hv, rfl⟩ := hq
    refine ⟨TauCeti.BisetProduct.mk _ ((⟨l, hl⟩ : L) : ↥L ⧸ V.subgroupOf L)
      (Quotient.mk'' (⟨m, hm⟩ : M)), ?_⟩
    rw [leviPieceMap_mk]
    exact DoubleCoset.eq.mpr ⟨u, hu, v, hv, by simp only [mul_assoc]⟩

/-- If `L ∩ U` and `M ∩ V` are trivial and `P ∩ Q = (L ∩ M) (L ∩ V) (M ∩ U) (U ∩ V)` for
`P = U ⊔ L` and `Q = V ⊔ M`, the piece map is injective. -/
theorem leviPieceMap_injective (hLU : Disjoint L U) (hMV : Disjoint M V)
    (hPQ : (↑((U ⊔ L) ⊓ (V ⊔ M)) : Set G) ⊆
      (↑(L ⊓ M) : Set G) * ↑(L ⊓ V) * ↑(M ⊓ U) * ↑(U ⊓ V)) :
    Function.Injective (leviPieceMap L U M V) := by
  have hL : L ≤ normalizer U := normal_subgroupOf_sup_iff_le_normalizer.mp hU
  have hM : M ≤ normalizer V := normal_subgroupOf_sup_iff_le_normalizer.mp hV
  intro z z' h
  induction z using bisetProduct_ind with
  | h l m =>
    induction z' using bisetProduct_ind with
    | h l' m' =>
      rw [leviPieceMap_mk, leviPieceMap_mk, DoubleCoset.eq] at h
      obtain ⟨t, ht, h₁, h₂⟩ := exists_mem_inf_of_mul_mem_doubleCoset hL hM hLU hMV hPQ
        l.property l'.property m.property m'.property (DoubleCoset.mem_doubleCoset.mpr h)
      refine TauCeti.BisetProduct.mk_eq_mk_iff.mpr ⟨⟨t, ht⟩, ?_, ?_⟩
      · rw [op_smul_quotientSubgroupOf_mk, QuotientGroup.eq, mem_subgroupOf]
        simpa using h₁
      · rw [smul_quotientRightRelSubgroupOf_mk, Quotient.eq'', rightRel_apply, mem_subgroupOf]
        simpa using h₂

/-- If the piece map is injective, then `P ∩ Q = (L ∩ M) (L ∩ V) (M ∩ U) (U ∩ V)` for
`P = U ⊔ L` and `Q = V ⊔ M`. -/
theorem coe_inf_subset_mul_of_injective_leviPieceMap
    (h : Function.Injective (leviPieceMap L U M V)) :
    (↑((U ⊔ L) ⊓ (V ⊔ M)) : Set G) ⊆ (↑(L ⊓ M) : Set G) * ↑(L ⊓ V) * ↑(M ⊓ U) * ↑(U ⊓ V) := by
  have hL : L ≤ normalizer U := normal_subgroupOf_sup_iff_le_normalizer.mp hU
  have hM : M ≤ normalizer V := normal_subgroupOf_sup_iff_le_normalizer.mp hV
  intro g hg
  -- Write `g = l u = m v`; then `U l⁻¹ m V = U V`, so `(l⁻¹, m)` and `(1, 1)` have the same class.
  have hgP : g ∈ (↑L : Set G) * ↑U := by
    rw [← coe_mul_of_left_le_normalizer_right L U hL, sup_comm]
    exact (mem_inf.mp hg).1
  have hgQ : g ∈ (↑M : Set G) * ↑V := by
    rw [← coe_mul_of_left_le_normalizer_right M V hM, sup_comm]
    exact (mem_inf.mp hg).2
  obtain ⟨l, hl, u, hu, rfl⟩ := Set.mem_mul.mp hgP
  obtain ⟨m, hm, v, hv, hg⟩ := Set.mem_mul.mp hgQ
  rw [SetLike.mem_coe] at hl hu hm hv
  have hmk : TauCeti.BisetProduct.mk ↥(L ⊓ M) ((⟨l, hl⟩⁻¹ : L) : ↥L ⧸ V.subgroupOf L)
      (Quotient.mk'' (⟨m, hm⟩ : M) : Quotient (rightRel (U.subgroupOf M))) =
      TauCeti.BisetProduct.mk ↥(L ⊓ M) ((1 : L) : ↥L ⧸ V.subgroupOf L) (Quotient.mk'' (1 : M)) := by
    refine h ?_
    rw [leviPieceMap_mk, leviPieceMap_mk]
    refine DoubleCoset.eq.mpr ⟨u⁻¹, inv_mem hu, v, hv, ?_⟩
    have hm' : m = l * u * v⁻¹ := eq_mul_inv_of_mul_eq hg
    simp only [InvMemClass.coe_inv, OneMemClass.coe_one, hm']
    group
  obtain ⟨t, h₁, h₂⟩ := TauCeti.BisetProduct.mk_eq_mk_iff.mp hmk
  rw [op_smul_quotientSubgroupOf_mk, QuotientGroup.eq, mem_subgroupOf] at h₁
  rw [smul_quotientRightRelSubgroupOf_mk, Quotient.eq'', rightRel_apply, mem_subgroupOf] at h₂
  have ht := mem_inf.mp t.property
  -- Now `l t ∈ V` and `t m ∈ U`, and `g = t⁻¹ (t l) (t m) ((t m)⁻¹ u)`.
  have ha : (t : G) * l ∈ V := by
    have h := le_normalizer_iff.mp hM t ht.2 _ (inv_mem h₁)
    simpa [mul_assoc] using h
  have hb : (t : G) * m ∈ U := by simpa using h₂
  have hc : ((t : G) * m)⁻¹ * u ∈ V := by
    have h := le_normalizer_iff.mp hM _ (inv_mem hm) _ h₁
    have hu' : ((t : G) * m)⁻¹ * u = m⁻¹ * ((t : G)⁻¹ * l⁻¹) * m⁻¹⁻¹ * v := by
      have hu'' : u = l⁻¹ * (m * v) := by
        rw [hg]
        group
      rw [hu'']
      group
    rw [hu']
    exact mul_mem (by simpa [mul_assoc] using h) hv
  have hfac : l * u = (t : G)⁻¹ * (t * l) * (t * m) * (((t : G) * m)⁻¹ * u) := by group
  rw [hfac]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul
    (SetLike.mem_coe.mpr (inv_mem t.property))
    (SetLike.mem_coe.mpr (mem_inf.mpr ⟨mul_mem ht.1 hl, ha⟩)))
    (SetLike.mem_coe.mpr (mem_inf.mpr ⟨mul_mem ht.2 hm, hb⟩)))
    (SetLike.mem_coe.mpr (mem_inf.mpr ⟨mul_mem (inv_mem hb) hu, hc⟩))

/-- When `L ∩ U` and `M ∩ V` are trivial, the piece map is injective if and only if
`P ∩ Q = (L ∩ M) (L ∩ V) (M ∩ U) (U ∩ V)` for `P = U ⊔ L` and `Q = V ⊔ M`. -/
theorem leviPieceMap_injective_iff (hLU : Disjoint L U) (hMV : Disjoint M V) :
    Function.Injective (leviPieceMap L U M V) ↔
      (↑((U ⊔ L) ⊓ (V ⊔ M)) : Set G) ⊆ (↑(L ⊓ M) : Set G) * ↑(L ⊓ V) * ↑(M ⊓ U) * ↑(U ⊓ V) :=
  ⟨coe_inf_subset_mul_of_injective_leviPieceMap L U M V,
    leviPieceMap_injective L U M V hLU hMV⟩

/-- The **piece bijection**: when `L ∩ U` and `M ∩ V` are trivial and
`P ∩ Q = (L ∩ M) (L ∩ V) (M ∩ U) (U ∩ V)` for `P = U ⊔ L` and `Q = V ⊔ M`, the balanced product
`L / (L ∩ V) ×_{L ∩ M} (U ∩ M) \ M` is in bijection with the double cosets `U g V`, `g ∈ P Q`. -/
noncomputable def leviPieceEquiv (hLU : Disjoint L U) (hMV : Disjoint M V)
    (hPQ : (↑((U ⊔ L) ⊓ (V ⊔ M)) : Set G) ⊆
      (↑(L ⊓ M) : Set G) * ↑(L ⊓ V) * ↑(M ⊓ U) * ↑(U ⊓ V)) :
    TauCeti.BisetProduct ↥(L ⊓ M) (↥L ⧸ V.subgroupOf L) (Quotient (rightRel (U.subgroupOf M))) ≃
      ↥(DoubleCoset.mk U V '' ((↑(U ⊔ L) : Set G) * (↑(V ⊔ M) : Set G))) :=
  (Equiv.ofInjective _ (leviPieceMap_injective L U M V hLU hMV hPQ)).trans
    (Set.equivOfEq (range_leviPieceMap L U M V))

/-- The piece bijection is the piece map. -/
@[simp]
theorem coe_leviPieceEquiv_apply (hLU : Disjoint L U) (hMV : Disjoint M V)
    (hPQ : (↑((U ⊔ L) ⊓ (V ⊔ M)) : Set G) ⊆
      (↑(L ⊓ M) : Set G) * ↑(L ⊓ V) * ↑(M ⊓ U) * ↑(U ⊓ V))
    (z : TauCeti.BisetProduct ↥(L ⊓ M) (↥L ⧸ V.subgroupOf L)
      (Quotient (rightRel (U.subgroupOf M)))) :
    (leviPieceEquiv L U M V hLU hMV hPQ z : DoubleCoset.Quotient (U : Set G) V) =
      leviPieceMap L U M V z :=
  (rfl)

/-- The piece map intertwines the left action of `L` on the balanced product with left translation
of double cosets: if `z` maps to `U g V`, then `l • z` maps to `U l g V`. -/
theorem leviPieceMap_smul (l : L)
    (z : TauCeti.BisetProduct ↥(L ⊓ M) (↥L ⧸ V.subgroupOf L)
      (Quotient (rightRel (U.subgroupOf M))))
    {g : G} (hg : leviPieceMap L U M V z = DoubleCoset.mk U V g) :
    leviPieceMap L U M V (l • z) = DoubleCoset.mk U V (l * g) := by
  have hL : L ≤ normalizer U := normal_subgroupOf_sup_iff_le_normalizer.mp hU
  induction z using bisetProduct_ind with
  | h l₀ m₀ =>
    rw [leviPieceMap_mk, DoubleCoset.eq] at hg
    obtain ⟨u, hu, v, hv, rfl⟩ := hg
    rw [TauCeti.BisetProduct.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, leviPieceMap_mk]
    refine DoubleCoset.eq.mpr ⟨l * u * (l : G)⁻¹, le_normalizer_iff.mp hL l l.property u hu,
      v, hv, ?_⟩
    simp only [coe_mul]
    group

/-- The piece map intertwines the right action of `M` on the balanced product with right
translation of double cosets: if `z` maps to `U g V`, then `z · m` maps to `U g m V`. -/
theorem leviPieceMap_op_smul (m : M)
    (z : TauCeti.BisetProduct ↥(L ⊓ M) (↥L ⧸ V.subgroupOf L)
      (Quotient (rightRel (U.subgroupOf M))))
    {g : G} (hg : leviPieceMap L U M V z = DoubleCoset.mk U V g) :
    leviPieceMap L U M V (op m • z) = DoubleCoset.mk U V (g * m) := by
  have hM : M ≤ normalizer V := normal_subgroupOf_sup_iff_le_normalizer.mp hV
  induction z using bisetProduct_ind with
  | h l₀ m₀ =>
    rw [leviPieceMap_mk, DoubleCoset.eq] at hg
    obtain ⟨u, hu, v, hv, rfl⟩ := hg
    rw [TauCeti.BisetProduct.op_smul_mk, op_smul_quotientRightRel_mk, leviPieceMap_mk]
    refine DoubleCoset.eq.mpr ⟨u, hu, (m : G)⁻¹ * v * (m : G)⁻¹⁻¹,
      le_normalizer_iff.mp hM _ (inv_mem m.property) v hv, ?_⟩
    simp only [coe_mul]
    group

end Map

end Subgroup
