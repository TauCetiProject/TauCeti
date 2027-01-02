/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.GroupTheory.GroupAction.BisetProduct
public import TauCeti.GroupTheory.GroupAction.Quotient.LeftAction
public import TauCeti.GroupTheory.GroupAction.Quotient.RightAction
import Mathlib.Tactic.Group

/-!
# Double cosets as bisets

Let `P` be a subgroup of a group `G` and `N` a normal subgroup of `P`, and let `Q` and `M` be
another such pair. Then the double cosets `N \ G / M` are a `(P ⧸ N, Q ⧸ M)`-biset, by

`[p] · N g M · [q] = N p g q M`,

which is well defined because `P` normalizes `N` and `Q` normalizes `M`. This biset is the composite
over `G` of the `(P ⧸ N, G)`-biset `N \ G` (`Subgroup.mk_smul_quotientRightRel_mk`) and the
`(G, Q ⧸ M)`-biset `G ⧸ M` (`Subgroup.op_mk_smul_mk`): for arbitrary subgroups `H` and `K` of `G`,

`(H \ G) ×_G (G ⧸ K) ≃ H \ G / K`, `(H g, g' K) ↦ H g g' K`,

and the bijection is equivariant for the actions above.

The actions on double cosets are defined on representatives, and their laws are those of the actions
on the balanced product, transferred along this bijection.

For parabolic subgroups `P` and `Q` of a finite reductive group with unipotent radicals `N` and
`M`, when the order of `N` is invertible in the coefficient ring, tensoring with the permutation
bimodule of `N \ G / M` is the composite of Harish-Chandra induction from the Levi quotient of `Q`
and Harish-Chandra restriction to the Levi quotient of `P`.

## Main definitions

* `DoubleCoset.instMulActionQuotientQuotientMapSubtype`,
  `DoubleCoset.instMulActionOpQuotientQuotientMapSubtype`: the left action of `P ⧸ N` on
  `N \ G / K` and the right action of `Q ⧸ M` on `H \ G / M`, characterised by
  `DoubleCoset.mk_smul_mk` and `DoubleCoset.op_mk_smul_mk`.
* `DoubleCoset.bisetProductEquiv H K`: the bijection `(H \ G) ×_G (G ⧸ K) ≃ H \ G / K`, with its
  equivariance `DoubleCoset.bisetProductEquiv_smul` and `DoubleCoset.bisetProductEquiv_op_smul`.

## References

* S. Bouc, *Biset functors for finite groups*, Lecture Notes in Math. **1990**, Springer, 2010,
  Chapter 2 (composition of bisets).
-/

public section

open MulOpposite QuotientGroup

namespace DoubleCoset

variable {G : Type*} [Group G]

/-! ### The residual operations on double cosets -/

section Left

variable {P : Subgroup G} (N : Subgroup P) [N.Normal] (K : Subgroup G)

/-- The left multiplication of the double cosets `N \ G / K` by `P ⧸ N`, by
`[p] • N g K = N p g K`. -/
instance instSMulQuotientQuotientMapSubtype :
    SMul (P ⧸ N) (DoubleCoset.Quotient (N.map P.subtype : Set G) K) where
  smul := Quotient.map₂ (fun p g ↦ (p : G) * g) fun p p' hp g g' hg ↦ by
    obtain ⟨_, ⟨n, hn, rfl⟩, c, hc, rfl⟩ := rel_iff.mp hg
    refine rel_iff.mpr ⟨_, Subgroup.mem_map_of_mem P.subtype (‹N.Normal›.conj_mem _
      (mul_mem (leftRel_apply.mp hp) hn) p), c, hc, ?_⟩
    simp [mul_assoc]

variable {N K} in
/-- The left action of `P ⧸ N` on `N \ G / K` is left multiplication by a representative. -/
@[simp]
theorem mk_smul_mk (p : P) (g : G) :
    (p : P ⧸ N) • mk (N.map P.subtype) K g = mk (N.map P.subtype) K (p * g) :=
  (rfl)

end Left

section Right

variable (H : Subgroup G) {Q : Subgroup G} (M : Subgroup Q) [M.Normal]

/-- The right multiplication of the double cosets `H \ G / M` by `Q ⧸ M`, by
`H g M · [q] = H g q M`, as a left multiplication by the opposite group. -/
instance instSMulOpQuotientQuotientMapSubtype :
    SMul (Q ⧸ M)ᵐᵒᵖ (DoubleCoset.Quotient (H : Set G) (M.map Q.subtype)) where
  smul a := Quotient.map₂ (fun (q : Q) (g : G) ↦ g * (q : G)) (fun q q' hq g g' hg ↦ by
    obtain ⟨c, hc, _, ⟨m, hm, rfl⟩, rfl⟩ := rel_iff.mp hg
    refine rel_iff.mpr ⟨c, hc, _, Subgroup.mem_map_of_mem Q.subtype
      (mul_mem (‹M.Normal›.conj_mem m hm q⁻¹) (leftRel_apply.mp hq)), ?_⟩
    simp [mul_assoc]) a.unop

variable {H M} in
/-- The right action of `Q ⧸ M` on `H \ G / M` is right multiplication by a representative. -/
@[simp]
theorem op_mk_smul_mk (q : Q) (g : G) :
    op (q : Q ⧸ M) • mk H (M.map Q.subtype) g = mk H (M.map Q.subtype) (g * q) :=
  (rfl)

end Right

/-! ### Double cosets as a composite of bisets -/

section BisetProduct

variable (H K : Subgroup G)

/-- The double coset `H g g' K` of the product of representatives of `H g` and `g' K`. -/
private def cosetMulMk (x : _root_.Quotient (rightRel H)) (y : G ⧸ K) :
    DoubleCoset.Quotient (H : Set G) K :=
  Quotient.liftOn₂' x y (fun g g' ↦ mk H K (g * g')) fun a b a' b' ha hb ↦ DoubleCoset.eq.mpr
    ⟨_, rightRel_apply.mp ha, _, leftRel_apply.mp hb, by group⟩

private theorem cosetMulMk_mk (g g' : G) :
    cosetMulMk H K (Quotient.mk'' g) (g' : G ⧸ K) = mk H K (g * g') :=
  (rfl)

private theorem cosetMulMk_op_smul (g : G) (x : _root_.Quotient (rightRel H)) (y : G ⧸ K) :
    cosetMulMk H K (op g • x) y = cosetMulMk H K x (g • y) := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      rw [← Quotient.mk''_eq_mk, Subgroup.op_smul_quotientRightRel_mk,
        MulAction.Quotient.smul_mk, cosetMulMk_mk, cosetMulMk_mk, smul_eq_mul, mul_assoc]

/-- **Double cosets are the balanced product of right and left cosets**: the bijection
`(H \ G) ×_G (G ⧸ K) ≃ H \ G / K`, `(H g, g' K) ↦ H g g' K`. -/
def bisetProductEquiv :
    TauCeti.BisetProduct G (_root_.Quotient (rightRel H)) (G ⧸ K) ≃
      DoubleCoset.Quotient (H : Set G) K where
  toFun := TauCeti.BisetProduct.lift (cosetMulMk H K) (cosetMulMk_op_smul H K)
  invFun := Quotient.lift
    (fun g ↦ TauCeti.BisetProduct.mk G (Quotient.mk'' 1) (g : G ⧸ K)) fun a b hab ↦ by
      obtain ⟨h, hh, c, hc, rfl⟩ := rel_iff.mp hab
      refine TauCeti.BisetProduct.mk_eq_mk_iff.mpr ⟨h, ?_, ?_⟩
      · rw [Subgroup.op_smul_quotientRightRel_mk, Quotient.eq'', rightRel_apply]
        simpa using inv_mem hh
      · rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.mk_mul_of_mem _ hc]
  left_inv z := by
    induction z using TauCeti.BisetProduct.ind with
    | h x y =>
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using QuotientGroup.induction_on with
        | H b =>
          rw [← Quotient.mk''_eq_mk, TauCeti.BisetProduct.lift_mk]
          refine TauCeti.BisetProduct.mk_eq_mk_iff.mpr ⟨a⁻¹, ?_, ?_⟩
          · rw [Subgroup.op_smul_quotientRightRel_mk, mul_inv_cancel]
          · rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_left]
  right_inv x := Quotient.inductionOn x fun g ↦
    (TauCeti.BisetProduct.lift_mk _ _ _ _).trans (congrArg (mk H K) (one_mul g))

variable {H K}

/-- `DoubleCoset.bisetProductEquiv` sends the class of the pair `(H g, g' K)` to the double coset
`H g g' K` of the product of the representatives. -/
@[simp]
theorem bisetProductEquiv_mk (g g' : G) :
    bisetProductEquiv H K (TauCeti.BisetProduct.mk G (Quotient.mk'' g) (g' : G ⧸ K)) =
      mk H K (g * g') :=
  TauCeti.BisetProduct.lift_mk _ _ _ _

/-- The inverse of `DoubleCoset.bisetProductEquiv` sends the double coset `H g K` to the class of
the pair `(H, g K)`. -/
@[simp]
theorem bisetProductEquiv_symm_mk (g : G) :
    (bisetProductEquiv H K).symm (mk H K g) =
      TauCeti.BisetProduct.mk G (Quotient.mk'' 1) (g : G ⧸ K) :=
  (rfl)

/-- `DoubleCoset.bisetProductEquiv` intertwines the left actions of `P ⧸ N`, for a normal subgroup
`N` of a subgroup `P` of `G`. -/
theorem bisetProductEquiv_smul {P : Subgroup G} {N : Subgroup P} [N.Normal] (a : P ⧸ N)
    (z : TauCeti.BisetProduct G (_root_.Quotient (rightRel (N.map P.subtype))) (G ⧸ K)) :
    bisetProductEquiv (N.map P.subtype) K (a • z) =
      a • bisetProductEquiv (N.map P.subtype) K z := by
  induction a using QuotientGroup.induction_on with
  | H p =>
    induction z using TauCeti.BisetProduct.ind with
    | h x y =>
      induction x using Quotient.inductionOn with
      | h g =>
        induction y using QuotientGroup.induction_on with
        | H g' =>
          rw [← Quotient.mk''_eq_mk, TauCeti.BisetProduct.smul_mk,
            Subgroup.mk_smul_quotientRightRel_mk, bisetProductEquiv_mk, bisetProductEquiv_mk,
            mk_smul_mk, mul_assoc]

/-- `DoubleCoset.bisetProductEquiv` intertwines the right actions of `Q ⧸ M`, for a normal subgroup
`M` of a subgroup `Q` of `G`. -/
theorem bisetProductEquiv_op_smul {Q : Subgroup G} {M : Subgroup Q} [M.Normal] (a : (Q ⧸ M)ᵐᵒᵖ)
    (z : TauCeti.BisetProduct G (_root_.Quotient (rightRel H)) (G ⧸ M.map Q.subtype)) :
    bisetProductEquiv H (M.map Q.subtype) (a • z) =
      a • bisetProductEquiv H (M.map Q.subtype) z := by
  induction a using MulOpposite.rec' with
  | h a =>
    induction a using QuotientGroup.induction_on with
    | H q =>
      induction z using TauCeti.BisetProduct.ind with
      | h x y =>
        induction x using Quotient.inductionOn with
        | h g =>
          induction y using QuotientGroup.induction_on with
          | H g' =>
            rw [← Quotient.mk''_eq_mk, TauCeti.BisetProduct.op_smul_mk, Subgroup.op_mk_smul_mk,
              bisetProductEquiv_mk, bisetProductEquiv_mk, op_mk_smul_mk, mul_assoc]

end BisetProduct

/-! ### The residual actions on double cosets -/

section MulAction

variable {P Q : Subgroup G} (N : Subgroup P) [N.Normal] (M : Subgroup Q) [M.Normal]
  (H K : Subgroup G)

/-- The left action of `P ⧸ N` on the double cosets `N \ G / K`, by `[p] • N g K = N p g K`. -/
noncomputable instance instMulActionQuotientQuotientMapSubtype :
    MulAction (P ⧸ N) (DoubleCoset.Quotient (N.map P.subtype : Set G) K) :=
  (bisetProductEquiv (N.map P.subtype) K).surjective.mulAction _ bisetProductEquiv_smul

/-- The right action of `Q ⧸ M` on the double cosets `H \ G / M`, by `H g M · [q] = H g q M`,
as an action of the opposite group. -/
noncomputable instance instMulActionOpQuotientQuotientMapSubtype :
    MulAction (Q ⧸ M)ᵐᵒᵖ (DoubleCoset.Quotient (H : Set G) (M.map Q.subtype)) :=
  (bisetProductEquiv H (M.map Q.subtype)).surjective.mulAction _ bisetProductEquiv_op_smul

/-- The left action of `P ⧸ N` and the right action of `Q ⧸ M` on `N \ G / M` commute. -/
instance : SMulCommClass (P ⧸ N) (Q ⧸ M)ᵐᵒᵖ
    (DoubleCoset.Quotient (N.map P.subtype : Set G) (M.map Q.subtype)) :=
  (bisetProductEquiv (N.map P.subtype) (M.map Q.subtype)).surjective.smulCommClass
    bisetProductEquiv_smul bisetProductEquiv_op_smul

end MulAction

end DoubleCoset
