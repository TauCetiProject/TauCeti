/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.CosetRepresentation
public import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# The right action of `P ⧸ N` on the cosets `G ⧸ N`

Let `P` be a subgroup of a group `G` and `N` a normal subgroup of `P`. Right multiplication by an
element `p` of `P` sends a left coset `gN` of `N` in `G` to the left coset `gpN`, because `p`
normalizes `N`, and the result depends only on the class of `p` modulo `N`. So the quotient group
`P ⧸ N` acts on the right of `G ⧸ N`, written here as a left action of `(P ⧸ N)ᵐᵒᵖ`:

`op [p] • [g] = [g * p]`.

This action commutes with the left action of `G` on its cosets, so `G ⧸ N` is a `(G, P ⧸ N)`-biset.

The permutations of `G ⧸ N` commuting with the left action of `G` are the right multiplications by
the cosets of `N` in its normalizer (`Subgroup.centralizerToPermHomQuotientMulEquiv`), and `P ⧸ N`
maps to that quotient of the normalizer because `P` normalizes `N`. The action is defined through
the resulting homomorphism `Subgroup.opQuotientToCentralizerToPermHomQuotient`.

Conversely, an operator on `G ⧸ H` commuting with the left action of `G` is determined by where it
sends the base coset: if it sends `[1]` to `[a]`, it is right multiplication by `a`
(`TauCeti.smul_mk_eq_mk_mul_of_smul_mk_one`).

The motivating case is a parabolic subgroup `P` of a finite reductive group with unipotent radical
`N` and Levi quotient `P ⧸ N`: the biset `G ⧸ N` is the one whose permutation bimodule defines
Harish-Chandra induction.

## Main definitions

* `Subgroup.opQuotientToCentralizerToPermHomQuotient`: right multiplication by `P ⧸ N`, as a
  homomorphism from `(P ⧸ N)ᵐᵒᵖ` to the permutations of `G ⧸ N.map P.subtype` commuting with `G`.
* `Subgroup.instMulActionOpQuotientQuotientMapSubtype`: the right action of `P ⧸ N` on
  `G ⧸ N.map P.subtype`, characterised by `Subgroup.op_mk_smul_mk`.
-/

public section

open MulOpposite

namespace TauCeti

variable {G M : Type*} [Group G] {H : Subgroup G} [SMul M (G ⧸ H)] [SMulCommClass G M (G ⧸ H)]

/-- If an operator `m` on `G ⧸ H` commuting with the left action of `G` moves the base coset `[1]`
to `[a]`, then it acts on every coset as right multiplication by `a`. -/
theorem smul_mk_eq_mk_mul_of_smul_mk_one {m : M} {a : G}
    (h : m • ((1 : G) : G ⧸ H) = (a : G ⧸ H)) (g : G) :
    m • (g : G ⧸ H) = ((g * a : G) : G ⧸ H) := by
  rw [apply_mk_eq_smul (f := (m • ·)) (fun g q ↦ (smul_comm g m q).symm) g, h,
    MulAction.Quotient.smul_mk, smul_eq_mul]

end TauCeti

namespace Subgroup

variable {G : Type*} [Group G] {P : Subgroup G} (N : Subgroup P) [hN : N.Normal]

/-- Right multiplication by the quotient `P ⧸ N` of a subgroup `P` of `G` by a normal subgroup `N`,
as a homomorphism from `(P ⧸ N)ᵐᵒᵖ` to the group of permutations of the left cosets of `N` in `G`
that commute with left translation by `G`. It is the composite of the map from `P ⧸ N` to the
quotient of the normalizer of `N` in `G` by `N` with
`Subgroup.centralizerToPermHomQuotientMulEquiv`. -/
noncomputable def opQuotientToCentralizerToPermHomQuotient :
    (P ⧸ N)ᵐᵒᵖ →* centralizer (Set.range (MulAction.toPermHom G (G ⧸ N.map P.subtype))) :=
  (N.map P.subtype).centralizerToPermHomQuotientMulEquiv.symm.toMonoidHom.comp <| MonoidHom.op <|
    QuotientGroup.map N _
      (P.subtype.codRestrict (normalizer ((N.map P.subtype : Subgroup G) : Set G)) fun p ↦
        le_normalizer_map P.subtype (mem_map_of_mem _ (by simp [normalizer_eq_top])))
      fun _ hn ↦ mem_map_of_mem P.subtype hn

variable {N} in
/-- `Subgroup.opQuotientToCentralizerToPermHomQuotient` sends the class of `p` to right
multiplication by `p`. -/
@[simp]
theorem coe_opQuotientToCentralizerToPermHomQuotient_op_mk_apply (p : P) (g : G) :
    (opQuotientToCentralizerToPermHomQuotient N (op (p : P ⧸ N)) : Equiv.Perm _)
      (g : G ⧸ N.map P.subtype) = ((g * p : G) : G ⧸ N.map P.subtype) :=
  coe_centralizerToPermHomQuotientMulEquiv_symm_apply (N.map P.subtype)
    (P.subtype.codRestrict _ _ p) g

/-- The right action of `P ⧸ N` on the left cosets of `N` in `G`, by `[g] · [p] = [g * p]`, as an
action of the opposite group: `G ⧸ N` is a right `P ⧸ N`-set. -/
noncomputable instance instMulActionOpQuotientQuotientMapSubtype :
    MulAction (P ⧸ N)ᵐᵒᵖ (G ⧸ N.map P.subtype) :=
  MulAction.compHom _ ((Subgroup.subtype _).comp (opQuotientToCentralizerToPermHomQuotient N))

variable {N} in
/-- The right action of `P ⧸ N` on `G ⧸ N` is right multiplication by a representative. -/
@[simp]
theorem op_mk_smul_mk (p : P) (g : G) :
    op (p : P ⧸ N) • (g : G ⧸ N.map P.subtype) = ((g * p : G) : G ⧸ N.map P.subtype) :=
  -- By definition, `a • x` is the permutation `opQuotientToCentralizerToPermHomQuotient N a`
  -- applied to `x`.
  coe_opQuotientToCentralizerToPermHomQuotient_op_mk_apply p g

/-- The right action of `P ⧸ N` on `G ⧸ N` commutes with the left action of `G`. -/
instance : SMulCommClass G (P ⧸ N)ᵐᵒᵖ (G ⧸ N.map P.subtype) where
  smul_comm g a x :=
    -- By definition, `a • x` is the permutation `opQuotientToCentralizerToPermHomQuotient N a`
    -- applied to `x`, and that permutation commutes with the permutation `g • ·`.
    Equiv.congr_fun
      (mem_centralizer_iff.mp (opQuotientToCentralizerToPermHomQuotient N a).property _ ⟨g, rfl⟩) x

end Subgroup
