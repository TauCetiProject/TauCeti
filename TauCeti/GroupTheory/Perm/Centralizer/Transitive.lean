/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Opposite
public import TauCeti.Algebra.GroupAction.CosetRepresentation
public import TauCeti.GroupTheory.Perm.Centralizer.Orbit
import TauCeti.GroupTheory.GroupAction.Centralizer
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Perm.Subgroup

/-!
# The centralizer of a transitive group action

Let a group `G` act transitively on `Ω`, let `C` be the centralizer in `Equiv.Perm Ω` of the image
`Set.range (MulAction.toPermHom G Ω)` of `G`, and let `a` be a point with stabilizer `G_a`. Then
`C` is isomorphic to the quotient `N_G(G_a) / G_a` of the normalizer of the stabilizer, the class
of `n` acting by `g • a ↦ (g * n⁻¹) • a`. So `C` is trivial exactly when `G_a` is its own
normalizer, and when `G_a` is finite the orbit of `a` under `C` is the set of fixed points of
`G_a`.

If a second group `N` acts transitively on `Ω` and its action commutes with that of `G`, then
`C` is the image of `N`.

When `G` is regular, that is, transitive and free, `C` is regular and isomorphic to `G`, and the
centralizer of `C` is the image of `G`. A group `N` with a transitive faithful action commuting
with that of `G` is therefore isomorphic to `G`. For `G` acting on itself by left multiplication,
`C` is the group of right multiplications.

A subgroup `H` of `Equiv.Perm Ω` is the image of its own action
(`Subgroup.range_coe_mulActionToPermHom`), so for `G = H` these are statements about the
centralizer of a transitive permutation group.

## Main definitions

* `TauCeti.MulAction.normalizerQuotientStabilizerMulEquivCentralizer`: the isomorphism from
  `N_G(G_a) / G_a` onto the centralizer of the image of a transitive action of `G`.
* `TauCeti.MulAction.regularMulEquivCentralizer`: the isomorphism from `G` onto the centralizer of
  the image of a regular action of `G`, in the coordinates given by the base point `a`.
* `TauCeti.MulAction.regularMulEquivOfSMulCommClass`: the isomorphism from `G` acting regularly
  onto a group acting transitively and faithfully on the same set, when the two actions commute,
  given by the base point `a`.

## Main results

* `TauCeti.MulAction.normalizerQuotientStabilizerMulEquivCentralizer_mk_smul_smul`,
  `TauCeti.MulAction.normalizerQuotientStabilizerMulEquivCentralizer_mk_smul`: the class of `n`
  sends `g • a` to `(g * n⁻¹) • a`, and `a` to `n⁻¹ • a`.
* `TauCeti.MulAction.orbit_centralizer_range_toPermHom_eq_fixedPoints_stabilizer`: for a finite
  stabilizer of `a`, the orbit of `a` under the centralizer is the set of fixed points of the
  stabilizer.
* `TauCeti.MulAction.centralizer_range_toPermHom_eq_bot_iff_normalizer_stabilizer_eq_self`: the
  centralizer is trivial exactly when a point stabilizer is its own normalizer.
* `TauCeti.MulAction.regularMulEquivCentralizer_apply_smul_smul`,
  `TauCeti.MulAction.regularMulEquivCentralizer_apply_smul`: for a regular action, the element `h`
  goes to the permutation sending `k • a` to `(k * h⁻¹) • a`, and `a` to `h⁻¹ • a`.
* `TauCeti.MulAction.centralizer_range_toPermHom_eq_range_of_smulCommClass`: if two transitive
  actions commute, the centralizer of the image of one is the image of the other.
* `TauCeti.MulAction.centralizer_centralizer_range_toPermHom`: the image of a regular action is the
  centralizer of its centralizer.
* `TauCeti.MulAction.regularMulEquivOfSMulCommClass_apply_smul`,
  `TauCeti.MulAction.regularMulEquivOfSMulCommClass_symm_apply_smul`: that isomorphism sends `g`
  to the element moving `a` to `g⁻¹ • a`, and its inverse sends `n` to the element moving `a` to
  `n⁻¹ • a`.
* `TauCeti.MulAction.centralizer_range_toPermHom_self`,
  `TauCeti.MulAction.mem_centralizer_range_toPermHom_self_iff`: the centralizer of the left
  multiplications of a group is the group of right multiplications.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, §4.2, Lemma 4.2A and Theorem 4.2A, pp. 108-109.
* J. S. Milne, *Group Theory*, Chapter 1 (transitive `G`-sets, coset spaces, and
  `G`-automorphisms), for the automorphisms of a coset space as a normalizer quotient.
-/

public section

namespace TauCeti.MulAction

open _root_.MulAction

variable (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]

section Pretransitive

variable [IsPretransitive G Ω]

/-- For a transitive action of `G` and a point `a`, the isomorphism from the quotient
`N_G(G_a) / G_a` of the normalizer of the stabilizer of `a` onto the centralizer of the image of
`G` in the permutations. The class of `n` goes to the permutation `g • a ↦ (g * n⁻¹) • a`; see
`normalizerQuotientStabilizerMulEquivCentralizer_mk_smul_smul`. -/
noncomputable def normalizerQuotientStabilizerMulEquivCentralizer (a : Ω) :
    (stabilizer G a).normalizerQuotient ≃* Subgroup.centralizer (Set.range (toPermHom G Ω)) :=
  (MulEquiv.inv' _).trans <|
    (quotientStabilizerEquiv G a).centralizerPermutationRepresentationQuotientMulEquiv.symm.trans
      (MulEquiv.subgroupCongr (congrArg (fun ρ : G →* Equiv.Perm Ω ↦
        Subgroup.centralizer (Set.range ρ))
        (permutationRepresentation_quotientStabilizerEquiv G a)))

/-- The centralizer of the coset representation, read on `Ω` through
`TauCeti.quotientStabilizerEquiv`: the permutation attached to the class of a normalizer element
`n` sends the translate `g • a` to `(g * n) • a`. -/
private theorem coe_centralizerPermutationRepresentationQuotientMulEquiv_symm_smul (a : Ω)
    (n : Subgroup.normalizer (stabilizer G a : Set G)) (g : G) :
    ((quotientStabilizerEquiv G a).centralizerPermutationRepresentationQuotientMulEquiv.symm
      (MulOpposite.op (n : (stabilizer G a).normalizerQuotient)) : Equiv.Perm Ω) (g • a) =
        (g * (n : G)) • a := by
  simp only [← quotientStabilizerEquiv_mk G a,
    Equiv.coe_centralizerPermutationRepresentationQuotientMulEquiv_symm_apply]

/-- The class of a normalizer element `n` acts as the permutation that the centralizer of the
coset representation attaches to the class of `n⁻¹`. -/
private theorem normalizerQuotientStabilizerMulEquivCentralizer_mk_smul_eq (a : Ω)
    (n : Subgroup.normalizer (stabilizer G a : Set G)) (x : Ω) :
    normalizerQuotientStabilizerMulEquivCentralizer G a
      (n : (stabilizer G a).normalizerQuotient) • x =
        ((quotientStabilizerEquiv G a).centralizerPermutationRepresentationQuotientMulEquiv.symm
          (MulOpposite.op ((n⁻¹ : Subgroup.normalizer (stabilizer G a : Set G)) :
            (stabilizer G a).normalizerQuotient)) : Equiv.Perm Ω) x :=
  -- This exposes the definition of `normalizerQuotientStabilizerMulEquivCentralizer` as a
  -- composite: inversion, then the inverse of the coset-representation equivalence, then a
  -- `MulEquiv.subgroupCongr`, which does not change the underlying permutation. The centralizer
  -- acts on `Ω` by applying that permutation.
  rfl

/-- The class of a normalizer element `n` acts on the translate `g • a` by right multiplication
of `g` by `n⁻¹`. -/
@[simp]
theorem normalizerQuotientStabilizerMulEquivCentralizer_mk_smul_smul (a : Ω)
    (n : Subgroup.normalizer (stabilizer G a : Set G)) (g : G) :
    normalizerQuotientStabilizerMulEquivCentralizer G a
      (n : (stabilizer G a).normalizerQuotient) • g • a = (g * (n : G)⁻¹) • a := by
  rw [normalizerQuotientStabilizerMulEquivCentralizer_mk_smul_eq,
    coe_centralizerPermutationRepresentationQuotientMulEquiv_symm_smul, Subgroup.coe_inv]

/-- The class of a normalizer element `n` sends the base point `a` to `n⁻¹ • a`. Since the
centralizer acts freely, this value determines the permutation. -/
@[simp]
theorem normalizerQuotientStabilizerMulEquivCentralizer_mk_smul (a : Ω)
    (n : Subgroup.normalizer (stabilizer G a : Set G)) :
    normalizerQuotientStabilizerMulEquivCentralizer G a
      (n : (stabilizer G a).normalizerQuotient) • a = (n : G)⁻¹ • a := by
  simpa only [one_smul, one_mul] using
    normalizerQuotientStabilizerMulEquivCentralizer_mk_smul_smul G a n 1

/-- For a transitive action with a finite point stabilizer, the orbit of that point under the
centralizer of the image is the fixed-point set of the stabilizer. In particular this holds for a
transitive action of a finite group. -/
theorem orbit_centralizer_range_toPermHom_eq_fixedPoints_stabilizer (a : Ω)
    [Finite (stabilizer G a)] :
    orbit (Subgroup.centralizer (Set.range (toPermHom G Ω))) a =
      fixedPoints (stabilizer G a) Ω := by
  rw [orbit_centralizer_range_toPermHom_eq_setOf_stabilizer_eq]
  ext b
  rw [Set.mem_ofPred_eq, mem_fixedPoints]
  constructor
  · intro h g
    rw [Subgroup.smul_def]
    exact mem_stabilizer_iff.mp (h.ge g.property)
  · intro h
    obtain ⟨g, hg⟩ := exists_smul_eq G a b
    let e := stabilizerEquivStabilizer hg.symm
    have : Finite (stabilizer G b) := Finite.of_injective _ e.symm.injective
    exact (Subgroup.eq_of_le_of_card_ge (fun s hs ↦ mem_stabilizer_iff.mpr (h ⟨s, hs⟩))
      (Nat.card_congr e.toEquiv).ge).symm

variable {G} in
/-- The centralizer of the image of a transitive action is trivial exactly when a point stabilizer
is its own normalizer. -/
theorem centralizer_range_toPermHom_eq_bot_iff_normalizer_stabilizer_eq_self (a : Ω) :
    Subgroup.centralizer (Set.range (toPermHom G Ω)) = ⊥ ↔
      Subgroup.normalizer (stabilizer G a : Set G) = stabilizer G a := by
  rw [Subgroup.eq_bot_iff_card, ← permutationRepresentation_quotientStabilizerEquiv G a,
    Equiv.natCard_centralizer_permutationRepresentation_quotient, Subgroup.relIndex_eq_one]
  exact ⟨fun h ↦ le_antisymm h Subgroup.le_normalizer, le_of_eq⟩

end Pretransitive

section Commuting

variable (N : Type*) [Group N] [MulAction N Ω] [SMulCommClass G N Ω]

/-- If the actions of two groups `G` and `N` on `Ω` commute and both are transitive, then the
centralizer of the image of `G` in the permutations is the image of `N`. -/
theorem centralizer_range_toPermHom_eq_range_of_smulCommClass [IsPretransitive G Ω]
    [IsPretransitive N Ω] :
    Subgroup.centralizer (Set.range (toPermHom G Ω)) = (toPermHom N Ω).range := by
  have := (isPretransitive_range_toPermHom_iff N Ω).mpr inferInstance
  have : IsCancelSMul (Subgroup.centralizer (Set.range (toPermHom G Ω))) Ω :=
    isCancelSMul_of_smulCommClass_of_isPretransitive G
  exact (eq_of_le_of_isPretransitive_of_isCancelSMul_of_faithfulSMul (X := Ω)
    (range_toPermHom_le_centralizer_range_toPermHom_iff.mpr inferInstance)).symm

end Commuting

section Regular

variable [IsPretransitive G Ω] [IsCancelSMul G Ω]

/-- For a regular action of `G` and a base point `a`, the isomorphism from `G` onto the centralizer
of the image of `G` in the permutations, in the coordinates `k ↦ k • a` that the base point gives
on `Ω`: the element `h` goes to the permutation `k • a ↦ (k * h⁻¹) • a`; see
`regularMulEquivCentralizer_apply_smul_smul`. The isomorphism depends on the base point: at the
base point `m • a` it sends `h` to the image of `m⁻¹ * h * m` under the isomorphism at `a`, which
is a different permutation when `m` and `h` do not commute. -/
noncomputable def regularMulEquivCentralizer (a : Ω) :
    G ≃* Subgroup.centralizer (Set.range (toPermHom G Ω)) :=
  QuotientGroup.quotientBot.symm.trans <|
    (Subgroup.normalizerQuotientEquivQuotientOfNormal (H := (⊥ : Subgroup G))).symm.trans <|
      (Subgroup.normalizerQuotientCongr (IsCancelSMul.stabilizer_eq_bot (G := G) a)).symm.trans <|
        normalizerQuotientStabilizerMulEquivCentralizer G a

/-- The isomorphism of a regular action with the centralizer sends an element `n`, taken in the
normalizer of the stabilizer of `a`, to the image of the class of `n` under
`normalizerQuotientStabilizerMulEquivCentralizer`. -/
private theorem regularMulEquivCentralizer_coe (a : Ω)
    (n : Subgroup.normalizer (stabilizer G a : Set G)) :
    regularMulEquivCentralizer G a n = normalizerQuotientStabilizerMulEquivCentralizer G a
      (n : (stabilizer G a).normalizerQuotient) :=
  -- This exposes the definition of `regularMulEquivCentralizer` as a composite: each of
  -- `QuotientGroup.quotientBot`, `normalizerQuotientEquivQuotientOfNormal` and
  -- `normalizerQuotientCongr` sends the class of an element to the class of the same element.
  rfl

/-- For a regular action, the image of `h` in the centralizer sends `k • a` to `(k * h⁻¹) • a`:
in the coordinates given by the base point, it is right multiplication by `h⁻¹`. -/
@[simp]
theorem regularMulEquivCentralizer_apply_smul_smul (a : Ω) (h k : G) :
    regularMulEquivCentralizer G a h • k • a = (k * h⁻¹) • a := by
  have hh : h ∈ Subgroup.normalizer (stabilizer G a : Set G) := by
    rw [IsCancelSMul.stabilizer_eq_bot, Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top h
  lift h to Subgroup.normalizer (stabilizer G a : Set G) using hh
  rw [regularMulEquivCentralizer_coe, normalizerQuotientStabilizerMulEquivCentralizer_mk_smul_smul]

/-- For a regular action, the image of `h` in the centralizer sends the base point `a` to
`h⁻¹ • a`. Since the centralizer acts freely, this value determines the permutation. -/
@[simp]
theorem regularMulEquivCentralizer_apply_smul (a : Ω) (h : G) :
    regularMulEquivCentralizer G a h • a = h⁻¹ • a := by
  simpa only [one_smul, one_mul] using regularMulEquivCentralizer_apply_smul_smul G a h 1

/-- The image of a regular action in the permutations is the centralizer of its centralizer. -/
theorem centralizer_centralizer_range_toPermHom :
    Subgroup.centralizer
        (Subgroup.centralizer (Set.range (toPermHom G Ω)) : Set (Equiv.Perm Ω)) =
      (toPermHom G Ω).range := by
  have := isPretransitive_centralizer_range_toPermHom_of_isCancelSMul (Ω := Ω) G
  rw [← centralizer_range_toPermHom_eq_range_of_smulCommClass
    (Subgroup.centralizer (Set.range (toPermHom G Ω))) G, Subgroup.range_coe_mulActionToPermHom]

section Commuting

variable (N : Type*) [Group N] [MulAction N Ω] [SMulCommClass G N Ω] [IsPretransitive N Ω]
  [FaithfulSMul N Ω]

/-- Let `G` act regularly on `Ω`, and let `N` act transitively and faithfully on `Ω` (hence
regularly) so that the two actions commute. For a base point `a`, this is the isomorphism from `G`
onto `N` sending `g` to the element `n` with `n • a = g⁻¹ • a`; see
`regularMulEquivOfSMulCommClass_apply_smul`. It is `regularMulEquivCentralizer G a` followed by
the identification of the centralizer of the image of `G` with `N`; see
`toPerm_regularMulEquivOfSMulCommClass`. -/
noncomputable def regularMulEquivOfSMulCommClass (a : Ω) : G ≃* N :=
  (regularMulEquivCentralizer G a).trans <|
    (MulEquiv.subgroupCongr (centralizer_range_toPermHom_eq_range_of_smulCommClass G N)).trans
      (MonoidHom.ofInjective (f := toPermHom N Ω) toPerm_injective).symm

/-- For a regular action of `G` commuting with a transitive faithful action of `N`, the image of
`g` under `regularMulEquivOfSMulCommClass` acts as the permutation that
`regularMulEquivCentralizer` attaches to `g`. -/
theorem toPerm_regularMulEquivOfSMulCommClass (a : Ω) (g : G) :
    toPerm (regularMulEquivOfSMulCommClass G N a g) =
      (regularMulEquivCentralizer G a g : Equiv.Perm Ω) :=
  -- This exposes the definition of `regularMulEquivOfSMulCommClass` as a composite ending in the
  -- inverse of `MonoidHom.ofInjective (toPermHom N Ω)`; the `MulEquiv.subgroupCongr` in the middle
  -- does not change the underlying permutation.
  MonoidHom.apply_ofInjective_symm (f := toPermHom N Ω) toPerm_injective _

/-- For a regular action of `G` commuting with a transitive faithful action of `N`, the
isomorphism `regularMulEquivOfSMulCommClass` sends `g` to an element that moves the base point `a`
to `g⁻¹ • a`. Since `N` acts freely, this value determines the element. -/
@[simp]
theorem regularMulEquivOfSMulCommClass_apply_smul (a : Ω) (g : G) :
    regularMulEquivOfSMulCommClass G N a g • a = g⁻¹ • a := by
  rw [← toPerm_apply, toPerm_regularMulEquivOfSMulCommClass, ← Equiv.Perm.smul_def,
    ← Subgroup.smul_def, regularMulEquivCentralizer_apply_smul]

/-- For a regular action of `G` commuting with a transitive faithful action of `N`, the inverse
of `regularMulEquivOfSMulCommClass` sends `n` to the element that moves the base point `a` to
`n⁻¹ • a`. -/
@[simp]
theorem regularMulEquivOfSMulCommClass_symm_apply_smul (a : Ω) (n : N) :
    (regularMulEquivOfSMulCommClass G N a).symm n • a = n⁻¹ • a := by
  obtain ⟨g, rfl⟩ := (regularMulEquivOfSMulCommClass G N a).surjective n
  rw [MulEquiv.symm_apply_apply, eq_inv_smul_iff, ← smul_comm,
    regularMulEquivOfSMulCommClass_apply_smul, smul_inv_smul]

end Commuting

end Regular

/-- For a group acting on itself by left multiplication, the isomorphism with the centralizer
based at `1` sends `h` to right multiplication by `h⁻¹`. -/
private theorem coe_regularMulEquivCentralizer_one (h : G) :
    (regularMulEquivCentralizer G (1 : G) h : Equiv.Perm G) = Equiv.mulRight h⁻¹ :=
  Equiv.ext fun k ↦ by
    simpa [Subgroup.smul_def] using regularMulEquivCentralizer_apply_smul_smul G (1 : G) h k

/-- The centralizer of the left multiplications of a group, the image of the action of `G` on
itself, is the subgroup of right multiplications, the image of the action of the opposite group
`Gᵐᵒᵖ` on `G`. -/
theorem centralizer_range_toPermHom_self :
    Subgroup.centralizer (Set.range (toPermHom G G)) = (toPermHom Gᵐᵒᵖ G).range := by
  have key (m : Gᵐᵒᵖ) : toPermHom Gᵐᵒᵖ G m =
      (regularMulEquivCentralizer G (1 : G) m.unop⁻¹ : Equiv.Perm G) := by
    rw [coe_regularMulEquivCentralizer_one, inv_inv]
    exact Equiv.ext fun x ↦ by simp
  ext c
  constructor
  · intro hc
    obtain ⟨h, hh⟩ := (regularMulEquivCentralizer G (1 : G)).surjective ⟨c, hc⟩
    exact ⟨MulOpposite.op h⁻¹, by rw [key, MulOpposite.unop_op, inv_inv, hh]⟩
  · rintro ⟨m, rfl⟩
    rw [key]
    exact SetLike.coe_mem _

variable {G} in
/-- The permutations of a group commuting with every left multiplication are the right
multiplications `x ↦ x * g⁻¹`. -/
@[simp high]
theorem mem_centralizer_range_toPermHom_self_iff {c : Equiv.Perm G} :
    c ∈ Subgroup.centralizer (Set.range (toPermHom G G)) ↔ ∃ g : G, c = Equiv.mulRight g⁻¹ := by
  rw [centralizer_range_toPermHom_self]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.unop⁻¹, Equiv.ext fun x ↦ by simp⟩
  · rintro ⟨g, rfl⟩
    exact ⟨MulOpposite.op g⁻¹, Equiv.ext fun x ↦ by simp⟩

end TauCeti.MulAction
