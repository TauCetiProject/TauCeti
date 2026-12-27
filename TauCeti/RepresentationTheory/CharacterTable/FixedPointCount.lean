/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.AlmostConjugate
public import TauCeti.RepresentationTheory.CharacterTable.Determined
public import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.GroupTheory.GroupAction.Burnside
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.OfMulAction

/-!
# Fixed-point counts and equivalence of permutation representations

Let `G` be a group acting on finite types `X` and `Y`. Over any nontrivial commutative ring `k`,
an equivalence of the permutation representations `k[X]` and `k[Y]` implies `#X^g = #Y^g` for
every `g : G`. The character alone sees only the count cast into `k`: in characteristic two,
the identity and the transposition on two points have the same trace.

Both actions factor through the finite image of `G` in `Perm X × Perm Y`. For this image the
numbers of orbits on `X × X`, `X × Y` and `Y × Y` agree: they are the ranks of the invariants
of three equivalent tensor products, by the orbit-sum basis. Burnside's lemma identifies these
numbers times the order of the image with the three dot products of the fixed-point count
vectors over `ℤ`. Thus the difference of the vectors has squared length zero.

Over a field of characteristic zero the converse holds: equal fixed-point counts give equal
characters (`TauCeti.char_ofMulAction`), which determine the representations of the finite image
(`Representation.nonempty_equiv_of_character_eq`). The converse can fail in characteristic two.
For the Klein four-group, the regular action plus two fixed points and the disjoint union of the
three two-point coset spaces both have six points, with two fixed by each nonidentity element.
The group sum acts nontrivially on the regular summand but vanishes on each two-point coset
space, where every stabilizer has order two.

The characteristic-zero criterion is strictly weaker than an equivalence of `G`-sets:
an equivariant equivalence `X ≃ Y` gives an equivalence of permutation representations
(`TauCeti.ofMulActionEquivCongr`), but the converse fails. Taking `X = G ⧸ H` and `Y = G ⧸ K`
for subgroups `H` and `K` of a finite group `G`, the criterion says that their trivial
representations induce to equivalent representations of `G` precisely when every element of `G`
fixes as many cosets of `H` as of `K` — the classical condition of Gassmann, satisfied by
non-conjugate subgroups, so that `G ⧸ H` and `G ⧸ K` need not be
isomorphic `G`-sets. By the fixed-coset identity `Subgroup.natCard_fixedBy_mul_natCard` the
condition says that `H` and `K` are almost conjugate, meeting every conjugacy class of `G` in the
same number of elements (`Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq`). Nothing about
Gassmann's examples is proved here; what is proved is the criterion they are examples for.

## Main statements

* `TauCeti.natCard_fixedBy_eq_of_nonempty_equiv_ofMulAction`: equivalent permutation representations
  over a nontrivial commutative ring have equal fixed-point counts as natural numbers.
* `TauCeti.nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq`: **the classification** —
  over a field of characteristic zero, two permutation representations of a group on finite sets are
  equivalent exactly when the fixed-point counts of the underlying `G`-sets agree.
* `TauCeti.nonempty_iso_repOfMulAction_iff_forall_natCard_fixedBy_eq`: the same classification,
  read on the objects of `Rep k G`.
* `TauCeti.nonempty_equiv_ind_trivial_iff_forall_natCard_fixedBy_eq`: the subgroup form, for the
  representations induced from the trivial representations of two subgroups.
* `TauCeti.almostConjugate_iff_nonempty_equiv_ofMulAction`: two subgroups are almost conjugate
  exactly when the permutation representations on their coset spaces are equivalent.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Part I, §2.3
  (characters determine representations) and §3.3 (permutation representations).
* F. Gassmann, *Bemerkungen zur vorstehenden Arbeit von Hurwitz*, Math. Z. **25** (1926), 665–675,
  for the subgroup condition the last statement characterizes.
-/

public section

open MulAction Representation

namespace TauCeti

universe u v w w'

section FixedPointCounts

variable (k : Type u) (G : Type v) (X : Type w) (Y : Type w') [Group G]
  [MulAction G X] [MulAction G Y]

/-- Both sides of the classification can be tested on the joint permutation image. -/
private theorem exists_perm_subgroup [Semiring k] :
    ∃ (H : Subgroup (Equiv.Perm X × Equiv.Perm Y)) (_ : MulAction H X) (_ : MulAction H Y),
      (Nonempty ((ofMulAction k G X).Equiv (ofMulAction k G Y)) ↔
        Nonempty ((ofMulAction k H X).Equiv (ofMulAction k H Y))) ∧
      ((∀ q : H, Nat.card (fixedBy X q) = Nat.card (fixedBy Y q)) ↔
        ∀ g : G, Nat.card (fixedBy X g) = Nat.card (fixedBy Y g)) := by
  let f := (toPermHom G X).prod (toPermHom G Y)
  letI : MulAction f.range X := compHom X ((MonoidHom.fst _ _).comp f.range.subtype)
  letI : MulAction f.range Y := compHom Y ((MonoidHom.snd _ _).comp f.range.subtype)
  exact ⟨f.range, inferInstance, inferInstance,
    Representation.nonempty_equiv_comp_iff_of_surjective (ρ := ofMulAction k f.range X)
      (σ := ofMulAction k f.range Y) f.rangeRestrict f.rangeRestrict_surjective,
    f.rangeRestrict_surjective.forall⟩

variable [CommRing k] [Nontrivial k] [Finite X]

/-- Compute the integral dot product by counting orbits, without taking traces in `k`. -/
private theorem dotProduct_natCard_fixedBy [Fintype G] [Finite Y] :
    (fun g : G ↦ (Nat.card (fixedBy X g) : ℤ)) ⬝ᵥ (fun g : G ↦ (Nat.card (fixedBy Y g) : ℤ)) =
      (Module.finrank k ((ofMulAction k G X).tprod (ofMulAction k G Y)).invariants : ℤ) *
        Nat.card G := by
  let e : (ofMulAction k G (X × Y)).Equiv ((ofMulAction k G X).tprod (ofMulAction k G Y)) :=
    .mk (MonoidAlgebra.tensorEquiv k).symm fun _ ↦
      (MonoidAlgebra.basis (X × Y) k).ext fun _ ↦ by
        simp [MonoidAlgebra.tensorEquiv_symm_single_eq_single_one_tmul]
  rw [← e.invariantsLinearEquiv.finrank_eq,
    Module.finrank_eq_nat_card_basis (invariantOrbitSumBasis k G (X × Y)), dotProduct]
  exact_mod_cast sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group (G := G) X Y

variable {G X Y} in
/-- **Equivalent permutation representations have equal fixed-point counts.** Over a nontrivial
commutative ring the counts agree as natural numbers, even in positive characteristic.
Finiteness of `X` implies that of `Y` by the underlying linear equivalence. -/
theorem natCard_fixedBy_eq_of_nonempty_equiv_ofMulAction
    (h : Nonempty ((ofMulAction k G X).Equiv (ofMulAction k G Y))) (g : G) :
    Nat.card (fixedBy X g) = Nat.card (fixedBy Y g) := by
  obtain ⟨H, _, _, he, hf⟩ := exists_perm_subgroup k G X Y
  obtain ⟨e⟩ := he.mp h
  have : Finite Y :=
    Module.Finite.finite_basis ((MonoidAlgebra.basis Y k).map e.toLinearEquiv.symm)
  letI := Fintype.ofFinite H
  have hXX := dotProduct_natCard_fixedBy k H X X
  have hXY := dotProduct_natCard_fixedBy k H X Y
  rw [(e.tprod e).invariantsLinearEquiv.finrank_eq] at hXX
  rw [(e.tprod (.refl (ofMulAction k H Y))).invariantsLinearEquiv.finrank_eq] at hXY
  have hEq := Matrix.eq_of_dotProduct_eq_self hXX (dotProduct_natCard_fixedBy k H Y Y) hXY
  exact hf.mp (fun q ↦ Nat.cast_injective (congrFun hEq q)) g

end FixedPointCounts

variable (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]

section Classification

variable {X Y : Type w} [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]

omit [Finite G] in
/-- **Permutation representations in characteristic zero are classified by fixed-point counts.**
For a group `G` acting on finite types `X` and `Y` and a field `k` of characteristic zero,
the permutation representations `k[X]` and `k[Y]` are equivalent exactly when `g` fixes as many
points of `X` as of `Y`, for every `g : G`. -/
theorem nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq [CharZero k] :
    Nonempty ((ofMulAction k G X).Equiv (ofMulAction k G Y)) ↔
      ∀ g : G, Nat.card (fixedBy X g) = Nat.card (fixedBy Y g) := by
  refine ⟨fun h g ↦ natCard_fixedBy_eq_of_nonempty_equiv_ofMulAction k h g, fun h ↦ ?_⟩
  obtain ⟨H, _, _, he, hf⟩ := exists_perm_subgroup k G X Y
  refine he.mpr (Representation.nonempty_equiv_of_character_eq _ _ (funext fun q ↦ ?_))
  rw [char_ofMulAction, char_ofMulAction]
  exact congrArg Nat.cast (hf.mpr h q)

omit [Finite G] in
/-- **The classification in `Rep k G`.** The permutation representations of two finite `G`-sets are
isomorphic as objects of `Rep k G`, over a field of characteristic zero, exactly when the
fixed-point counts agree. This is
`TauCeti.nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq` read through `Rep.mkIso` and
`Representation.equivOfIso`, which identify the two notions of sameness on the objects
`Rep.of ρ`. -/
theorem nonempty_iso_repOfMulAction_iff_forall_natCard_fixedBy_eq [CharZero k] :
    Nonempty (Rep.ofMulAction k G X ≅ Rep.ofMulAction k G Y) ↔
      ∀ g : G, Nat.card (fixedBy X g) = Nat.card (fixedBy Y g) := by
  rw [← nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq k]
  refine ⟨fun ⟨i⟩ ↦ ⟨?_⟩, fun ⟨e⟩ ↦ ⟨Rep.mkIso e⟩⟩
  have e := Representation.equivOfIso i
  rwa [Rep.of_ρ, Rep.of_ρ] at e

end Classification

section Subgroup

variable (H K : Subgroup G)

omit [Finite G] in
/-- **The subgroup form of the classification.** The trivial representations of two subgroups `H`
and `K` of finite index in a group `G` induce to equivalent representations of `G`, over a field of
characteristic zero, exactly when every `g : G` fixes as many cosets of `H` as of `K`.

The induced representations are the permutation representations on the coset spaces
(`TauCeti.indTrivialEquiv`), so this is
`TauCeti.nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq` at `X = G ⧸ H` and
`Y = G ⧸ K`. -/
theorem nonempty_equiv_ind_trivial_iff_forall_natCard_fixedBy_eq [CharZero k]
    [Finite (G ⧸ H)] [Finite (G ⧸ K)] :
    Nonempty (((Representation.trivial k H k).ind H.subtype).Equiv
        ((Representation.trivial k K k).ind K.subtype)) ↔
      ∀ g : G, Nat.card (fixedBy (G ⧸ H) g) = Nat.card (fixedBy (G ⧸ K) g) := by
  refine Iff.trans ?_
    (nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq (X := G ⧸ H) (Y := G ⧸ K) k)
  exact ⟨fun ⟨φ⟩ ↦ ⟨((indTrivialEquiv k H).symm.trans φ).trans (indTrivialEquiv k K)⟩,
    fun ⟨φ⟩ ↦ ⟨((indTrivialEquiv k H).trans φ).trans (indTrivialEquiv k K).symm⟩⟩

/-- **Almost-conjugate subgroups are those with equivalent permutation representations.** Two
subgroups `H` and `K` of a finite group `G` meet every conjugacy class of `G` in the same number of
elements exactly when, over a field of characteristic zero, the permutation representations
`k[G ⧸ H]` and `k[G ⧸ K]` are equivalent. -/
theorem almostConjugate_iff_nonempty_equiv_ofMulAction [CharZero k] :
    H.AlmostConjugate K ↔
      Nonempty ((ofMulAction k G (G ⧸ H)).Equiv (ofMulAction k G (G ⧸ K))) :=
  -- Almost-conjugacy is equality of the fixed-coset counts, and those counts classify the
  -- permutation representations.
  H.almostConjugate_iff_forall_natCard_fixedBy_eq.trans
    (nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq k).symm

end Subgroup

end TauCeti
