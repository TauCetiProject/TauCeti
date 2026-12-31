/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.FixingAut
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases

/-!
# The isomorphism theorem for reductive groups with a split maximal torus

Let `G` and `G'` be reductive groups over a field `k` of characteristic zero, with split maximal
tori `T` and `T'` of the same rank which lie in Borel subgroups. Let their root data `P` and `Q` be
realized on the tori by root models (`TauCeti.SplitMaximalTorus.RootModel`). This file proves that
every isomorphism `P ≃ Q` of root data is induced by an isomorphism of `G'` with `G` which matches
the tori, and that this isomorphism is unique up to the action of the group of characters `ℤΦ → kˣ`
of the root lattice, which are the rational points of `T / Z(G)`. No compatibility with bases or
root vectors is assumed.

For `G = G'` this gives the exact sequence

`1 → Hom(ℤΦ, kˣ) → Aut(G, T) → Aut(P) → 1`,

where `Aut(G, T)` is the group of automorphisms of `G` which preserve `T`
(`TauCeti.SplitMaximalTorus.stabilizerAut`).

Two such groups are isomorphic exactly when their root data are, even if the isomorphism does not
match the tori: the root data do not change when the base field is extended to its algebraic
closure, over which all maximal tori are conjugate.

As in `TauCeti.SplitMaximalTorus.comapOfIso`, isomorphisms are written on coordinate Hopf algebras.

## Outline of the proof

An isomorphism of root data carries the base of `P` to some base of `Q`. A unique element of the
Weyl group of `Q` carries this base to the given one, so after composition with it the isomorphism
is one of based root data. The isomorphism theorem for pinned groups
(`TauCeti.SplitMaximalTorus.RootModel.existsUnique_pinning_comapOfIso_eq_reindex`) lifts the
composite, and the element of the Weyl group lifts to an inner automorphism.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.stabilizerAutQuotientEquiv`: the automorphisms which preserve
  `T`, modulo those which are the identity on `T`, are the automorphisms of the root datum.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.exists_comapOfIso_eq_reindex`: every isomorphism of root data
  lifts to an isomorphism of the groups.
* `TauCeti.SplitMaximalTorus.RootModel.comapOfIso_eq_reindex_iff_existsUnique`: the lift is unique
  up to a unique character of the root lattice.
* `TauCeti.SplitMaximalTorus.RootModel.stabilizerAutHom_surjective`: every automorphism of the root
  datum comes from an automorphism of the group.
* `TauCeti.SplitMaximalTorus.RootModel.exists_comapOfSurjective_definingIdeal_eq_iff`: there is an
  isomorphism of the groups which matches the tori exactly when the root data are isomorphic.
* `TauCeti.SplitMaximalTorus.RootModel.nonempty_iso_iff`: the groups are isomorphic exactly when
  the root data are.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25 and Remark 23.26.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {b : P.Base} {Q : RootDatum ι' X' Y'} {c : Q.Base}
  {k : Type u} [Field k] [CharZero k] {H L : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.FiniteType k L] {r : ℕ} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  {T' : SplitMaximalTorus k L r} {B' : HopfIdeal k L} (M : T.RootModel B b) (N : T'.RootModel B' c)
  (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
  (hB : B.IsBorelOver k H) (hBT : B ≤ T.definingIdeal)
  (hL : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k L))
  (hB' : B'.IsBorelOver k L) (hBT' : B' ≤ T'.definingIdeal)

omit [CharZero k] in
include M N in
/-- An isomorphism of groups which matches the closed subgroups `T` and `T'` gives an isomorphism of
root data. -/
private theorem nonempty_equiv_of_definingIdeal_eq {f : H ≅ L}
    (h : (T'.comapOfIso f).definingIdeal = T.definingIdeal) : Nonempty (P.Equiv Q) := by
  obtain ⟨φ, hφ⟩ := definingIdeal_eq_iff_exists_reindex_eq.mp h.symm
  exact ⟨(M.exists_equiv_of_comapOfIso_eq_reindex N hφ.symm).choose⟩

omit [CharZero k] in
include M N in
/-- Over an algebraically closed field, the root datum does not depend on the maximal torus. -/
private theorem nonempty_equiv_of_isAlgClosed [IsAlgClosed k] (f : H ≅ L) :
    Nonempty (P.Equiv Q) := by
  -- The torus of `H` given by `T'` through `f` is conjugate to `T`.
  obtain ⟨g, hg⟩ := HopfIdeal.IsMaximalTorus.exists_conjugate_eq
    (H := FiniteTypeCommHopfAlgCat.of k H) (T'.comapOfIso f).isMaximalTorus_definingIdeal
    T.isMaximalTorus_definingIdeal
  refine M.nonempty_equiv_of_definingIdeal_eq N (f := H.innerConjugationIso g ≪≫ f) ?_
  rw [← comapOfIso_comapOfIso, definingIdeal_comapOfIso_innerConjugationIso]
  exact hg

include hH hB hBT

section Iso

include hL hB' hBT' M N

/-- **The isomorphism theorem: existence.** Let `G` and `G'` be reductive groups over a field of
characteristic zero with split maximal tori `T` and `T'` contained in Borel subgroups. Every
isomorphism `e` of their root data is induced by an isomorphism `G' ≅ G`, given here on coordinate
Hopf algebras, which matches the tori and acts on their characters through `e`. -/
theorem exists_comapOfIso_eq_reindex (e : P.Equiv Q) :
    ∃ f : H ≅ L, T'.comapOfIso f = T.reindex (M.characterCongr N e) := by
  have := hH.smooth
  have := hL.smooth
  have := N.finite_index
  have := N.isReduced
  obtain ⟨p, rfl, rfl⟩ := T.exists_pinning hH hB hBT
  obtain ⟨q, rfl, rfl⟩ := T'.exists_pinning hL hB' hBT'
  obtain ⟨w, hw, -⟩ := (b.map e).existsUnique_map_eq c
  obtain ⟨f, hf, -⟩ := M.existsUnique_pinning_comapOfIso_eq_reindex N
    (RootPairing.Equiv.comp (w : Q.Aut) e) (by rw [RootPairing.Base.map_comp, hw])
  replace hf : q.torus.comapOfIso f =
      p.torus.reindex (M.characterCongr N (RootPairing.Equiv.comp (w : Q.Aut) e)) := by
    rw [← Pinning.comapOfIso_torus, hf, Pinning.reindex_torus]
  obtain ⟨g, hg⟩ := N.exists_comapOfIso_innerConjugationIso_eq_reindex w⁻¹
  refine ⟨_, (comapOfIso_trans_eq_reindex hg hf).trans (congrArg p.torus.reindex ?_)⟩
  rw [characterCongr_trans, eq_characterCongr_iff]
  intro x
  simp only [characterCongr_characterEquiv, RootPairing.Equiv.weightEquiv_comp,
    LinearEquiv.trans_apply, Subgroup.coe_inv, RootPairing.Equiv.inv_eq_symm,
    RootPairing.Equiv.weightEquiv_symm, LinearEquiv.symm_apply_apply]

/-- **The isomorphism theorem for reductive groups with split maximal tori**, over a field of
characteristic zero: there is an isomorphism of the groups which matches the tori exactly when the
root data are isomorphic. -/
theorem exists_comapOfSurjective_definingIdeal_eq_iff :
    (∃ f : H ≅ L, T'.definingIdeal.comapOfSurjective f.hom.hom
      (ConcreteCategory.bijective_of_isIso f.hom).2 = T.definingIdeal) ↔ Nonempty (P.Equiv Q) := by
  simp only [← definingIdeal_comapOfIso]
  refine ⟨fun ⟨f, hf⟩ ↦ M.nonempty_equiv_of_definingIdeal_eq N hf, fun ⟨e⟩ ↦ ?_⟩
  obtain ⟨f, hf⟩ := M.exists_comapOfIso_eq_reindex N hH hB hBT hL hB' hBT' e
  exact ⟨f, by rw [hf, definingIdeal_reindex]⟩

/-- **Reductive groups with split maximal tori are classified by their root data**, over a field of
characteristic zero: two such groups are isomorphic exactly when their root data are isomorphic. The
isomorphism of the groups need not match the tori, which are assumed to have the same rank. -/
theorem nonempty_iso_iff : Nonempty (H ≅ L) ↔ Nonempty (P.Equiv Q) := by
  refine ⟨fun ⟨f⟩ ↦ ?_,
    fun ⟨e⟩ ↦ (M.exists_comapOfIso_eq_reindex N hH hB hBT hL hB' hBT' e).nonempty⟩
  let K := AlgebraicClosure k
  have := hH.smooth
  have := hL.smooth
  have := (hH.baseChange (K := K)).geometricallyConnected.connectedSpace
  have := (hL.baseChange (K := K)).geometricallyConnected.connectedSpace
  exact (M.baseChange K).nonempty_equiv_of_isAlgClosed (N.baseChange K)
    ((CommHopfAlgCat.baseChangeFunctor (K := K)).mapIso f)

end Iso

omit hH hB hBT in
/-- **The isomorphism theorem: uniqueness.** Let `f` be an isomorphism `G' ≅ G` which matches the
split maximal tori and acts on their characters by `φ`. The isomorphisms with these properties
are the composites of `f` with the automorphisms of `G'` which are attached to the characters
`ℤΦ → kˣ` of the root lattice, that is, to the rational points of `T' / Z(G')`. The character is
unique. -/
theorem comapOfIso_eq_reindex_iff_existsUnique {f g : H ≅ L}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (hf : T'.comapOfIso f = T.reindex φ) :
    T'.comapOfIso g = T.reindex φ ↔
      ∃! χ, g = f ≪≫ ((N.fixingAutEquiv hL hB' hBT').symm χ : Aut L).asIso := by
  rw [← hf, comapOfIso_eq_comapOfIso_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨N.fixingAutEquiv hL hB' hBT' ⟨σ, hσ⟩, by simp only [MulEquiv.symm_apply_apply],
      fun χ hχ ↦ ?_⟩
    rw [← MulEquiv.symm_apply_eq]
    exact Subtype.ext (Aut.ext (Iso.ext ((cancel_epi f.hom).mp (congrArg Iso.hom hχ))).symm)
  · rintro ⟨χ, h, -⟩
    exact ⟨_, ((N.fixingAutEquiv hL hB' hBT').symm χ).property, h⟩

/-- Over a field of characteristic zero, every automorphism of the root datum comes from an
automorphism of the group which preserves the split maximal torus. -/
theorem stabilizerAutHom_surjective : Function.Surjective M.stabilizerAutHom := fun e ↦ by
  obtain ⟨f, hf⟩ := M.exists_comapOfIso_eq_reindex M hH hB hBT hH hB hBT e
  exact ⟨⟨.of f, T.mem_stabilizerAut_iff_exists_eq_reindex.mpr ⟨_, hf⟩⟩,
    M.stabilizerAutHom_eq_iff.mpr hf⟩

/-- **The automorphisms of a reductive group which preserve a split maximal torus `T`, modulo those
which are the identity on `T`, are the automorphisms of the root datum**, over a field of
characteristic zero. -/
noncomputable def stabilizerAutQuotientEquiv :
    T.stabilizerAut ⧸ M.stabilizerAutHom.ker ≃* P.Aut :=
  QuotientGroup.quotientKerEquivOfSurjective M.stabilizerAutHom
    (M.stabilizerAutHom_surjective hH hB hBT)

/-- The class of an automorphism goes to the automorphism of the root datum which it induces. -/
@[simp]
theorem stabilizerAutQuotientEquiv_mk (σ : T.stabilizerAut) :
    M.stabilizerAutQuotientEquiv hH hB hBT (QuotientGroup.mk σ) = M.stabilizerAutHom σ :=
  QuotientGroup.quotientKerEquivOfSurjective_apply_mk ..

end TauCeti.SplitMaximalTorus.RootModel
