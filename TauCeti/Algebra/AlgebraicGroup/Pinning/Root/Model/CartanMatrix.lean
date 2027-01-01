/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.OuterAutomorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.LinearAlgebra.RootSystem.Isomorphism.CartanMatrix
import TauCeti.Algebra.AlgebraicGroup.Pinning.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Center
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace

/-!
# Split semisimple groups are classified by Cartan matrices

Let `G` and `G'` be split reductive groups over a field of characteristic zero with pinnings `p` and
`q`, and let `(P, b)` and `(Q, c)` be their based root data. By the isomorphism theorem
(`TauCeti.SplitMaximalTorus.RootModel.existsUnique_pinning_comapOfIso_eq_reindex`), the
isomorphisms which match the pinnings are the isomorphisms of based root data. This file describes
them by means of the Cartan matrices, for semisimple groups. Isomorphisms of groups are written on
coordinate Hopf algebras, as in `TauCeti.Pinning.comapOfIso`.

A pinned isomorphism gives a bijection `e` between the simple roots of `b` and those of `c`, which
preserves the Cartan matrix. If the groups are semisimple, then `e` determines the isomorphism, and
a bijection preserving the Cartan matrix comes from an isomorphism exactly when it also matches the
character lattices, embedded in `ℤ^b` and `ℤ^c` by their values on the simple coroots. There is no
condition on the lattices in the two extreme cases:

* both groups have trivial centre, that is, they are adjoint;
* in both groups the coroots span the cocharacters of the torus.

So over an algebraically closed field two groups with trivial centre are isomorphic exactly when
their Cartan matrices agree up to a bijection of the simple roots, and the same holds for two groups
whose coroots span the cocharacters. Moreover the group of outer automorphisms of such a group is
the symmetry group of its Cartan matrix.

The second case is that of the simply connected groups. Here it is stated as the condition
`P.corootSpan ℤ = ⊤` on the root datum, and the comparison of this condition with
`TauCeti.simplyConnectedSemisimpleCommHopfAlgProperty` is not proved in this file.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.pinnedAutEquivMatrixSymmetryGroup`: the pinned automorphisms
  are the symmetries of the Cartan matrix, in the two extreme cases.
* `TauCeti.SplitMaximalTorus.RootModel.outerAutEquivMatrixSymmetryGroup`: over an algebraically
  closed field the outer automorphisms are, too.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.existsUnique_isPinnedIso_iff`: for semisimple groups, the
  bijections of the simple roots which come from a pinned isomorphism.
* `SplitMaximalTorus.RootModel.existsUnique_isPinnedIso_of_centerDefiningIdeal_eq_augmentation`
  and `SplitMaximalTorus.RootModel.existsUnique_isPinnedIso_of_corootSpan_eq_top`, in the namespace
  `TauCeti`: in the two extreme cases every bijection preserving the Cartan matrix comes from
  exactly one pinned isomorphism.
* `TauCeti.SplitMaximalTorus.RootModel.nonempty_iso_iff_of_centerDefiningIdeal_eq_augmentation` and
  `TauCeti.SplitMaximalTorus.RootModel.nonempty_iso_iff_of_corootSpan_eq_top`: the classification up
  to isomorphism in the two extreme cases, over an algebraically closed field.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorems 23.25 and 23.58.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and Proposition 7.1.6.
-/

public section

open CategoryTheory Module RootPairing.Base

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {k : Type u} [Field k] [CharZero k]
  {H L : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H]
  [Algebra.FiniteType k L] [Algebra.Smooth k L] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {Q : RootDatum ι' X' Y'} {c : Q.Base}
  {p : Pinning k H r} {q : Pinning k L r}
  (M : p.torus.RootModel p.borel b) (N : q.torus.RootModel q.borel c)

include M in
/-- **A split reductive group has trivial centre exactly when the roots span the characters of the
torus**, over a field of characteristic zero. -/
theorem centerDefiningIdeal_eq_augmentation_iff_rootSpan_eq_top :
    CommHopfAlgCat.centerDefiningIdeal H = HopfIdeal.augmentation k H ↔ P.rootSpan ℤ = ⊤ := by
  have hH := p.reductive.reductiveCommHopfAlgProperty
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  exact M.centerDefiningIdeal_eq_augmentation_iff
    (definingIdeal_le_of_isCentral hH p.torus (CommHopfAlgCat.isCentral_centerDefiningIdeal H))

section Isomorphism

/-- An isomorphism of root data with prescribed values on the simple roots gives one of groups. -/
private theorem existsUnique_isPinnedIso_of_existsUnique_equiv {e : b.support ≃ c.support}
    (h : ∃! g : P.Equiv Q, ∀ i : b.support, g.indexEquiv i = e i) :
    ∃! f : H ≅ L, ∃ g : P.Equiv Q, (∀ i : b.support, g.indexEquiv i = e i) ∧
      M.IsPinnedIso N g f := by
  obtain ⟨g, hg, huniq⟩ := h
  obtain ⟨f, hf, -⟩ := M.existsUnique_pinning_comapOfIso_eq_reindex N g
    (map_eq_of_indexEquiv_apply e hg)
  have hf : M.IsPinnedIso N g f := isPinnedIso_iff.mpr <| hf.trans <|
    congrArg p.reindex <| AddEquiv.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
      simp
  refine ⟨f, ⟨g, hg, hf⟩, ?_⟩
  rintro f' ⟨g', hg', hf'⟩
  obtain rfl := huniq g' hg'
  exact hf'.eq hf

/-- **Pinned isomorphisms of semisimple groups.** A bijection `e` of the simple roots comes from
exactly one pinned isomorphism precisely when it preserves the Cartan matrix and matches the
character lattices of the tori, each embedded by its values on the simple coroots. -/
theorem existsUnique_isPinnedIso_iff
    (hH : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hL : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k L))
    (e : b.support ≃ c.support) :
    (∃! f : H ≅ L, ∃ g : P.Equiv Q, (∀ i : b.support, g.indexEquiv i = e i) ∧
      M.IsPinnedIso N g f) ↔
      (∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j) ∧
        (LinearMap.range c.simpleCorootEval).map (LinearMap.funLeft ℤ ℤ e) =
          LinearMap.range b.simpleCorootEval := by
  have := M.finite_index
  have := N.finite_index
  have hP := M.corootKer_eq_bot_of_semisimple hH
  rw [← b.existsUnique_equiv_indexEquiv_eq_iff c hP (N.corootKer_eq_bot_of_semisimple hL) e]
  refine ⟨fun ⟨_, ⟨g, hg, _⟩, _⟩ ↦ ⟨g, hg, fun g' hg' ↦ b.equiv_ext hP fun i hi ↦ ?_⟩,
    M.existsUnique_isPinnedIso_of_existsUnique_equiv N⟩
  exact (hg' ⟨i, hi⟩).trans (hg ⟨i, hi⟩).symm

/-- **Pinned isomorphisms of adjoint groups.** Between two split reductive groups with trivial
centre, every bijection of the simple roots which preserves the Cartan matrix comes from exactly one
pinned isomorphism. -/
theorem existsUnique_isPinnedIso_of_centerDefiningIdeal_eq_augmentation
    (hH : CommHopfAlgCat.centerDefiningIdeal H = HopfIdeal.augmentation k H)
    (hL : CommHopfAlgCat.centerDefiningIdeal L = HopfIdeal.augmentation k L)
    (e : b.support ≃ c.support)
    (he : ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j) :
    ∃! f : H ≅ L, ∃ g : P.Equiv Q, (∀ i : b.support, g.indexEquiv i = e i) ∧
      M.IsPinnedIso N g f := by
  have := M.finite_index
  have := N.finite_index
  exact M.existsUnique_isPinnedIso_of_existsUnique_equiv N
    (b.existsUnique_equiv_of_rootSpan_eq_top c
      (M.centerDefiningIdeal_eq_augmentation_iff_rootSpan_eq_top.mp hH)
      (N.centerDefiningIdeal_eq_augmentation_iff_rootSpan_eq_top.mp hL) e he)

/-- **Pinned isomorphisms of groups whose coroots span the cocharacters**, as for simply connected
groups: every bijection of the simple roots which preserves the Cartan matrix comes from exactly one
pinned isomorphism. -/
theorem existsUnique_isPinnedIso_of_corootSpan_eq_top (hP : P.corootSpan ℤ = ⊤)
    (hQ : Q.corootSpan ℤ = ⊤) (e : b.support ≃ c.support)
    (he : ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j) :
    ∃! f : H ≅ L, ∃ g : P.Equiv Q, (∀ i : b.support, g.indexEquiv i = e i) ∧
      M.IsPinnedIso N g f := by
  have := M.finite_index
  have := N.finite_index
  exact M.existsUnique_isPinnedIso_of_existsUnique_equiv N
    (b.existsUnique_equiv_of_corootSpan_eq_top c hP hQ e he)

end Isomorphism

section PinnedAut

/-- A pinned automorphism of a semisimple group is determined by its permutation of the simple
roots. -/
theorem injective_basedAutSupportPerm_comp_pinnedAutHom
    (hH : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    Function.Injective (b.basedAutSupportPerm.comp M.pinnedAutHom) :=
  (basedAutSupportPerm_injective (M.corootKer_eq_bot_of_semisimple hH)).comp
    M.pinnedAutHom_injective

/-- **The pinned automorphisms are the symmetries of the Cartan matrix**, over a field of
characteristic zero, if the roots span the characters of the torus or the coroots span the
cocharacters. By `centerDefiningIdeal_eq_augmentation_iff_rootSpan_eq_top` the first condition says
that the centre is trivial. -/
noncomputable def pinnedAutEquivMatrixSymmetryGroup
    (h : P.rootSpan ℤ = ⊤ ∨ P.corootSpan ℤ = ⊤) :
    p.pinnedAut ≃* matrixSymmetryGroup b.cartanMatrix :=
  have := M.finite_index
  M.pinnedAutEquiv.trans (b.basedAutEquivMatrixSymmetryGroup h)

/-- The symmetry of the Cartan matrix attached to a pinned automorphism is its permutation of the
simple roots. -/
@[simp]
theorem coe_pinnedAutEquivMatrixSymmetryGroup_apply
    (h : P.rootSpan ℤ = ⊤ ∨ P.corootSpan ℤ = ⊤) (σ : p.pinnedAut) :
    (M.pinnedAutEquivMatrixSymmetryGroup h σ : Equiv.Perm b.support) =
      b.basedAutSupportPerm (M.pinnedAutHom σ) := by
  have := M.finite_index
  rw [pinnedAutEquivMatrixSymmetryGroup, MulEquiv.trans_apply, pinnedAutEquiv_apply,
    coe_basedAutEquivMatrixSymmetryGroup_apply]

end PinnedAut

section IsAlgClosed

variable [IsAlgClosed k]

include M N in
/-- Isomorphic groups have the same Cartan matrix, because all pinnings of a group are conjugate. -/
theorem exists_supportEquiv_of_iso (f : H ≅ L) :
    ∃ e : b.support ≃ c.support, ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j := by
  classical
  obtain ⟨x, φ, h⟩ := Pinning.exists_comapOfIso_innerAut_eq_reindex p (q.comapOfIso f)
  rw [Pinning.comapOfIso_comapOfIso] at h
  obtain ⟨g, rfl, -⟩ := M.exists_equiv_map_eq_of_pinning_comapOfIso_eq_reindex N h
  exact ⟨b.supportMapEquiv g, b.cartanMatrix_apply_eq_of_indexEquiv_eq _ g fun i ↦
    (supportMapEquiv_apply_coe ..).symm⟩

include M N in
/-- **Classification of adjoint groups.** Over an algebraically closed field of characteristic zero,
two reductive groups with trivial centre are isomorphic exactly when their Cartan matrices agree up
to a bijection of the simple roots. -/
theorem nonempty_iso_iff_of_centerDefiningIdeal_eq_augmentation
    (hH : CommHopfAlgCat.centerDefiningIdeal H = HopfIdeal.augmentation k H)
    (hL : CommHopfAlgCat.centerDefiningIdeal L = HopfIdeal.augmentation k L) :
    Nonempty (H ≅ L) ↔
      ∃ e : b.support ≃ c.support, ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j :=
  ⟨fun ⟨f⟩ ↦ M.exists_supportEquiv_of_iso N f, fun ⟨e, he⟩ ↦
    ⟨(M.existsUnique_isPinnedIso_of_centerDefiningIdeal_eq_augmentation N hH hL e he).choose⟩⟩

include M N in
/-- **Classification of groups whose coroots span the cocharacters**, as for simply connected
groups. Over an algebraically closed field of characteristic zero, two such groups are isomorphic
exactly when their Cartan matrices agree up to a bijection of the simple roots. -/
theorem nonempty_iso_iff_of_corootSpan_eq_top (hP : P.corootSpan ℤ = ⊤)
    (hQ : Q.corootSpan ℤ = ⊤) :
    Nonempty (H ≅ L) ↔
      ∃ e : b.support ≃ c.support, ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j :=
  ⟨fun ⟨f⟩ ↦ M.exists_supportEquiv_of_iso N f, fun ⟨e, he⟩ ↦
    ⟨(M.existsUnique_isPinnedIso_of_corootSpan_eq_top N hP hQ e he).choose⟩⟩

/-- **The outer automorphisms are the symmetries of the Cartan matrix**, over an algebraically
closed field of characteristic zero, if the roots span the characters of the torus or the coroots
span the cocharacters. -/
noncomputable def outerAutEquivMatrixSymmetryGroup
    (h : P.rootSpan ℤ = ⊤ ∨ P.corootSpan ℤ = ⊤) :
    Aut H ⧸ H.innerAut.range ≃* matrixSymmetryGroup b.cartanMatrix :=
  p.outerAutEquivPinnedAut.trans (M.pinnedAutEquivMatrixSymmetryGroup h)

/-- The symmetry of the Cartan matrix attached to the class of a pinned automorphism is its
permutation of the simple roots. -/
@[simp]
theorem coe_outerAutEquivMatrixSymmetryGroup_mk_coe
    (h : P.rootSpan ℤ = ⊤ ∨ P.corootSpan ℤ = ⊤) (σ : p.pinnedAut) :
    (M.outerAutEquivMatrixSymmetryGroup h (QuotientGroup.mk (σ : Aut H)) : Equiv.Perm b.support) =
      b.basedAutSupportPerm (M.pinnedAutHom σ) := by
  rw [outerAutEquivMatrixSymmetryGroup, MulEquiv.trans_apply, Pinning.outerAutEquivPinnedAut_mk_coe,
    coe_pinnedAutEquivMatrixSymmetryGroup_apply]

end IsAlgClosed

end TauCeti.SplitMaximalTorus.RootModel
