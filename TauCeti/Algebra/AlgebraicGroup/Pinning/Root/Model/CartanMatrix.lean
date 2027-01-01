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
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Center
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.SimpleRoots

/-!
# Cartan matrices and pinned isomorphisms of split semisimple groups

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

Up to a bijection of the simple roots, the Cartan matrix of a split reductive group depends only on
the group over the algebraic closure, and not on the torus and the base, in every characteristic. So
two groups with trivial centre are isomorphic exactly when their Cartan matrices agree up to a
bijection of the simple roots, and the same holds for two groups whose coroots span the
cocharacters. In general the Cartan matrix does not determine the group: those of `SL₂` and `PGL₂`
are equal. Over an algebraically closed field, the group of outer automorphisms of a group of one of
the two extreme cases is the symmetry group of its Cartan matrix.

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
* `TauCeti.SplitMaximalTorus.RootModel.exists_supportEquiv_of_baseChange_iso`: the Cartan matrices
  of two reductive groups which are isomorphic over the algebraic closure agree up to a bijection of
  the simple roots, over any field.
* `TauCeti.SplitMaximalTorus.RootModel.nonempty_iso_iff_of_centerDefiningIdeal_eq_augmentation` and
  `TauCeti.SplitMaximalTorus.RootModel.nonempty_iso_iff_of_corootSpan_eq_top`: two groups
  with trivial centre, or two groups whose coroots span the cocharacters, are isomorphic exactly
  when their Cartan matrices agree up to a bijection of the simple roots.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorems 23.25 and 23.58.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and Proposition 7.1.6.
-/

public section

open CategoryTheory Module RootPairing.Base

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {k : Type u} [Field k] {H L : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.FiniteType k L] {r s : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {Q : RootDatum ι' X' Y'} {c : Q.Base}

section SupportEquiv

variable {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} {T' : SplitMaximalTorus k L s}
  {B' : HopfIdeal k L}

/-- The based root datum of a root model is that of an absolute root datum of the group. -/
private theorem exists_absoluteRootData (M : T.RootModel B b)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    ∃ (D : AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k H) ι (ULift.{u} (Fin r) →₀ ℤ)
      (Dual ℤ (ULift.{u} (Fin r) →₀ ℤ))) (g : P.Equiv D.rootDatum), b.map g = D.base := by
  let g := P.equivMapDual (.refl ι) M.characterEquiv
  refine ⟨.ofSplit hH T (P.mapDual (.refl ι) M.characterEquiv) (b.map g) ?_ fun i _ ↦ ?_, g, ?_⟩
  · simpa using M.range_root_eq
  · refine ⟨_, (M.weylGroupEquiv.symm (RootPairing.weylGroup.ofIdx P i)).property, fun x ↦ ?_⟩
    obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
    have h := g.weightEquiv_reflection i x
    rw [RootPairing.equivMapDual_weightEquiv, RootPairing.equivMapDual_indexEquiv,
      Equiv.refl_apply] at h
    refine (M.weylGroupEquiv_symm_apply _ x).trans ?_
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]
    exact congrArg Multiplicative.ofAdd h
  · exact (AbsoluteRootData.base_ofSplit ..).symm

/-- **The Cartan matrix of a split reductive group does not depend on choices.** If two reductive
groups over a field are isomorphic over the algebraic closure, then the Cartan matrices given by
root models on any split maximal tori agree up to a bijection of the simple roots. -/
theorem exists_supportEquiv_of_baseChange_iso (M : T.RootModel B b) (N : T'.RootModel B' c)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) L) :
    ∃ e : b.support ≃ c.support, ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j := by
  classical
  have hL : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k L) :=
    .of_baseChange ((reductiveCommHopfAlgProperty (AlgebraicClosure k)).prop_of_iso
      (ObjectProperty.isoMk _ f) hH.baseChange)
  obtain ⟨D, g, hg⟩ := M.exists_absoluteRootData hH
  obtain ⟨D', g', hg'⟩ := N.exists_absoluteRootData hL
  obtain ⟨F, -, hF⟩ := (D.existsUnique_isConjugation_map_base_eq D' f.symm).exists
  obtain ⟨φ, rfl⟩ : ∃ φ : P.Equiv Q, b.map φ = c :=
    ⟨.comp (.symm _ _ g') (.comp F g), by
      rw [RootPairing.Base.map_comp, RootPairing.Base.map_comp, hg, hF, ← hg', map_symm_map]⟩
  exact ⟨b.supportMapEquiv φ, b.cartanMatrixIn_apply_eq_of_indexEquiv_eq ℤ _ φ.toHom
    fun i ↦ (b.supportMapEquiv_apply_coe φ i).symm⟩

end SupportEquiv

variable [CharZero k] [Algebra.Smooth k H] [Algebra.Smooth k L] {p : Pinning k H r}
  (M : p.torus.RootModel p.borel b)

section Isomorphism

variable {q : Pinning k L r} (N : q.torus.RootModel q.borel c)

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
      ((M.centerDefiningIdeal_eq_augmentation_iff_of_reductive
        p.reductive.reductiveCommHopfAlgProperty).mp hH)
      ((N.centerDefiningIdeal_eq_augmentation_iff_of_reductive
        q.reductive.reductiveCommHopfAlgProperty).mp hL) e he)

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
cocharacters. By `centerDefiningIdeal_eq_augmentation_iff_of_reductive` the first condition says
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

/-- The pinned automorphism attached to a symmetry of the Cartan matrix permutes the simple roots by
that symmetry. -/
@[simp]
theorem basedAutSupportPerm_pinnedAutHom_pinnedAutEquivMatrixSymmetryGroup_symm
    (h : P.rootSpan ℤ = ⊤ ∨ P.corootSpan ℤ = ⊤) (σ : matrixSymmetryGroup b.cartanMatrix) :
    b.basedAutSupportPerm (M.pinnedAutHom ((M.pinnedAutEquivMatrixSymmetryGroup h).symm σ)) =
      σ := by
  rw [← coe_pinnedAutEquivMatrixSymmetryGroup_apply M h, MulEquiv.apply_symm_apply]

end PinnedAut

section Classification

variable {q : Pinning k L s} (N : q.torus.RootModel q.borel c)

include M N in
/-- If all bijections of the simple roots which preserve the Cartan matrix extend to isomorphisms of
root data, the groups are classified by their Cartan matrices. -/
private theorem nonempty_iso_iff_of_exists_equiv
    (h : ∀ e : b.support ≃ c.support, (∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j) →
      ∃ g : P.Equiv Q, ∀ i : b.support, g.indexEquiv i = e i) :
    Nonempty (H ≅ L) ↔
      ∃ e : b.support ≃ c.support, ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j := by
  refine ⟨fun ⟨f⟩ ↦ M.exists_supportEquiv_of_baseChange_iso N
    p.reductive.reductiveCommHopfAlgProperty (CommHopfAlgCat.baseChangeFunctor.mapIso f),
    fun ⟨e, he⟩ ↦ ?_⟩
  obtain ⟨g, hg⟩ := h e he
  obtain rfl : r = s := by rw [← M.finrank_eq, ← N.finrank_eq, g.weightEquiv.finrank_eq]
  obtain ⟨f, -⟩ := M.existsUnique_pinning_comapOfIso_eq_reindex N g
    (map_eq_of_indexEquiv_apply e hg)
  exact ⟨f⟩

include M N in
/-- **Classification of adjoint groups.** Over a field of characteristic zero, two split reductive
groups with trivial centre are isomorphic exactly when their Cartan matrices agree up to a bijection
of the simple roots. -/
theorem nonempty_iso_iff_of_centerDefiningIdeal_eq_augmentation
    (hH : CommHopfAlgCat.centerDefiningIdeal H = HopfIdeal.augmentation k H)
    (hL : CommHopfAlgCat.centerDefiningIdeal L = HopfIdeal.augmentation k L) :
    Nonempty (H ≅ L) ↔
      ∃ e : b.support ≃ c.support, ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j :=
  have := M.finite_index
  have := N.finite_index
  M.nonempty_iso_iff_of_exists_equiv N fun e he ↦
    (b.existsUnique_equiv_of_rootSpan_eq_top c
      ((M.centerDefiningIdeal_eq_augmentation_iff_of_reductive
        p.reductive.reductiveCommHopfAlgProperty).mp hH)
      ((N.centerDefiningIdeal_eq_augmentation_iff_of_reductive
        q.reductive.reductiveCommHopfAlgProperty).mp hL) e he).exists

include M N in
/-- **Classification of groups whose coroots span the cocharacters**, as for simply connected
groups. Over a field of characteristic zero, two split reductive groups of this kind are isomorphic
exactly when their Cartan matrices agree up to a bijection of the simple roots. -/
theorem nonempty_iso_iff_of_corootSpan_eq_top (hP : P.corootSpan ℤ = ⊤)
    (hQ : Q.corootSpan ℤ = ⊤) :
    Nonempty (H ≅ L) ↔
      ∃ e : b.support ≃ c.support, ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j :=
  have := M.finite_index
  have := N.finite_index
  M.nonempty_iso_iff_of_exists_equiv N fun e he ↦
    (b.existsUnique_equiv_of_corootSpan_eq_top c hP hQ e he).exists

end Classification

section OuterAut

variable [IsAlgClosed k]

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

/-- The outer automorphism attached to a symmetry of the Cartan matrix is the class of the pinned
automorphism attached to it. -/
@[simp]
theorem outerAutEquivMatrixSymmetryGroup_symm_apply
    (h : P.rootSpan ℤ = ⊤ ∨ P.corootSpan ℤ = ⊤) (σ : matrixSymmetryGroup b.cartanMatrix) :
    (M.outerAutEquivMatrixSymmetryGroup h).symm σ =
      QuotientGroup.mk ((M.pinnedAutEquivMatrixSymmetryGroup h).symm σ : Aut H) := by
  rw [outerAutEquivMatrixSymmetryGroup, MulEquiv.symm_trans_apply,
    Pinning.outerAutEquivPinnedAut_symm_apply]

end OuterAut

end TauCeti.SplitMaximalTorus.RootModel
