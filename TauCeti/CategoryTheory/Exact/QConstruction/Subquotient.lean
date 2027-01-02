/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
public import TauCeti.CategoryTheory.Exact.QConstruction.Functor
public import TauCeti.CategoryTheory.Subobject.Functor
import TauCeti.CategoryTheory.Exact.QConstruction.Opposite

/-!
# Subquotients and the Q-construction of an abelian category

Let `A` be an abelian category, with its canonical exact structure. A Q-morphism `N ⟶ M` is
represented by a span `N ↞ Z ↣ M` of an epimorphism and a monomorphism, that is, by a subobject `Z`
of `M`, a smaller subobject `B`, and an isomorphism of `Z / B` with `N`. So the Q-morphisms `N ⟶ M`
are the presentations of `N` as a subquotient of `M`, in the sense of
`TauCeti.SubquotientPresentation`, and their composition is the composition of presentations. A
Q-morphism into `M` factors through another one exactly when its two subobjects lie between those
of the other one, and then the factorization is unique. The two differ by an isomorphism of their
sources exactly when they have the same two subobjects.

An exact functor `F` sends the Q-morphism given by two subobjects `B ≤ Z` of `M` to the one given by
the images of `B` and `Z` under `F`.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.ofSubquotientPresentation`: the Q-morphism of a presentation
  of a subquotient.
* `TauCeti.ExactStructure.QConstruction.subquotientPresentationEquiv`: the bijection between
  presentations of `N` as a subquotient of `M` and Q-morphisms `N ⟶ M`.

## Main results

* `TauCeti.ExactStructure.QConstruction.ofSubquotientPresentation_trans`: composition of
  presentations is composition of Q-morphisms.
* `TauCeti.ExactStructure.QConstruction.existsUnique_comp_ofSubquotientPresentation_eq` and
  `TauCeti.ExactStructure.QConstruction.exists_comp_ofSubquotientPresentation_eq_iff`:
  factorizations of Q-morphisms correspond to inclusions of subobjects.
* `TauCeti.ExactStructure.QConstruction.exists_iso_hom_comp_eq_iff`: two Q-morphisms into `M` differ
  by an isomorphism of their sources exactly when they have the same subobjects.
* `TauCeti.ExactStructure.QConstruction.subquotientPresentationEquiv_symm_map_B` and
  `TauCeti.ExactStructure.QConstruction.subquotientPresentationEquiv_symm_map_Z`: the subobjects of
  the image of a Q-morphism under an exact functor.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2 and §5, proof of Theorem 4.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Devissage Theorem 4.1.
-/

public section

open CategoryTheory Limits

universe v v' u u'

namespace TauCeti.ExactStructure.QConstruction

variable {A : Type u} [Category.{v} A] [Abelian A] {K M N N' : A}

/-- The Q-morphism `N ⟶ M` of a presentation of `N` as a subquotient `Z / B` of `M`: it is
represented by the span `N ↞ Z ↣ M`. -/
noncomputable def ofSubquotientPresentation (S : SubquotientPresentation M N) :
    mk (abelian A) N ⟶ mk (abelian A) M :=
  homMk S.π ((abelian_isDeflation_iff _).2 inferInstance) S.Z.arrow
    ((abelian_isInflation_iff _).2 inferInstance)

/-- The span defining the Q-morphism of a subquotient presentation. -/
theorem ofSubquotientPresentation_def (S : SubquotientPresentation M N) :
    ofSubquotientPresentation S = homMk S.π ((abelian_isDeflation_iff _).2 inferInstance)
      S.Z.arrow ((abelian_isInflation_iff _).2 inferInstance) :=
  (rfl)

/-- The identity presentation gives the identity Q-morphism. -/
@[simp]
theorem ofSubquotientPresentation_refl :
    ofSubquotientPresentation (.refl M) = 𝟙 (mk (abelian A) M) := by
  have : IsIso (SubquotientPresentation.refl M).Z.arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 SubquotientPresentation.refl_Z
  simp [ofSubquotientPresentation_def]

/-- The presentation of the source of a monomorphism `i` gives the Q-morphism of the inflation
`i`. -/
@[simp]
theorem ofSubquotientPresentation_ofMono (i : N ⟶ M) [Mono i] :
    ofSubquotientPresentation (.ofMono i) =
      ofInflation i ((abelian_isInflation_iff i).2 inferInstance) := by
  have : IsIso (SubquotientPresentation.ofMono i).π :=
    have := mono_of_mono_fac (SubquotientPresentation.π_ofMono_comp i)
    isIso_of_mono_of_epi _
  rw [ofSubquotientPresentation_def, ← homMk_id_left ((abelian A).isDeflation_id N),
    homMk_eq_homMk_iff]
  exact ⟨asIso (SubquotientPresentation.ofMono i).π, by simp, by simp⟩

/-- The presentation of the target of an epimorphism `p` gives the reversed Q-morphism of the
deflation `p`. -/
@[simp]
theorem ofSubquotientPresentation_ofEpiTop (p : M ⟶ N) [Epi p] :
    ofSubquotientPresentation (.ofEpiTop p) =
      ofDeflation p ((abelian_isDeflation_iff p).2 inferInstance) := by
  have : IsIso (SubquotientPresentation.ofEpiTop p).Z.arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 (SubquotientPresentation.ofEpiTop_Z p)
  rw [ofSubquotientPresentation_def, ← homMk_id_right p _ ((abelian A).isInflation_id M),
    homMk_eq_homMk_iff]
  exact ⟨asIso (SubquotientPresentation.ofEpiTop p).Z.arrow, by simp, by simp⟩

/-- Composing subquotient presentations is composing their Q-morphisms. -/
@[simp]
theorem ofSubquotientPresentation_trans (P : SubquotientPresentation M N)
    (Q : SubquotientPresentation N K) :
    ofSubquotientPresentation (P.trans Q) =
      ofSubquotientPresentation Q ≫ ofSubquotientPresentation P := by
  rw [ofSubquotientPresentation_def Q, ofSubquotientPresentation_def P,
    homMk_comp_homMk _ _ _ _ (P.isPullback_preimageπ Q.Z)]
  rw [ofSubquotientPresentation_def, homMk_eq_homMk_iff]
  exact ⟨Subobject.isoOfEq _ _ (P.trans_Z Q), (P.π_trans' Q).symm, by simp⟩

/-- Transporting a presentation of `N` along an isomorphism `e : N ≅ N'` precomposes its Q-morphism
with that of the inverse of `e`. -/
@[simp]
theorem ofSubquotientPresentation_mapIso (S : SubquotientPresentation M N) (e : N ≅ N') :
    ofSubquotientPresentation (S.mapIso e) = (ofIso e).inv ≫ ofSubquotientPresentation S := by
  rw [← ofDeflation_hom, ofSubquotientPresentation_def S, ofDeflation_comp_homMk,
    ofSubquotientPresentation_def, homMk_eq_homMk_iff]
  exact ⟨Subobject.isoOfEq _ _ (S.mapIso_Z e), (S.π_mapIso' e).symm, by simp⟩

/-- **The morphisms of the Q-construction of an abelian category.** The Q-morphisms `N ⟶ M` are the
presentations of `N` as a subquotient of `M`. -/
theorem ofSubquotientPresentation_bijective :
    Function.Bijective (ofSubquotientPresentation (M := M) (N := N)) := by
  refine ⟨fun S S' h ↦ ?_, fun f ↦ ?_⟩
  · rw [ofSubquotientPresentation_def, ofSubquotientPresentation_def, homMk_eq_homMk_iff] at h
    obtain ⟨e, hπ, hZ⟩ := h
    have hZ' : S.Z = S'.Z := Subobject.eq_of_comm e hZ
    refine SubquotientPresentation.ext hZ' ?_
    rw [← hπ, (cancel_mono S'.Z.arrow).1 (hZ.trans (Subobject.ofLE_arrow hZ'.le).symm)]
  · obtain ⟨L, p, hp, i, hi, rfl⟩ := homMk_surjective f
    have := (abelian_isDeflation_iff p).1 hp
    have := (abelian_isInflation_iff i).1 hi
    exact ⟨(SubquotientPresentation.ofMono i).trans (.ofEpiTop p), by
      simp [ofSubquotientPresentation_trans]⟩

/-- The presentations of `N` as a subquotient of `M` are the Q-morphisms `N ⟶ M`. -/
noncomputable def subquotientPresentationEquiv (M N : A) :
    SubquotientPresentation M N ≃ (mk (abelian A) N ⟶ mk (abelian A) M) :=
  .ofBijective _ ofSubquotientPresentation_bijective

/-- The bijection between presentations and Q-morphisms sends a presentation to its Q-morphism. -/
@[simp]
theorem subquotientPresentationEquiv_apply (S : SubquotientPresentation M N) :
    subquotientPresentationEquiv M N S = ofSubquotientPresentation S :=
  (rfl)

/-- The presentation attached to the Q-morphism of a presentation is that presentation. -/
@[simp]
theorem subquotientPresentationEquiv_symm_ofSubquotientPresentation
    (S : SubquotientPresentation M N) :
    (subquotientPresentationEquiv M N).symm (ofSubquotientPresentation S) = S :=
  (Equiv.symm_apply_eq _).2 (subquotientPresentationEquiv_apply S).symm

/-- The presentation attached to the Q-morphism of a span `N ↞ L ↣ M` is the one by the image of `L`
in `M` and the image of the kernel of `L ↠ N`. -/
@[simp]
theorem subquotientPresentationEquiv_symm_homMk {L : A} (p : L ⟶ N)
    (hp : (abelian A).IsDeflation p) (i : L ⟶ M) (hi : (abelian A).IsInflation i) :
    (subquotientPresentationEquiv M N).symm (homMk p hp i hi) =
      haveI := (abelian_isDeflation_iff p).1 hp
      haveI := (abelian_isInflation_iff i).1 hi
      (SubquotientPresentation.ofMono i).trans (.ofEpiTop p) :=
  (Equiv.symm_apply_eq _).2 (by simp)

/-- The Q-morphism of the presentation attached to a Q-morphism is that Q-morphism. -/
@[simp]
theorem ofSubquotientPresentation_subquotientPresentationEquiv_symm
    (f : mk (abelian A) N ⟶ mk (abelian A) M) :
    ofSubquotientPresentation ((subquotientPresentationEquiv M N).symm f) = f :=
  (subquotientPresentationEquiv_apply _).symm.trans (Equiv.apply_symm_apply _ f)

/-- If the subobjects of `M` presenting `N` lie between those presenting `N'`, then the Q-morphism
`N ⟶ M` factors uniquely through the Q-morphism `N' ⟶ M`. -/
theorem existsUnique_comp_ofSubquotientPresentation_eq (S : SubquotientPresentation M N)
    (S' : SubquotientPresentation M N') (hB : S'.B ≤ S.B) (hZ : S.Z ≤ S'.Z) :
    ∃! h, h ≫ ofSubquotientPresentation S' = ofSubquotientPresentation S := by
  obtain ⟨Q, rfl⟩ := (S'.existsUnique_trans_eq S hB hZ).exists
  -- The factorization is unique because Q-morphisms are monomorphisms.
  exact ⟨ofSubquotientPresentation Q, (ofSubquotientPresentation_trans S' Q).symm,
    fun h hh ↦ (cancel_mono _).1 (hh.trans (ofSubquotientPresentation_trans S' Q))⟩

/-- The Q-morphism `N ⟶ M` of `S` factors through the Q-morphism `N' ⟶ M` of `S'` exactly when the
subobjects of `M` presenting `N` lie between those presenting `N'`. -/
theorem exists_comp_ofSubquotientPresentation_eq_iff {S : SubquotientPresentation M N}
    {S' : SubquotientPresentation M N'} :
    (∃ h, h ≫ ofSubquotientPresentation S' = ofSubquotientPresentation S) ↔
      S'.B ≤ S.B ∧ S.Z ≤ S'.Z := by
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨hB, hZ⟩ ↦
    (existsUnique_comp_ofSubquotientPresentation_eq S S' hB hZ).exists⟩
  obtain ⟨Q, rfl⟩ := ofSubquotientPresentation_bijective.2 h
  obtain rfl := ofSubquotientPresentation_bijective.1
    ((ofSubquotientPresentation_trans S' Q).trans hh)
  exact ⟨S'.B_le_preimage Q.B, S'.trans_Z_le Q⟩

/-- Two Q-morphisms `f : N ⟶ M` and `f' : N' ⟶ M` differ by an isomorphism `N ≅ N'` of `Q(A)`
exactly when `N` and `N'` are presented by the same subobjects of `M`. -/
theorem exists_iso_hom_comp_eq_iff {f : mk (abelian A) N ⟶ mk (abelian A) M}
    {f' : mk (abelian A) N' ⟶ mk (abelian A) M} :
    (∃ e : mk (abelian A) N ≅ mk (abelian A) N', e.hom ≫ f' = f) ↔
      ((subquotientPresentationEquiv M N).symm f).B =
          ((subquotientPresentationEquiv M N').symm f').B ∧
        ((subquotientPresentationEquiv M N).symm f).Z =
          ((subquotientPresentationEquiv M N').symm f').Z := by
  obtain ⟨S, rfl⟩ := ofSubquotientPresentation_bijective.2 f
  obtain ⟨S', rfl⟩ := ofSubquotientPresentation_bijective.2 f'
  rw [subquotientPresentationEquiv_symm_ofSubquotientPresentation,
    subquotientPresentationEquiv_symm_ofSubquotientPresentation]
  refine ⟨fun ⟨e, h⟩ ↦ ?_, fun ⟨hB, hZ⟩ ↦ ⟨ofIso (S.isoOfEq S' hB hZ), ?_⟩⟩
  · have h₁ := exists_comp_ofSubquotientPresentation_eq_iff.1 ⟨e.hom, h⟩
    have h₂ := exists_comp_ofSubquotientPresentation_eq_iff.1 ⟨e.inv, (Iso.inv_comp_eq e).2 h.symm⟩
    exact ⟨le_antisymm h₂.1 h₁.1, le_antisymm h₁.2 h₂.2⟩
  · rw [← Iso.eq_inv_comp, ← ofSubquotientPresentation_mapIso, S.mapIso_isoOfEq S' hB hZ]

section Map

variable {D : Type u'} [Category.{v'} D] [Abelian D] {F : A ⥤ D} [F.Additive]
  (hF : (abelian A).IsConflationExact (abelian D) F) [F.PreservesMonomorphisms]

/-- The presentation attached to the image under `F` of the Q-morphism of a presentation `S`, whose
span is the image of that of `S`. -/
private theorem subquotientPresentationEquiv_symm_map_ofSubquotientPresentation
    [F.PreservesEpimorphisms] (S : SubquotientPresentation M N) :
    (subquotientPresentationEquiv (F.obj M) (F.obj N)).symm
        ((map hF).map (ofSubquotientPresentation S)) =
      (SubquotientPresentation.ofMono (F.map S.Z.arrow)).trans (.ofEpiTop (F.map S.π)) := by
  rw [ofSubquotientPresentation_def]
  exact (congrArg _ (map_map_homMk hF _ _ _ _)).trans
    (subquotientPresentationEquiv_symm_homMk _ _ _ _)

/-- An exact functor `F` sends the smaller subobject of `M` presenting the source of a Q-morphism
`f : N ⟶ M` to the smaller subobject of `F M` presenting the source of the image of `f`. -/
@[simp]
theorem subquotientPresentationEquiv_symm_map_B (f : mk (abelian A) N ⟶ mk (abelian A) M) :
    ((subquotientPresentationEquiv (F.obj M) (F.obj N)).symm ((map hF).map f)).B =
      F.mapSubobject M ((subquotientPresentationEquiv M N).symm f).B := by
  obtain ⟨_, _⟩ := (isConflationExact_abelian_iff F).1 hF
  obtain ⟨S, rfl⟩ := ofSubquotientPresentation_bijective.2 f
  rw [subquotientPresentationEquiv_symm_map_ofSubquotientPresentation hF,
    SubquotientPresentation.trans_B, SubquotientPresentation.ofEpiTop_B,
    SubquotientPresentation.preimage_ofMono, ← F.mapSubobject_kernelSubobject,
    ← F.mapSubobject_map, S.kernelSubobject_π, Subobject.map_pullback_arrow_of_le S.le,
    subquotientPresentationEquiv_symm_ofSubquotientPresentation]

/-- An exact functor `F` sends the larger subobject of `M` presenting the source of a Q-morphism
`f : N ⟶ M` to the larger subobject of `F M` presenting the source of the image of `f`. -/
@[simp]
theorem subquotientPresentationEquiv_symm_map_Z (f : mk (abelian A) N ⟶ mk (abelian A) M) :
    ((subquotientPresentationEquiv (F.obj M) (F.obj N)).symm ((map hF).map f)).Z =
      F.mapSubobject M ((subquotientPresentationEquiv M N).symm f).Z := by
  obtain ⟨_, _⟩ := (isConflationExact_abelian_iff F).1 hF
  obtain ⟨S, rfl⟩ := ofSubquotientPresentation_bijective.2 f
  rw [subquotientPresentationEquiv_symm_map_ofSubquotientPresentation hF,
    SubquotientPresentation.trans_Z, SubquotientPresentation.ofEpiTop_Z,
    SubquotientPresentation.preimage_top, SubquotientPresentation.ofMono_Z, ← F.mapSubobject_apply,
    subquotientPresentationEquiv_symm_ofSubquotientPresentation]

end Map

end TauCeti.ExactStructure.QConstruction
