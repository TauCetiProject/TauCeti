/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
public import TauCeti.CategoryTheory.Exact.QConstruction.Functor

/-!
# Subquotients and the Q-construction of an abelian category

Let `A` be an abelian category, with its canonical exact structure. A Q-morphism `N ⟶ M` is
represented by a span `N ↞ Z ↣ M` of an epimorphism and a monomorphism, that is, by a subobject `Z`
of `M`, a smaller subobject `B`, and an isomorphism of `Z / B` with `N`. So the Q-morphisms `N ⟶ M`
are the presentations of `N` as a subquotient of `M`, in the sense of
`TauCeti.SubquotientPresentation`, and their composition is the composition of presentations. A
Q-morphism into `M` factors through another one exactly when its two subobjects lie between those
of the other one, and then the factorization is unique.

Let `F : B ⥤ A` be a fully faithful exact functor of abelian categories whose essential image is
closed under subobjects. Then the middle term of a Q-morphism `F X ⟶ F Y` lies in the essential
image, so the functor `Q(B) ⥤ Q(A)` induced by `F` is full. It is faithful by
`TauCeti.ExactStructure.QConstruction.faithful_map`.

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
* `TauCeti.ExactStructure.QConstruction.full_map_of_isClosedUnderSubobjects`: the functor
  `Q(B) ⥤ Q(A)` induced by `F` is full.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2 and §5, proof of Theorem 4.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Devissage Theorem 4.1.
-/

public section

open CategoryTheory Limits ObjectProperty

universe v v' u u'

namespace TauCeti.ExactStructure.QConstruction

section Hom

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
  have : IsIso (SubquotientPresentation.refl M).Z.arrow := by
    rw [SubquotientPresentation.refl_Z]
    infer_instance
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
  have : IsIso (SubquotientPresentation.ofEpiTop p).Z.arrow := by
    rw [SubquotientPresentation.ofEpiTop_Z]
    infer_instance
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
  exact homMk_eq_homMk_iff.2 ⟨Iso.refl _,
    (Category.id_comp _).trans (SubquotientPresentation.π_trans P Q).symm,
    (Category.id_comp _).trans (Subobject.ofLE_arrow _)⟩

/-- Transporting a presentation of `N` along an isomorphism `e : N ≅ N'` precomposes its Q-morphism
with that of the inverse of `e`. -/
@[simp]
theorem ofSubquotientPresentation_mapIso (S : SubquotientPresentation M N) (e : N ≅ N') :
    ofSubquotientPresentation (S.mapIso e) = (ofIso e).inv ≫ ofSubquotientPresentation S := by
  have he : (ofIso e : mk (abelian A) N ≅ mk (abelian A) N').inv =
      ofDeflation e.hom ((abelian A).isDeflation_of_isIso _) := by
    rw [ofIso_inv, ← homMk_id_left ((abelian A).isDeflation_id N'),
      ← homMk_id_right _ _ ((abelian A).isInflation_id N), homMk_eq_homMk_iff]
    exact ⟨e.symm, by simp, by simp⟩
  rw [he, ofSubquotientPresentation_def S, ofDeflation_comp_homMk, ofSubquotientPresentation_def,
    homMk_eq_homMk_iff]
  exact ⟨Subobject.isoOfEq _ _ (S.mapIso_Z e), (S.π_mapIso' e).symm, Subobject.ofLE_arrow _⟩

/-- **The morphisms of the Q-construction of an abelian category.** The Q-morphisms `N ⟶ M` are the
presentations of `N` as a subquotient of `M`. -/
theorem ofSubquotientPresentation_bijective :
    Function.Bijective (ofSubquotientPresentation (M := M) (N := N)) := by
  refine ⟨fun S S' h ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨e, hπ, hZ⟩ := homMk_eq_homMk_iff.1 h
    have hZ' : S.Z = S'.Z := le_antisymm (Subobject.le_of_comm e.hom hZ)
      (Subobject.le_of_comm e.inv (by rw [← hZ, e.inv_hom_id_assoc]))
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
  (subquotientPresentationEquiv M N).symm_apply_apply S

/-- The presentation attached to the Q-morphism of a span `N ↞ L ↣ M` is the one by the image of `L`
in `M` and the image of the kernel of `L ↠ N`. -/
@[simp]
theorem subquotientPresentationEquiv_symm_homMk {L : A} (p : L ⟶ N) [Epi p]
    (hp : (abelian A).IsDeflation p) (i : L ⟶ M) [Mono i] (hi : (abelian A).IsInflation i) :
    (subquotientPresentationEquiv M N).symm (homMk p hp i hi) =
      (SubquotientPresentation.ofMono i).trans (.ofEpiTop p) :=
  (Equiv.symm_apply_eq _).2 (by simp)

/-- The Q-morphism of the presentation attached to a Q-morphism is that Q-morphism. -/
@[simp]
theorem ofSubquotientPresentation_subquotientPresentationEquiv_symm
    (f : mk (abelian A) N ⟶ mk (abelian A) M) :
    ofSubquotientPresentation ((subquotientPresentationEquiv M N).symm f) = f :=
  (subquotientPresentationEquiv M N).apply_symm_apply f

/-- If the subobjects of `M` presenting `N` lie between those presenting `N'`, then the Q-morphism
`N ⟶ M` factors uniquely through the Q-morphism `N' ⟶ M`. -/
theorem existsUnique_comp_ofSubquotientPresentation_eq (S : SubquotientPresentation M N)
    (S' : SubquotientPresentation M N') (hB : S'.B ≤ S.B) (hZ : S.Z ≤ S'.Z) :
    ∃! h, h ≫ ofSubquotientPresentation S' = ofSubquotientPresentation S := by
  obtain ⟨Q, hQ, huniq⟩ := S'.existsUnique_trans_eq S hB hZ
  refine ⟨ofSubquotientPresentation Q, by simp [← ofSubquotientPresentation_trans, hQ],
    fun h hh ↦ ?_⟩
  obtain ⟨Q', rfl⟩ := ofSubquotientPresentation_bijective.2 h
  rw [huniq Q' (ofSubquotientPresentation_bijective.1
    ((ofSubquotientPresentation_trans S' Q').trans hh))]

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

end Hom

section Map

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  {F : B ⥤ A} [F.Additive]

/-- A fully faithful exact functor between abelian categories whose essential image is closed under
subobjects induces a full functor on Q-constructions. -/
instance full_map_of_isClosedUnderSubobjects (hF : (abelian B).IsConflationExact (abelian A) F)
    [F.Full] [F.Faithful] [F.essImage.IsClosedUnderSubobjects] : (map hF).Full where
  map_surjective {X Y} f := by
    obtain ⟨X, rfl⟩ := mk_surjective _ X
    obtain ⟨Y, rfl⟩ := mk_surjective _ Y
    obtain ⟨L, p, hp, i, hi, rfl⟩ := homMk_surjective (X := F.obj X) (Y := F.obj Y) f
    have := (abelian_isDeflation_iff p).1 hp
    have := (abelian_isInflation_iff i).1 hi
    obtain ⟨Z, ⟨e⟩⟩ := F.essImage.prop_of_mono i (F.obj_mem_essImage Y)
    have hp : Epi (F.preimage (e.hom ≫ p)) := F.epi_of_epi_map (by simpa using epi_comp e.hom p)
    have hi : Mono (F.preimage (e.hom ≫ i)) := F.mono_of_mono_map (by simpa using mono_comp e.hom i)
    refine ⟨homMk _ ((abelian_isDeflation_iff _).2 hp) _ ((abelian_isInflation_iff _).2 hi), ?_⟩
    rw [map_map_homMk]
    exact homMk_eq_homMk_iff.2 ⟨e, by simp, by simp⟩

end Map

end TauCeti.ExactStructure.QConstruction
