/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Subobject.Layer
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
closed under subobjects. For an object `M` of `A`, consider the category of the objects `Y` of
`Q(B)` with a Q-morphism `F Y ⟶ M`. By the above, it is equivalent to the partially ordered set of
layers of `M` whose quotient lies in the essential image of `F`. This is the category to which
Quillen applies his Theorem A in the proof of the dévissage theorem.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.ofSubquotientPresentation`: the Q-morphism of a presentation
  of a subquotient.
* `TauCeti.ExactStructure.QConstruction.subquotientPresentationEquiv`: the bijection between
  presentations of `N` as a subquotient of `M` and Q-morphisms `N ⟶ M`.
* `TauCeti.ExactStructure.QConstruction.costructuredArrowMapToLayer`: the functor from the
  Q-morphisms `F Y ⟶ M` to the layers of `M`.

## Main results

* `TauCeti.ExactStructure.QConstruction.ofSubquotientPresentation_trans`: composition of
  presentations is composition of Q-morphisms.
* `TauCeti.ExactStructure.QConstruction.existsUnique_comp_ofSubquotientPresentation_eq` and
  `TauCeti.ExactStructure.QConstruction.exists_comp_ofSubquotientPresentation_eq_iff`:
  factorizations of Q-morphisms correspond to inclusions of subobjects.
* `TauCeti.ExactStructure.QConstruction.map_map_bijective_of_isClosedUnderSubobjects`: the functor
  `Q(B) ⥤ Q(A)` induced by `F` is fully faithful.
* `costructuredArrowMapToLayer` is an equivalence of categories, as an instance.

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
theorem ofSubquotientPresentation_trans (P : SubquotientPresentation M N)
    (Q : SubquotientPresentation N K) :
    ofSubquotientPresentation (P.trans Q) =
      ofSubquotientPresentation Q ≫ ofSubquotientPresentation P := by
  rw [ofSubquotientPresentation_def Q, ofSubquotientPresentation_def P,
    homMk_comp_homMk _ _ _ _ (P.isPullback_preimageπ Q.Z)]
  exact homMk_eq_homMk_iff.2 ⟨Iso.refl _,
    (Category.id_comp _).trans (SubquotientPresentation.π_trans P Q).symm,
    (Category.id_comp _).trans (Subobject.ofLE_arrow _)⟩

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
  {F : B ⥤ A} [F.Additive] (hF : (abelian B).IsConflationExact (abelian A) F)

/-- The presentation of `F Y` as a subquotient of `M` given by a Q-morphism `F Y ⟶ M`. -/
noncomputable def costructuredArrowMapPresentation {M : A}
    (Y : CostructuredArrow (map hF) (mk (abelian A) M)) :
    SubquotientPresentation M (F.obj Y.left.obj) :=
  (subquotientPresentationEquiv M (F.obj Y.left.obj)).symm Y.hom

/-- The Q-morphism of the presentation attached to a Q-morphism `F Y ⟶ M` is that Q-morphism. -/
@[simp]
theorem ofSubquotientPresentation_costructuredArrowMapPresentation {M : A}
    (Y : CostructuredArrow (map hF) (mk (abelian A) M)) :
    ofSubquotientPresentation (costructuredArrowMapPresentation hF Y) = Y.hom :=
  (subquotientPresentationEquiv M (F.obj Y.left.obj)).apply_symm_apply Y.hom

/-- The functor which sends a Q-morphism `F Y ⟶ M`, represented by a span `F Y ↞ Z ↣ M`, to the
layer `(B, Z)` of `M`, where `B` is the kernel of `Z ↠ F Y`. -/
noncomputable def costructuredArrowMapToLayer (M : A) :
    CostructuredArrow (map hF) (mk (abelian A) M) ⥤ F.essImage.Layer M where
  obj Y :=
    let S := costructuredArrowMapPresentation hF Y
    ⟨⟨(S.B, S.Z), S.le⟩, (prop_cokernel_ofLE_iff S S.le rfl rfl).2 (F.obj_mem_essImage _)⟩
  map g := homOfLE (exists_comp_ofSubquotientPresentation_eq_iff.1 ⟨(map hF).map g.left, by
    rw [ofSubquotientPresentation_costructuredArrowMapPresentation,
      ofSubquotientPresentation_costructuredArrowMapPresentation]
    exact CostructuredArrow.w g⟩)

/-- The smaller subobject of the layer of a Q-morphism `F Y ⟶ M`. -/
@[simp]
theorem costructuredArrowMapToLayer_obj_fst {M : A}
    (Y : CostructuredArrow (map hF) (mk (abelian A) M)) :
    ((costructuredArrowMapToLayer hF M).obj Y).val.fst =
      (costructuredArrowMapPresentation hF Y).B :=
  (rfl)

/-- The larger subobject of the layer of a Q-morphism `F Y ⟶ M`. -/
@[simp]
theorem costructuredArrowMapToLayer_obj_snd {M : A}
    (Y : CostructuredArrow (map hF) (mk (abelian A) M)) :
    ((costructuredArrowMapToLayer hF M).obj Y).val.snd =
      (costructuredArrowMapPresentation hF Y).Z :=
  (rfl)

variable [F.Full] [F.Faithful] [F.essImage.IsClosedUnderSubobjects]

/-- A fully faithful exact functor between abelian categories whose essential image is closed under
subobjects induces a fully faithful functor on Q-constructions. -/
theorem map_map_bijective_of_isClosedUnderSubobjects (X Y : (abelian B).QConstruction) :
    Function.Bijective ((map hF).map : (X ⟶ Y) → _) := by
  obtain ⟨X, rfl⟩ := mk_surjective _ X
  obtain ⟨Y, rfl⟩ := mk_surjective _ Y
  refine ⟨fun f g h ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨L, p, hp, i, hi, rfl⟩ := homMk_surjective f
    obtain ⟨L', p', hp', i', hi', rfl⟩ := homMk_surjective g
    rw [map_map_homMk, map_map_homMk] at h
    obtain ⟨e, he, he'⟩ := homMk_eq_homMk_iff.1 h
    exact homMk_eq_homMk_iff.2 ⟨F.preimageIso e, F.map_injective (by simpa using he),
      F.map_injective (by simpa using he')⟩
  · obtain ⟨L, p, hp, i, hi, rfl⟩ := homMk_surjective (X := F.obj X) (Y := F.obj Y) f
    have := (abelian_isDeflation_iff p).1 hp
    have := (abelian_isInflation_iff i).1 hi
    obtain ⟨Z, ⟨e⟩⟩ := F.essImage.prop_of_mono i (F.obj_mem_essImage Y)
    have hp : Epi (F.preimage (e.hom ≫ p)) := F.epi_of_epi_map (by simpa using epi_comp e.hom p)
    have hi : Mono (F.preimage (e.hom ≫ i)) := F.mono_of_mono_map (by simpa using mono_comp e.hom i)
    refine ⟨homMk _ ((abelian_isDeflation_iff _).2 hp) _ ((abelian_isInflation_iff _).2 hi), ?_⟩
    rw [map_map_homMk]
    exact homMk_eq_homMk_iff.2 ⟨e, by simp, by simp⟩

omit [F.Full] [F.Faithful] [F.essImage.IsClosedUnderSubobjects] in
/-- If the layer of `F Y ⟶ M` lies below that of `F Y' ⟶ M`, then the first Q-morphism factors
uniquely through the second. -/
private theorem existsUnique_comp_hom_eq {M : A}
    {Y Y' : CostructuredArrow (map hF) (mk (abelian A) M)}
    (l : (costructuredArrowMapToLayer hF M).obj Y ⟶ (costructuredArrowMapToLayer hF M).obj Y') :
    ∃! h : (map hF).obj Y.left ⟶ (map hF).obj Y'.left, h ≫ Y'.hom = Y.hom := by
  have h := existsUnique_comp_ofSubquotientPresentation_eq _ _ (leOfHom l).1 (leOfHom l).2
  rwa [ofSubquotientPresentation_costructuredArrowMapPresentation,
    ofSubquotientPresentation_costructuredArrowMapPresentation] at h

/-- If `F` is fully faithful with essential image closed under subobjects, then the category of
Q-morphisms `F Y ⟶ M` is equivalent to the partially ordered set of layers of `M` whose quotient
lies in the essential image of `F`. -/
instance (M : A) : (costructuredArrowMapToLayer hF M).IsEquivalence where
  faithful := ⟨fun {_ _} g g' _ ↦ CostructuredArrow.hom_ext _ _
    ((map_map_bijective_of_isClosedUnderSubobjects hF _ _).1
      ((existsUnique_comp_hom_eq hF ((costructuredArrowMapToLayer hF M).map g)).unique
        (CostructuredArrow.w g) (CostructuredArrow.w g')))⟩
  full := ⟨fun {_ _} l ↦ by
    obtain ⟨h, hh, -⟩ := existsUnique_comp_hom_eq hF l
    obtain ⟨g, rfl⟩ := (map_map_bijective_of_isClosedUnderSubobjects hF _ _).2 h
    exact ⟨CostructuredArrow.homMk g hh, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun I ↦ by
    obtain ⟨Z, ⟨e⟩⟩ := I.property
    let S := (SubquotientPresentation.quotient _ _ I.val.fst_le_snd).mapIso e.symm
    let Y : CostructuredArrow (map hF) (mk (abelian A) M) :=
      .mk (Y := mk (abelian B) Z) (ofSubquotientPresentation S)
    have hS : costructuredArrowMapPresentation hF Y = S :=
      (subquotientPresentationEquiv M (F.obj Z)).symm_apply_apply S
    exact ⟨Y, ⟨eqToIso (Subtype.ext (NonemptyInterval.ext (Prod.ext
      (congrArg SubquotientPresentation.B hS) (congrArg SubquotientPresentation.Z hS))))⟩⟩⟩

end Map

end TauCeti.ExactStructure.QConstruction
