/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.RingTheory.FinitePresentation
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# Approximation by finitely presented algebras

`CommRingCat.ind_finitePresentation` expresses any algebra as a small filtered colimit of
finitely presented algebras over the same base. This is the ring approximation used in
Bhatt–Scholze, *Projectivity of the Witt vector affine Grassmannian*, Lemma 2.12.

Over a non-Noetherian base it does not suffice to take finitely generated subalgebras.
Instead, at each finite set of generators we also vary a finitely generated ideal of
relations. This allows us to impose any equality witnessed in the target at a later stage.
-/

open CategoryTheory Limits MvPolynomial

universe u

namespace TauCeti

-- A finite partial presentation of the target algebra.
private structure Stage (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] where
  gens : Finset S
  rel : Ideal (MvPolynomial gens R)
  fg : rel.FG
  vanishes : rel ≤ RingHom.ker (aeval (R := R) (Subtype.val : gens → S)).toRingHom

namespace Stage

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

private instance : LE (Stage R S) where
  le i j := ∃ h : (i.gens : Set S) ⊆ j.gens,
    i.rel ≤ j.rel.comap (rename (R := R) (Set.inclusion h)).toRingHom

private theorem le_of_rel_le (i : Stage R S) {J : Ideal (MvPolynomial i.gens R)} {fg hv}
    (h : i.rel ≤ J) : i ≤ ⟨i.gens, J, fg, hv⟩ := by
  refine ⟨Set.Subset.rfl, fun p hp ↦ ?_⟩
  simpa only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Set.inclusion_eq_id, rename_id_apply] using h hp

private instance : Preorder (Stage R S) where
  le_refl i := i.le_of_rel_le le_rfl
  le_trans i j k := by
    rintro ⟨h, hij⟩ ⟨h', hjk⟩
    refine ⟨h.trans h', fun p hp ↦ ?_⟩
    have he := hjk (hij hp)
    simpa only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      rename_rename, Set.inclusion_comp_inclusion] using he

private noncomputable def free (R : Type u) [CommRing R] [Algebra R S] (s : Finset S) : Stage R S :=
  ⟨s, ⊥, Submodule.fg_bot, bot_le⟩

private instance : Nonempty (Stage R S) := ⟨free R ∅⟩

private theorem map_le_ker (i : Stage R S) {s : Finset S} (h : (i.gens : Set S) ⊆ s) :
    i.rel.map (rename (R := R) (Set.inclusion h)).toRingHom ≤
      RingHom.ker (aeval (R := R) (Subtype.val : s → S)).toRingHom := by
  refine Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_
  simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    aeval_rename]
  rw [Set.val_comp_inclusion]
  exact RingHom.mem_ker.mp (i.vanishes hp)

private instance : IsDirectedOrder (Stage R S) where
  directed i j := by
    classical
    let s := i.gens ∪ j.gens
    have hi : (i.gens : Set S) ⊆ s := Finset.coe_subset.mpr Finset.subset_union_left
    have hj : (j.gens : Set S) ⊆ s := Finset.coe_subset.mpr Finset.subset_union_right
    refine ⟨⟨s, _, Submodule.FG.sup (Ideal.FG.map i.fg _) (Ideal.FG.map j.fg _),
      sup_le (i.map_le_ker hi) (j.map_le_ker hj)⟩, ?_, ?_⟩
    · exact ⟨hi, Ideal.map_le_iff_le_comap.mp le_sup_left⟩
    · exact ⟨hj, Ideal.map_le_iff_le_comap.mp le_sup_right⟩

private noncomputable def transition {i j : Stage R S} (h : i ≤ j) :
    (MvPolynomial i.gens R ⧸ i.rel) →ₐ[R] (MvPolynomial j.gens R ⧸ j.rel) :=
  Ideal.quotientMapₐ j.rel (rename (Set.inclusion (Exists.choose h))) (Exists.choose_spec h)

private theorem transition_mk {i j : Stage R S} (h : i ≤ j) (p : MvPolynomial i.gens R) :
    transition h (Ideal.Quotient.mk i.rel p) =
      Ideal.Quotient.mk j.rel (rename (Set.inclusion (Exists.choose h)) p) :=
  Ideal.quotient_map_mkₐ _ _ _

private noncomputable def diagram (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Stage R S ⥤ CommRingCat.{u} where
  obj i := .of (MvPolynomial i.gens R ⧸ i.rel)
  map f := CommRingCat.ofHom (transition f.le).toRingHom
  map_id i := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun p ↦ ?_
    simp only [RingHom.comp_apply, CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, transition_mk, Set.inclusion_eq_id, rename_id_apply,
      CommRingCat.hom_id, RingHom.id_apply]
  map_comp f g := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun p ↦ ?_
    simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, transition_mk, rename_rename,
      Set.inclusion_comp_inclusion]

private noncomputable def eval (i : Stage R S) : (MvPolynomial i.gens R ⧸ i.rel) →ₐ[R] S :=
  Ideal.Quotient.liftₐ i.rel (aeval Subtype.val) fun _ hp ↦ RingHom.mem_ker.mp (i.vanishes hp)

private theorem eval_mk (i : Stage R S) (p : MvPolynomial i.gens R) :
    i.eval (Ideal.Quotient.mk i.rel p) = aeval Subtype.val p :=
  Ideal.Quotient.lift_mk _ _ _

private noncomputable def cocone (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Cocone (diagram R S) where
  pt := .of S
  ι.app i := CommRingCat.ofHom i.eval.toRingHom
  ι.naturality i j f := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun p ↦ ?_
    simp only [diagram, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, transition_mk, eval_mk, aeval_rename]
    exact congrArg (fun g : i.gens → S ↦ aeval g p) (Set.val_comp_inclusion (Exists.choose f.le))

private theorem exists_transition_eq (i : Stage R S) (x y : MvPolynomial i.gens R ⧸ i.rel)
    (h : i.eval x = i.eval y) :
    ∃ (j : Stage R S) (hij : i ≤ j), transition hij x = transition hij y := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [eval_mk, eval_mk] at h
  -- Keep the generators and impose the single additional relation `p = q`.
  let j : Stage R S := ⟨i.gens, i.rel ⊔ Ideal.span {p - q},
    Submodule.FG.sup i.fg (Submodule.fg_span_singleton _), sup_le i.vanishes (by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub]
      exact sub_eq_zero.mpr h)⟩
  have hij : i ≤ j := i.le_of_rel_le le_sup_left
  refine ⟨j, hij, ?_⟩
  rw [transition_mk, transition_mk, Ideal.Quotient.eq]
  have he : Set.inclusion (Exists.choose hij) = id := Set.inclusion_eq_id _
  rw [he, rename_id_apply, rename_id_apply]
  exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton (p - q)))

private noncomputable def isColimit (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    IsColimit (cocone R S) := by
  refine isColimitOfReflects (forget _) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · intro (x : S)
    let i := free R ({x} : Finset S)
    let t : i.gens := ⟨x, Finset.mem_singleton_self x⟩
    exact ⟨i, Ideal.Quotient.mk i.rel (X t), ((eval_mk i _).trans (aeval_X _ t)).symm⟩
  · intro i x y h
    obtain ⟨j, hij, he⟩ := i.exists_transition_eq x y h
    exact ⟨j, homOfLE hij, he⟩

end Stage

/-- Every ring map is a filtered colimit of finitely presented ring maps with fixed source. -/
public theorem _root_.CommRingCat.ind_finitePresentation {R S : CommRingCat.{u}} (f : R ⟶ S) :
    MorphismProperty.ind.{u} (RingHom.toMorphismProperty RingHom.FinitePresentation) f := by
  let := f.hom.toAlgebra
  let t : (Functor.const _).obj R ⟶ Stage.diagram R S :=
    { app i := CommRingCat.ofHom (algebraMap R (MvPolynomial i.gens R ⧸ i.rel))
      naturality := fun i j g ↦ by
        refine (Category.id_comp _).trans ?_
        simp only [Stage.diagram, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
          AlgHom.comp_algebraMap] }
  refine ⟨Stage R S, inferInstance, inferInstance, Stage.diagram R S, t,
    (Stage.cocone R S).ι, Stage.isColimit R S, fun i ↦ ⟨?_, ?_⟩⟩
  · have hp : Algebra.FinitePresentation R (MvPolynomial i.gens R ⧸ i.rel) :=
      Algebra.FinitePresentation.quotient i.fg
    exact (RingHom.finitePresentation_algebraMap (A := R)).mpr hp
  · apply CommRingCat.hom_ext
    simp only [t, Stage.cocone, Stage.diagram, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      AlgHom.toRingHom_eq_coe]
    exact i.eval.comp_algebraMap.trans f.hom.algebraMap_toAlgebra

end TauCeti
