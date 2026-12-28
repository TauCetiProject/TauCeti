/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Map

/-!
# The groupoid of lifts of a torsor

For a homomorphism `φ : B ⟶ D` of sheaves of groups and a `D`-torsor `P`,
`Torsor.LiftingFiber φ P` is the groupoid of `B`-torsors equipped with an isomorphism from
their extension of structure group to `P`. It is the costructured-arrow category of
`Torsor.mapFunctor φ` at `P`; all its structure arrows are automatically invertible.

The projection is `CostructuredArrow.proj _ P`. An arrow `f : L ⟶ M` has underlying
`B`-torsor morphism `f.left`, and `CostructuredArrow.w f` states the compatibility with the
structure isomorphisms. Use `CostructuredArrow.homMk` and `CostructuredArrow.isoMk` to
construct arrows and isomorphisms. An isomorphism of target torsors induces the equivalence
`CostructuredArrow.mapIso`.

Nonemptiness is equivalent to the class of `P` belonging to the image on nonabelian `H¹`.
In particular the trivial torsor lifts, every torsor with a global section lifts, and every torsor
lifts along a split homomorphism. If all `B`-torsors are trivial, a torsor lifts only when it is
trivial. Two lifts with global sections that have the same image in `P` are isomorphic.

## References

J. S. Milne, *Étale Cohomology*, IV §2, p. 9, and Olsson's stack lectures,
Remark 31.8, for the groupoid of lifts underlying a lifting gerbe.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {B D : Sheaf J GrpCat.{w}}

/-- The groupoid of lifts of a `D`-torsor through `φ : B ⟶ D`: objects are `B`-torsors `Q`
with an isomorphism `Q.map φ ≅ P`, and arrows are equivariant isomorphisms commuting with it. -/
abbrev LiftingFiber (φ : B ⟶ D) (P : Torsor D) := CostructuredArrow (mapFunctor φ) P

namespace LiftingFiber

variable (φ : B ⟶ D) (P : Torsor D)

/-- Every arrow in the fibre is invertible. -/
instance : IsGroupoid (LiftingFiber φ P) :=
  isGroupoid_of_reflects_iso (CostructuredArrow.proj _ _)

variable {φ P} in
/-- An endomorphism of a lift induces the identity on its extended torsor. -/
@[simp]
lemma mapFunctor_map_left_eq_id {L : LiftingFiber φ P} (f : L ⟶ L) :
    (mapFunctor φ).map f.left = 𝟙 (L.left.map φ) := by
  apply (cancel_mono L.hom).mp
  exact (CostructuredArrow.w f).trans (Category.id_comp _).symm

/-- A lift exists exactly when the torsor class is in the image of extension of structure group. -/
theorem nonempty_iff :
    Nonempty (LiftingFiber φ P) ↔ NonabelianH1.mk P ∈ Set.range (NonabelianH1.map φ) := by
  constructor
  · rintro ⟨L⟩
    exact ⟨NonabelianH1.mk L.left, (NonabelianH1.map_mk φ L.left).trans
      (NonabelianH1.mk_eq_mk_of_hom L.hom)⟩
  · rintro ⟨c, hc⟩
    obtain ⟨Q, rfl⟩ := NonabelianH1.mk_surjective c
    obtain ⟨α⟩ := NonabelianH1.mk_eq_mk_iff.mp ((NonabelianH1.map_mk φ Q).symm.trans hc)
    exact ⟨CostructuredArrow.mk α.hom⟩

/-- The trivial torsor has the lift given by the trivial `B`-torsor.

The body is exposed because the torsor underlying this lift is, by definition, the trivial
`B`-torsor: the statement of `toMap_trivial_hom` relies on it. Use `trivial_left` and
`toMap_trivial_hom` rather than unfolding it. -/
@[expose] def trivial : LiftingFiber φ (Torsor.trivial D) :=
  CostructuredArrow.mk <| (Torsor.trivial B).mapLift
    ((sheafCompose J (forget GrpCat.{w})).map φ)
    fun U g p ↦ map_mul (φ.hom.app U).hom g p

@[simp]
lemma trivial_left : (trivial φ).left = Torsor.trivial B := (rfl)

/-- The chosen trivial lift extends the underlying coefficient homomorphism. -/
@[simp]
lemma toMap_trivial_hom :
    (Torsor.trivial B).toMap φ ≫ (trivial φ).hom.hom =
      (sheafCompose J (forget GrpCat.{w})).map φ :=
  (Torsor.trivial B).toMap_mapLift _ _

/-- Every torsor lifts along a homomorphism with a specified right inverse. -/
theorem nonempty_of_split (s : D ⟶ B) (hs : s ≫ φ = 𝟙 D) :
    Nonempty (LiftingFiber φ P) := by
  apply (nonempty_iff φ P).mpr
  refine ⟨NonabelianH1.map s (NonabelianH1.mk P), ?_⟩
  rw [NonabelianH1.map_map, hs, NonabelianH1.map_id]
  rfl

variable {P} in
/-- Every torsor with a global section lifts, with no hypothesis on `φ`. -/
theorem nonempty_of_sections_nonempty (hP : P.sheaf.obj.sections.Nonempty) :
    Nonempty (LiftingFiber φ P) :=
  (nonempty_iff φ P).mpr ⟨1, (NonabelianH1.map_one φ).trans
    ((NonabelianH1.mk_eq_one_iff P).mpr hP).symm⟩

/-- **Lifts along a sheaf of groups with trivial torsors.** If every `B`-torsor is trivial, for
instance if every group of sections of `B` is trivial, a `D`-torsor lifts along `φ` exactly when it
is trivial. -/
theorem nonempty_iff_of_subsingleton [Subsingleton (NonabelianH1 B)] :
    Nonempty (LiftingFiber φ P) ↔ Nonempty (Torsor.trivial D ≅ P) := by
  rw [nonempty_trivial_iso_iff]
  refine ⟨fun h ↦ ?_, nonempty_of_sections_nonempty φ⟩
  -- Every class of `B`-torsors is trivial, and so is its image.
  obtain ⟨c, hc⟩ := (nonempty_iff φ P).mp h
  rwa [Subsingleton.elim c 1, NonabelianH1.map_one, eq_comm, NonabelianH1.mk_eq_one_iff] at hc

variable {φ P} in
/-- Global sections `q` and `r` of two lifts with the same image in `P` determine an arrow of lifts
sending `q` to `r`. -/
theorem exists_hom_app_eq {L M : LiftingFiber φ P} (q : L.left.sheaf.obj.sections)
    (r : M.left.sheaf.obj.sections)
    (h : ∀ U, L.hom.hom.hom.app U ((L.left.toMap φ).hom.app U (q.val U)) =
      M.hom.hom.hom.app U ((M.left.toMap φ).hom.app U (r.val U))) :
    ∃ f : L ⟶ M, ∀ U, f.left.hom.hom.app U (q.val U) = r.val U := by
  let a := (trivialHomEquiv L.left).symm q
  let b := (trivialHomEquiv M.left).symm r
  have hf (U : Cᵒᵖ) : (inv a ≫ b).hom.hom.app U (q.val U) = r.val U := by
    have ha : a.hom.hom.app U (1 : B.obj.obj U) = q.val U :=
      (trivialHomEquiv_symm_apply_hom_app L.left q U 1).trans (one_smul _ _)
    have hb : b.hom.hom.app U (1 : B.obj.obj U) = r.val U :=
      (trivialHomEquiv_symm_apply_hom_app M.left r U 1).trans (one_smul _ _)
    rw [← ha, ← hb]
    exact congrArg (fun k ↦ k.hom.hom.app U (1 : B.obj.obj U)) (IsIso.hom_inv_id_assoc a b)
  refine ⟨CostructuredArrow.homMk (inv a ≫ b) ?_, hf⟩
  refine hom_ext_of_coversTop (Y := id) (fun X ↦ ?_)
    (fun X ↦ (L.left.toMap φ).hom.app (op X) (q.val (op X))) fun X ↦ ?_
  · exact J.superset_covering (fun Y _ _ ↦ ⟨Y, ⟨𝟙 Y⟩⟩) (J.top_mem X)
  · refine Eq.trans ?_ (h (op X)).symm
    refine congrArg (M.hom.hom.hom.app (op X)) ?_
    exact (congrArg (fun k ↦ k.hom.app (op X) (q.val (op X)))
      (toMap_mapFunctor_map φ (inv a ≫ b))).trans
        (congrArg ((M.left.toMap φ).hom.app (op X)) (hf (op X)))

end LiftingFiber

end CategoryTheory.Sheaf.Torsor
