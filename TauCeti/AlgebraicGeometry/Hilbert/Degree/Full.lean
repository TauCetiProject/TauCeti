/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.UniversalFamily
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Rank
import TauCeti.CategoryTheory.Yoneda

/-!
# Full-degree Hilbert families

For a finite flat morphism of constant degree `d`, the only degree-`d` family on a test
scheme is the whole base change. This identifies the Hilbert scheme with the base, including
on nonreduced tests. For the total equivalence relation, the universal projection is therefore
the original morphism, not just a family with the same geometric fibres.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Hilbert

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsFinite f] [Flat f] {d : ℕ}

/-- A closed family of the full degree of a finite flat ambient scheme has zero ideal. -/
theorem hilbertFunctor_obj_val_eq_bot_of_finrank_eq (hf : ∀ s, f.finrank s = d)
    {T : (Over S)ᵒᵖ} (I : (hilbertFunctor f d).obj T) : I.val = ⊥ := by
  have hI := (mem_hilbertSubfunctor_obj_iff f d (T := T)).mp I.property
  have := hI.flat
  apply (Scheme.isIso_subschemeι_iff_eq_bot I.val).mp
  apply (Scheme.Hom.isIso_iff_finrank_comp_eq I.val.subschemeι (pullback.fst T.unop.hom f)).mpr
  exact funext fun t ↦ (hI.finrank t).trans
    ((Scheme.Hom.finrank_pullback_fst f T.unop.hom t).trans (hf _)).symm

/-- The full-degree Hilbert functor of a finite flat scheme is represented by its base. -/
noncomputable def fullDegreeRepresentableBy (hf : ∀ s, f.finrank s = d) :
    (hilbertFunctor f d).RepresentableBy (Over.mk (𝟙 S)) := by
  letI (T : (Over S)ᵒᵖ) : Unique ((hilbertFunctor f d).obj T) := {
    default := ⟨⊥, (mem_hilbertSubfunctor_obj_iff f d (T := T)).mpr (by
      apply Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mpr
      have hι := (Scheme.isIso_subschemeι_iff_eq_bot
        (⊥ : (pullback T.unop.hom f).IdealSheafData)).mpr rfl
      refine ⟨inferInstance, inferInstance, funext fun t ↦ ?_⟩
      rw [Scheme.Hom.finrank_comp_left_of_isIso, Scheme.Hom.finrank_pullback_fst]
      exact hf _)⟩
    uniq I := Subtype.ext (hilbertFunctor_obj_val_eq_bot_of_finrank_eq hf I) }
  exact Functor.RepresentableBy.ofIsTerminal (hilbertFunctor f d) Over.mkIdTerminal

end TauCeti.AlgebraicGeometry.Hilbert

namespace CategoryTheory.Functor.RepresentableBy

open TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S} {d : ℕ} {H : Over S}
  (e : (hilbertFunctor f d).RepresentableBy H) [IsFinite f] [Flat f]

include e in
/-- Any scheme representing the full-degree Hilbert functor maps isomorphically to the base. -/
theorem isIso_hom_of_hilbertFunctor_finrank_eq (hf : ∀ s, f.finrank s = d) : IsIso H.hom := by
  let i : H ≅ Over.mk (𝟙 S) := e.uniqueUpToIso (Hilbert.fullDegreeRepresentableBy hf)
  have hi : i.hom.left = H.hom := by
    simpa only [Over.mk_hom, Over.mk_left, Category.comp_id] using Over.w i.hom
  rw [← hi]
  infer_instance

/-- The universal family of full degree identifies with the original finite flat scheme. -/
theorem isIso_hilbertUniversalPoint_of_finrank_eq (hf : ∀ s, f.finrank s = d) :
    IsIso e.hilbertUniversalPoint := by
  have := e.isIso_hom_of_hilbertFunctor_finrank_eq hf
  have hsnd : IsIso (pullback.snd H.hom f) :=
    (IsPullback.of_hasPullback H.hom f).isIso_snd_of_isIso
  have hI : e.universalIdeal (hilbertSubfunctor f d).ι = ⊥ := by
    rw [universalIdeal_ι]
    exact Hilbert.hilbertFunctor_obj_val_eq_bot_of_finrank_eq hf (T := op H) (e.homEquiv (𝟙 H))
  rw [e.hilbertUniversalPoint_def]
  have := (Scheme.isIso_subschemeι_iff_eq_bot _).mpr hI
  infer_instance

/-- The classifying map for the total relation pulls back the universal family to `f`.
The point map of the pullback is the identity on the original scheme. -/
theorem exists_isPullback_hilbertUniversalProjection_of_finrank_eq
    (hf : ∀ s, f.finrank s = d) :
    ∃ (j : S ⟶ H.left) (b : X ⟶ (e.universalIdeal (hilbertSubfunctor f d).ι).subscheme),
      j ≫ H.hom = 𝟙 S ∧
      IsPullback b f e.hilbertUniversalProjection j ∧
      b ≫ e.hilbertUniversalPoint = 𝟙 X := by
  have := e.isIso_hom_of_hilbertFunctor_finrank_eq hf
  have := e.isIso_hilbertUniversalPoint_of_finrank_eq hf
  refine ⟨CategoryTheory.inv H.hom, CategoryTheory.inv e.hilbertUniversalPoint, IsIso.inv_hom_id _,
    IsPullback.of_horiz_isIso ⟨?_⟩, IsIso.inv_hom_id _⟩
  rw [← cancel_mono H.hom, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    ← e.hilbertUniversalPoint_comp, IsIso.inv_hom_id_assoc]

end CategoryTheory.Functor.RepresentableBy
