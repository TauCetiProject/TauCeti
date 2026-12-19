/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import TauCeti.CategoryTheory.MorphismProperty.PreIndSpreads
import Mathlib.Order.Filter.Germ.Basic
import TauCeti.Algebra.Category.Ring.AdjoinFinset
import TauCeti.RingTheory.Pullback

/-!
# Base change stability from spreading out

`CategoryTheory.MorphismProperty.isStableUnderBaseChange_of_preIndSpreads` shows that
a scheme morphism property given by a local ring homomorphism property that spreads out
of filtered colimits is stable under arbitrary base change.

For a ring map `f : A →+* B`, consider
the ring of pairs `(a, x)` where the sequence `x : ℕ → B` is eventually equal to `f a`.
The projection to `A` splits. By
`CategoryTheory.MorphismProperty.exists_isPushout_of_isSplitEpi`, a model over `A`
lifts to this ring. Spread the lift out again over a finitely generated subring.
On this subring the composite to `B` agrees with evaluation at a sufficiently large index.
Evaluation induces an open immersion, so Zariski locality gives the property over `B`.

The open immersion argument adapts the proof for `Pi.evalRingHom` in
`Mathlib.AlgebraicGeometry.Limits` to the ring of pairs, using the idempotent
`(0, Pi.single m 1)` for evaluation at `m`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace RingHom

open Filter

private abbrev constGerm {A B : Type*} [NonAssocSemiring A] [Semiring B] (f : A →+* B) :
    A →+* Germ (atTop : Filter ℕ) B :=
  (Germ.coeRingHom atTop).comp ((Pi.constRingHom ℕ B).comp f)

section

variable {A B : Type*} [Ring A] [Ring B] (f : A →+* B)

-- The two entries of a pair agree after passing to germs at infinity.
private abbrev sequenceRing : Subring (A × (ℕ → B)) :=
  (constGerm f).pullback (Germ.coeRingHom atTop)

private lemma mem_sequenceRing {a : A} {x : ℕ → B} :
    (a, x) ∈ sequenceRing f ↔ ∀ᶠ n in atTop, x n = f a := by
  simp [sequenceRing, RingHom.pullback, constGerm, Germ.coe_eq, Filter.EventuallyEq, eq_comm]

private abbrev sequenceProj : sequenceRing f →+* A :=
  (constGerm f).pullbackFst (Germ.coeRingHom atTop)

private abbrev sequenceEval (m : ℕ) : sequenceRing f →+* B :=
  (Pi.evalRingHom (fun _ : ℕ ↦ B) m).comp
    ((constGerm f).pullbackSnd (Germ.coeRingHom atTop))

private lemma sequenceEval_apply (m : ℕ) (x : sequenceRing f) :
    sequenceEval f m x = x.val.2 m := by
  simp [sequenceEval, RingHom.pullbackSnd]

end

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

private theorem isSplitEpi_sequenceProj : IsSplitEpi (CommRingCat.ofHom (sequenceProj f)) := by
  let σ := (constGerm f).pullbackLift (Germ.coeRingHom atTop) (.id A)
    ((Pi.constRingHom ℕ B).comp f) (RingHom.comp_id _)
  apply IsSplitEpi.mk' ⟨CommRingCat.ofHom σ, ?_⟩
  dsimp only [σ]
  rw [← CommRingCat.ofHom_comp, sequenceProj, RingHom.pullbackFst_comp_pullbackLift,
    CommRingCat.ofHom_id]

-- Each coordinate is cut out by an idempotent, even if B is the zero ring.
private theorem isOpenImmersion_sequenceEval (m : ℕ) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (sequenceEval f m))) := by
  let := (sequenceEval f m).toAlgebra
  let single (b : B) : sequenceRing f := ⟨(0, Pi.single m b), (mem_sequenceRing f).mpr
    ((eventually_gt_atTop m).mono fun n hn ↦ by simp [Pi.single_eq_of_ne hn.ne'])⟩
  have : IsLocalization.Away (single 1) B := by
    apply IsLocalization.away_of_isIdempotentElem_of_mul
    · apply Subtype.ext
      simp [single, ← Pi.single_mul_left]
    · intro x y
      simp [RingHom.algebraMap_toAlgebra, sequenceEval_apply, Subtype.ext_iff,
        single, Prod.ext_iff, ← Pi.single_mul_left,
        (Pi.single_injective (M := fun _ : ℕ ↦ B) m).eq_iff]
    · intro b
      exact ⟨single b, by simp [RingHom.algebraMap_toAlgebra, sequenceEval_apply, single]⟩
  simpa only [RingHom.algebraMap_toAlgebra] using
    IsOpenImmersion.of_isLocalization (S := B) (single 1)

-- A finite set of sequences has a common tail on which all evaluations agree with
-- the composite through A. This equality extends to the subring they generate.
private theorem exists_sequenceEval_eq (s : Finset (sequenceRing f)) :
    ∃ n : ℕ, (TauCeti.CommRingCat.adjoinFinsetCocone ℤ (sequenceRing f)).ι.app s ≫
      CommRingCat.ofHom (sequenceProj f) ≫ CommRingCat.ofHom f =
      (TauCeti.CommRingCat.adjoinFinsetCocone ℤ (sequenceRing f)).ι.app s ≫
        CommRingCat.ofHom (sequenceEval f n) := by
  have hall : ∀ᶠ n in atTop, ∀ x ∈ s, x.val.2 n = f x.val.1 :=
    (eventually_all_finset s).mpr fun x _ ↦ (mem_sequenceRing f).mp x.property
  obtain ⟨n, hn⟩ := hall.exists
  have he : Set.EqOn (f.comp (sequenceProj f)) (sequenceEval f n) (s : Set (sequenceRing f)) := by
    intro x hx
    rw [RingHom.comp_apply, sequenceEval_apply, hn x hx]
    simp [sequenceProj, RingHom.pullbackFst]
  refine ⟨n, ?_⟩
  simp only [TauCeti.CommRingCat.adjoinFinsetCocone_ι_app, Functor.const_obj_obj]
  -- The diagram object and cocone point reduce to the bundled subalgebra and ambient ring.
  erw [← CommRingCat.ofHom_comp (sequenceProj f) f, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  apply congrArg CommRingCat.ofHom
  ext ⟨x, hx⟩
  rw [Algebra.adjoin_int, mem_subalgebraOfSubring] at hx
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Subalgebra.val_apply] using RingHom.eqOn_set_closure he hx

end RingHom

/-- A scheme morphism property corresponding to a local ring homomorphism property
that spreads out of filtered colimits is stable under arbitrary base change. -/
theorem CategoryTheory.MorphismProperty.isStableUnderBaseChange_of_preIndSpreads
    (P : MorphismProperty Scheme.{u})
    {Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop}
    [HasRingHomProperty P Q] [(RingHom.toMorphismProperty Q).PreIndSpreads.{u}] :
    P.IsStableUnderBaseChange := by
  apply HasRingHomProperty.isStableUnderBaseChange
  apply RingHom.IsStableUnderBaseChange.mk
    (HasRingHomProperty.isLocal_ringHomProperty P).respectsIso
  intro A B C _ _ _ _ _ h
  let f := algebraMap A B
  let W := RingHom.toMorphismProperty Q
  have := f.isSplitEpi_sequenceProj
  obtain ⟨T, g, u, sq, hg⟩ := W.exists_isPushout_of_isSplitEpi (CommRingCat.ofHom f.sequenceProj)
    (f := CommRingCat.ofHom (algebraMap A C))
    (by simpa only [W, RingHom.toMorphismProperty, CommRingCat.hom_ofHom] using h)
  obtain ⟨s, T', g', u', sq', _⟩ := W.exists_isPushout_of_isFiltered
    (TauCeti.CommRingCat.isColimitAdjoinFinsetCocone ℤ f.sequenceRing) g hg
  obtain ⟨n, hn⟩ := f.exists_sequenceEval_eq s
  -- Paste the two models with the desired base change, then cancel the first square
  -- to identify that base change with restriction along the open immersion.
  have outer := sq'.paste_horiz (sq.paste_horiz (CommRingCat.isPushout_tensorProduct A B C))
  -- The cocone point here is definitionally the bundled sequence ring.
  erw [hn] at outer
  have pb := (isPullback_SpecMap_of_isPushout _ _ _ _ (outer.of_left' sq')).flip
  have := f.isOpenImmersion_sequenceEval n
  simp only [W, RingHom.toMorphismProperty] at hg
  simpa only [CommRingCat.hom_ofHom, Algebra.TensorProduct.algebraMap_def,
    Algebra.algebraMap_self, RingHom.comp_id] using
    (HasRingHomProperty.Spec_iff (P := P)).1 (IsZariskiLocalAtTarget.of_isPullback
      (iY := Spec.map (CommRingCat.ofHom (f.sequenceEval n))) pb
      ((HasRingHomProperty.Spec_iff (P := P)).2 hg))
