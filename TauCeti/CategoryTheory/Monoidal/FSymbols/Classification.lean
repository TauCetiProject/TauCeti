/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Model
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Relabeling
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.FusionBasis
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Linear
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.Monoidal

import TauCeti.CategoryTheory.Monoidal.Functor

/-!
# Classification of models of F-symbols up to linear monoidal equivalence

Over a nontrivial commutative ring `R`, the models of two systems of F-symbols `P` and `Q` are
related by an `R`-linear monoidal equivalence if and only if `Q` is obtained from `P` by a
relabeling of the simple objects and a normalized gauge. For F-symbols over the same fusion rules,
the condition says that `Q` lies in the orbit of `P` under the group of relabelings and gauges.

The equivalences classified here are `R`-linear. Semilinear monoidal equivalences, which can
relate F-symbols that are not gauge equivalent, such as Galois-conjugate ones, are not covered.

## Main definitions

* `TauCeti.FSymbols.Model.smulReindexEquivalence`: the `R`-linear monoidal equivalence from the
  model of `P` to the model of `g • P.reindex σ`, which sends `simple a` to `simple (σ a)`
  (`TauCeti.FSymbols.Model.smulReindexEquivalenceSimpleIso`). Its unit comparison and tensorator
  are computed from those of the reconstruction it inverts
  (`TauCeti.FSymbols.Model.smulReindexEquivalence_ε`,
  `TauCeti.FSymbols.Model.smulReindexEquivalence_μ`).

## Main results

* `TauCeti.FSymbols.Model.exists_eq_smul_reindex`: a linear monoidal equivalence sends simple
  objects to simple objects, and this bijection is the relabeling of the classification.
* `TauCeti.FSymbols.Model.exists_linear_monoidal_equivalence`: a relabeling and a gauge give a
  linear monoidal equivalence that realizes the relabeling on simple objects, over any commutative
  ring. This is the existential form of `TauCeti.FSymbols.Model.smulReindexEquivalence`.
* `TauCeti.FSymbols.Model.exists_linear_monoidal_equivalence_iff` and
  `TauCeti.FSymbols.Model.exists_linear_monoidal_equivalence_iff_mem_orbit`: the classification.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Section 4.10, p. 78,
  for categorifications of a based ring over a field.
* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, (239)–(242), and §E.7.3, over `ℂ`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u u'

namespace TauCeti.FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {ι' : Type u'} [Fintype ι'] [DecidableEq ι']
  {R : Type v} [CommRing R] {N : FusionRules ι} {N' : FusionRules ι'}

section Functor

variable [Nontrivial R] {P : FSymbols R N} {Q : FSymbols R N'}
  (F : Model P.toPreFSymbols ⥤ Model Q.toPreFSymbols) [F.IsEquivalence] [F.Linear R]
  [F.Monoidal]

include F in
/-- **A linear monoidal equivalence of models comes from a relabeling and a gauge.** The relabeling
is the bijection that the equivalence induces between the simple objects. -/
theorem exists_eq_smul_reindex :
    ∃ (σ : N.Equiv N') (g : N'.gaugeGroup R),
      (∀ a, Nonempty (F.obj (simple P.toPreFSymbols a) ≅ simple Q.toPreFSymbols (σ a))) ∧
        Q = g • P.reindex σ := by
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  have hP := isSplitSimpleFamily_simple (P := P.toPreFSymbols)
  have hQ := isSplitSimpleFamily_simple (P := Q.toPreFSymbols)
  -- Compare the image of the standard fusion basis of `P` with the standard fusion basis of `Q`.
  obtain ⟨σ, g, hσ, h⟩ := (P.standardFusionBasis.map F).exists_fSymbols_eq_smul_reindex
    (hP.map F) Q.standardFusionBasis hQ
  rw [FusionBasis.map_fSymbols _ F hP, standardFusionBasis_fSymbols,
    standardFusionBasis_fSymbols] at h
  exact ⟨σ, g, hσ, h⟩

end Functor

section SmulReindex

variable {P : FSymbols R N} (σ : N.Equiv N') (g : N'.gaugeGroup R)

/-- The F-symbols of the standard fusion basis of the model of `P`, relabeled along `σ⁻¹` and then
transformed by `g`, are `g • P.reindex σ`. -/
theorem smul_comap_standardFusionBasis_fSymbols :
    (g • P.standardFusionBasis.comap σ.symm).fSymbols
      (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv) = g • P.reindex σ := by
  rw [FusionBasis.smul_fSymbols, FusionBasis.comap_fSymbols _ _ isSplitSimpleFamily_simple,
    standardFusionBasis_fSymbols, FusionRules.Equiv.symm_symm]

/-- The reconstruction of the model of `P` from its simple objects relabeled along `σ⁻¹`, in the
standard fusion basis relabeled and then transformed by `g`. -/
abbrev smulReindexReconstruction :
    Model ((g • P.standardFusionBasis.comap σ.symm).fSymbols
      (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv)).toPreFSymbols ≌
      Model P.toPreFSymbols :=
  Reconstruction.equivalence _ (fun a ↦ simple P.toPreFSymbols (σ.symm a))
    (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv)

/-- **The relabel-and-gauge equivalence.** For an isomorphism of fusion rules `σ` and a normalized
gauge `g`, the `R`-linear monoidal equivalence from the model of `P` to the model of
`g • P.reindex σ`. It sends `simple a` to `simple (σ a)`
(`TauCeti.FSymbols.Model.smulReindexEquivalenceSimpleIso`). It is the inverse of the
reconstruction `TauCeti.FSymbols.Model.smulReindexReconstruction` of the model of `P`, whose
F-symbols are `g • P.reindex σ`. -/
@[expose]
def smulReindexEquivalence :
    Model P.toPreFSymbols ≌ Model (g • P.reindex σ).toPreFSymbols where
  functor := (smulReindexReconstruction σ g).inverse ⋙ changeFunctor _ _
  inverse := changeFunctor _ _ ⋙ (smulReindexReconstruction σ g).functor
  unitIso := (smulReindexReconstruction σ g).counitIso.symm
  counitIso := (changeFunctor _ _).isoWhiskerLeft
    (Functor.isoWhiskerRight (smulReindexReconstruction σ g).unitIso.symm (changeFunctor _ _))
  functor_unitIso_comp := (smulReindexReconstruction σ g).symm.functor_unitIso_comp

/-- The functor of the relabel-and-gauge equivalence is the inverse of the reconstruction, followed
by the functor keeping graded bases and matrices. -/
theorem smulReindexEquivalence_functor :
    (smulReindexEquivalence (P := P) σ g).functor =
      (smulReindexReconstruction σ g).inverse ⋙ changeFunctor _ _ := (rfl)

/-- The inverse of the relabel-and-gauge equivalence keeps graded bases and matrices, and then
applies the reconstruction functor. -/
theorem smulReindexEquivalence_inverse :
    (smulReindexEquivalence (P := P) σ g).inverse =
      changeFunctor _ _ ⋙ (smulReindexReconstruction σ g).functor := (rfl)

/-- The unit of the relabel-and-gauge equivalence is the inverse of the counit of the
reconstruction. -/
@[simp]
theorem smulReindexEquivalence_unit_app (X : Model P.toPreFSymbols) :
    (smulReindexEquivalence σ g).unit.app X = (smulReindexReconstruction σ g).counitInv.app X :=
  (rfl)

/-- The inverse of the unit of the relabel-and-gauge equivalence is the counit of the
reconstruction. -/
@[simp]
theorem smulReindexEquivalence_unitInv_app (X : Model P.toPreFSymbols) :
    (smulReindexEquivalence σ g).unitInv.app X = (smulReindexReconstruction σ g).counit.app X :=
  (rfl)

/-- The counit of the relabel-and-gauge equivalence is the inverse of the unit of the
reconstruction. -/
@[simp]
theorem smulReindexEquivalence_counit_app (Y : Model (g • P.reindex σ).toPreFSymbols) :
    (smulReindexEquivalence σ g).counit.app Y =
      (changeFunctor _ _).map ((smulReindexReconstruction σ g).unitInv.app
        ((changeFunctor _ _).obj Y)) :=
  (rfl)

/-- The inverse of the counit of the relabel-and-gauge equivalence is the unit of the
reconstruction. -/
@[simp]
theorem smulReindexEquivalence_counitInv_app (Y : Model (g • P.reindex σ).toPreFSymbols) :
    (smulReindexEquivalence σ g).counitInv.app Y =
      (changeFunctor _ _).map ((smulReindexReconstruction σ g).unit.app
        ((changeFunctor _ _).obj Y)) :=
  (rfl)

instance : (smulReindexEquivalence (P := P) σ g).functor.Linear R := by
  rw [smulReindexEquivalence_functor]
  infer_instance

/-- The monoidal structure on the relabel-and-gauge equivalence: that of the inverse of the
reconstruction, followed by the identity comparisons of `TauCeti.FSymbols.Model.changeMonoidal`. -/
instance smulReindexEquivalenceMonoidal :
    (smulReindexEquivalence (P := P) σ g).functor.Monoidal :=
  letI := (smulReindexReconstruction (P := P) σ g).inverseMonoidal
  letI := changeMonoidal (smul_comap_standardFusionBasis_fSymbols (P := P) σ g)
  inferInstanceAs ((smulReindexReconstruction σ g).inverse ⋙ changeFunctor _ _).Monoidal

/-- The unit comparison of the relabel-and-gauge equivalence, in terms of that of the
reconstruction. -/
@[simp]
theorem smulReindexEquivalence_ε :
    Functor.LaxMonoidal.ε (smulReindexEquivalence (P := P) σ g).functor =
      (changeFunctor _ _).map ((smulReindexReconstruction σ g).unit.app (𝟙_ _) ≫
        (smulReindexReconstruction σ g).inverse.map (Reconstruction.unitComparisonIso _ _
          (g • P.standardFusionBasis.comap σ.symm)).inv) := by
  let E := smulReindexReconstruction (P := P) σ g
  have hP := smul_comap_standardFusionBasis_fSymbols (P := P) σ g
  let := E.inverseMonoidal
  let := changeMonoidal hP
  refine (Functor.LaxMonoidal.comp_ε E.inverse (changeFunctor _ _)).trans ?_
  have h : Functor.LaxMonoidal.ε E.inverse = _ :=
    E.unit_app_comp_inverse_map_η_functor.symm.trans (congrArg (E.unit.app _ ≫ E.inverse.map ·)
      (Reconstruction.extractedMonoidal_η _ (g • P.standardFusionBasis.comap σ.symm)
        (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv)))
  exact (congrArg₂ (· ≫ ·)
    (changeMonoidal_ε hP) (congrArg (changeFunctor _ _).map h)).trans (Category.id_comp _)

/-- The inverse of the unit comparison of the relabel-and-gauge equivalence, in terms of the unit
comparison of the reconstruction. -/
@[simp]
theorem smulReindexEquivalence_η :
    Functor.OplaxMonoidal.η (smulReindexEquivalence (P := P) σ g).functor =
      (changeFunctor _ _).map ((smulReindexReconstruction σ g).inverse.map
        (Reconstruction.unitComparisonIso _ _ (g • P.standardFusionBasis.comap σ.symm)).hom ≫
          (smulReindexReconstruction σ g).unitInv.app (𝟙_ _)) := by
  let E := smulReindexReconstruction (P := P) σ g
  have hP := smul_comap_standardFusionBasis_fSymbols (P := P) σ g
  let := E.inverseMonoidal
  let := changeMonoidal hP
  refine (Functor.OplaxMonoidal.comp_η E.inverse (changeFunctor _ _)).trans ?_
  have h := E.symm.functor_map_ε_inverse_comp_counit_app.symm
  dsimp only [Equivalence.symm_functor, Equivalence.symm_inverse, Equivalence.symm_counit] at h
  -- The monoidal structure on `E.functor`, the reconstruction functor, is by definition
  -- `Reconstruction.extractedMonoidal`, so its unit comparison is computed by the lemma on that.
  have hε : Functor.LaxMonoidal.ε E.functor =
      (Reconstruction.unitComparisonIso _ _ (g • P.standardFusionBasis.comap σ.symm)).hom :=
    Reconstruction.extractedMonoidal_ε _ (g • P.standardFusionBasis.comap σ.symm)
      (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv)
  rw [hε] at h
  exact (congrArg₂ (· ≫ ·)
    (congrArg (changeFunctor _ _).map h) (changeMonoidal_η hP)).trans (Category.comp_id _)

/-- The tensorator of the relabel-and-gauge equivalence, in terms of the inverse of the tensorator
of the reconstruction, which is built from the fusion vectors transformed by `g`. -/
@[simp]
theorem smulReindexEquivalence_μ (X Y : Model P.toPreFSymbols) :
    letI E := smulReindexReconstruction (P := P) σ g
    Functor.LaxMonoidal.μ (smulReindexEquivalence (P := P) σ g).functor X Y =
      (changeFunctor _ _).map (E.unit.app (E.inverse.obj X ⊗ E.inverse.obj Y) ≫
        E.inverse.map (Reconstruction.tensoratorInv _ _ (g • P.standardFusionBasis.comap σ.symm)
          (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv)
          (E.inverse.obj X) (E.inverse.obj Y) ≫ (E.counit.app X ⊗ₘ E.counit.app Y))) := by
  let E := smulReindexReconstruction (P := P) σ g
  have hP := smul_comap_standardFusionBasis_fSymbols (P := P) σ g
  let := E.inverseMonoidal
  let := changeMonoidal hP
  refine (Functor.LaxMonoidal.comp_μ E.inverse (changeFunctor _ _) X Y).trans ?_
  have h : Functor.LaxMonoidal.μ E.inverse X Y = E.unit.app _ ≫ E.inverse.map
      (Functor.OplaxMonoidal.δ E.functor _ _ ≫ (E.counit.app X ⊗ₘ E.counit.app Y)) :=
    Adjunction.IsMonoidal.leftAdjoint_μ (adj := E.toAdjunction) X Y
  have h' : Functor.OplaxMonoidal.δ E.functor (E.inverse.obj X) (E.inverse.obj Y) = _ :=
    Reconstruction.extractedMonoidal_δ _ (g • P.standardFusionBasis.comap σ.symm)
      (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv) _ _
  rw [h'] at h
  exact (congrArg₂ (· ≫ ·)
    (changeMonoidal_μ hP _ _) (congrArg (changeFunctor _ _).map h)).trans (Category.id_comp _)

/-- The inverse of the tensorator of the relabel-and-gauge equivalence, in terms of the tensorator
of the reconstruction, which is built from the fusion vectors transformed by `g`. -/
@[simp]
theorem smulReindexEquivalence_δ (X Y : Model P.toPreFSymbols) :
    letI E := smulReindexReconstruction (P := P) σ g
    Functor.OplaxMonoidal.δ (smulReindexEquivalence (P := P) σ g).functor X Y =
      (changeFunctor _ _).map (E.inverse.map ((E.counitInv.app X ⊗ₘ E.counitInv.app Y) ≫
        Reconstruction.tensorator _ _ (g • P.standardFusionBasis.comap σ.symm)
          (E.inverse.obj X) (E.inverse.obj Y)) ≫
        E.unitInv.app (E.inverse.obj X ⊗ E.inverse.obj Y)) := by
  let E := smulReindexReconstruction (P := P) σ g
  have hP := smul_comap_standardFusionBasis_fSymbols (P := P) σ g
  let := E.inverseMonoidal
  let := changeMonoidal hP
  refine (Functor.OplaxMonoidal.comp_δ E.inverse (changeFunctor _ _) X Y).trans ?_
  have h := E.δ_inverse_eq X Y
  have h' : Functor.LaxMonoidal.μ E.functor (E.inverse.obj X) (E.inverse.obj Y) = _ :=
    Reconstruction.extractedMonoidal_μ _ (g • P.standardFusionBasis.comap σ.symm)
      (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv) _ _
  rw [h'] at h
  exact (congrArg₂ (· ≫ ·)
    (congrArg (changeFunctor _ _).map h) (changeMonoidal_δ hP _ _)).trans (Category.comp_id _)

/-- The relabel-and-gauge equivalence `TauCeti.FSymbols.Model.smulReindexEquivalence` sends the
simple object `simple a` to `simple (σ a)`. -/
def smulReindexEquivalenceSimpleIso (a : ι) :
    (smulReindexEquivalence (P := P) σ g).functor.obj (simple _ a) ≅ simple _ (σ a) :=
  (changeFunctor _ _).mapIso
    ((smulReindexReconstruction σ g).inverse.mapIso
      (eqToIso (congrArg (simple _) (σ.symm_apply_apply a).symm) ≪≫
        (Reconstruction.simpleIso _ (fun k ↦ simple _ (σ.symm k)) (σ a)).symm) ≪≫
      (smulReindexReconstruction σ g).unitIso.symm.app (simple _ (σ a)))

/-- The isomorphism `smulReindexEquivalenceSimpleIso` is adjoint to the inclusion of `simple a`,
as the summand `simple (σ⁻¹ (σ a))`, in the reconstruction of `simple (σ a)`. -/
@[simp]
theorem smulReindexEquivalenceSimpleIso_hom (a : ι) :
    (smulReindexEquivalenceSimpleIso (P := P) σ g a).hom =
      (changeFunctor _ _).map ((smulReindexReconstruction σ g).inverse.map
        (eqToHom (congrArg (simple _) (σ.symm_apply_apply a).symm) ≫
          Reconstruction.incl _ (fun k ↦ simple _ (σ.symm k)) (simple _ (σ a)) (σ a) default) ≫
        (smulReindexReconstruction σ g).unitInv.app (simple _ (σ a))) :=
  congrArg (fun f ↦ (changeFunctor _ _).map
    ((smulReindexReconstruction σ g).inverse.map (eqToHom _ ≫ f) ≫
      (smulReindexReconstruction σ g).unitInv.app _)) (Reconstruction.simpleIso_inv _ _ (σ a))

/-- The inverse of `smulReindexEquivalenceSimpleIso` is adjoint to the projection of the
reconstruction of `simple (σ a)` onto its summand `simple (σ⁻¹ (σ a))`, which is `simple a`. -/
@[simp]
theorem smulReindexEquivalenceSimpleIso_inv (a : ι) :
    (smulReindexEquivalenceSimpleIso (P := P) σ g a).inv =
      (changeFunctor _ _).map ((smulReindexReconstruction σ g).unit.app (simple _ (σ a)) ≫
        (smulReindexReconstruction σ g).inverse.map
          (Reconstruction.proj _ (fun k ↦ simple _ (σ.symm k)) (simple _ (σ a)) (σ a) default ≫
            eqToHom (congrArg (simple _) (σ.symm_apply_apply a)))) :=
  congrArg (fun f ↦ (changeFunctor _ _).map ((smulReindexReconstruction σ g).unit.app _ ≫
    (smulReindexReconstruction σ g).inverse.map (f ≫ eqToHom _)))
    (Reconstruction.simpleIso_hom _ _ (σ a))

end SmulReindex

/-- **A relabeling and a gauge give a linear monoidal equivalence of models.** The equivalence
realizes the relabeling `σ`: it sends the simple object `a` to the simple object `σ a`. -/
theorem exists_linear_monoidal_equivalence (P : FSymbols R N) (σ : N.Equiv N')
    (g : N'.gaugeGroup R) :
    ∃ E : Model P.toPreFSymbols ≌ Model (g • P.reindex σ).toPreFSymbols,
      E.functor.Linear R ∧ Nonempty E.functor.Monoidal ∧
        ∀ a, Nonempty (E.functor.obj (simple P.toPreFSymbols a) ≅
          simple (g • P.reindex σ).toPreFSymbols (σ a)) :=
  ⟨smulReindexEquivalence σ g, inferInstance, ⟨inferInstance⟩,
    fun a ↦ ⟨smulReindexEquivalenceSimpleIso σ g a⟩⟩

/-- **Classification of models.** Over a nontrivial commutative ring, the models of `P` and `Q` are
related by an `R`-linear monoidal equivalence if and only if `Q` is obtained from `P` by an
isomorphism of the fusion rules and a normalized gauge. -/
theorem exists_linear_monoidal_equivalence_iff [Nontrivial R] (P : FSymbols R N)
    (Q : FSymbols R N') :
    (∃ E : Model P.toPreFSymbols ≌ Model Q.toPreFSymbols,
      E.functor.Linear R ∧ Nonempty E.functor.Monoidal) ↔
      ∃ (σ : N.Equiv N') (g : N'.gaugeGroup R), Q = g • P.reindex σ := by
  constructor
  · rintro ⟨E, _, ⟨_⟩⟩
    obtain ⟨σ, g, -, h⟩ := exists_eq_smul_reindex E.functor
    exact ⟨σ, g, h⟩
  · rintro ⟨σ, g, rfl⟩
    obtain ⟨E, hE, hE', -⟩ := exists_linear_monoidal_equivalence P σ g
    exact ⟨E, hE, hE'⟩

/-- **Classification of models over fixed fusion rules.** Over a nontrivial commutative ring, the
models of F-symbols `P` and `Q` for the same fusion rules `N` are related by an `R`-linear
monoidal equivalence if and only if `Q` lies in the orbit of `P` under the group of relabelings
and gauges. -/
theorem exists_linear_monoidal_equivalence_iff_mem_orbit [Nontrivial R] (P Q : FSymbols R N) :
    (∃ E : Model P.toPreFSymbols ≌ Model Q.toPreFSymbols,
      E.functor.Linear R ∧ Nonempty E.functor.Monoidal) ↔
      Q ∈ MulAction.orbit (N.RelabelingGaugeGroup R) P := by
  rw [exists_linear_monoidal_equivalence_iff, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨σ, g, h⟩ ↦ ⟨⟨g, σ⟩, h.symm⟩, fun ⟨x, h⟩ ↦ ⟨x.right, x.left, h.symm⟩⟩

end TauCeti.FSymbols.Model
