/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Comap
public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Model
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Relabeling
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.FusionBasis
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.Monoidal

/-!
# Classification of F-symbol models up to relabeling and gauge

The F-symbols extracted from a monoidal linear category depend on two choices: the split simple
family `S` together with its labeling by the fusion rules, and the fusion basis. This file shows
that, over a commutative semiring with the strong rank condition, these are the only ambiguities.
Two split simple families of the same category are matched by an isomorphism of fusion rules `σ`,
and the F-symbols extracted from fusion bases of the two differ by the relabeling `σ` followed by a
normalized gauge (`TauCeti.FusionBasis.exists_fSymbols_eq_smul_reindex`).

Applied to the models of F-symbols, this classifies them. Over a nontrivial commutative ring, the
models of `P` and `Q` are related by an `R`-linear monoidal equivalence if and only if
`Q = g • P.reindex σ` for an isomorphism of fusion rules `σ` and a normalized gauge `g`
(`TauCeti.FSymbols.Model.exists_monoidal_equivalence_iff`). The relabeling `σ` is the action of the
equivalence on simple objects. For F-symbols over the same fusion rules, the condition says that
`Q` lies in the orbit of `P` under the group of relabelings and gauges
(`TauCeti.FSymbols.Model.exists_monoidal_equivalence_iff_mem_orbit`).

The equivalences classified here are `R`-linear. Semilinear monoidal equivalences, which can
relate F-symbols that are not gauge equivalent, such as Galois-conjugate ones, are not covered.

## Main results

* `TauCeti.FusionBasis.exists_fSymbols_eq_smul_reindex`: the F-symbols extracted from fusion bases
  of two split simple families of one category differ by a relabeling and a gauge.
* `TauCeti.FSymbols.Model.exists_eq_smul_reindex_of_equivalence`: an `R`-linear monoidal
  equivalence of models sends simple objects to simple objects, along an isomorphism of fusion
  rules `σ`, and the F-symbols differ by `σ` and a gauge.
* `TauCeti.FSymbols.Model.smulReindexEquivalence`: conversely, the `R`-linear monoidal
  equivalence from the model of `P` to the model of `g • P.reindex σ`, which sends `simple a` to
  `simple (σ a)` (`TauCeti.FSymbols.Model.smulReindexEquivalenceSimpleIso`). Its unit comparison
  and tensorator are computed from those of the reconstruction it inverts
  (`TauCeti.FSymbols.Model.smulReindexEquivalence_ε`,
  `TauCeti.FSymbols.Model.smulReindexEquivalence_μ`);
  `TauCeti.FSymbols.Model.exists_equivalence_of_eq_smul_reindex` is its existential form.
* `TauCeti.FSymbols.Model.exists_monoidal_equivalence_iff` and
  `TauCeti.FSymbols.Model.exists_monoidal_equivalence_iff_mem_orbit`: the classification.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, AMS Mathematical Surveys
  and Monographs 205 (2015), §4.10, p. 78: categorifications of a based ring are the solutions of
  the pentagon equations modulo gauge, over a field.
* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, (239)–(242), and §E.7.3, over `ℂ`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Module

universe w v u u' u''

namespace TauCeti.FusionBasis

variable {R : Type w} [CommSemiring R] [StrongRankCondition R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  [HasFiniteBiproducts C] [MonoidalPreadditive C] [MonoidalLinear R C]
variable {ι : Type u'} [Fintype ι] [DecidableEq ι] {ι' : Type u''} [Fintype ι'] [DecidableEq ι']
  {N : FusionRules ι} {N' : FusionRules ι'} {S : ι → C} {T : ι' → C}

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [MonoidalPreadditive C]
  [MonoidalLinear R C] in
/-- A bijection of labels matching two families with fusion bases up to isomorphism preserves the
unit label and the multiplicities, which are the ranks of the fusion spaces. -/
private def fusionRulesEquivOfIso (φ : FusionBasis R S N) (ψ : FusionBasis R T N')
    (hT : IsSplitSimpleFamily R T) (σ : ι ≃ ι') (hσ : ∀ a, Nonempty (S a ≅ T (σ a))) :
    N.Equiv N' where
  toEquiv := σ
  map_unit' := by
    obtain ⟨e⟩ := hσ N.unit
    exact hT.eq_of_iso (e.symm ≪≫ φ.unitIso.symm ≪≫ ψ.unitIso)
  map_N' a b c := by
    obtain ⟨ea⟩ := hσ a
    obtain ⟨eb⟩ := hσ b
    obtain ⟨ec⟩ := hσ c
    rw [Equiv.toFun_as_coe, ← ψ.finrank_hom, ← φ.finrank_hom,
      (Linear.homCongr R (tensorIso ea eb) ec).finrank_eq]

/-- **Extracted F-symbols are unique up to relabeling and gauge.** Let `S` and `T` be split simple
families of one monoidal linear category, with fusion bases `φ` for the fusion rules `N` and `ψ`
for `N'`. Then there is an isomorphism of fusion rules `σ : N ≃ N'` with `S a ≅ T (σ a)` for every
label `a`, and a normalized gauge `g`, such that the F-symbols of `ψ` are those of `φ` relabeled
along `σ` and then transformed by `g`. -/
theorem exists_fSymbols_eq_smul_reindex (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)
    (ψ : FusionBasis R T N') (hT : IsSplitSimpleFamily R T) :
    ∃ σ : N.Equiv N', (∀ a, Nonempty (S a ≅ T (σ a))) ∧
      ∃ g : N'.gaugeGroup R, ψ.fSymbols hT = g • (φ.fSymbols hS).reindex σ := by
  obtain ⟨σ₀, hσ₀⟩ := hS.exists_equiv_nonempty_iso hT
  let σ := fusionRulesEquivOfIso φ ψ hT σ₀ hσ₀
  have hσ (a : ι) : Nonempty (S a ≅ T (σ a)) := hσ₀ a
  -- Relabel `φ` along `σ⁻¹` and transport it to `T`; it then has the F-symbols of `φ`, relabeled.
  let e (a : ι') : S (σ.symm a) ≅ T a :=
    (hσ (σ.symm a)).some ≪≫ eqToIso (congrArg T (σ.apply_symm_apply a))
  obtain ⟨g, hg⟩ := ((φ.comap σ.symm).congrIso e).exists_fSymbols_eq_smul hT ψ
  refine ⟨σ, hσ, g, ?_⟩
  rw [hg, congrIso_fSymbols _ _ (hS.comp_equiv σ.symm.toEquiv), comap_fSymbols,
    FusionRules.Equiv.symm_symm]

end TauCeti.FusionBasis

namespace TauCeti.FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {ι' : Type u'} [Fintype ι'] [DecidableEq ι']
  {R : Type v} [CommRing R] {N : FusionRules ι} {N' : FusionRules ι'}
  {P : FSymbols R N} {Q : FSymbols R N'}

/-- **An equivalence of models is a relabeling followed by a gauge.** Over a nontrivial commutative
ring, an `R`-linear monoidal equivalence `E` from the model of `P` to the model of `Q` sends each
simple object `simple a` to a simple object `simple (σ a)`, along an isomorphism of fusion rules
`σ`, and `Q = g • P.reindex σ` for a normalized gauge `g`. -/
theorem exists_eq_smul_reindex_of_equivalence [Nontrivial R]
    (E : Model P.toPreFSymbols ≌ Model Q.toPreFSymbols) [E.functor.Linear R]
    [E.functor.Monoidal] :
    ∃ σ : N.Equiv N', (∀ a, Nonempty (E.functor.obj (simple _ a) ≅ simple _ (σ a))) ∧
      ∃ g : N'.gaugeGroup R, Q = g • P.reindex σ := by
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have hS := (isSplitSimpleFamily_simple (P := P.toPreFSymbols)).map E.functor
  obtain ⟨σ, hσ, g, hg⟩ := (P.standardFusionBasis.map E.functor).exists_fSymbols_eq_smul_reindex
    hS Q.standardFusionBasis isSplitSimpleFamily_simple
  refine ⟨σ, hσ, g, ?_⟩
  rwa [standardFusionBasis_fSymbols, FusionBasis.map_fSymbols _ _ isSplitSimpleFamily_simple,
    standardFusionBasis_fSymbols] at hg

section InverseComparisons

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
  [MonoidalCategory D] (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- The inverse of the unit comparison of the inverse of a monoidal equivalence, in terms of the
unit comparison of its functor. -/
private theorem η_inverse_eq :
    η e.inverse = e.inverse.map (ε e.functor) ≫ e.unitInv.app (𝟙_ C) := by
  simp [← cancel_epi (ε e.inverse)]

/-- The inverse of the tensorator of the inverse of a monoidal equivalence, in terms of the
tensorator of its functor. -/
private theorem δ_inverse_eq (X Y : D) :
    δ e.inverse X Y =
      e.inverse.map ((e.counitInv.app X ⊗ₘ e.counitInv.app Y) ≫ μ e.functor _ _) ≫
        e.unitInv.app (e.inverse.obj X ⊗ e.inverse.obj Y) := by
  have h : e.counitInv.app (X ⊗ Y) ≫ e.functor.map (δ e.inverse X Y) =
      (e.counitInv.app X ⊗ₘ e.counitInv.app Y) ≫ μ e.functor _ _ := by
    rw [← cancel_epi (e.counit.app (X ⊗ Y)), ← cancel_epi (e.functor.map (μ e.inverse X Y))]
    simp [e.functor_map_μ_inverse_comp_counit_app_tensor_assoc]
  rw [← h]
  simp

end InverseComparisons

section SmulReindex

variable (σ : N.Equiv N') (g : N'.gaugeGroup R)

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
  have h := η_inverse_eq E
  rw [show Functor.LaxMonoidal.ε E.functor = _ from
    Reconstruction.extractedMonoidal_ε _ (g • P.standardFusionBasis.comap σ.symm)
      (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv)] at h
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
  have h := δ_inverse_eq E X Y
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

/-- **Relabeled and gauge transformed F-symbols have equivalent models.** For an isomorphism of
fusion rules `σ` and a normalized gauge `g`, the models of `P` and of `g • P.reindex σ` are
related by an `R`-linear monoidal equivalence, namely
`TauCeti.FSymbols.Model.smulReindexEquivalence`. -/
theorem exists_equivalence_of_eq_smul_reindex (σ : N.Equiv N') (g : N'.gaugeGroup R)
    (h : Q = g • P.reindex σ) :
    ∃ E : Model P.toPreFSymbols ≌ Model Q.toPreFSymbols,
      E.functor.Linear R ∧ Nonempty E.functor.Monoidal := by
  subst h
  exact ⟨smulReindexEquivalence σ g, inferInstance, ⟨inferInstance⟩⟩

/-- **Classification of models.** Over a nontrivial commutative ring, the models of F-symbols `P`
and `Q` are related by an `R`-linear monoidal equivalence if and only if `Q = g • P.reindex σ` for
an isomorphism of fusion rules `σ` and a normalized gauge `g`. -/
theorem exists_monoidal_equivalence_iff [Nontrivial R] :
    (∃ E : Model P.toPreFSymbols ≌ Model Q.toPreFSymbols,
      E.functor.Linear R ∧ Nonempty E.functor.Monoidal) ↔
      ∃ (σ : N.Equiv N') (g : N'.gaugeGroup R), Q = g • P.reindex σ := by
  refine ⟨fun ⟨E, _, ⟨_⟩⟩ ↦ ?_, fun ⟨σ, g, h⟩ ↦ exists_equivalence_of_eq_smul_reindex σ g h⟩
  obtain ⟨σ, -, g, h⟩ := exists_eq_smul_reindex_of_equivalence E
  exact ⟨σ, g, h⟩

/-- **Classification of models over fixed fusion rules.** Over a nontrivial commutative ring, the
models of F-symbols `P` and `Q` for the same fusion rules `N` are related by an `R`-linear
monoidal equivalence if and only if `Q` lies in the orbit of `P` under the group of relabelings
and gauges. -/
theorem exists_monoidal_equivalence_iff_mem_orbit [Nontrivial R] {Q : FSymbols R N} :
    (∃ E : Model P.toPreFSymbols ≌ Model Q.toPreFSymbols,
      E.functor.Linear R ∧ Nonempty E.functor.Monoidal) ↔
      Q ∈ MulAction.orbit (N.RelabelingGaugeGroup R) P := by
  rw [exists_monoidal_equivalence_iff, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨σ, g, h⟩ ↦ ⟨⟨g, σ⟩, h.symm⟩, fun ⟨x, h⟩ ↦ ⟨x.right, x.left, h.symm⟩⟩

end TauCeti.FSymbols.Model
