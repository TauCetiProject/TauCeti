/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Classification
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Equivariance
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.Braided
import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
import TauCeti.CategoryTheory.Monoidal.Functor
import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Extraction

/-!
# Classification of braided models up to linear braided equivalence

Let `X` be R-symbols for F-symbols `P`, and `Y` R-symbols for F-symbols `Q`, over a nontrivial
commutative ring `R`. The models of `P` and `Q`, braided by `X` and `Y`, are related by an
`R`-linear braided equivalence if and only if the pair `(Q, Y)` is obtained from `(P, X)` by a
relabeling of the simple objects and a normalized gauge. This is the braided form of the
classification in `TauCeti.CategoryTheory.Monoidal.FSymbols.Classification`.

## Main definitions

* `TauCeti.FSymbols.Model.changeBraided`: for equal F-symbols and R-symbols with equal matrices, the
  functor keeping graded bases and matrices is braided.
* `TauCeti.FSymbols.Model.smulReindexEquivalenceBraided`: the equivalence from the model of `P` to
  the model of `g • P.reindex σ` is braided for `X` and its relabeling and gauge change.

## Main results

* `TauCeti.FSymbols.Model.exists_sigma_eq_smul_reindex`: a linear braided equivalence of models
  comes from a relabeling and a gauge.
* `TauCeti.FSymbols.Model.exists_linear_braided_equivalence_iff`: the classification.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, (239)–(242), and §E.7.5, over `ℂ`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe v u u'

namespace TauCeti.FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {ι' : Type u'} [Fintype ι'] [DecidableEq ι']
  {R : Type v} [CommRing R] {N : FusionRules ι} {N' : FusionRules ι'}

/-- For equal F-symbols `P` and `Q`, and R-symbols for them with the same matrices, the functor
`Model P ⥤ Model Q` keeping graded bases and matrices is braided. Its monoidal structure is
`TauCeti.FSymbols.Model.changeMonoidal`. -/
@[instance_reducible]
def changeBraided {P Q : FSymbols R N} (h : P = Q) (X : RSymbols P) (Y : RSymbols Q)
    (hR : X.R = Y.R) :
    letI := X.braidedCategory
    letI := Y.braidedCategory
    (changeFunctor P.toPreFSymbols Q.toPreFSymbols).Braided :=
  letI := X.braidedCategory
  letI := Y.braidedCategory
  { changeMonoidal h with
    braided V W := by
      subst h
      obtain rfl : X = Y := RSymbols.ext hR
      rw [changeMonoidal_μ, changeMonoidal_μ]
      exact (Category.id_comp _).trans (Category.comp_id _).symm }

/-- The monoidal structure of `TauCeti.FSymbols.Model.changeBraided` is
`TauCeti.FSymbols.Model.changeMonoidal`. -/
@[simp]
theorem changeBraided_toMonoidal {P Q : FSymbols R N} (h : P = Q) (X : RSymbols P)
    (Y : RSymbols Q) (hR : X.R = Y.R) :
    letI := X.braidedCategory
    letI := Y.braidedCategory
    (changeBraided h X Y hR).toMonoidal = changeMonoidal h :=
  (rfl)

section Functor

variable [Nontrivial R] {P : FSymbols R N} {Q : FSymbols R N'} (X : RSymbols P) (Y : RSymbols Q)

/-- **A linear braided equivalence of models comes from a relabeling and a gauge**, which act on
the F-symbols and on the R-symbols. The relabeling is the bijection that the equivalence induces
between the simple objects. -/
theorem exists_sigma_eq_smul_reindex (F : Model P.toPreFSymbols ⥤ Model Q.toPreFSymbols)
    [F.IsEquivalence] [F.Linear R]
    (hF : letI := X.braidedCategory; letI := Y.braidedCategory; F.Braided) :
    ∃ (σ : N.Equiv N') (g : N'.gaugeGroup R),
      (∀ a, Nonempty (F.obj (simple P.toPreFSymbols a) ≅ simple Q.toPreFSymbols (σ a))) ∧
        (⟨Q, Y⟩ : Σ Q : FSymbols R N', RSymbols Q) = g • ⟨P.reindex σ, X.reindex σ⟩ := by
  let := X.braidedCategory
  let := Y.braidedCategory
  let := hF
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  have hP := isSplitSimpleFamily_simple (P := P.toPreFSymbols)
  have hQ := isSplitSimpleFamily_simple (P := Q.toPreFSymbols)
  -- Compare the image of the standard fusion basis of `P` with the standard fusion basis of `Q`.
  obtain ⟨σ, g, hσ, h⟩ := (P.standardFusionBasis.map F).exists_rSymbols_eq_smul_reindex
    Q.standardFusionBasis (hP.map F) hQ
  have hPX : (⟨(P.standardFusionBasis.map F).fSymbols (hP.map F),
      (P.standardFusionBasis.map F).rSymbols (hP.map F)⟩ : Σ P : FSymbols R N, RSymbols P) =
        ⟨P, X⟩ :=
    RSymbols.sigma_ext
      ((FusionBasis.map_fSymbols _ F hP _).trans P.standardFusionBasis_fSymbols)
      ((FusionBasis.map_rSymbols_R _ hP F _).trans X.standardFusionBasis_rSymbols_R)
  have hQY : (⟨Q.standardFusionBasis.fSymbols hQ, Q.standardFusionBasis.rSymbols hQ⟩ :
      Σ Q : FSymbols R N', RSymbols Q) = ⟨Q, Y⟩ :=
    RSymbols.sigma_ext Q.standardFusionBasis_fSymbols Y.standardFusionBasis_rSymbols_R
  refine ⟨σ, g, hσ, hQY.symm.trans (h.trans (congrArg (g • ·) ?_))⟩
  exact congrArg (fun x : Σ P : FSymbols R N, RSymbols P ↦
    (⟨x.1.reindex σ, x.2.reindex σ⟩ : Σ P : FSymbols R N', RSymbols P)) hPX

end Functor

section SmulReindex

variable {P : FSymbols R N} (σ : N.Equiv N') (g : N'.gaugeGroup R) (X : RSymbols P)

/-- In the model of `P` braided by `X`, the R-matrices of the standard fusion basis, relabeled along
`σ⁻¹` and then transformed by `g`, are those of `(X.reindex σ).changeGauge g`. -/
theorem smul_comap_standardFusionBasis_rSymbols_R :
    letI := X.braidedCategory
    ((g • P.standardFusionBasis.comap σ.symm).rSymbols
      (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv)).R =
        ((X.reindex σ).changeGauge g).R := by
  let := X.braidedCategory
  have hP := isSplitSimpleFamily_simple (P := P.toPreFSymbols)
  rw [FusionBasis.smul_rSymbols_R]
  funext a b c
  rw [RSymbols.changeGauge_toPreRSymbols, RSymbols.changeGauge_toPreRSymbols,
    PreRSymbols.changeGauge_R, PreRSymbols.changeGauge_R,
    P.standardFusionBasis.comap_rSymbols_R hP, FusionRules.Equiv.symm_symm,
    RSymbols.reindex_R, RSymbols.reindex_R, X.standardFusionBasis_rSymbols_R]

/-- **The relabel-and-gauge equivalence is braided**, for the braiding of the model of `P` given by
`X` and the braiding of the model of `g • P.reindex σ` given by the relabeling and the gauge change
of `X`. Its monoidal structure is `TauCeti.FSymbols.Model.smulReindexEquivalenceMonoidal`. This is
not an instance, because the braidings depend on the R-symbols. -/
@[instance_reducible]
def smulReindexEquivalenceBraided :
    letI := X.braidedCategory
    letI := ((X.reindex σ).changeGauge g).braidedCategory
    (smulReindexEquivalence (P := P) σ g).functor.Braided :=
  letI := X.braidedCategory
  letI := ((X.reindex σ).changeGauge g).braidedCategory
  letI Z := (g • P.standardFusionBasis.comap σ.symm).rSymbols
    (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv)
  letI := Z.braidedCategory
  letI : (smulReindexReconstruction (P := P) σ g).functor.Braided :=
    Reconstruction.extractedBraided _ (g • P.standardFusionBasis.comap σ.symm)
      (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv)
  letI := (smulReindexReconstruction (P := P) σ g).inverseBraided
  letI := changeBraided (smul_comap_standardFusionBasis_fSymbols (P := P) σ g) Z
    ((X.reindex σ).changeGauge g) (smul_comap_standardFusionBasis_rSymbols_R σ g X)
  inferInstanceAs ((smulReindexReconstruction σ g).inverse ⋙ changeFunctor _ _).Braided

/-- The monoidal structure of `TauCeti.FSymbols.Model.smulReindexEquivalenceBraided` is
`TauCeti.FSymbols.Model.smulReindexEquivalenceMonoidal`. -/
@[simp]
theorem smulReindexEquivalenceBraided_toMonoidal :
    letI := X.braidedCategory
    letI := ((X.reindex σ).changeGauge g).braidedCategory
    (smulReindexEquivalenceBraided σ g X).toMonoidal =
      smulReindexEquivalenceMonoidal (P := P) σ g := by
  let := X.braidedCategory
  -- Both sides are built in the same way from a monoidal structure on the reconstruction functor.
  exact congrArg (fun m : (smulReindexReconstruction (P := P) σ g).functor.Monoidal ↦
    letI := m
    letI := (smulReindexReconstruction (P := P) σ g).inverseMonoidal
    letI := changeMonoidal (smul_comap_standardFusionBasis_fSymbols (P := P) σ g)
    show (smulReindexEquivalence (P := P) σ g).functor.Monoidal from
      inferInstanceAs ((smulReindexReconstruction σ g).inverse ⋙ changeFunctor _ _).Monoidal)
    (Reconstruction.extractedBraided_toMonoidal _ (g • P.standardFusionBasis.comap σ.symm)
      (isSplitSimpleFamily_simple.comp_equiv σ.symm.toEquiv))

end SmulReindex

/-- **Classification of braided models.** Over a nontrivial commutative ring, the models of `P` and
`Q`, braided by the R-symbols `X` and `Y`, are related by an `R`-linear braided equivalence if and
only if the pair `(Q, Y)` is obtained from `(P, X)` by an isomorphism of the fusion rules and a
normalized gauge. -/
theorem exists_linear_braided_equivalence_iff [Nontrivial R] {P : FSymbols R N}
    {Q : FSymbols R N'} (X : RSymbols P) (Y : RSymbols Q) :
    letI := X.braidedCategory
    letI := Y.braidedCategory
    (∃ E : Model P.toPreFSymbols ≌ Model Q.toPreFSymbols,
      E.functor.Linear R ∧ Nonempty E.functor.Braided) ↔
      ∃ (σ : N.Equiv N') (g : N'.gaugeGroup R),
        (⟨Q, Y⟩ : Σ Q : FSymbols R N', RSymbols Q) = g • ⟨P.reindex σ, X.reindex σ⟩ := by
  constructor
  · rintro ⟨E, _, ⟨hE⟩⟩
    obtain ⟨σ, g, -, h⟩ := exists_sigma_eq_smul_reindex X Y E.functor hE
    exact ⟨σ, g, h⟩
  · rintro ⟨σ, g, h⟩
    rw [FusionRules.gaugeGroup.smul_sigma_mk] at h
    cases h
    exact ⟨smulReindexEquivalence σ g, inferInstance, ⟨smulReindexEquivalenceBraided σ g X⟩⟩

end TauCeti.FSymbols.Model
