/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.FusionBasis
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Linear
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.Monoidal

/-!
# Classification of models of F-symbols up to linear monoidal equivalence

Over a nontrivial commutative ring `R`, the models of two systems of F-symbols `P` and `Q` are
related by an `R`-linear monoidal equivalence if and only if `Q` is obtained from `P` by a
relabeling of the simple objects and a normalized gauge.

## Main results

* `TauCeti.FSymbols.Model.exists_eq_smul_reindex`: a linear monoidal equivalence sends simple
  objects to simple objects, and this bijection is the relabeling of the classification.
* `TauCeti.FSymbols.Model.exists_linear_monoidal_equivalence`: a relabeling and a gauge give a
  linear monoidal equivalence that realizes the relabeling on simple objects, over any commutative
  ring.
* `TauCeti.FSymbols.Model.exists_linear_monoidal_equivalence_iff`: the classification.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Section 4.10, p. 78,
  for categorifications of a based ring over a field.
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

/-- **A relabeling and a gauge give a linear monoidal equivalence of models.** The equivalence
realizes the relabeling `σ`: it sends the simple object `a` to the simple object `σ a`. -/
theorem exists_linear_monoidal_equivalence (P : FSymbols R N) (σ : N.Equiv N')
    (g : N'.gaugeGroup R) :
    ∃ E : Model P.toPreFSymbols ≌ Model (g • P.reindex σ).toPreFSymbols,
      E.functor.Linear R ∧ Nonempty E.functor.Monoidal ∧
        ∀ a, Nonempty (E.functor.obj (simple P.toPreFSymbols a) ≅
          simple (g • P.reindex σ).toPreFSymbols (σ a)) := by
  have hP := isSplitSimpleFamily_simple (P := P.toPreFSymbols)
  have hS := hP.comp_equiv σ.symm.toEquiv
  have h : (g • P.standardFusionBasis.comap σ.symm).fSymbols hS = g • P.reindex σ := by
    rw [FusionBasis.smul_fSymbols, FusionBasis.comap_fSymbols _ _ hP, standardFusionBasis_fSymbols,
      FusionRules.Equiv.symm_symm]
  rw [← h]
  -- Reconstruction from the relabeled and gauged fusion basis is an equivalence onto `Model P`.
  let E := Reconstruction.equivalence
    ((g • P.standardFusionBasis.comap σ.symm).fSymbols hS).toPreFSymbols _ hS
  let : E.functor.Monoidal := Reconstruction.extractedEquivalenceMonoidal _ _ hS
  refine ⟨E.symm, inferInstanceAs (E.inverse.Linear R), ⟨E.inverseMonoidal⟩, fun a ↦ ⟨?_⟩⟩
  let e : E.functor.obj (simple _ (σ a)) ≅ simple P.toPreFSymbols a :=
    Reconstruction.simpleIso _ _ (σ a) ≪≫
      eqToIso (congrArg (simple P.toPreFSymbols) (σ.symm_apply_apply a))
  exact E.inverse.mapIso e.symm ≪≫ (E.unitIso.app _).symm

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

end TauCeti.FSymbols.Model
