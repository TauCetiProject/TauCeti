/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Comap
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
  linear monoidal equivalence, over any commutative ring.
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
  obtain ⟨s, hs⟩ := (hP.map F).exists_equiv_nonempty_iso hQ
  let e := fun a ↦ (hs a).some
  -- The image of the standard fusion basis of `P`, on the simple objects `simple (s a)` of `Q`.
  let φ := (P.standardFusionBasis.map F).congrIso e
  let σ : N.Equiv N' :=
    { s with
      map_unit' := hQ.eq_of_iso (φ.unitIso.symm ≪≫ Q.standardFusionBasis.unitIso)
      map_N' := fun a b c ↦
        (Q.standardFusionBasis.finrank_hom (s a) (s b) (s c)).symm.trans (φ.finrank_hom a b c) }
  have hsQ : IsSplitSimpleFamily R fun a ↦ simple Q.toPreFSymbols (σ a) :=
    hQ.comp_equiv σ.toEquiv
  -- Relabel it to a fusion basis of the simple objects of `Q`.
  let ψ := (φ.comap σ.symm).congrIso fun b ↦
    eqToIso (congrArg (simple Q.toPreFSymbols) (σ.apply_symm_apply b))
  have hψ : ψ.fSymbols hQ = P.reindex σ := by
    rw [FusionBasis.congrIso_fSymbols _ _ (hsQ.comp_equiv σ.symm.toEquiv) hQ,
      FusionBasis.comap_fSymbols _ _ hsQ, FusionBasis.congrIso_fSymbols _ _ (hP.map F) hsQ,
      FusionBasis.map_fSymbols _ F hP, standardFusionBasis_fSymbols, FusionRules.Equiv.symm_symm]
  obtain ⟨g, hg⟩ := ψ.exists_fSymbols_eq_smul hQ Q.standardFusionBasis
  exact ⟨σ, g, hs, by rw [← hψ, ← hg, standardFusionBasis_fSymbols]⟩

end Functor

/-- Relabeling and gauging F-symbols gives a model related by a linear monoidal equivalence. -/
theorem exists_linear_monoidal_equivalence (P : FSymbols R N) (σ : N.Equiv N')
    (g : N'.gaugeGroup R) :
    ∃ E : Model (g • P.reindex σ).toPreFSymbols ≌ Model P.toPreFSymbols,
      E.functor.Linear R ∧ Nonempty E.functor.Monoidal := by
  have hP := isSplitSimpleFamily_simple (P := P.toPreFSymbols)
  have hS := hP.comp_equiv σ.symm.toEquiv
  have h : (g • P.standardFusionBasis.comap σ.symm).fSymbols hS = g • P.reindex σ := by
    rw [FusionBasis.smul_fSymbols, FusionBasis.comap_fSymbols _ _ hP, standardFusionBasis_fSymbols,
      FusionRules.Equiv.symm_symm]
  rw [← h]
  exact ⟨Reconstruction.equivalence _ _ hS, inferInstance,
    ⟨Reconstruction.extractedEquivalenceMonoidal _ _ hS⟩⟩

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
    obtain ⟨E, _, ⟨_⟩⟩ := exists_linear_monoidal_equivalence P σ g
    exact ⟨E.symm, inferInstanceAs (E.inverse.Linear R), ⟨E.inverseMonoidal⟩⟩

end TauCeti.FSymbols.Model
