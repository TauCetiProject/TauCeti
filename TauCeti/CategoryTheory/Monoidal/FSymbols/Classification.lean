/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Comap
public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Extraction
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
* `TauCeti.FSymbols.Model.exists_equivalence_of_eq_smul_reindex`: conversely, relabeled and gauge
  transformed F-symbols have `R`-linearly monoidally equivalent models.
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

/-- **Relabeled and gauge transformed F-symbols have equivalent models.** For an isomorphism of
fusion rules `σ` and a normalized gauge `g`, the models of `P` and of `g • P.reindex σ` are
related by an `R`-linear monoidal equivalence. -/
theorem exists_equivalence_of_eq_smul_reindex (σ : N.Equiv N') (g : N'.gaugeGroup R)
    (h : Q = g • P.reindex σ) :
    ∃ E : Model P.toPreFSymbols ≌ Model Q.toPreFSymbols,
      E.functor.Linear R ∧ Nonempty E.functor.Monoidal := by
  -- The model of `P` with the simple objects relabeled along `σ⁻¹`, in the standard fusion
  -- basis relabeled and transformed by `g`, has the F-symbols `Q`; reconstruct it.
  have hT := (isSplitSimpleFamily_simple (P := P.toPreFSymbols)).comp_equiv σ.symm.toEquiv
  have hQ : (g • P.standardFusionBasis.comap σ.symm).fSymbols hT = Q := by
    rw [h, FusionBasis.smul_fSymbols, FusionBasis.comap_fSymbols _ _ isSplitSimpleFamily_simple,
      standardFusionBasis_fSymbols, FusionRules.Equiv.symm_symm]
  subst hQ
  let E := Reconstruction.equivalence
    ((g • P.standardFusionBasis.comap σ.symm).fSymbols hT).toPreFSymbols _ hT
  exact ⟨E.symm, inferInstanceAs (E.inverse.Linear R), ⟨E.inverseMonoidal⟩⟩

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
