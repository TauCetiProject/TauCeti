/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.FieldTheory.SolvablyClosed
public import TauCeti.NumberTheory.NumberField.PlacesOver.Place
import TauCeti.Analysis.AbsoluteValue.RamificationComparison
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.AdicCompletion
import TauCeti.NumberTheory.NumberField.ComplexEmbedding.IsReal
import TauCeti.NumberTheory.NumberField.PlacesOver.DecompositionGroup
import TauCeti.NumberTheory.NumberField.PlacesOver.InfinitePlace.Comparison
import TauCeti.NumberTheory.NumberField.PlacesOver.PadicEmbedding
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Decomposition groups over solvably closed fields are full

Let `Ω` be a solvably closed field algebraic over `ℚ`, for instance `ℚ^alg` or the maximal solvable
extension of `ℚ`. Every embedding of `Ω` in `ℚ_pᵃˡᵍ` or `ℂ` has dense image
(`RingHom.denseRange_padicAlgCl`, and `TauCeti.NumberField.denseRange_of_not_isReal` since `Ω` has
no real embedding), so `Ω` is dense in every algebraic extension `L` for every place of `L`, finite
or infinite, and an automorphism of `L` over `Ω` that fixes a place is trivial.

Suppose that `Ω` is moreover normal over a field `K`, and let `w` be a place of a Galois extension
`L / K` containing `Ω`, for instance an algebraic closure of `K`. Restriction to `Ω` maps the
decomposition group of `w` in `Gal(L/K)` onto that of `w.under Ω` in `Gal(Ω/K)`, and it is
injective by the previous paragraph. So passing from `L` to `Ω` loses nothing locally. If `K` is a
number field, the decomposition group of a finite place `w` of `Ω` is the full absolute Galois group
of the completion of `K` at the place below `w`, although `Gal(Ω/K)` can be a proper quotient of the
absolute Galois group of `K`. These statements fail for the maximal abelian extension of `ℚ`, whose
decomposition groups are abelian.

As elsewhere, the decomposition group of `w` is `MulAction.stabilizer (Ω ≃ₐ[K] Ω) w`.

## Main definitions

* `AbsoluteValue.Place.stabilizerRestrictEquiv`: restriction to a solvably closed subextension, as
  an isomorphism of topological groups between decomposition groups.

## Main results

* `AbsoluteValue.Place.exists_apply_sub_algebraMap_lt`: a solvably closed field is dense in its
  algebraic extensions at every place.
* `AbsoluteValue.Place.stabilizer_eq_bot_of_isSolvablyClosed`: over a solvably closed field the
  decomposition groups are trivial.
* `AbsoluteValue.Place.exists_absoluteGaloisGroup_continuousMulEquiv_stabilizer`: over a number
  field `K`, the decomposition group of a finite place of a solvably closed normal extension is
  the absolute Galois group of the completion of `K`, compatibly with an embedding of the extension
  in the algebraic closure of the completion that induces the place.

## References

* J. Neukirch, *Kennzeichnung der endlich-algebraischen Zahlkörper durch die Galoisgruppe der
  maximal auflösbaren Erweiterungen*, J. reine angew. Math. 238 (1969), 135–147, Lemma 5.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
  Chapter XII, §1.
-/

public section

open IsDedekindDomain MulAction NumberField TauCeti TauCeti.PadicAlgCl

namespace AbsoluteValue.Place

section Dense

variable {Ω L : Type*} [Field Ω] [IsSolvablyClosed Ω] [Field L] [CharZero L]
  [Algebra.IsAlgebraic ℚ L] [Algebra Ω L]

/-- **A solvably closed field is dense at every place.** If `L` is algebraic over `ℚ` and contains
the solvably closed field `Ω`, then every element of `L` can be approximated by elements of `Ω` for
every place `w` of `L`, finite or infinite. -/
theorem exists_apply_sub_algebraMap_lt (w : Place L) (x : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Ω, w (x - algebraMap Ω L a) < ε := by
  by_cases hw : IsNonarchimedean w.val
  · obtain ⟨p, _, hp⟩ := w.isNonarchimedean_iff.mp hw
    obtain ⟨e, he⟩ := exists_forall_apply_eq_norm_padicAlgCl hp
    obtain ⟨a, ha⟩ :=
      (e.comp (algebraMap Ω L)).denseRange_padicAlgCl.exists_dist_lt (e x) hε
    exact ⟨a, by rwa [he, map_sub, ← dist_eq_norm]⟩
  · obtain ⟨φ, hφ⟩ := w.exists_forall_apply_eq_norm hw
    have hΩ : ¬ ComplexEmbedding.IsReal (φ.comp (algebraMap Ω L)) :=
      fun h ↦ isEmptyElim h.embedding
    obtain ⟨a, ha⟩ := (TauCeti.NumberField.denseRange_of_not_isReal hΩ).exists_dist_lt (φ x) hε
    exact ⟨a, by rwa [hφ, map_sub, ← dist_eq_norm]⟩

/-- **Over a solvably closed field, decomposition groups are trivial.** If `Ω` is solvably closed
and `L` is an extension of `Ω` algebraic over `ℚ`, then the only automorphism of `L` over `Ω` fixing
a given place of `L` is the identity. -/
theorem stabilizer_eq_bot_of_isSolvablyClosed (w : Place L) : stabilizer (L ≃ₐ[Ω] L) w = ⊥ := by
  by_cases hw : IsNonarchimedean w.val
  · obtain ⟨p, _, hp⟩ := w.isNonarchimedean_iff.mp hw
    obtain ⟨e, he⟩ := exists_forall_apply_eq_norm_padicAlgCl hp
    refine (Subgroup.eq_bot_iff_forall _).mpr fun σ hσ ↦ AlgEquiv.ext fun x ↦ ?_
    rw [stabilizer_eq_decompositionSubgroup w hw,
      valuationSubring_eq_comap_integerValuationSubring hw he] at hσ
    -- the image of `Ω` is dense, and the decomposition group fixes its closure
    rw [AlgEquiv.one_apply, e.apply_eq_self_of_mem_decompositionSubgroup_of_mem_closure hσ
      ((e.comp (algebraMap Ω L)).denseRange_padicAlgCl (e x))]
  · -- `Ω` has no real embedding, so `w` is unramified over `Ω`
    rw [stabilizer_eq_stabilizer_infinitePlaceEquiv w hw]
    refine (InfinitePlace.isUnramified_iff.mpr (.inr ?_)).stabilizer_eq_bot
    exact InfinitePlace.not_isReal_iff_isComplex.mp fun h ↦
      isEmptyElim (InfinitePlace.embedding_of_isReal h)

end Dense

section Restrict

variable (K Ω : Type*) {L : Type*} [Field K] [Field Ω] [CharZero Ω] [IsSolvablyClosed Ω] [Field L]
  [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra K Ω] [Algebra K L] [Algebra Ω L]
  [IsScalarTower K Ω L] [IsGalois K L] [Normal K Ω]

private theorem bijective_stabilizerRestrictHom (w : Place L) :
    Function.Bijective (stabilizerRestrictHom (k := K) Ω w) := by
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mp ?_, surjective_stabilizerRestrictHom Ω w⟩
  rw [← Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective _),
    map_subtype_ker_stabilizerRestrictHom, stabilizer_eq_bot_of_isSolvablyClosed, Subgroup.map_bot]

/-- **Restriction to a solvably closed subextension is an isomorphism on decomposition groups.** Let
`L / K` be a Galois extension algebraic over `ℚ`, for instance an algebraic closure of `K`, and `Ω`
a solvably closed normal subextension. For a place `w` of `L`, finite or infinite, restriction of
automorphisms to `Ω` is an isomorphism of topological groups from the decomposition group of `w` in
`Gal(L/K)` onto the decomposition group of `w.under Ω` in `Gal(Ω/K)`. -/
noncomputable def stabilizerRestrictEquiv (w : Place L) :
    stabilizer (L ≃ₐ[K] L) w ≃ₜ* stabilizer (Ω ≃ₐ[K] Ω) (w.under Ω) :=
  have : T2Space (Ω ≃ₐ[K] Ω) := krullTopology_t2
  .ofBijectiveOfCompact (stabilizerRestrictHom Ω w) (continuous_stabilizerRestrictHom Ω w)
    (bijective_stabilizerRestrictHom K Ω w)

/-- `stabilizerRestrictEquiv` is restriction of automorphisms. -/
@[simp]
theorem coe_stabilizerRestrictEquiv_apply (w : Place L) (σ : stabilizer (L ≃ₐ[K] L) w) :
    (stabilizerRestrictEquiv K Ω w σ : Ω ≃ₐ[K] Ω) =
      AlgEquiv.restrictNormalHom Ω (σ : L ≃ₐ[K] L) := by
  rw [stabilizerRestrictEquiv, ContinuousMulEquiv.coe_ofBijectiveOfCompact,
    coe_stabilizerRestrictHom_apply]

/-- The inverse of `stabilizerRestrictEquiv` lifts automorphisms: the restriction to `Ω` of the lift
of `τ` is `τ`. -/
@[simp]
theorem restrictNormalHom_stabilizerRestrictEquiv_symm_apply (w : Place L)
    (τ : stabilizer (Ω ≃ₐ[K] Ω) (w.under Ω)) :
    AlgEquiv.restrictNormalHom Ω ((stabilizerRestrictEquiv K Ω w).symm τ : L ≃ₐ[K] L) =
      (τ : Ω ≃ₐ[K] Ω) := by
  rw [← coe_stabilizerRestrictEquiv_apply K Ω w, ContinuousMulEquiv.apply_symm_apply]

end Restrict

section NumberField

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsSolvablyClosed Ω]
  [Algebra K Ω] [Normal K Ω]

/-- **Over a solvably closed field the decomposition groups are full local Galois groups.** Let `K`
be a number field, `Ω` a solvably closed normal extension of `K`, and `w` a place of `Ω` over the
finite place `v` of `K`. There are an embedding `τ` of `Ω` in the algebraic closure of the
completion `K_v` and an isomorphism `φ` of topological groups from the absolute Galois group of
`K_v` onto the decomposition group of `w` in `Gal(Ω/K)`, such that `τ` induces `w`, that is,
`w x ≤ 1` exactly when `τ x` is integral over the ring of integers of `K_v`, and `τ` intertwines
`φ σ` with `σ`. -/
theorem exists_absoluteGaloisGroup_continuousMulEquiv_stabilizer {w : Place Ω}
    {v : HeightOneSpectrum (𝓞 K)} (hv : w.under K = (FinitePlace.mk v).toPlace) :
    ∃ (τ : Ω →ₐ[K] AlgebraicClosure (v.adicCompletion K))
      (φ : Field.absoluteGaloisGroup (v.adicCompletion K) ≃ₜ* stabilizer (Ω ≃ₐ[K] Ω) w),
      (∀ x : Ω, w x ≤ 1 ↔ IsIntegral (v.adicCompletionIntegers K) (τ x)) ∧
        ∀ (σ : Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K)) (x : Ω),
          τ ((φ σ : Ω ≃ₐ[K] Ω) x) = σ (τ x) := by
  have : Algebra.IsAlgebraic ℚ Ω := .trans ℚ K Ω
  have hw : IsNonarchimedean w.val :=
    (isNonarchimedean_iff_of_liesOver (K := K) w.val (w.under K).val).mpr
      (hv ▸ (FinitePlace.mk v).isNonarchimedean_toPlace)
  obtain ⟨p, _, hp⟩ := w.isNonarchimedean_iff.mp hw
  obtain ⟨e, he⟩ := exists_forall_apply_eq_norm_padicAlgCl hp
  -- `v` is the prime of `K` induced by `e`
  obtain rfl : (e.comp (algebraMap K Ω)).padicPrime p = v := by
    refine FinitePlace.mk_eq_iff.mp (FinitePlace.toPlace_injective (Eq.trans ?_ hv))
    refine Place.ext fun x ↦ ?_
    rw [under_apply, he, coe_apply, FinitePlace.val_toPlace,
      ← RingHom.place_eq_relativeAbsValue_padicPrime, place_apply, RingHom.comp_apply]
  -- the decomposition group of `w` is that of the valuation subring induced by `e`
  have hstab : ((PadicAlgCl.integerValuationSubring p).comap e).decompositionSubgroup K =
      stabilizer (Ω ≃ₐ[K] Ω) w := by
    rw [stabilizer_eq_decompositionSubgroup w hw,
      valuationSubring_eq_comap_integerValuationSubring hw he]
  rw [← hstab]
  exact ⟨toAlgebraicClosureAdicCompletion K e, absoluteGaloisGroupEquivDecompositionSubgroup K e,
    fun x ↦ by rw [isIntegral_toAlgebraicClosureAdicCompletion_iff, he],
    toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e⟩

end NumberField

end AbsoluteValue.Place
