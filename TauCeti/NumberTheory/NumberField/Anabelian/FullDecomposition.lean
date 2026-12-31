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
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
import TauCeti.NumberTheory.NumberField.PlacesOver.PadicEmbedding
import TauCeti.NumberTheory.NumberField.PlacesOver.ValuationSubring
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Topology
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Decomposition groups over solvably closed fields are full

Let `Ω` be a solvably closed field algebraic over `ℚ`, for instance `ℚ^alg` or the maximal solvable
extension of `ℚ`. Every embedding of `Ω` in `ℚ_pᵃˡᵍ` has dense image
(`RingHom.denseRange_padicAlgCl`), so `Ω` is dense in every algebraic extension `L` for every finite
place of `L`, and an automorphism of `L` over `Ω` that fixes a finite place is trivial.

Suppose that `Ω` is moreover normal over a field `K`, and let `w` be a finite place of a Galois
extension `L / K` containing `Ω`, for instance an algebraic closure of `K`. Restriction to `Ω` maps
the decomposition group of `w` in `Gal(L/K)` onto that of `w.under Ω` in `Gal(Ω/K)`, and it is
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
  algebraic extensions at every finite place.
* `AbsoluteValue.Place.stabilizer_eq_bot_of_isSolvablyClosed`: over a solvably closed field the
  decomposition groups of finite places are trivial.
* `AbsoluteValue.Place.exists_absoluteGaloisGroup_continuousMulEquiv_stabilizer`: over a number
  field `K`, the decomposition group of a finite place of a solvably closed normal extension is
  the absolute Galois group of the completion of `K`, compatibly with an embedding of the extension
  in the algebraic closure of the completion.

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

/-- **A solvably closed field is dense at every finite place.** If `L` is algebraic over `ℚ` and
contains the solvably closed field `Ω`, then every element of `L` can be approximated by elements of
`Ω` for every finite place `w` of `L`. -/
theorem exists_apply_sub_algebraMap_lt {w : Place L} (hw : IsNonarchimedean w.val) (x : L) {ε : ℝ}
    (hε : 0 < ε) : ∃ a : Ω, w (x - algebraMap Ω L a) < ε := by
  obtain ⟨p, _, hp⟩ := w.isNonarchimedean_iff.mp hw
  obtain ⟨e, he⟩ := exists_forall_apply_eq_norm_padicAlgCl hp
  obtain ⟨a, ha⟩ :=
    (e.comp (algebraMap Ω L)).denseRange_padicAlgCl.exists_dist_lt (e x) hε
  exact ⟨a, by rwa [he, map_sub, ← dist_eq_norm]⟩

variable {K : Type*} [Field K] [Algebra K L]

/-- An automorphism in the decomposition group of a finite place that fixes a solvably closed
subfield pointwise is trivial. -/
private theorem eq_one_of_mem_stabilizer {w : Place L} (hw : IsNonarchimedean w.val)
    {σ : L ≃ₐ[K] L} (hσ : σ ∈ stabilizer (L ≃ₐ[K] L) w)
    (h : ∀ a : Ω, σ (algebraMap Ω L a) = algebraMap Ω L a) : σ = 1 := by
  have hσw (y : L) : w (σ y) = w y := by
    conv_rhs => rw [← mem_stabilizer_iff.mp (inv_mem hσ), smul_apply, inv_inv, AlgEquiv.smul_def]
  refine AlgEquiv.ext fun x ↦ sub_eq_zero.mp <| (map_eq_zero w).mp ?_
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (apply_nonneg w _)
  obtain ⟨a, ha⟩ := exists_apply_sub_algebraMap_lt (Ω := Ω) hw x hε
  -- `σ x - x = σ (x - a) - (x - a)`, and both terms are small
  have hsub : σ x - x = σ (x - algebraMap Ω L a) - (x - algebraMap Ω L a) := by
    rw [map_sub, h, sub_sub_sub_cancel_right]
  rw [AlgEquiv.one_apply, zero_add, hsub, sub_eq_add_neg, coe_apply]
  refine (hw _ _).trans_lt (max_lt ((hσw _).trans_lt ha) ?_)
  rwa [AbsoluteValue.map_neg, ← coe_apply]

/-- **Over a solvably closed field, decomposition groups are trivial.** If `Ω` is solvably closed
and `L` is an extension of `Ω` algebraic over `ℚ`, then the only automorphism of `L` over `Ω` fixing
a given finite place of `L` is the identity. -/
theorem stabilizer_eq_bot_of_isSolvablyClosed {w : Place L} (hw : IsNonarchimedean w.val) :
    stabilizer (L ≃ₐ[Ω] L) w = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).mpr fun σ hσ ↦ eq_one_of_mem_stabilizer (Ω := Ω) hw hσ σ.commutes

end Dense

section Restrict

variable (K Ω : Type*) {L : Type*} [Field K] [Field Ω] [CharZero Ω] [IsSolvablyClosed Ω] [Field L]
  [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra K Ω] [Algebra K L] [Algebra Ω L]
  [IsScalarTower K Ω L] [IsGalois K L] [Normal K Ω]

omit [Algebra.IsAlgebraic ℚ L] in
/-- The decomposition group of a finite place of a Galois extension is compact. -/
private theorem compactSpace_stabilizer {w : Place L} (hw : IsNonarchimedean w.val) :
    CompactSpace (stabilizer (L ≃ₐ[K] L) w) := by
  rw [stabilizer_eq_decompositionSubgroup w hw]
  infer_instance

omit [IsSolvablyClosed Ω] [Algebra.IsAlgebraic ℚ L] in
/-- Restriction to `Ω`, as a homomorphism from the decomposition group of `w` to that of the place
of `Ω` below `w`. -/
private noncomputable def stabilizerRestrictHom (w : Place L) :
    stabilizer (L ≃ₐ[K] L) w →* stabilizer (Ω ≃ₐ[K] Ω) (w.under Ω) :=
  ((AlgEquiv.restrictNormalHom Ω).comp (stabilizer (L ≃ₐ[K] L) w).subtype).codRestrict _ fun σ ↦
    map_stabilizer_restrictNormalHom (k := K) Ω w ▸ Subgroup.mem_map_of_mem _ σ.property

omit [IsSolvablyClosed Ω] [Algebra.IsAlgebraic ℚ L] in
private theorem continuous_stabilizerRestrictHom (w : Place L) :
    Continuous (stabilizerRestrictHom K Ω w) := by
  have hcont : Continuous (AlgEquiv.restrictNormalHom Ω : (L ≃ₐ[K] L) →* (Ω ≃ₐ[K] Ω)) :=
    AlgHom.restrictNormalHom_toAlgHom (F := K) (M := Ω) (K := L) ▸
      (IsScalarTower.toAlgHom K Ω L).continuous_restrictNormalHom
  exact (hcont.comp continuous_subtypeVal).subtype_mk _

private theorem bijective_stabilizerRestrictHom {w : Place L} (hw : IsNonarchimedean w.val) :
    Function.Bijective (stabilizerRestrictHom K Ω w) := by
  refine ⟨(injective_iff_map_eq_one _).mpr fun σ hσ ↦ Subtype.ext <|
    eq_one_of_mem_stabilizer (Ω := Ω) hw σ.property fun a ↦ ?_, fun σ ↦ ?_⟩
  · rw [← AlgEquiv.restrictNormal_commutes]
    exact congrArg (algebraMap Ω L) (DFunLike.congr_fun (congrArg Subtype.val hσ) a)
  · obtain ⟨τ, hτ, h⟩ := (map_stabilizer_restrictNormalHom (k := K) Ω w).ge σ.property
    exact ⟨⟨τ, hτ⟩, Subtype.ext h⟩

/-- **Restriction to a solvably closed subextension is an isomorphism on decomposition groups.** Let
`L / K` be a Galois extension algebraic over `ℚ`, for instance an algebraic closure of `K`, and `Ω`
a solvably closed normal subextension. For a finite place `w` of `L`, restriction of automorphisms
to `Ω` is an isomorphism of topological groups from the decomposition group of `w` in `Gal(L/K)`
onto the decomposition group of `w.under Ω` in `Gal(Ω/K)`. -/
noncomputable def stabilizerRestrictEquiv (w : Place L) (hw : IsNonarchimedean w.val) :
    stabilizer (L ≃ₐ[K] L) w ≃ₜ* stabilizer (Ω ≃ₐ[K] Ω) (w.under Ω) :=
  have := compactSpace_stabilizer K hw
  have : T2Space (Ω ≃ₐ[K] Ω) := krullTopology_t2
  .ofBijectiveOfCompact (stabilizerRestrictHom K Ω w) (continuous_stabilizerRestrictHom K Ω w)
    (bijective_stabilizerRestrictHom K Ω hw)

/-- `stabilizerRestrictEquiv` is restriction of automorphisms. -/
@[simp]
theorem coe_stabilizerRestrictEquiv_apply (w : Place L) (hw : IsNonarchimedean w.val)
    (σ : stabilizer (L ≃ₐ[K] L) w) :
    (stabilizerRestrictEquiv K Ω w hw σ : Ω ≃ₐ[K] Ω) =
      AlgEquiv.restrictNormalHom Ω (σ : L ≃ₐ[K] L) :=
  -- the bijection of `ContinuousMulEquiv.ofBijectiveOfCompact` is the given homomorphism
  have := compactSpace_stabilizer K hw
  congrArg Subtype.val (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) σ)

end Restrict

section NumberField

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsSolvablyClosed Ω]
  [Algebra K Ω] [Normal K Ω]

/-- **Over a solvably closed field the decomposition groups are full local Galois groups.** Let `K`
be a number field, `Ω` a solvably closed normal extension of `K`, and `w` a place of `Ω` over the
finite place `v` of `K`. There are an embedding `τ` of `Ω` in the algebraic closure of the
completion `K_v` and an isomorphism `φ` of topological groups from the absolute Galois group of
`K_v` onto the decomposition group of `w` in `Gal(Ω/K)`, such that `τ` intertwines `φ σ` with
`σ`. -/
theorem exists_absoluteGaloisGroup_continuousMulEquiv_stabilizer {w : Place Ω}
    {v : HeightOneSpectrum (𝓞 K)} (hv : w.under K = (FinitePlace.mk v).toPlace) :
    ∃ (τ : Ω →ₐ[K] AlgebraicClosure (v.adicCompletion K))
      (φ : Field.absoluteGaloisGroup (v.adicCompletion K) ≃ₜ* stabilizer (Ω ≃ₐ[K] Ω) w),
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
      ← RingHom.place_eq_relativeAbsValue_padicPrime]
    rfl
  -- the decomposition group of `w` is that of the valuation subring induced by `e`
  have hstab : ((PadicAlgCl.integerValuationSubring p).comap e).decompositionSubgroup K =
      stabilizer (Ω ≃ₐ[K] Ω) w := by
    rw [stabilizer_eq_decompositionSubgroup w hw]
    congr 1
    ext x
    rw [ValuationSubring.mem_comap, PadicAlgCl.mem_integerValuationSubring,
      mem_valuationSubring_iff, ← coe_apply, he]
  rw [← hstab]
  exact ⟨toAlgebraicClosureAdicCompletion K e, absoluteGaloisGroupEquivDecompositionSubgroup K e,
    toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e⟩

end NumberField

end AbsoluteValue.Place
