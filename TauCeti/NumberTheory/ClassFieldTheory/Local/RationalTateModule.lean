/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.CompletedIntegers
public import TauCeti.NumberTheory.ClassFieldTheory.Local.LubinTate
public import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
public import TauCeti.RingTheory.FormalGroup.LubinTate.RationalTateModule
import TauCeti.Analysis.Normed.Field.IsAlgClosed
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.RingTheory.FormalGroup.LubinTate.Polynomial

/-!
# The rational Tate module of a Lubin–Tate formal module over a local field

Let `K` be a nonarchimedean local field with uniformizer `π`, let `C` be the completion of its
algebraic closure, and let `g` be a Lubin–Tate series for `π`. Let `U` be the universal cover along
`π` of the Lubin–Tate formal module of `g`. Its points `U(𝒪_C)` over the integers of `C` form a
`K`-vector space on which the absolute Galois group of `K` acts linearly, and the action preserves
the rational Tate module `V`, the points whose zeroth coordinate is torsion. The representation
`U(𝒪_C)` with its subspace `V` depends only on `π`, up to isomorphism, so statements about it can be
checked for a Lubin–Tate polynomial. The space `V` is a line in `U(𝒪_C)`. Hence `V ∖ {0}` is a
torsor under `Kˣ`, and the orbits of `𝒪[K]ˣ` on it are distinguished by the normalized valuation.

The character through which the Galois group acts on the torsion points over `𝒪_C` is the
Lubin–Tate character of local class field theory, so the Galois group acts on `V` through this
character.

## Main definitions

* `TauCeti.ClassFieldTheory.CompletedUniversalCover`: the space `U(𝒪_C)`.
* `TauCeti.ClassFieldTheory.galoisUniversalCover`: the action of the absolute Galois group on
  `U(𝒪_C)`.
* `TauCeti.ClassFieldTheory.completedRationalTateModule`: the rational Tate module `V`.

## Main results

* `TauCeti.ClassFieldTheory.character_toCompletedIntegersEquiv`: the character of the action on
  `𝒪_C` is the Lubin–Tate character.
* `TauCeti.ClassFieldTheory.galoisUniversalCover_mem_completedRationalTateModule`: the Galois group
  preserves `V`.
* `TauCeti.ClassFieldTheory.exists_linearEquiv_completedUniversalCover`: up to isomorphism,
  `U(𝒪_C)` and `V` do not depend on the Lubin–Tate series.
* `TauCeti.ClassFieldTheory.finrank_completedRationalTateModule`: `V` is one-dimensional.
* `TauCeti.ClassFieldTheory.existsUnique_units_smul_eq_of_mem_completedRationalTateModule`:
  `V ∖ {0}` is a torsor under `Kˣ`.
* `TauCeti.ClassFieldTheory.galoisUniversalCover_eq_lubinTateCharacter_smul`: the Galois group acts
  on `V` through the Lubin–Tate character.

## References

* P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Camb. J. Math. 1 (2013),
  Proposition 3.1.3.
* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387.
-/

public section

noncomputable section

open Polynomial ValuativeRel

namespace TauCeti.ClassFieldTheory

open FormalGroup

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [ValuativeRel K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]} (hπ : Irreducible π)

open CompletedIntegers

variable {g : PowerSeries 𝒪[K]} (hg : IsLubinTateSeries π (Nat.card 𝓀[K]) g)

/-! ### The Galois action on the universal cover -/

/-- The points over `𝒪_C` of the universal cover of the Lubin–Tate formal module of `g`. -/
abbrev CompletedUniversalCover : Type _ :=
  (hg.formalModule hπ).universalCover π (CompletedIntegers K)

/-- The universal cover of a Lubin–Tate formal module is a vector space over `K = 𝒪[K][1/π]`. -/
@[expose, instance_reducible]
def completedUniversalCoverModule : Module K (CompletedUniversalCover hπ hg) :=
  have := hπ.isLocalizationAway_fractionRing (K := K)
  (hg.formalModule hπ).universalCoverModule π (CompletedIntegers K) K

attribute [local instance] completedUniversalCoverModule

/-- The action of `K` on the universal cover extends the action of `𝒪[K]`. -/
theorem isScalarTower_completedUniversalCover :
    letI := (hg.formalModule hπ).topNilpotentPointModule (CompletedIntegers K)
    IsScalarTower 𝒪[K] K (CompletedUniversalCover hπ hg) :=
  have := hπ.isLocalizationAway_fractionRing (K := K)
  (hg.formalModule hπ).isScalarTower_universalCoverModule π (CompletedIntegers K) K

/-- The action of the absolute Galois group on the points over `𝒪_C` of the universal cover, through
its action on `𝒪_C`. It is `K`-linear, since the formal module is defined over `𝒪[K]`. -/
def galoisUniversalCover : Representation K (Field.absoluteGaloisGroup K)
    (CompletedUniversalCover hπ hg) where
  toFun σ :=
    letI := (hg.formalModule hπ).topNilpotentPointModule (CompletedIntegers K)
    have := hπ.isLocalizationAway_fractionRing (K := K)
    have := isScalarTower_completedUniversalCover hπ hg
    ((hg.formalModule hπ).mapUniversalCover π
      (σ.toCompletedIntegersEquiv : CompletedIntegers K →A[𝒪[K]]
        CompletedIntegers K)).toLinearMap.extendScalarsOfIsLocalization (Submonoid.powers π) K
  map_one' := LinearMap.ext fun x ↦ FormalModule.universalCover_ext 0 fun n _ ↦ by simp
  map_mul' σ τ := LinearMap.ext fun x ↦ FormalModule.universalCover_ext 0 fun n _ ↦ by
    simp

/-- The Galois group acts on the coordinates. -/
@[simp]
theorem galoisUniversalCover_apply (σ : Field.absoluteGaloisGroup K)
    (x : CompletedUniversalCover hπ hg) :
    galoisUniversalCover hπ hg σ x = (hg.formalModule hπ).mapUniversalCover π
      (σ.toCompletedIntegersEquiv : CompletedIntegers K →A[𝒪[K]] CompletedIntegers K) x :=
  (rfl)

/-- The rational Tate module over `𝒪_C` of the Lubin–Tate formal module of `g`: the points of the
universal cover whose zeroth coordinate is killed by a power of `π`. -/
abbrev completedRationalTateModule : Submodule K (CompletedUniversalCover hπ hg) :=
  have := hπ.isLocalizationAway_fractionRing (K := K)
  (hg.formalModule hπ).rationalTateModule π (CompletedIntegers K) K

variable {hπ hg} in
/-- The Galois group preserves the rational Tate module. -/
theorem galoisUniversalCover_mem_completedRationalTateModule (σ : Field.absoluteGaloisGroup K)
    {x : CompletedUniversalCover hπ hg} (hx : x ∈ completedRationalTateModule hπ hg) :
    galoisUniversalCover hπ hg σ x ∈ completedRationalTateModule hπ hg := by
  have := hπ.isLocalizationAway_fractionRing (K := K)
  rw [galoisUniversalCover_apply]
  exact (hg.formalModule hπ).mapUniversalCover_mem_rationalTateModule _ hx

/-- Up to isomorphism, the representation of the Galois group on the universal cover, with its
subspace the rational Tate module, does not depend on the Lubin–Tate series for `π`. -/
theorem exists_linearEquiv_completedUniversalCover {g' : PowerSeries 𝒪[K]}
    (hg' : IsLubinTateSeries π (Nat.card 𝓀[K]) g') :
    ∃ e : CompletedUniversalCover hπ hg ≃ₗ[K] CompletedUniversalCover hπ hg',
      (∀ σ x, e (galoisUniversalCover hπ hg σ x) = galoisUniversalCover hπ hg' σ (e x)) ∧
        ∀ x, e x ∈ completedRationalTateModule hπ hg' ↔ x ∈ completedRationalTateModule hπ hg := by
  let _ := (hg.formalModule hπ).topNilpotentPointModule (CompletedIntegers K)
  let _ := (hg'.formalModule hπ).topNilpotentPointModule (CompletedIntegers K)
  have := hπ.isLocalizationAway_fractionRing (K := K)
  have := isScalarTower_completedUniversalCover hπ hg
  have := isScalarTower_completedUniversalCover hπ hg'
  have he := (FormalModule.eq_conj_iff _ (hg'.formalGroupIso hg hπ 1) _).1
    (hg'.formalModule_conj_formalGroupIso hg hπ 1).symm
  refine ⟨(FormalModule.universalCoverContinuousLinearEquiv π (CompletedIntegers K)
    (hg'.formalGroupIso hg hπ 1) he).toLinearEquiv.extendScalarsOfIsLocalization
      (Submonoid.powers π) K, fun σ x ↦ ?_, fun x ↦ ?_⟩
  · simpa using FormalModule.universalCoverContinuousLinearEquiv_mapUniversalCover π
      (hg'.formalGroupIso hg hπ 1) he _ x
  · simpa using FormalModule.universalCoverContinuousLinearEquiv_mem_rationalTateModule_iff
      (E := K) (hg'.formalGroupIso hg hπ 1) he (x := x)

/-! ### The torsor of nonzero elements of the rational Tate module -/

/-- The rational Tate module is one-dimensional. -/
theorem finrank_completedRationalTateModule :
    Module.finrank K (completedRationalTateModule hπ hg) = 1 := by
  have := hπ.isLocalizationAway_fractionRing (K := K)
  -- Compare with the Lubin–Tate polynomial `X ^ q + π X`.
  have hf := isLubinTatePolynomial_uniformizerPolynomial hπ.not_isUnit
    (Finite.one_lt_card (α := 𝓀[K]))
  obtain ⟨e, -, he⟩ := exists_linearEquiv_completedUniversalCover hπ hg hf.isLubinTateSeries
  have hcomap : completedRationalTateModule hπ hg =
      (completedRationalTateModule hπ hf.isLubinTateSeries).comap (e : _ →ₗ[K] _) :=
    Submodule.ext fun x ↦ (he x).symm
  rw [hcomap, (e.ofSubmodule' _).finrank_eq]
  exact hf.finrank_rationalTateModule hπ K
    (CompletedIntegers.isTopologicallyNilpotent_algebraMap hπ.not_isUnit)
    fun m ↦ IsAbsolutelyIntegrallyClosed.splits ((hf.isMonicOfDegree_iterate m).monic.map _)

variable {hπ hg}

/-- **The nonzero elements of the rational Tate module form a torsor under `Kˣ`.** -/
theorem existsUnique_units_smul_eq_of_mem_completedRationalTateModule
    {s t : CompletedUniversalCover hπ hg}
    (hs : s ∈ completedRationalTateModule hπ hg) (hs₀ : s ≠ 0)
    (ht : t ∈ completedRationalTateModule hπ hg) (ht₀ : t ≠ 0) :
    ∃! c : Kˣ, (c : K) • s = t := by
  obtain ⟨c, hc⟩ := exists_units_smul_eq_of_finrank_eq_one
    (finrank_completedRationalTateModule hπ hg) (x := ⟨t, ht⟩) (y := ⟨s, hs⟩)
    (fun h ↦ ht₀ (congrArg Subtype.val h)) fun h ↦ hs₀ (congrArg Subtype.val h)
  refine ⟨c, congrArg Subtype.val hc, fun d hd ↦ Units.ext <| smul_left_injective K hs₀ ?_⟩
  exact hd.trans (congrArg Subtype.val hc).symm

/-! ### The Lubin–Tate character on `𝒪_C` and on the rational Tate module -/

section Character

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [ValuativeRel K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]} (hπ : Irreducible π) {f : 𝒪[K][X]}
  (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f)

/-- On `𝒪_C` the Lubin–Tate character of `σ` is its value on the class of `σ` in `G_K^ab`. -/
theorem character_toCompletedIntegersEquiv (σ : Field.absoluteGaloisGroup K) :
    hf.character 𝒪[K] hπ
      (fun m ↦ IsAbsolutelyIntegrallyClosed.splits ((hf.isMonicOfDegree_iterate m).monic.map _))
      (σ.toCompletedIntegersEquiv : CompletedIntegers K ≃ₐ[𝒪[K]] CompletedIntegers K) =
        lubinTateCharacter hπ (σ : Field.absoluteGaloisGroupAbelianization K) := by
  have : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
  have : FaithfulSMul 𝒪[K] (CompletedAlgClosure K) := .trans 𝒪[K] K _
  have hC (m : ℕ) : ((f.comp^[m] X).map (algebraMap 𝒪[K] (CompletedAlgClosure K))).Splits :=
    IsAlgClosed.splits _
  rw [lubinTateCharacter_mk hπ hf]
  -- Compare both sides with the character of `σ` on `C`.
  refine (IsLubinTatePolynomial.character_eq_of_commutes (K' := K)
    (σ' := (σ.toContinuousAlgEquiv : CompletedAlgClosure K ≃ₐ[K] CompletedAlgClosure K)) hπ hf _ hC
    (val K) fun x ↦ ?_).symm.trans
    (IsLubinTatePolynomial.character_eq_of_commutes hπ hf _ hC
      ((CompletedAlgClosure.algebraicClosureEmbedding K).restrictScalars 𝒪[K]) fun x ↦ ?_)
  · exact (σ.val_toCompletedIntegersEquiv x).symm
  · rw [ContinuousAlgEquiv.coe_toAlgEquiv, AlgHom.restrictScalars_apply,
      CompletedAlgClosure.algebraicClosureEmbedding_apply,
      Field.absoluteGaloisGroup.toContinuousAlgEquiv_coe, AlgHom.restrictScalars_apply,
      CompletedAlgClosure.algebraicClosureEmbedding_apply,
      SpectralAlgClosure.absoluteGaloisGroupEquiv_apply, AlgEquiv.symm_apply_apply]
    -- `Field.absoluteGaloisGroup K` is by definition the group of these automorphisms.
    rfl

/-- **The Galois group acts on the rational Tate module through the Lubin–Tate character.** -/
theorem galoisUniversalCover_eq_lubinTateCharacter_smul {g : PowerSeries 𝒪[K]}
    {hg : IsLubinTateSeries π (Nat.card 𝓀[K]) g} (σ : Field.absoluteGaloisGroup K)
    {x : CompletedUniversalCover hπ hg} (hx : x ∈ completedRationalTateModule hπ hg) :
    galoisUniversalCover hπ hg σ x =
      ((lubinTateCharacter hπ (σ : Field.absoluteGaloisGroupAbelianization K) : 𝒪[K]) : K) • x := by
  have := hπ.isLocalizationAway_fractionRing (K := K)
  -- Compare with the Lubin–Tate polynomial `X ^ q + π X`.
  have hf := isLubinTatePolynomial_uniformizerPolynomial hπ.not_isUnit
    (Finite.one_lt_card (α := 𝓀[K]))
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule (CompletedIntegers K)
  have := isScalarTower_completedUniversalCover hπ hf.isLubinTateSeries
  obtain ⟨e, he, hmem⟩ := exists_linearEquiv_completedUniversalCover hπ hg hf.isLubinTateSeries
  refine e.injective ?_
  rw [he, map_smul, galoisUniversalCover_apply, hf.mapUniversalCover_eq_character_smul hπ
    (fun m ↦ IsAbsolutelyIntegrallyClosed.splits ((hf.isMonicOfDegree_iterate m).monic.map _)) K _
      ((hmem x).2 hx), character_toCompletedIntegersEquiv, ← algebraMap_smul K (_ : 𝒪[K]) (e x),
    Algebra.algebraMap_ofSubsemiring_apply]

end Character

end TauCeti.ClassFieldTheory
