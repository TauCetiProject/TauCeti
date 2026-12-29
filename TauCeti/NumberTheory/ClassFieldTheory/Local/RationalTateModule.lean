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
import Mathlib.RingTheory.Localization.Module
import TauCeti.Analysis.Normed.Field.IsAlgClosed
import TauCeti.LinearAlgebra.Dimension.FinrankOne

/-!
# The rational Tate module of a Lubin–Tate formal module over a local field

Let `K` be a nonarchimedean local field with uniformizer `π`, let `C` be the completion of its
algebraic closure, and let `f` be a Lubin–Tate polynomial for `π`. Let `U` be the universal cover
along `π` of the Lubin–Tate formal module of `f`. Its points `U(𝒪_C)` over the integers of `C` form
a `K`-vector space on which the absolute Galois group of `K` acts linearly. The rational Tate module
`V`, the points whose zeroth coordinate is torsion, is a line in `U(𝒪_C)`. Hence `V ∖ {0}` is a
torsor under `Kˣ`, and the orbits of `𝒪[K]ˣ` on it are distinguished by the normalized valuation.

The character through which the Galois group acts on the torsion points over `𝒪_C` is the
Lubin–Tate character of local class field theory.

## Main definitions

* `TauCeti.ClassFieldTheory.CompletedUniversalCover`: the space `U(𝒪_C)`.
* `TauCeti.ClassFieldTheory.galoisUniversalCover`: the action of the absolute Galois group on
  `U(𝒪_C)`.
* `TauCeti.ClassFieldTheory.completedRationalTateModule`: the line `V`.

## Main results

* `TauCeti.ClassFieldTheory.character_toCompletedIntegersEquiv`: the character of the action on
  `𝒪_C` is the Lubin–Tate character.
* `TauCeti.ClassFieldTheory.finrank_completedRationalTateModule`: `V` is one-dimensional.
* `TauCeti.ClassFieldTheory.existsUnique_units_smul_eq`: `V ∖ {0}` is a torsor under `Kˣ`.
* `TauCeti.ClassFieldTheory.exists_unit_smul_smul_eq_iff`: the orbits of `𝒪[K]ˣ` on the multiples
  of a nonzero vector.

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

/-- Two multiples `c • s` and `c' • s` of a nonzero vector over a nonarchimedean local field `K`
differ by a unit of `𝒪[K]` exactly when `c` and `c'` have the same normalized valuation. -/
theorem exists_unit_smul_smul_eq_iff {K V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [AddCommGroup V] [Module K V] {s : V} (hs₀ : s ≠ 0)
    (c c' : Kˣ) :
    (∃ u : 𝒪[K]ˣ, ((u : 𝒪[K]) : K) • (c : K) • s = (c' : K) • s) ↔
      normalizedValuation K c = normalizedValuation K c' := by
  simp only [smul_smul, smul_left_inj hs₀]
  have hunits (u : 𝒪[K]ˣ) : ((u : 𝒪[K]) : K) * c = c' ↔
      Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u = c' * c⁻¹ := by
    simp [eq_mul_inv_iff_mul_eq, Units.ext_iff]
  simp only [hunits]
  rw [eq_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker,
    ker_normalizedValuation, mem_unitFiltration_iff_exists]
  simp [Units.ext_iff]

open FormalGroup

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [ValuativeRel K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]} (hπ : Irreducible π) {f : 𝒪[K][X]}
  (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f)

open CompletedIntegers

/-! ### The Lubin–Tate character on `𝒪_C` -/

/-- On `𝒪_C` the Lubin–Tate character of `σ` is its value on the class of `σ` in `G_K^ab`. -/
theorem character_toCompletedIntegersEquiv (σ : Field.absoluteGaloisGroup K) :
    hf.character 𝒪[K] hπ (fun m ↦ (hf.isMonicOfDegree_iterate m).monic.splits_map_completedIntegers)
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

/-! ### The Galois action on the universal cover -/

/-- The points over `𝒪_C` of the universal cover of the Lubin–Tate formal module of `f`. -/
abbrev CompletedUniversalCover : Type :=
  (hf.isLubinTateSeries.formalModule hπ).universalCover π (CompletedIntegers K)

/-- The universal cover of a Lubin–Tate formal module is a vector space over `K = 𝒪[K][1/π]`. -/
@[expose, instance_reducible]
def completedUniversalCoverModule {g : PowerSeries 𝒪[K]}
    (hg : IsLubinTateSeries π (Nat.card 𝓀[K]) g) :
    Module K ((hg.formalModule hπ).universalCover π (CompletedIntegers K)) :=
  have := hπ.isLocalizationAway_fractionRing (K := K)
  (hg.formalModule hπ).universalCoverModule π (CompletedIntegers K) K

attribute [local instance] completedUniversalCoverModule

/-- The action of the absolute Galois group on the points over `𝒪_C` of the universal cover, through
its action on `𝒪_C`. It is `K`-linear, since the formal module is defined over `𝒪[K]`. -/
def galoisUniversalCover : Representation K (Field.absoluteGaloisGroup K)
    (CompletedUniversalCover hπ hf) where
  toFun σ :=
    letI := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule (CompletedIntegers K)
    have := hπ.isLocalizationAway_fractionRing (K := K)
    have := (hf.isLubinTateSeries.formalModule hπ).isScalarTower_universalCoverModule π
      (CompletedIntegers K) K
    ((hf.isLubinTateSeries.formalModule hπ).mapUniversalCover π
      (σ.toCompletedIntegersEquiv : CompletedIntegers K →A[𝒪[K]]
        CompletedIntegers K)).toLinearMap.extendScalarsOfIsLocalization (Submonoid.powers π) K
  map_one' := LinearMap.ext fun x ↦ FormalModule.universalCover_ext 0 fun n _ ↦ by simp
  map_mul' σ τ := LinearMap.ext fun x ↦ FormalModule.universalCover_ext 0 fun n _ ↦ by
    simp

/-- The Galois group acts on the coordinates. -/
@[simp]
theorem galoisUniversalCover_apply (σ : Field.absoluteGaloisGroup K)
    (x : CompletedUniversalCover hπ hf) :
    galoisUniversalCover hπ hf σ x = (hf.isLubinTateSeries.formalModule hπ).mapUniversalCover π
      (σ.toCompletedIntegersEquiv : CompletedIntegers K →A[𝒪[K]] CompletedIntegers K) x :=
  (rfl)

/-! ### The torsor of nonzero elements of the rational Tate module -/

/-- The rational Tate module over `𝒪_C` of the Lubin–Tate formal module of `f`: the points of the
universal cover whose zeroth coordinate is killed by a power of `π`. -/
abbrev completedRationalTateModule : Submodule K (CompletedUniversalCover hπ hf) :=
  have := hπ.isLocalizationAway_fractionRing (K := K)
  (hf.isLubinTateSeries.formalModule hπ).rationalTateModule π (CompletedIntegers K) K

/-- The rational Tate module is one-dimensional. -/
theorem finrank_completedRationalTateModule :
    Module.finrank K (completedRationalTateModule hπ hf) = 1 :=
  have := hπ.isLocalizationAway_fractionRing (K := K)
  hf.finrank_rationalTateModule hπ K
    (CompletedIntegers.isTopologicallyNilpotent_algebraMap hπ.not_isUnit)
    fun m ↦ (hf.isMonicOfDegree_iterate m).monic.splits_map_completedIntegers

variable {hπ hf}

/-- **The nonzero elements of the rational Tate module form a torsor under `Kˣ`.** -/
theorem existsUnique_units_smul_eq {s t : CompletedUniversalCover hπ hf}
    (hs : s ∈ completedRationalTateModule hπ hf) (hs₀ : s ≠ 0)
    (ht : t ∈ completedRationalTateModule hπ hf) (ht₀ : t ≠ 0) :
    ∃! c : Kˣ, (c : K) • s = t := by
  obtain ⟨c, hc⟩ := exists_units_smul_eq_of_finrank_eq_one
    (finrank_completedRationalTateModule hπ hf) (x := ⟨t, ht⟩) (y := ⟨s, hs⟩)
    (fun h ↦ ht₀ (congrArg Subtype.val h)) fun h ↦ hs₀ (congrArg Subtype.val h)
  refine ⟨c, congrArg Subtype.val hc, fun d hd ↦ Units.ext <| smul_left_injective K hs₀ ?_⟩
  exact hd.trans (congrArg Subtype.val hc).symm

end TauCeti.ClassFieldTheory
