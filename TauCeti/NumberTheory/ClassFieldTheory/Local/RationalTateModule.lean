/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Int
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
the rational Tate module `V`, the points whose zeroth coordinate is torsion. The space `V` is a line
in `U(𝒪_C)`. Hence `V ∖ {0}` is a torsor under `Kˣ`.

The character through which the Galois group acts on the torsion points over `𝒪_C` is the
Lubin–Tate character of local class field theory, so the Galois group acts on `V` through this
character.

## Main definitions

* `TauCeti.ClassFieldTheory.LubinTateUniversalCover`: the space `U(𝒪_C)`.
* `TauCeti.ClassFieldTheory.universalCoverGaloisRepresentation`: the action of the absolute
  Galois group on `U(𝒪_C)`.
* `TauCeti.ClassFieldTheory.lubinTateRationalTateModule`: the rational Tate module `V`.

## Main results

* `TauCeti.ClassFieldTheory.character_toCompletedAlgClosureIntEquiv`: the character of the action on
  `𝒪_C` is the Lubin–Tate character.
* `TauCeti.ClassFieldTheory.mem_lubinTateRationalTateModule`: membership in `V`.
* `universalCoverGaloisRepresentation_mem_lubinTateRationalTateModule`, in the namespace
  `Field.absoluteGaloisGroup`: the Galois group preserves `V`.
* `TauCeti.ClassFieldTheory.finrank_lubinTateRationalTateModule`: `V` is one-dimensional.
* `TauCeti.ClassFieldTheory.existsUnique_units_smul_eq_of_mem_lubinTateRationalTateModule`:
  `V ∖ {0}` is a torsor under `Kˣ`.
* `TauCeti.ClassFieldTheory.universalCoverGaloisRepresentation_eq_lubinTateCharacter_smul`: the
  Galois group acts on `V` through the Lubin–Tate character.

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

open CompletedAlgClosureInt

variable {g : PowerSeries 𝒪[K]} (hg : IsLubinTateSeries π (Nat.card 𝓀[K]) g)

/-! ### The Galois action on the universal cover -/

/-- The points over `𝒪_C` of the universal cover of the Lubin–Tate formal module of `g`. -/
abbrev LubinTateUniversalCover : Type _ :=
  (hg.formalModule hπ).universalCover π (CompletedAlgClosureInt K)

/-- The universal cover of a Lubin–Tate formal module is a vector space over `K = 𝒪[K][1/π]`. -/
abbrev lubinTateUniversalCoverModule : Module K (LubinTateUniversalCover hπ hg) :=
  haveI := hπ.isLocalizationAway_fractionRing (K := K)
  (hg.formalModule hπ).universalCoverModule π (CompletedAlgClosureInt K) K

attribute [local instance] lubinTateUniversalCoverModule

/-- The action of `K` on the universal cover extends the action of `𝒪[K]`. -/
theorem isScalarTower_lubinTateUniversalCover :
    letI := (hg.formalModule hπ).topNilpotentPointModule (CompletedAlgClosureInt K)
    IsScalarTower 𝒪[K] K (LubinTateUniversalCover hπ hg) :=
  have := hπ.isLocalizationAway_fractionRing (K := K)
  (hg.formalModule hπ).isScalarTower_universalCoverModule π (CompletedAlgClosureInt K) K

/-- The action of the absolute Galois group on the points over `𝒪_C` of the universal cover, through
its action on `𝒪_C`. It is `K`-linear, since the formal module is defined over `𝒪[K]`. -/
def universalCoverGaloisRepresentation : Representation K (Field.absoluteGaloisGroup K)
    (LubinTateUniversalCover hπ hg) where
  toFun σ :=
    letI := (hg.formalModule hπ).topNilpotentPointModule (CompletedAlgClosureInt K)
    have := hπ.isLocalizationAway_fractionRing (K := K)
    have := isScalarTower_lubinTateUniversalCover hπ hg
    ((hg.formalModule hπ).mapUniversalCover π
      (σ.toCompletedAlgClosureIntEquiv : CompletedAlgClosureInt K →A[𝒪[K]]
        CompletedAlgClosureInt K)).toLinearMap.extendScalarsOfIsLocalization (Submonoid.powers π) K
  map_one' := LinearMap.ext fun x ↦ FormalModule.universalCover_ext 0 fun n _ ↦ by simp
  map_mul' σ τ := LinearMap.ext fun x ↦ FormalModule.universalCover_ext 0 fun n _ ↦ by
    simp

/-- The Galois group acts on the coordinates. -/
@[simp]
theorem universalCoverGaloisRepresentation_apply (σ : Field.absoluteGaloisGroup K)
    (x : LubinTateUniversalCover hπ hg) :
    universalCoverGaloisRepresentation hπ hg σ x = (hg.formalModule hπ).mapUniversalCover π
      (σ.toCompletedAlgClosureIntEquiv :
        CompletedAlgClosureInt K →A[𝒪[K]] CompletedAlgClosureInt K) x :=
  (rfl)

/-- The rational Tate module over `𝒪_C` of the Lubin–Tate formal module of `g`: the points of the
universal cover whose zeroth coordinate is killed by a power of `π`. -/
abbrev lubinTateRationalTateModule : Submodule K (LubinTateUniversalCover hπ hg) :=
  haveI := hπ.isLocalizationAway_fractionRing (K := K)
  (hg.formalModule hπ).rationalTateModule π (CompletedAlgClosureInt K) K

variable {hπ hg} in
/-- A point of the universal cover lies in the rational Tate module exactly when its zeroth
coordinate is killed by a power of `π`. -/
theorem mem_lubinTateRationalTateModule {x : LubinTateUniversalCover hπ hg} :
    letI := (hg.formalModule hπ).topNilpotentPointModule (CompletedAlgClosureInt K)
    x ∈ lubinTateRationalTateModule hπ hg ↔ ∃ k : ℕ,
      π ^ k • (x : ℕ → (hg.formalGroup hπ).TopNilpotentPoint (CompletedAlgClosureInt K)) 0 = 0 :=
  have := hπ.isLocalizationAway_fractionRing (K := K)
  FormalModule.mem_rationalTateModule

/-! ### The torsor of nonzero elements of the rational Tate module -/

/-- The rational Tate module is one-dimensional. -/
theorem finrank_lubinTateRationalTateModule :
    Module.finrank K (lubinTateRationalTateModule hπ hg) = 1 := by
  have := hπ.isLocalizationAway_fractionRing (K := K)
  -- Compare with the Lubin–Tate polynomial `X ^ q + π X`.
  have hf := isLubinTatePolynomial_uniformizerPolynomial hπ.not_isUnit
    (Finite.one_lt_card (α := 𝓀[K]))
  exact hg.finrank_rationalTateModule hπ K hf
    (CompletedAlgClosureInt.isTopologicallyNilpotent_algebraMap hπ.not_isUnit)
    fun m ↦ IsAbsolutelyIntegrallyClosed.splits ((hf.isMonicOfDegree_iterate m).monic.map _)

variable {hπ hg}

/-- **The nonzero elements of the rational Tate module form a torsor under `Kˣ`.** -/
theorem existsUnique_units_smul_eq_of_mem_lubinTateRationalTateModule
    {s t : LubinTateUniversalCover hπ hg}
    (hs : s ∈ lubinTateRationalTateModule hπ hg) (hs₀ : s ≠ 0)
    (ht : t ∈ lubinTateRationalTateModule hπ hg) (ht₀ : t ≠ 0) :
    ∃! c : Kˣ, (c : K) • s = t := by
  simpa only [Subtype.ext_iff, Submodule.coe_smul, Units.smul_def] using
    existsUnique_units_smul_eq_of_finrank_eq_one (finrank_lubinTateRationalTateModule hπ hg)
      (x := ⟨t, ht⟩) (y := ⟨s, hs⟩) (fun h ↦ ht₀ (congrArg Subtype.val h))
      fun h ↦ hs₀ (congrArg Subtype.val h)

/-! ### The Lubin–Tate character on `𝒪_C` and on the rational Tate module -/

section Character

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [ValuativeRel K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]} (hπ : Irreducible π) {f : 𝒪[K][X]}
  (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f)

/-- The character `TauCeti.IsLubinTatePolynomial.character` of the automorphism of `𝒪_C` induced by
`σ`, computed from the roots in `𝒪_C` of the iterates of `f`, equals the Lubin–Tate character
`TauCeti.ClassFieldTheory.lubinTateCharacter` at the class of `σ` in `G_K^ab`. -/
theorem character_toCompletedAlgClosureIntEquiv (σ : Field.absoluteGaloisGroup K) :
    hf.character 𝒪[K] hπ
      (fun m ↦ IsAbsolutelyIntegrallyClosed.splits ((hf.isMonicOfDegree_iterate m).monic.map _))
      (σ.toCompletedAlgClosureIntEquiv :
        CompletedAlgClosureInt K ≃ₐ[𝒪[K]] CompletedAlgClosureInt K) =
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
  · exact (σ.val_toCompletedAlgClosureIntEquiv x).symm
  · simp only [ContinuousAlgEquiv.coe_toAlgEquiv, AlgHom.restrictScalars_apply,
      CompletedAlgClosure.algebraicClosureEmbedding_apply,
      Field.absoluteGaloisGroup.toContinuousAlgEquiv_coe,
      SpectralAlgClosure.absoluteGaloisGroupEquiv_apply, AlgEquiv.symm_apply_apply]
    -- `Field.absoluteGaloisGroup K` is by definition the group of these automorphisms.
    rfl

/-- **The Galois group acts on the rational Tate module through the Lubin–Tate character.** -/
theorem universalCoverGaloisRepresentation_eq_lubinTateCharacter_smul {g : PowerSeries 𝒪[K]}
    {hg : IsLubinTateSeries π (Nat.card 𝓀[K]) g} (σ : Field.absoluteGaloisGroup K)
    {x : LubinTateUniversalCover hπ hg}
    (hx : x ∈ lubinTateRationalTateModule hπ hg) :
    universalCoverGaloisRepresentation hπ hg σ x =
      ((lubinTateCharacter hπ (σ : Field.absoluteGaloisGroupAbelianization K) : 𝒪[K]) : K) • x := by
  have := hπ.isLocalizationAway_fractionRing (K := K)
  -- Compare with the Lubin–Tate polynomial `X ^ q + π X`.
  have hf := isLubinTatePolynomial_uniformizerPolynomial hπ.not_isUnit
    (Finite.one_lt_card (α := 𝓀[K]))
  let _ := (hg.formalModule hπ).topNilpotentPointModule (CompletedAlgClosureInt K)
  have := isScalarTower_lubinTateUniversalCover hπ hg
  rw [universalCoverGaloisRepresentation_apply, hg.mapUniversalCover_eq_character_smul hπ hf
    (fun m ↦ IsAbsolutelyIntegrallyClosed.splits ((hf.isMonicOfDegree_iterate m).monic.map _)) K _
      hx, character_toCompletedAlgClosureIntEquiv, ← algebraMap_smul K (_ : 𝒪[K]) x,
    Algebra.algebraMap_ofSubsemiring_apply]

end Character

end TauCeti.ClassFieldTheory

namespace Field.absoluteGaloisGroup

open TauCeti TauCeti.ClassFieldTheory

attribute [local instance] lubinTateUniversalCoverModule

/-- The Galois group preserves the rational Tate module. -/
theorem universalCoverGaloisRepresentation_mem_lubinTateRationalTateModule {K : Type*}
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] [ValuativeRel K]
    [IsNonarchimedeanLocalField K] {π : 𝒪[K]} {hπ : Irreducible π} {g : PowerSeries 𝒪[K]}
    {hg : IsLubinTateSeries π (Nat.card 𝓀[K]) g} (σ : Field.absoluteGaloisGroup K)
    {x : LubinTateUniversalCover hπ hg}
    (hx : x ∈ lubinTateRationalTateModule hπ hg) :
    universalCoverGaloisRepresentation hπ hg σ x ∈ lubinTateRationalTateModule hπ hg := by
  have := hπ.isLocalizationAway_fractionRing (K := K)
  rw [universalCoverGaloisRepresentation_apply]
  exact (hg.formalModule hπ).mapUniversalCover_mem_rationalTateModule _ hx

end Field.absoluteGaloisGroup
