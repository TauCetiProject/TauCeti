/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Tower.Absolute
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.PadicEmbedding
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.GaloisCharacter

/-!
# Base change of the `p`-adic Galois character of an algebraic Hecke character

Let `L / K` be a finite extension of number fields, `χ` a Hecke character of `K` of algebraic
infinity type `n`, and `ι : ℂ →+* ℚ_pᵃˡᵍ`. The base change `χ ∘ N_{L/K}` is a Hecke character of
`L` of algebraic infinity type `n.baseChange L`, whose exponent at `σ : L → ℂ` is `n (σ|_K)`. Its
`p`-adic Galois character is the restriction of that of `χ` along `G_L → G_K`:
`r_{χ ∘ N_{L/K}} (g) = r_χ (g|_{Kᵃˡᵍ})`.

The `p`-adic finite part of `χ ∘ N_{L/K}` is the `p`-adic finite part of `χ` at the norm: the
finite part is so by definition of base change, and the factor `∏_σ (ι ∘ σ)_𝔸(x) ^ n(σ|_K)` over
the embeddings of `L` is, grouped by their restrictions to `K`, the factor
`∏_τ (ι ∘ τ)_𝔸(N_{L/K} x) ^ n(τ)` of `K`, by
`RingHom.finiteAdeleRingExtension_finiteAdeleNorm`. The statement on Galois characters then follows
from the compatibility of the Artin maps of `K` and `L` with the norm,
`Units.finiteIdeleArtinMap_unitsMap_finiteAdeleNorm`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.infinityType_baseChange_eq`: the base change of a
  character of algebraic type `n` has algebraic type `n.baseChange L`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.padicFinitePart_baseChange`: the `p`-adic finite part
  of the base change is the `p`-adic finite part at the norm.
* `TauCeti.GlobalNumberFields.HeckeCharacter.galoisCharacter_baseChange`: the `p`-adic Galois
  character of the base change is the restriction of the `p`-adic Galois character.

## Provenance

The statement of `galoisCharacter_baseChange` is adapted from `New.GaloisRep.avatar_baseChange` in
`src/Lib/ClassField/Avatar/LocalGlobalCompatibility.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There `K` is
totally complex, `L` is a CM field, and the proof compares both sides at Frobenius elements; here
`L / K` is any finite extension of number fields and the proof goes through the norm compatibility
of the Artin maps.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]
  {p : ℕ} [Fact p.Prime]

/-- The base change of a Hecke character of algebraic infinity type `n` has algebraic infinity
type `n.baseChange L`. -/
theorem infinityType_baseChange_eq {χ : HeckeCharacter K} {n : AlgebraicInfinityType K}
    (hn : χ.infinityType = n.toContinuous) :
    (baseChange L χ).infinityType = (n.baseChange L).toContinuous := by
  rw [infinityType_baseChange, hn, AlgebraicInfinityType.toContinuous_baseChange]

/-- The finite part of the base change of `χ` is the finite part of `χ` at the norm. -/
theorem finitePart_baseChange (χ : HeckeCharacter K) (x : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    (baseChange L χ).finitePart x = χ.finitePart (Units.map (finiteAdeleNorm K L) x) := by
  rw [finitePart_apply, finitePart_apply, baseChange_apply, ideleClassNormMap_mk,
    Units.ideleNormMap_ofFiniteIdele]

open scoped Classical in
/-- **The `p`-adic finite part of a base change** is the `p`-adic finite part at the norm. -/
theorem padicFinitePart_baseChange (χ : HeckeCharacter K) (n : AlgebraicInfinityType K)
    (ι : ℂ →+* PadicAlgCl p) (x : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    padicFinitePart (baseChange L χ) (n.baseChange L) ι x =
      padicFinitePart χ n ι (Units.map (finiteAdeleNorm K L) x) := by
  refine Units.ext ?_
  rw [coe_padicFinitePart_apply, coe_padicFinitePart_apply, finitePart_baseChange]
  congr 1
  rw [← Finset.prod_fiberwise Finset.univ (fun σ : L →+* ℂ ↦ σ.comp (algebraMap K L))]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [Units.coe_map, RingHom.finiteAdeleRingExtension_finiteAdeleNorm, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun σ hσ ↦ ?_
  rw [AlgebraicInfinityType.baseChange_apply, (Finset.mem_filter.1 hσ).2]

/-- **Base change of the `p`-adic Galois character.** For a finite extension `L/K` of number
fields, with algebraic closures compatibly embedded, the `p`-adic Galois character of the base
change of `χ` is the `p`-adic Galois character of `χ` on the image of `G_L` in `G_K`. -/
theorem galoisCharacter_baseChange [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]
    (χ : HeckeCharacter K) {n : AlgebraicInfinityType K} (hn : χ.infinityType = n.toContinuous)
    (ι : ℂ →+* PadicAlgCl p) (g : Field.absoluteGaloisGroup L) :
    galoisCharacter (baseChange L χ) (infinityType_baseChange_eq hn) ι g =
      galoisCharacter χ hn ι (Field.absoluteGaloisGroup.mapOfAlgebra K L g) := by
  obtain ⟨x, hx⟩ := surjective_finiteIdeleArtinMap L (QuotientGroup.mk g)
  rw [galoisCharacter_apply_of_mk_eq _ _ ι hx.symm, padicFinitePart_baseChange,
    galoisCharacter_apply_of_mk_eq χ hn ι
      (x.finiteIdeleArtinMap_unitsMap_finiteAdeleNorm g hx.symm).symm]

end TauCeti.GlobalNumberFields.HeckeCharacter
