/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.Topology.Algebra.ValuativeRel.Integer

/-!
# Open subgroups of units span a finite extension of `ℚ_[p]`

Let `K` be a finite extension of `ℚ_[p]`. This file shows that every open subgroup `I` of the unit
group `𝒪[K]ˣ` spans `K` as a `ℚ_[p]`-vector space. Consequently a `ℚ_[p]`-algebra homomorphism out
of `K` is determined by its values on `I`.

The image of `I` in `K` is an open neighbourhood of `1`, so it contains `1 + x` for every `x`
close enough to `0`; then `x = (1 + x) - 1` lies in the span. Every element of `K` is brought that
close to `0` by a power of `p`, which is invertible in `ℚ_[p]`.

This is the form in which a homomorphism of unit groups pins down a field embedding: two
`ℚ_[p]`-algebra homomorphisms out of `K` (in particular, via `RingHom.toPadicAlgHom`, any two ring
homomorphisms into a finite extension of `ℚ_[p]`) that agree on an open subgroup of units, as
when both are read off a character of the Galois group through the Artin map, are equal.

## Main results

* `TauCeti.span_units_eq_top`: an open subgroup of `𝒪[K]ˣ` spans `K` over `ℚ_[p]`.
* `TauCeti.algHom_ext_of_eqOn_units`: two `ℚ_[p]`-algebra homomorphisms out of `K` that agree
  on an open subgroup of `𝒪[K]ˣ` are equal.

## References

* S. Mochizuki, *A version of the Grothendieck conjecture for p-adic local fields*, Internat. J.
  Math. **8** (1997), Lemma 4.1.
* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), Lemma 6.1.
-/

public section

open Topology ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]

/-- **An open subgroup of units spans** [Mochizuki 1997, Lem. 4.1; Hyeon 2025, Lem. 6.1]. For a
finite extension `K` of `ℚ_[p]` and an open subgroup `I` of `𝒪[K]ˣ`, the image of `I` in `K` spans
`K` as a `ℚ_[p]`-vector space. -/
theorem span_units_eq_top (I : Subgroup 𝒪[K]ˣ) (hI : IsOpen (I : Set 𝒪[K]ˣ)) :
    Submodule.span ℚ_[p] ((fun u : 𝒪[K]ˣ ↦ ((u : 𝒪[K]) : K)) '' I) = ⊤ := by
  set S := (fun u : 𝒪[K]ˣ ↦ ((u : 𝒪[K]) : K)) '' I
  -- The image of `I` in `K` is open, since `𝒪[K]ˣ → 𝒪[K] → K` is an open embedding.
  have hS : IsOpen S := by
    have he : IsOpenEmbedding fun u : 𝒪[K]ˣ ↦ ((u : 𝒪[K]) : K) := by
      have h := (isOpenEmbedding_ofId_integer (E := K)).comp
        (IsOpenUnits.isOpenEmbedding_unitsVal (M := 𝒪[K]))
      rwa [coe_ofId_integer] at h
    exact he.isOpenMap _ hI
  have h1 : (1 : K) ∈ S := ⟨1, I.one_mem, by simp⟩
  -- Every `x` of small enough valuation has `1 + x ∈ S`.
  obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero K).mem_iff.mp
    ((hS.preimage (continuous_const_add 1)).mem_nhds (by simpa using h1))
  refine eq_top_iff.mpr fun y _ ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy
  · exact zero_mem _
  have hvy : valuation K y ≠ 0 := by simpa using hy
  obtain ⟨k, hk⟩ := exists_pow_lt₀ (valuation_residuePrime_lt_one K p) (γ * (Units.mk0 _ hvy)⁻¹)
  have hmem : (p : K) ^ k * y ∈ Submodule.span ℚ_[p] S := by
    have hsmall : 1 + (p : K) ^ k * y ∈ S := by
      refine hγ ?_
      rw [Set.mem_ofPred_eq, map_mul, map_pow]
      simpa [lt_mul_inv_iff₀ (pos_iff_ne_zero.mpr hvy)] using hk
    simpa using Submodule.sub_mem _ (Submodule.subset_span hsmall) (Submodule.subset_span h1)
  convert Submodule.smul_mem _ ((p : ℚ_[p]) ^ k)⁻¹ hmem using 1
  rw [Algebra.smul_def, map_inv₀, map_pow, map_natCast, inv_mul_cancel_left₀]
  exact pow_ne_zero _ (NeZero.ne (p : K))

/-- **Algebra homomorphisms are determined on an open subgroup of units.** Two `ℚ_[p]`-algebra
homomorphisms out of a finite extension `K` of `ℚ_[p]` that agree on an open subgroup of
`𝒪[K]ˣ` are equal. -/
theorem algHom_ext_of_eqOn_units {Ω : Type*} [Semiring Ω] [Algebra ℚ_[p] Ω]
    (I : Subgroup 𝒪[K]ˣ) (hI : IsOpen (I : Set 𝒪[K]ˣ)) (f g : K →ₐ[ℚ_[p]] Ω)
    (hfg : ∀ u ∈ I, f ((u : 𝒪[K]) : K) = g ((u : 𝒪[K]) : K)) : f = g :=
  AlgHom.toLinearMap_injective <| LinearMap.ext_on (span_units_eq_top I hI) <| by
    rintro _ ⟨u, hu, rfl⟩
    exact hfg u hu

end TauCeti
