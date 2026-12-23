/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
public import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Embeddings of a number field into `PadicAlgCl p` inducing a given prime

For a number field `K`, a rational prime `p` and a finite place `v` of `K` above `p`, there is
a ring homomorphism `σ : K →+* PadicAlgCl p` whose induced prime `σ.padicPrime p` is `v`
(`TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq`). It is built from the normal closure `N`
of `K` in `AlgebraicClosure K`: any embedding of `N` into the algebraically closed field
`PadicAlgCl p` induces a prime of `𝓞 N` above `p`, and the Galois group of `N` over `ℚ`
permutes those primes transitively (`AlgHom.exists_algEquiv_smul_padicPrime_asIdeal_eq`), so a
Galois correction of the embedding induces a prime above `v`. Such a `σ` extends continuously
to the completion `K_v`, matching the integers of `K_v` with
`PadicAlgCl.integerValuationSubring p`
(`RingHom.exists_continuous_ringHom_adicCompletion_padicAlgCl`).

## Main results

* `AlgHom.exists_algEquiv_smul_padicPrime_asIdeal_eq`: for a finite Galois extension `N` of
  `ℚ`, every prime of `𝓞 N` above `p` is a Galois conjugate of the prime induced by an
  embedding `N →ₐ[ℚ] PadicAlgCl p`.
* `TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq`: every finite place above `p` is induced by
  an embedding into `PadicAlgCl p`.
* `RingHom.exists_continuous_ringHom_adicCompletion_padicAlgCl`: such an embedding extends
  continuously to the completion, compatibly with the rings of integers.
* `RingHom.adicCompletionAlgHom_algebraMap_adicCompletion`: for number fields `K ⊆ L` inside `Ω`
  and an embedding `e` of `Ω`, the extension of `e` to the completion `L_u` restricts to the
  extension of `e` to `K_v`.

## Provenance

These are the counterparts, for a general number field `K` and the library's
`RingHom.padicPrime` in place of a custom type of finite places, of the existence clause of
`New.IsPlaceOver.exists_isCompletionEmb` in grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207
(`grh/src/Lib/ClassField/Places/DecompositionCompletion.lean`), Apache 2.0,
Copyright 2026 Anthropic, PBC. The proofs here are new.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

section Embedding

variable {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
  {v : HeightOneSpectrum (𝓞 K)}

namespace AlgHom

/-- **Transitivity step for embeddings into `PadicAlgCl p`.** Let `N` be a finite Galois
extension of `ℚ`. Any prime of `𝓞 N` above the rational prime `p` is the Galois conjugate
of the prime induced by any embedding of `N` into `PadicAlgCl p`: the Galois group permutes
the primes above `p` transitively. -/
theorem exists_algEquiv_smul_padicPrime_asIdeal_eq {N : Type*} [Field N] [Algebra ℚ N]
    [NumberField N] [IsGalois ℚ N] (ι₀ : N →ₐ[ℚ] PadicAlgCl p)
    {P₁ : Ideal (𝓞 N)} [P₁.IsPrime] (hP₁ : (p : 𝓞 N) ∈ P₁) :
    ∃ γ : N ≃ₐ[ℚ] N, γ • (ι₀.toRingHom.padicPrime p).asIdeal = P₁ := by
  have hP₁over : P₁.LiesOver (Ideal.span {(p : ℤ)}) :=
    (TauCeti.NumberField.liesOver_span_natCast_iff Ideal.IsPrime.ne_top').mpr hP₁
  have hgal : IsGaloisGroup (N ≃ₐ[ℚ] N) ℤ (𝓞 N) :=
    IsGaloisGroup.of_isFractionRing (N ≃ₐ[ℚ] N) ℤ (𝓞 N) ℚ N
  exact Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)})
    (ι₀.toRingHom.padicPrime p).asIdeal P₁ (N ≃ₐ[ℚ] N)

end AlgHom

/-- **An embedding of `K` into `PadicAlgCl p` inducing a given place above `p`.** For every
finite place `v` of a number field `K` lying above the rational prime `p`, there is a
ring homomorphism `σ : K →+* PadicAlgCl p` whose induced prime (`RingHom.padicPrime`) is `v`. -/
theorem TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃ σ : K →+* PadicAlgCl p, σ.padicPrime p = v := by
  -- The embedding is the restriction to `K` of an embedding of the normal closure
  -- of `K` in its algebraic closure, corrected by a Galois automorphism of the
  -- normal closure so that it induces `v`.
  -- the normal closure of `K` in its algebraic closure, as a type
  set N := ↥(IntermediateField.normalClosure ℚ K (AlgebraicClosure K))
  have : NumberField N := NumberField.of_module_finite ℚ N
  let ιK : K →ₐ[ℚ] N := IsScalarTower.toAlgHom ℚ K N
  have : Normal ℚ (AlgebraicClosure K) :=
    { isAlgebraic := (Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)).isAlgebraic
      splits' := fun _ ↦ IsAlgClosed.splits _ }
  have : IsGalois ℚ N := ⟨⟩
  obtain ⟨ι₀⟩ : Nonempty (N →ₐ[ℚ] PadicAlgCl p) := ⟨IsAlgClosed.lift⟩
  obtain ⟨⟨P₁, hP₁prime, hP₁over⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 N) v.asIdeal
  have := hP₁prime
  -- the prime `P₁` of `𝓞 N` above `v` contains `p`, since `v` does
  have hP₁mem : (p : 𝓞 N) ∈ P₁ := by
    have h1 : (p : 𝓞 K) ∈ P₁.under (𝓞 K) := hP₁over.over ▸ hv
    have h2 := (Ideal.mem_under (𝓞 K) P₁).mp h1
    rwa [map_natCast] at h2
  obtain ⟨γ, hγ⟩ := AlgHom.exists_algEquiv_smul_padicPrime_asIdeal_eq p ι₀ hP₁mem
  refine ⟨ι₀.toRingHom.comp ((γ⁻¹).toRingHom.comp ιK.toRingHom), ?_⟩
  apply HeightOneSpectrum.ext
  ext x
  let xN : 𝓞 N := ⟨ιK (x : K), IsIntegral.map ιK x.property⟩
  have hxN : algebraMap (𝓞 K) (𝓞 N) x = xN := by
    apply Subtype.ext
    -- the coercion of an integral-closure element is the algebra map into `N`,
    -- and `ιK` is the scalar-tower algebra map of `K` into `N`
    change algebraMap (𝓞 K) N x = ιK (x : K)
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K N, ← RingOfIntegers.coe_eq_algebraMap,
      IsScalarTower.toAlgHom_apply]
  have hσx : (ι₀.toRingHom.comp ((γ⁻¹).toRingHom.comp ιK.toRingHom)) (x : K)
      = ι₀.toRingHom ((γ⁻¹ • xN : 𝓞 N) : N) := by
    simp only [RingHom.comp_apply]
    rw [RingOfIntegers.coe_smul', AlgEquiv.smul_def]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.toRingHom_eq_coe,
      AlgEquiv.coe_toRingEquiv]
    exact congrArg (fun y ↦ ι₀ (γ⁻¹ y)) (RingOfIntegers.coe_mk (IsIntegral.map ιK x.property)).symm
  -- membership in the induced prime is the norm condition, read at the Galois
  -- translate `γ⁻¹ • xN` of the transported integer
  rw [RingHom.mem_padicPrime_iff, hσx, ← RingHom.mem_padicPrime_iff (p := p),
    ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hγ]
  -- the transported integer is the image of `x`, and `P₁` contracts to `v`
  rw [← hxN, ← Ideal.mem_under, hP₁over.over]

namespace RingHom

/-- **Extension of an embedding to the completion.** The embedding `σ : K →+* PadicAlgCl p`
inducing `v` extends to a continuous ring homomorphism `K_v →+* PadicAlgCl p`, and an element
of `K_v` maps into `integerValuationSubring p` exactly when it is an integer of `K_v`. This
is the extension supplied by `RingHom.adicCompletionExtension`, transported along
`σ.padicPrime p = v`. -/
theorem exists_continuous_ringHom_adicCompletion_padicAlgCl (σ : K →+* PadicAlgCl p)
    (hσ : σ.padicPrime p = v) :
    ∃ e : v.adicCompletion K →+* PadicAlgCl p, Continuous e ∧
      (∀ x : K, e (algebraMap K (v.adicCompletion K) x) = σ x) ∧
      ∀ x : v.adicCompletion K, e x ∈ PadicAlgCl.integerValuationSubring p ↔
        x ∈ v.adicCompletionIntegers K := by
  rw [← hσ]
  refine ⟨σ.adicCompletionExtension p, σ.continuous_adicCompletionExtension p,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [HeightOneSpectrum.algebraMap_adicCompletion]
    exact σ.adicCompletionExtension_coe p x
  · rw [PadicAlgCl.mem_integerValuationSubring]
    exact σ.norm_adicCompletionExtension_le_one_iff p x

end RingHom

end Embedding

section Tower

open HeightOneSpectrum
open scoped AdicCompletionExtension

variable (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  {F : Type*} [NormedDivisionRing F] [NormedAlgebra ℚ_[p] F] (e : Ω →+* F)

attribute [local instance] finitePadicExtensionOfLiesOver

local notation "Kᵥ" => adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

local notation "Lᵤ" => adicCompletion L (RingHom.padicPrime (RingHom.comp e (algebraMap L Ω)) p)

namespace RingHom

-- Not `@[simp]`: `algebraMap_adicCompletionExtensionAlgebra` already simplifies the left-hand side
/-- **Extensions to completions in a tower.** For number fields `K ⊆ L` inside `Ω` and an
embedding `e` of `Ω`, the extension of `e` to `L_u` restricts to the extension of `e` to `K_v`. -/
theorem adicCompletionAlgHom_algebraMap_adicCompletion (x : Kᵥ) :
    (e.comp (algebraMap L Ω)).adicCompletionAlgHom p (algebraMap Kᵥ Lᵤ x) =
      (e.comp (algebraMap K Ω)).adicCompletionAlgHom p x := by
  -- the two embeddings of `K` into `L_u` agree
  have hK (y : K) : algebraMap Kᵥ Lᵤ (y : Kᵥ) = algebraMap L Lᵤ (algebraMap K L y) := by
    have hy : (y : Kᵥ) = algebraMap K Kᵥ y := by
      rw [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply]
    rw [hy, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have h := (e.comp (algebraMap K Ω)).eq_adicCompletionExtension_of_continuous p
    (f := ((e.comp (algebraMap L Ω)).adicCompletionAlgHom p).toRingHom.comp (algebraMap Kᵥ Lᵤ))
    (((e.comp (algebraMap L Ω)).continuous_adicCompletionAlgHom p).comp
      (continuous_algebraMap Kᵥ Lᵤ)) fun y ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hK,
        adicCompletionAlgHom_algebraMap, IsScalarTower.algebraMap_apply K L Ω]
  exact (DFunLike.congr_fun h x).trans (congrFun (coe_adicCompletionAlgHom _ p) x).symm

end RingHom

end Tower
