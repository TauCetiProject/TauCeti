/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
public import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.Padics.Basic

/-!
# Local norms and p-adic embeddings of a number field

Let `Ω` be an algebraically closed normed extension of `ℚ_p`. The embeddings of a number field
`K` into `Ω` are partitioned by their induced primes `v` over `p`. The part at `v` identifies
with the embeddings of `K_v` over `ℚ_p`. This partitions the factors in a product of conjugates,
allowing a different integer exponent on the norm of each completion. The algebra structure
on `K_v` is given by `IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver`.

The equivalence uses `RingHom.adicCompletionExtension`
for extension and `IsDedekindDomain.HeightOneSpectrum.sum_finrank_adicCompletion_of_finite`
to count the local embeddings. The norm calculation uses `Algebra.norm_eq_prod_embeddings`.
For the decomposition by places see J. Neukirch, *Algebraic Number Theory*, Chapter II, §8.
-/

public section

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField AdicCompletionExtension

namespace TauCeti.NumberField

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

variable (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] [IsAlgClosed Ω]

local notation "vₚ" => Equiv.symm (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  (Subtype.mk p Fact.out)
local notation "𝒱" => {w : HeightOneSpectrum (𝓞 K) //
  Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal vₚ)}

attribute [local instance] IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver

/-- Every embedding `K → Ω` corresponds to a place `v` over `p` and an embedding
`K_v → Ω` over `ℚ_p`. The place is the prime induced by the original embedding,
and the local embedding agrees with it on `K`. -/
theorem exists_equiv_sigma_adicCompletion :
    ∃ e : (K →+* Ω) ≃
        (Σ v : 𝒱, (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω)),
      ∀ σ, (e σ).1.val = σ.padicPrime p ∧
        ∀ x : K, (e σ).2 (algebraMap K ((e σ).1.val.adicCompletion K) x) = σ x := by
  let V : (K →+* Ω) → 𝒱 := fun σ ↦ ⟨σ.padicPrime p, inferInstance⟩
  have hex (σ : K →+* Ω) :
      ∃ g : (V σ).val.adicCompletion K →ₐ[ℚ_[p]] Ω,
        ∀ x : K, g (algebraMap K ((V σ).val.adicCompletion K) x) = σ x := by
    let f := σ.adicCompletionExtension p
    have hf := σ.continuous_adicCompletionExtension p
    have hc := RingHom.ext_padic_of_continuous
      (f.comp (algebraMap ℚ_[p] ((V σ).val.adicCompletion K))) (algebraMap ℚ_[p] Ω)
      (hf.comp (continuous_algebraMap ℚ_[p] _)) (continuous_algebraMap ℚ_[p] _)
    exact ⟨{ toRingHom := f, commutes' := fun y ↦ DFunLike.congr_fun hc y },
      σ.adicCompletionExtension_coe p⟩
  choose g hg using hex
  let f : (K →+* Ω) →
      (Σ v : 𝒱, (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω)) := fun σ ↦ ⟨V σ, g σ⟩
  have hi : Function.Injective f := by
    intro σ τ h
    ext x
    let eval : (Σ v : 𝒱, (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω)) → Ω :=
      fun z ↦ z.2 (algebraMap K (z.1.val.adicCompletion K) x)
    exact (hg σ x).symm.trans ((congrArg eval h).trans (hg τ x))
  have hb : Function.Bijective f := by
    let _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
    let _ : Fintype 𝒱 := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, ?_⟩
    rw [Embeddings.card K, Fintype.card_sigma,
      ← sum_finrank_adicCompletion_of_finite (B := 𝓞 K) (K := ℚ) (L := K) (vₚ)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [AlgHom.card, v.val.finrank_padic_eq_finrank_adicCompletion p]
  exact ⟨Equiv.ofBijective f hb, fun σ ↦ ⟨rfl, hg σ⟩⟩

/-- The product of local norms of `x` over places above `p`, raised to arbitrary integer
weights, equals the product of `σ x` over all `p`-adic embeddings, with each exponent taken
at the prime induced by `σ`. Weights need only be specified above `p`. The equality holds
also for `x = 0`. -/
theorem algebraMap_prod_norm_adicCompletion_eq_prod_embeddings
    (k : 𝒱 → ℤ) (x : K) :
    letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
    letI : Fintype 𝒱 := Fintype.ofFinite _
    algebraMap ℚ_[p] Ω (∏ v : 𝒱, Algebra.norm ℚ_[p]
      (algebraMap K (v.val.adicCompletion K) x) ^ k v) =
      ∏ σ : K →+* Ω, σ x ^ k ⟨σ.padicPrime p, inferInstance⟩ := by
  let _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  let _ : Fintype 𝒱 := Fintype.ofFinite _
  obtain ⟨e, he⟩ := exists_equiv_sigma_adicCompletion K p Ω
  simp only [map_prod, map_zpow₀, Algebra.norm_eq_prod_embeddings ℚ_[p] Ω]
  simp_rw [← Finset.prod_zpow]
  rw [← Fintype.prod_sigma
    (fun z : Σ v : 𝒱, (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω) ↦
      z.2 (algebraMap K (z.1.val.adicCompletion K) x) ^ k z.1)]
  refine (Fintype.prod_equiv e _ _ fun σ ↦ ?_).symm
  have hv : (e σ).1 = (⟨σ.padicPrime p, inferInstance⟩ : 𝒱) := Subtype.ext (he σ).1
  rw [(he σ).2, hv]

end TauCeti.NumberField
