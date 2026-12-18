/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Norm
import TauCeti.NumberTheory.NumberField.Embeddings

/-!
# Infinity types from weighted local norms

An embedding of an algebraically closed extension of `ℚ_p` into `ℂ` identifies the embeddings
of a number field into these fields. An integer at each place above `p` therefore defines an
algebraic infinity type. Under the chosen embedding, the product of the corresponding powers of
the local norms is its embedding character on principal elements.

The formula is used in the global purity argument in Lawrence–Venkatesh, §2.4.
-/

public section

noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField AdicCompletionExtension

namespace TauCeti.GlobalNumberFields.AlgebraicInfinityType

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {Ω : Type*} [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] [CharZero Ω] [IsAlgClosed Ω]

local notation "vₚ" => Equiv.symm (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  (Subtype.mk p (Fact.out : p.Prime))

local notation "𝒱" => {w : HeightOneSpectrum (𝓞 K) //
  Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal vₚ)}

attribute [local instance] IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver

/-- Transport the weights at places above `p` to an algebraic infinity type. -/
def ofPadicWeights (ι : Ω →+* ℂ) (k : 𝒱 → ℤ) : AlgebraicInfinityType K :=
  fun τ ↦ k ⟨((Equiv.ofBijective _ (RingHom.comp_left_bijective (K := K) ι)).symm τ).padicPrime p,
    inferInstance⟩

/-- At the complex embedding obtained from a p-adic embedding, the exponent is the weight
of the induced finite place. -/
@[simp]
theorem ofPadicWeights_apply_comp (ι : Ω →+* ℂ) (k : 𝒱 → ℤ) (σ : K →+* Ω) :
    ofPadicWeights ι k (ι.comp σ) = k ⟨σ.padicPrime p, inferInstance⟩ := by
  let e := Equiv.ofBijective _ (RingHom.comp_left_bijective (K := K) ι)
  change k ⟨(e.symm (e σ)).padicPrime p, _⟩ = _
  apply congrArg k
  apply Subtype.ext
  exact congrArg (fun τ : K →+* Ω ↦ τ.padicPrime p) (e.symm_apply_apply σ)

/-- The embedding character of the transported infinity type equals the product of
weighted local norms after taking their image in the complex numbers. -/
theorem coe_embeddingCharacter_ofPadicWeights [Fintype 𝒱] (ι : Ω →+* ℂ) (k : 𝒱 → ℤ)
    (x : Kˣ) :
    ((ofPadicWeights ι k).embeddingCharacter x : ℂ) =
      (ι.comp (algebraMap ℚ_[p] Ω)) (∏ v : 𝒱,
        Algebra.norm ℚ_[p] (algebraMap K (v.val.adicCompletion K) (x : K)) ^ k v) := by
  rw [coe_embeddingCharacter_apply, RingHom.comp_apply,
    TauCeti.NumberField.algebraMap_prod_norm_adicCompletion_eq_prod_embeddings K p Ω k (x : K)]
  simp only [map_prod, map_zpow₀]
  let e := Equiv.ofBijective _ (RingHom.comp_left_bijective (K := K) ι)
  refine (Fintype.prod_equiv e _ _ fun σ ↦ ?_).symm
  rw [show e σ = ι.comp σ from rfl, ofPadicWeights_apply_comp, RingHom.comp_apply]

end TauCeti.GlobalNumberFields.AlgebraicInfinityType
