/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AlgebraicWeight.Embedding
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Norm

/-!
# Recovering global algebraic weights from local Hodge–Tate numbers

An ordinary weight is labelled by embeddings of a number field, whereas its local flags
are labelled by embeddings of the completions at primes over `p`. The equivalence
`TauCeti.EmbeddingWeight.padicEquiv` groups the labels by place. It works over any
coefficient domain over the p-adic field, without fixing a norm on that domain.

In the convention of Barnet-Lamb, Gee, Geraghty and Taylor, *Potential automorphy and
change of weight*, §§1.4 and 2.1, the numbers at each label are the shifted entries
of a dominant weight. The unordered local multisets determine the global weight
uniquely, and their only constraints are cardinality and absence of repetitions.
This recovers the weight data alone. Ordinarity of a representation also requires
invariant flags.
-/

public section

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField AdicCompletionExtension

namespace TauCeti.EmbeddingWeight

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
  (A : Type*) [CommRing A] [IsDomain A] [Algebra ℚ_[p] A] (n : ℕ)

local notation "vₚ" => Equiv.symm (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  (Subtype.mk p Fact.out)
local notation "𝒱" => {w : HeightOneSpectrum (𝓞 K) //
  Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal vₚ)}
local notation "L" v:arg => HeightOneSpectrum.adicCompletion K (Subtype.val v)

attribute [local instance] IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver

/-- Decompose a global weight into the weights at every prime over `p` by restricting
each local embedding to the number field. -/
noncomputable def padicEquiv :
    EmbeddingWeight (K →+* A) n ≃
      ∀ v : 𝒱, EmbeddingWeight (L v →ₐ[ℚ_[p]] A) n :=
  Equiv.ofBijective (fun a v τ ↦ a ((τ : L v →+* A).comp (algebraMap K (L v)))) (by
    obtain ⟨e, he⟩ := NumberField.exists_equiv_sigma_adicCompletion_of_isDomain K p A
    let curry := Equiv.piCurry (β := fun v : 𝒱 ↦ L v →ₐ[ℚ_[p]] A)
      (fun _ _ ↦ DominantWeight n)
    let E := (e.arrowCongr (Equiv.refl (DominantWeight n))).trans curry
    have hr (z : Σ v : 𝒱, L v →ₐ[ℚ_[p]] A) :
        (z.2 : L z.1 →+* A).comp (algebraMap K (L z.1)) = e.symm z := by
      obtain ⟨σ, rfl⟩ := e.surjective z
      rw [e.symm_apply_apply]
      exact RingHom.ext (he σ)
    simp_rw [fun (v : 𝒱) (τ : L v →ₐ[ℚ_[p]] A) ↦ hr ⟨v, τ⟩]
    exact E.bijective)

variable {K A n}

/-- The local label reads the global row at its restriction. -/
@[simp]
theorem padicEquiv_apply (a : EmbeddingWeight (K →+* A) n) (v : 𝒱)
    (τ : L v →ₐ[ℚ_[p]] A) :
    padicEquiv K p A n a v τ = a ((τ : L v →+* A).comp (algebraMap K (L v))) := (rfl)

/-- Gluing local rows recovers each row at the corresponding global embedding. -/
@[simp]
theorem padicEquiv_symm_apply (b : ∀ v : 𝒱, EmbeddingWeight (L v →ₐ[ℚ_[p]] A) n)
    (v : 𝒱) (τ : L v →ₐ[ℚ_[p]] A) :
    (padicEquiv K p A n).symm b ((τ : L v →+* A).comp (algebraMap K (L v))) = b v τ := by
  rw [← padicEquiv_apply p ((padicEquiv K p A n).symm b) v τ, Equiv.apply_symm_apply]

/-- Equality of the Hodge–Tate multisets at every local embedding detects equality
of global weights. -/
theorem eq_iff_forall_padic_hodgeMultiset_eq (a b : EmbeddingWeight (K →+* A) n) :
    a = b ↔ ∀ (v : 𝒱) (τ : L v →ₐ[ℚ_[p]] A),
      (padicEquiv K p A n a v τ).hodgeMultiset = (padicEquiv K p A n b v τ).hodgeMultiset := by
  simp only [DominantWeight.hodgeMultiset_inj, ← funext_iff, Equiv.apply_eq_iff_eq]

/-- A family of local Hodge–Tate multisets comes from a unique global dominant weight
of rank `n` exactly when each label carries `n` distinct integers. -/
theorem existsUnique_padic_hodgeMultiset_eq_iff (n : ℕ)
    (s : ∀ v : 𝒱, (L v →ₐ[ℚ_[p]] A) → Multiset ℤ) :
    (∃! a : EmbeddingWeight (K →+* A) n, ∀ v τ,
      (padicEquiv K p A n a v τ).hodgeMultiset = s v τ) ↔
      ∀ v τ, (s v τ).Nodup ∧ (s v τ).card = n := by
  simp_rw [← DominantWeight.exists_hodgeMultiset_eq_iff]
  refine ⟨fun ⟨a, ha, _⟩ v τ ↦ ⟨_, ha v τ⟩, fun h ↦ ?_⟩
  choose b hb using h
  obtain ⟨a, rfl⟩ := (padicEquiv K p A n).surjective b
  exact ⟨a, hb, fun c hc ↦ (eq_iff_forall_padic_hodgeMultiset_eq p c a).mpr
    fun v τ ↦ (hc v τ).trans (hb v τ).symm⟩

end TauCeti.EmbeddingWeight
