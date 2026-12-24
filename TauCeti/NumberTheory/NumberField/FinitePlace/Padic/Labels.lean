/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Norm
import TauCeti.NumberTheory.NumberField.Embeddings

/-!
# Embeddings labelling the Hodge–Tate weights at a finite place

Fix a place `v` above `p` and a field embedding `ι : C →+* Ω`, with `C`
algebraically closed and `Ω` a normed extension of `ℚ_[p]`. A local
embedding of the completion into `Ω` determines a unique embedding
of the number field into `C`. The image consists of exactly those
embeddings which induce `v` after composition with `ι`.

For `C = ℂ`, use the individual complex embeddings. Passing to infinite
places would identify conjugate embeddings even though their labelled
weights can differ. No continuity of `ι` is involved.

See GaloisParametersForLAlgebraicRepresentations §§1.3 and 5.2.
-/

public section

noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField AdicCompletionExtension

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {C Ω : Type*} [Field C] [IsAlgClosed C] [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
  (ι : C →+* Ω) (v : HeightOneSpectrum (𝓞 K))

variable [hv : v.asIdeal.LiesOver
  ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal]

local notation "vₚ" => Equiv.symm (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  (Subtype.mk p Fact.out)

attribute [local instance] IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver

private theorem exists_adicCompletionLabelEquiv :
    ∃ e : (v.adicCompletion K →ₐ[ℚ_[p]] Ω) ≃
        {σ : K →+* C // (ι.comp σ).padicPrime p = v},
      ∀ τ x, ι ((e τ).val x) = τ (algebraMap K (v.adicCompletion K) x) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have : CharZero C := ι.charZero
  obtain ⟨e, he⟩ := exists_equiv_sigma_adicCompletion K p Ω
  let d := (Equiv.ofBijective _ (ι.comp_left_bijective (K := K))).trans e
  let w : {w : HeightOneSpectrum (𝓞 K) //
    w.asIdeal.LiesOver (HeightOneSpectrum.asIdeal vₚ)} := ⟨v, hv⟩
  have hd (σ : K →+* C) : (ι.comp σ).padicPrime p = v ↔ (d σ).1 = w := by
    rw [← (he (ι.comp σ)).1]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  let r := (d.subtypeEquiv (q := fun z ↦ z.1 = w) hd).trans (Equiv.sigmaSubtype w)
  refine ⟨r.symm, fun τ x ↦ ?_⟩
  have h (z : Σ u : {u : HeightOneSpectrum (𝓞 K) //
      u.asIdeal.LiesOver (HeightOneSpectrum.asIdeal vₚ)},
      u.val.adicCompletion K →ₐ[ℚ_[p]] Ω) :
      ι (d.symm z x) = z.2 (algebraMap K (z.1.val.adicCompletion K) x) := by
    obtain ⟨σ, rfl⟩ := d.surjective z
    rw [Equiv.symm_apply_apply]
    exact ((he (ι.comp σ)).2 x).symm
  exact h ⟨w, τ⟩

/-- The local embeddings correspond to exactly the global labels inducing the given place. -/
def adicCompletionLabelEquiv : (v.adicCompletion K →ₐ[ℚ_[p]] Ω) ≃
    {σ : K →+* C // (ι.comp σ).padicPrime p = v} :=
  (exists_adicCompletionLabelEquiv (p := p) ι v).choose

/-- A label transported by `ι` restricts the local embedding to the number field. -/
@[simp]
theorem adicCompletionLabelEquiv_apply (τ : v.adicCompletion K →ₐ[ℚ_[p]] Ω) (x : K) :
    ι ((adicCompletionLabelEquiv (p := p) ι v τ).val x) = τ (algebraMap K (v.adicCompletion K) x) :=
  (exists_adicCompletionLabelEquiv (p := p) ι v).choose_spec τ x

/-- The inverse map extends the transported label to the completion. -/
@[simp]
theorem adicCompletionLabelEquiv_symm_apply
    (σ : {σ : K →+* C // (ι.comp σ).padicPrime p = v}) (x : K) :
    (adicCompletionLabelEquiv (p := p) ι v).symm σ (algebraMap K (v.adicCompletion K) x) =
      ι (σ.val x) := by
  rw [← adicCompletionLabelEquiv_apply ι, Equiv.apply_symm_apply]

end TauCeti.NumberField
