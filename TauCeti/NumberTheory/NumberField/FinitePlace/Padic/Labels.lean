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
-/

public section

noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField AdicCompletionExtension

open TauCeti.NumberField

namespace RingHom

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {C Ω : Type*} [Field C] [IsAlgClosed C] [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
  (ι : C →+* Ω) (v : HeightOneSpectrum (𝓞 K))

variable [hv : v.asIdeal.LiesOver
  ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal]

attribute [local instance] IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver

private def compPadicPrimeEquiv :
    {σ : K →+* C // (ι.comp σ).padicPrime p = v} ≃
      {σ : K →+* Ω // σ.padicPrime p = v} :=
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  letI : CharZero C := ι.charZero
  (ι.compLeftEquiv (K := K)).subtypeEquiv fun σ ↦ by rw [RingHom.compLeftEquiv_apply]

/-- The local embeddings correspond to exactly the global labels inducing the given place. -/
def adicCompletionLabelEquiv : (v.adicCompletion K →ₐ[ℚ_[p]] Ω) ≃
    {σ : K →+* C // (ι.comp σ).padicPrime p = v} :=
  (adicCompletionEmbeddingEquiv (p := p) Ω v).trans (compPadicPrimeEquiv (p := p) ι v).symm

/-- A label transported by `ι` restricts the local embedding to the number field. -/
@[simp]
theorem adicCompletionLabelEquiv_apply (τ : v.adicCompletion K →ₐ[ℚ_[p]] Ω) (x : K) :
    ι ((ι.adicCompletionLabelEquiv (p := p) v τ).val x) =
      τ (algebraMap K (v.adicCompletion K) x) := by
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  let : CharZero C := ι.charZero
  simp only [adicCompletionLabelEquiv, Equiv.trans_apply, compPadicPrimeEquiv,
    Equiv.subtypeEquiv_symm, Equiv.subtypeEquiv_apply]
  rw [← RingHom.comp_apply, RingHom.comp_compLeftEquiv_symm_apply,
    adicCompletionEmbeddingEquiv_apply]

/-- The inverse map extends the transported label to the completion. -/
@[simp]
theorem adicCompletionLabelEquiv_symm_apply
    (σ : {σ : K →+* C // (ι.comp σ).padicPrime p = v}) (x : K) :
    (ι.adicCompletionLabelEquiv (p := p) v).symm σ (algebraMap K (v.adicCompletion K) x) =
      ι (σ.val x) := by
  rw [← adicCompletionLabelEquiv_apply ι, Equiv.apply_symm_apply]

end RingHom
