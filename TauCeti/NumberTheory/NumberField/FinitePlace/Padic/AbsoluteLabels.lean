/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Norm

/-!
# Labelling embeddings of the algebraic closure by local data

Fix a number field `K` and a field isomorphism `ι : C ≃+* Ω` into a normed extension of
`ℚ_[p]`. For each place `v` above `p` and each local embedding `τ : Kᵥ → Ω` over `ℚ_[p]`,
choose an isomorphism `j` from the algebraic closure of the completion to `Ω` extending `τ`.

An embedding of the algebraic closure of `K` into `C` determines the place, local
embedding and a unique compatible prolongation of the completion map. Thus one can
use the same prolongation to restrict a global Galois action and to label an
infinitesimal weight. No continuity of `ι` is required.

See Buzzard and Gee, _The conjectural connections between automorphic representations
and Galois representations_, Remark 3.2.3.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField AdicCompletionExtension

namespace TauCeti.NumberField

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {C Ω : Type*} [Field C] [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] (ι : C ≃+* Ω)

local notation "vₚ" => Equiv.symm (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  (Subtype.mk p Fact.out)
local notation "𝒱" => {w : HeightOneSpectrum (𝓞 K) //
  Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal vₚ)}
local notation "L" v:arg => HeightOneSpectrum.adicCompletion K (Subtype.val v)
local notation "Hom" v:arg => (L v →ₐ[ℚ_[p]] Ω)
local notation "Emb" v:arg => (AlgebraicClosure K →ₐ[K] AlgebraicClosure (L v))

variable (j : ∀ v : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal},
    (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω) → AlgebraicClosure (v.val.adicCompletion K) ≃+* Ω)
  (hj : ∀ v τ x, j v τ (algebraMap (v.val.adicCompletion K) _ x) = τ x)

include hj in
private theorem exists_adicCompletionAbsoluteLabelEquiv :
    ∃ d : (Σ v : 𝒱, Hom v × Emb v) ≃ (AlgebraicClosure K →+* C),
      ∀ (v : 𝒱) (τ : Hom v) (e : Emb v) x, ι (d ⟨v, τ, e⟩ x) = j v τ (e x) := by
  obtain ⟨a, ha⟩ := exists_equiv_sigma_adicCompletion K p Ω
  let f : (Σ v : 𝒱, Hom v × Emb v) → (AlgebraicClosure K →+* C) := fun z ↦
    ι.symm.toRingHom.comp ((j z.1 z.2.1).toRingHom.comp z.2.2.toRingHom)
  have hf (v : 𝒱) (τ : Hom v) (e : Emb v) (x : AlgebraicClosure K) :
      ι (f ⟨v, τ, e⟩ x) = j v τ (e x) := ι.apply_symm_apply _
  let res (σ : AlgebraicClosure K →+* C) :=
    ι.toRingHom.comp (σ.comp (algebraMap K (AlgebraicClosure K)))
  have hs (z : Σ v : 𝒱, Hom v) (x : K) :
      a.symm z x = z.2 (algebraMap K (L z.1) x) := by
    obtain ⟨σ, rfl⟩ := a.surjective z
    rw [Equiv.symm_apply_apply]
    exact ((ha σ).2 x).symm
  have hr (v : 𝒱) (τ : Hom v) (e : Emb v) : a (res (f ⟨v, τ, e⟩)) = ⟨v, τ⟩ := by
    apply a.symm.injective
    rw [Equiv.symm_apply_apply]
    refine RingHom.ext fun x ↦ ?_
    change ι (f ⟨v, τ, e⟩ (algebraMap K _ x)) = _
    rw [hf, e.commutes, IsScalarTower.algebraMap_apply K (L v) (AlgebraicClosure (L v)), hj, hs]
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · rintro ⟨v, τ, e⟩ ⟨w, υ, e'⟩ h
    have h' := (hr v τ e).symm.trans ((congrArg (fun σ ↦ a (res σ)) h).trans (hr w υ e'))
    obtain ⟨rfl, hτ⟩ := Sigma.mk.inj h'
    cases hτ
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (AlgHom.ext fun x ↦ (j v τ).injective ?_)))
    rw [← hf, ← hf, h]
  · intro σ
    let z := a (res σ)
    let e : Emb z.1 := {
      toRingHom := (j z.1 z.2).symm.toRingHom.comp (ι.toRingHom.comp σ)
      commutes' x := by
        apply (j z.1 z.2).injective
        change j z.1 z.2 ((j z.1 z.2).symm (ι (σ _))) = _
        rw [RingEquiv.apply_symm_apply, IsScalarTower.algebraMap_apply K (L z.1)
          (AlgebraicClosure (L z.1)), hj]
        exact ((ha (res σ)).2 x).symm }
    refine ⟨⟨z.1, z.2, e⟩, RingHom.ext fun x ↦ ι.injective ?_⟩
    rw [hf]
    exact (j z.1 z.2).apply_symm_apply _

/-- Global embeddings of the algebraic closure correspond to triples consisting
of a place above `p`, a local embedding and a compatible prolongation. -/
def adicCompletionAbsoluteLabelEquiv
    (hj : ∀ (v : 𝒱) (τ : Hom v) x, j v τ (algebraMap (L v) _ x) = τ x) :
    (Σ v : 𝒱, Hom v × Emb v) ≃ (AlgebraicClosure K →+* C) :=
  (exists_adicCompletionAbsoluteLabelEquiv ι j hj).choose

/-- The square of embeddings commutes on the entire algebraic closure. -/
@[simp] theorem adicCompletionAbsoluteLabelEquiv_apply (v : 𝒱) (τ : Hom v) (e : Emb v)
    (x : AlgebraicClosure K) :
    ι (adicCompletionAbsoluteLabelEquiv ι j hj ⟨v, τ, e⟩ x) = j v τ (e x) :=
  (exists_adicCompletionAbsoluteLabelEquiv ι j hj).choose_spec v τ e x

/-- Precomposing a prolongation by a global automorphism precomposes its label
by that same automorphism. -/
theorem adicCompletionAbsoluteLabelEquiv_comp (v : 𝒱) (τ : Hom v) (e : Emb v)
    (γ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    adicCompletionAbsoluteLabelEquiv ι j hj ⟨v, τ, e.comp γ.toAlgHom⟩ =
      (adicCompletionAbsoluteLabelEquiv ι j hj ⟨v, τ, e⟩).comp γ.toRingHom := by
  refine RingHom.ext fun x ↦ ι.injective ?_
  simp only [RingHom.comp_apply, adicCompletionAbsoluteLabelEquiv_apply]
  rfl

/-- Characterization of the inverse by the compatibility condition on embeddings. -/
theorem adicCompletionAbsoluteLabelEquiv_symm_apply_eq_iff (σ : AlgebraicClosure K →+* C)
    (v : 𝒱) (τ : Hom v) (e : Emb v) :
    (adicCompletionAbsoluteLabelEquiv ι j hj).symm σ = ⟨v, τ, e⟩ ↔
      ∀ x, ι (σ x) = j v τ (e x) := by
  rw [Equiv.symm_apply_eq]
  constructor
  · rintro rfl x
    exact adicCompletionAbsoluteLabelEquiv_apply ι j hj v τ e x
  · intro h
    exact RingHom.ext fun x ↦ ι.injective
      ((h x).trans (adicCompletionAbsoluteLabelEquiv_apply ι j hj v τ e x).symm)

/-- The place of a global embedding is the prime induced on the number field. -/
@[simp] theorem adicCompletionAbsoluteLabelEquiv_symm_fst_val (σ : AlgebraicClosure K →+* C) :
    ((adicCompletionAbsoluteLabelEquiv ι j hj).symm σ).1.val =
      (ι.toRingHom.comp (σ.comp (algebraMap K _))).padicPrime p := by
  obtain ⟨⟨v, τ, e⟩, rfl⟩ := (adicCompletionAbsoluteLabelEquiv ι j hj).surjective σ
  rw [Equiv.symm_apply_apply]
  refine (padicPrime_comp_algebraMap_adicCompletion K p Ω v τ).symm.trans
    (congrArg (fun φ : K →+* Ω ↦ φ.padicPrime p) ?_)
  refine RingHom.ext fun x ↦ ?_
  change τ (algebraMap K (L v) x) = ι (adicCompletionAbsoluteLabelEquiv ι j hj ⟨v, τ, e⟩ _)
  rw [adicCompletionAbsoluteLabelEquiv_apply, e.commutes,
    IsScalarTower.algebraMap_apply K (L v) (AlgebraicClosure (L v)), hj]

end TauCeti.NumberField
