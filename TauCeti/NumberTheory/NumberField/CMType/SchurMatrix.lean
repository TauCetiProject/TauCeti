/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.IntegralScalars
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Localization
import TauCeti.RingTheory.DedekindDomain.AdicValuation.GeneralLinearGroup

/-!
# Integrality of multi-place Schur matrices for CM types

Let `E` be a number field with a CM type `Φ`, and let `j : ℂ → F` be an embedding into an
ultrametric normed field over `ℚ_[p]` with valuation ring `𝒪 = {z | ‖j z‖ ≤ 1}`. If
`γ ∈ GL_n(E)` is integral at the induced `p`-adic prime of every place `τ ∈ S` whose weight
diagram `μ τ` is nonempty, then the multi-place Schur matrix of `γ` on `S` is the image of an
invertible matrix over `𝒪`.

## Main results

* `TauCeti.CMType.exists_prodSchurMatrix_eq_map_of_integral`: local integrality of `γ` at the
  induced `p`-adic primes of nonempty places in `S` yields an invertible matrix `M ∈ GL _ 𝒪` whose
  image in `ℂ` is `prodSchurMatrix` of `γ` on `S`.
-/

public section
noncomputable section

open HeckeRing.GLn NumberField TauCeti.DualWeylModule

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  (j : ℂ →+* F)

local notation "𝒪" => RingHom.integralScalarSubring j

/-- If `γ ∈ GL_n(E)` is integral at the induced `p`-adic prime of every `τ ∈ S` whose diagram
`μ τ` is nonempty, then its multi-place Schur matrix on `S` is the image of an invertible matrix
over `𝒪`. -/
theorem exists_prodSchurMatrix_eq_map_of_integral {S : InfinitePlace E → Prop} [DecidablePred S]
    (γ : GL (Fin n) E)
    (hγ : ∀ τ : Subtype S, μ τ.val = ⊥ ∨
      Matrix.GeneralLinearGroup.map
          (algebraMap E ((RingHom.padicPrime
            (RingHom.comp j (ComplexEmbedding.conjugate (Φ.embedding τ.val))) p).adicCompletion E))
          γ ∈
        integralGL ((RingHom.padicPrime
            (RingHom.comp j (ComplexEmbedding.conjugate (Φ.embedding τ.val)))
              p).adicCompletionIntegers E)
          ((RingHom.padicPrime
            (RingHom.comp j (ComplexEmbedding.conjugate (Φ.embedding τ.val))) p).adicCompletion E)
          (Fin n)) :
    ∃ M : GL (∀ τ : Subtype S, BoundedSSYT n (μ τ.val)) 𝒪,
      prodSchurMatrix (fun τ : Subtype S ↦ μ τ.val)
          (fun τ ↦ (γ : Matrix (Fin n) (Fin n) E).map
            (ComplexEmbedding.conjugate (Φ.embedding τ.val))) =
        (M : Matrix _ _ 𝒪).map (𝒪).subtype := by
  have hplace (τ : Subtype S) : ∃ m : GL (Fin n) 𝒪,
      schurMatrix (μ τ.val) ((γ : Matrix (Fin n) (Fin n) E).map
        (ComplexEmbedding.conjugate (Φ.embedding τ.val))) =
      schurMatrix (μ τ.val) ((m : Matrix (Fin n) (Fin n) 𝒪).map (𝒪).subtype) := by
    rcases hγ τ with hbot | hint
    · refine ⟨1, ?_⟩
      clear hγ
      generalize hμτ : μ τ.val = μ₀ at hbot ⊢
      subst hbot
      simp
    · obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp hint
      let vτ := RingHom.padicPrime
        (RingHom.comp j (ComplexEmbedding.conjugate (Φ.embedding τ.val))) p
      obtain ⟨g, hg, -⟩ := vτ.exists_gl_localization_of_map_eq γ u hu.symm
      let ι : Localization.AtPrime vτ.asIdeal →+* 𝒪 :=
        RingHom.localizationToIntegralScalars (ComplexEmbedding.conjugate (Φ.embedding τ.val)) j p
      refine ⟨Matrix.GeneralLinearGroup.map ι g, ?_⟩
      congr 1
      ext i k
      simp only [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, ι]
      rw [Subring.coe_subtype, RingHom.coe_localizationToIntegralScalars,
        ← Matrix.map_apply (f := algebraMap _ E), ← Matrix.GeneralLinearGroup.val_map_apply, hg]
  choose m hm using hplace
  refine ⟨prodSchurRep (N := fun _ ↦ n) (fun τ : Subtype S ↦ μ τ.val) 0 m, ?_⟩
  simp only [coe_prodSchurRep_apply, Pi.zero_apply, zpow_zero, Finset.prod_const_one,
    Units.val_one, one_smul, prodSchurMatrix_map]
  simp only [prodSchurMatrix_def, hm]

end TauCeti.CMType
