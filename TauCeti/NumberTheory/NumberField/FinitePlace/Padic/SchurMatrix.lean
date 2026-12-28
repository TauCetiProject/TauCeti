/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.IntegralScalars
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Localization
import TauCeti.RingTheory.DedekindDomain.AdicValuation.GeneralLinearGroup

/-!
# Integrality of multi-place Schur matrices for families of embeddings

Let `E` be a number field, `j : K →+* F` an embedding of a field `K` into an ultrametric normed
field `F` over `ℚ_[p]` with valuation ring `𝒪 = j.integralScalarSubring`, and `σ : I → E →+* K`
a finite family of embeddings. If `γ ∈ GL_n(E)` is integral at the induced `p`-adic prime of every
`i : I` whose weight diagram `μ i` is nonempty, then the multi-place Schur matrix of `γ` along `σ`
is the image of an invertible matrix over `𝒪`.

## Main results

* `TauCeti.DualWeylModule.exists_prodSchurMatrix_eq_map_of_integral`: local integrality of `γ` at
  the induced `p`-adic primes of nonempty indices `i : I` yields an invertible matrix `M ∈ GL _ 𝒪`
  whose image in `K` is `prodSchurMatrix` of `γ` along `σ`.
-/

public section
noncomputable section

open HeckeRing.GLn NumberField

namespace TauCeti.DualWeylModule

/-- If `γ ∈ GL_n(E)` is integral at the induced `p`-adic prime of every `i : I` whose diagram
`μ i` is nonempty, then its multi-place Schur matrix along `σ : I → E →+* K` is the image of an
invertible matrix over `j.integralScalarSubring`. -/
theorem exists_prodSchurMatrix_eq_map_of_integral {E K F : Type*} [Field E] [NumberField E]
    [Field K] [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (j : K →+* F) {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (σ : I → E →+* K) (μ : I → YoungDiagram) [∀ i, DecidableEq (BoundedSSYT n (μ i))]
    (γ : GL (Fin n) E)
    (hγ : ∀ i : I, μ i = ⊥ ∨
      Matrix.GeneralLinearGroup.map
          (algebraMap E ((RingHom.padicPrime (j.comp (σ i)) p).adicCompletion E)) γ ∈
        integralGL ((RingHom.padicPrime (j.comp (σ i)) p).adicCompletionIntegers E)
          ((RingHom.padicPrime (j.comp (σ i)) p).adicCompletion E) (Fin n)) :
    ∃ M : GL (∀ i : I, BoundedSSYT n (μ i)) j.integralScalarSubring,
      prodSchurMatrix μ (fun i ↦ (γ : Matrix (Fin n) (Fin n) E).map (σ i)) =
        (M : Matrix _ _ j.integralScalarSubring).map j.integralScalarSubring.subtype := by
  have hplace (i : I) : ∃ m : GL (Fin n) j.integralScalarSubring,
      schurMatrix (μ i) ((γ : Matrix (Fin n) (Fin n) E).map (σ i)) =
      schurMatrix (μ i)
        ((m : Matrix (Fin n) (Fin n) j.integralScalarSubring).map
          j.integralScalarSubring.subtype) := by
    rcases hγ i with hbot | hint
    · refine ⟨1, ?_⟩
      clear hγ
      generalize hμi : μ i = μ₀ at hbot ⊢
      subst hbot
      simp
    · obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp hint
      let vi := RingHom.padicPrime (j.comp (σ i)) p
      obtain ⟨g, hg, -⟩ := vi.exists_gl_localization_of_map_eq γ u hu.symm
      let ι : Localization.AtPrime vi.asIdeal →+* j.integralScalarSubring :=
        RingHom.localizationToIntegralScalars (σ i) j p
      refine ⟨Matrix.GeneralLinearGroup.map ι g, ?_⟩
      congr 1
      ext a b
      simp only [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, ι]
      rw [Subring.coe_subtype, RingHom.coe_localizationToIntegralScalars,
        ← Matrix.map_apply (f := algebraMap _ E), ← Matrix.GeneralLinearGroup.val_map_apply, hg]
  choose m hm using hplace
  refine ⟨prodSchurRep (N := fun _ ↦ n) μ 0 m, ?_⟩
  simp only [coe_prodSchurRep_apply, Pi.zero_apply, zpow_zero, Finset.prod_const_one,
    Units.val_one, one_smul, prodSchurMatrix_map]
  simp only [prodSchurMatrix_def, hm]

end TauCeti.DualWeylModule
