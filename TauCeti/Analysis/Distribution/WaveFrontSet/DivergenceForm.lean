/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.DivergenceForm
public import TauCeti.Analysis.Distribution.WaveFrontSet.EllipticRegularity
import TauCeti.Analysis.Distribution.LineDeriv

/-!
# Hypoellipticity of divergence-form operators

Let `b i` be finitely many vectors of a Euclidean space `E` and let `a i j` and `V` be smooth real
functions. This file specializes elliptic regularity for differential operators to the operator

`L φ = -∑ i, ∂_{b i} (∑ j, a i j • ∂_{b j} φ) + V • φ`

(`TestFunction.divergenceFormCLM`), tested weakly: if `a` is elliptic on `Ω` and
`T (L φ) = ∫ φ f` for all test functions `φ` on `Ω`, with `f` smooth on `Ω`, then the distribution
`T` is a function smooth on `Ω`. The distribution is not assumed to have weak derivatives, so the
result applies to the merely square-integrable elements of the domain of the adjoint of such an
operator.

## Main results

* `Distribution.exists_contDiffOn_eq_ofFun_of_divergenceForm`: hypoellipticity for distributions.
* `MeasureTheory.LocallyIntegrableOn.exists_contDiffOn_ae_eq_of_divergenceForm`: hypoellipticity
  for locally integrable functions.
-/

public section

open LineDeriv MeasureTheory TauCeti TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {ι : Type*} [Fintype ι]

/-- **Elliptic divergence-form operators are hypoelliptic.** Let `a i j` and `V` be smooth, with
`∑ i, ∑ j, a i j x ⟪b i, ξ⟫ ⟪b j, ξ⟫ ≠ 0` for `x ∈ Ω` and `ξ ≠ 0`. If a distribution `T` on `Ω`
satisfies `T (L φ) = ∫ φ f` for all test functions `φ`, where
`L φ = -∑ i, ∂_{b i} (∑ j, a i j ∂_{b j} φ) + V φ` and `f` is smooth on `Ω`, then `T` is a function
smooth on `Ω`. -/
theorem exists_contDiffOn_eq_ofFun_of_divergenceForm (b : ι → E)
    {a : ι → ι → E → ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {V : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hell : ∀ x ∈ Ω, ∀ ξ : E, ξ ≠ 0 → ∑ i, ∑ j, a i j x * (⟪b i, ξ⟫_ℝ * ⟪b j, ξ⟫_ℝ) ≠ 0)
    {T : 𝓓'(Ω, ℂ)} {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hT : ∀ φ : 𝓓(Ω, ℝ), T (TestFunction.divergenceFormCLM Ω b a V φ) = ofFun Ω f volume ⊤ φ) :
    ∃ g : E → ℂ, ContDiffOn ℝ ∞ g Ω ∧ T = ofFun Ω g volume ⊤ := by
  classical
  -- The transpose of `L` is a differential operator indexed by `(ι × ι) ⊕ (ι × ι) ⊕ Unit`, with
  -- terms of orders two, one and zero.
  let c : (ι × ι) ⊕ (ι × ι) ⊕ Unit → ℂ := Sum.elim (fun _ ↦ -1) (Sum.elim (fun _ ↦ -1) fun _ ↦ 1)
  let A : (ι × ι) ⊕ (ι × ι) ⊕ Unit → E → ℝ :=
    Sum.elim (fun p ↦ a p.1 p.2) (Sum.elim (fun p x ↦ fderiv ℝ (a p.1 p.2) x (b p.2)) fun _ ↦ V)
  let k : (ι × ι) ⊕ (ι × ι) ⊕ Unit → ℕ := Sum.elim (fun _ ↦ 2) (Sum.elim (fun _ ↦ 1) fun _ ↦ 0)
  let m : ∀ l, Fin (k l) → E := fun l ↦ match l with
    | .inl p => ![b p.2, b p.1]
    | .inr (.inl p) => ![b p.1]
    | .inr (.inr _) => ![]
  have hA : ∀ l, ContDiff ℝ ∞ (A l) := by
    rintro (p | p | -)
    · exact ha _ _
    · exact ((ha _ _).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · exact hV
  refine exists_contDiffOn_eq_ofFun_of_sum_smul_smulLeftCLM_iteratedLineDerivOp_eq_ofFun
    Finset.univ c hA m (M := 2) (by rintro (p | p | -) - <;> simp [k]) (fun x hx ξ hξ ↦ ?_) hf ?_
  · have hsym : principalSymbol Finset.univ (fun l y ↦ c l * A l y) m 2 x ξ =
        ((-∑ i, ∑ j, a i j x * (⟪b i, ξ⟫_ℝ * ⟪b j, ξ⟫_ℝ) : ℝ) : ℂ) := by
      have h (p : ι × ι) : (a p.1 p.2 x : ℂ) * ∏ l, (⟪m (.inl p) l, ξ⟫_ℝ : ℂ) =
          a p.1 p.2 x * (⟪b p.1, ξ⟫_ℝ * ⟪b p.2, ξ⟫_ℝ) := by
        have hprod : ∏ l : Fin 2, (⟪(![b p.2, b p.1] : Fin 2 → E) l, ξ⟫_ℝ : ℂ) =
            ⟪b p.1, ξ⟫_ℝ * ⟪b p.2, ξ⟫_ℝ := by
          simp [Fin.prod_univ_two, mul_comm]
        -- By definition, `k (.inl p)` is `2` and `m (.inl p)` is `![b p.2, b p.1]`.
        exact congrArg _ hprod
      simpa [principalSymbol_def, constCoeffPrincipalSymbol_def, Finset.sum_filter,
        Fintype.sum_prod_type, k, c, A] using Fintype.sum_congr _ _ h
    rw [hsym]
    exact_mod_cast neg_ne_zero.2 (hell x hx ξ hξ)
  · ext φ
    rw [← hT φ, TestFunction.divergenceFormCLM_apply]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, lineDerivOp_sum, map_add, map_neg,
      map_sum, apply_lineDerivOp_smulLeftCLM_lineDerivOp (ha _ _), Finset.sum_add_distrib]
    simp [k, c, A, m, iteratedLineDerivOp_succ_left, smulLeftCLM_apply_apply]
    abel

/-- **Weak solutions of elliptic divergence-form equations are smooth.** Let `a i j` and `V` be
smooth, with `∑ i, ∑ j, a i j x ⟪b i, ξ⟫ ⟪b j, ξ⟫ ≠ 0` for `x ∈ Ω` and `ξ ≠ 0`. If `u` is locally
integrable on `Ω` and `∫ (L φ) u = ∫ φ f` for all test functions `φ` on `Ω`, where
`L φ = -∑ i, ∂_{b i} (∑ j, a i j ∂_{b j} φ) + V φ` and `f` is smooth on `Ω`, then `u` agrees almost
everywhere on `Ω` with a function smooth on `Ω`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.exists_contDiffOn_ae_eq_of_divergenceForm
    (b : ι → E)
    {a : ι → ι → E → ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {V : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hell : ∀ x ∈ Ω, ∀ ξ : E, ξ ≠ 0 → ∑ i, ∑ j, a i j x * (⟪b i, ξ⟫_ℝ * ⟪b j, ξ⟫_ℝ) ≠ 0)
    {u f : E → ℂ} (hu : LocallyIntegrableOn u Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, TestFunction.divergenceFormCLM Ω b a V φ x • u x = ∫ x, φ x • f x) :
    ∃ g : E → ℂ, ContDiffOn ℝ ∞ g Ω ∧ u =ᵐ[volume.restrict Ω] g := by
  have hloc {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) : LocallyIntegrableOn g Ω :=
    hg.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  obtain ⟨g, hg, hgu⟩ := exists_contDiffOn_eq_ofFun_of_divergenceForm b ha hV hell hf
    (T := ofFun Ω u volume ⊤) fun φ ↦ by rw [ofFun_apply hu, ofFun_apply (hloc hf), h φ]
  exact ⟨g, hg, ofFun_injective hu (hloc hg) hgu⟩

end Distribution
