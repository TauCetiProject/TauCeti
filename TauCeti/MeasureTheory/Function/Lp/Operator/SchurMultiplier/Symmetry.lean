/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Adjoint
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.CompletelyBounded
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Transpose

/-!
# Transposed and conjugated symbols of Schur multipliers

Let `M ∈ L^∞(μ ⊗ ν)` for σ-finite `μ` and `ν`, and let `1 ≤ p ≤ ∞`. The symbols

* `Mᵗ (y, x) = M (x, y)` (`MeasureTheory.Lp.swapKernel`),
* `M⋆ (y, x) = conj (M (x, y))` (`TauCeti.adjointKernel`),
* `conj M (x, y) = conj (M (x, y))` (`star M`)

have the same `S_p` norm and the same completely bounded `S_p` norm as `M`. For the transpose and
the `S_p` norm this is `TauCeti.schurMultiplierNorm_swapKernel`. For `M⋆` it follows from
`S_M(A)† = S_{M⋆}(A†)` (`TauCeti.adjoint_schurMultiplierOperator`), and `conj M = (M⋆)ᵗ`. The
completely bounded norms follow because all three operations commute with amplification of the
symbol (`TauCeti.amplifySymbol_swapKernel`, `TauCeti.amplifySymbol_adjointKernel`,
`TauCeti.amplifySymbol_star`).

Multiplying a symbol by functions of one variable of modulus one changes neither norm: if
`f ∈ L^∞(μ)` and `g ∈ L^∞(ν)` are unitary, then `f(x) g(y) M(x, y)` has the norms of `M`
(`TauCeti.schurMultiplierNorm_prodMul_mul_of_mem_unitary`,
`TauCeti.schurMultiplierCbNorm_prodMul_mul_of_mem_unitary`).

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, Lemma 1.9.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

/-! ### Amplification of transposed and conjugated symbols -/

section Amplify

variable {γ δ : Type*} {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ} [SFinite μ] [SFinite ν]
  (ρ : Measure γ) (σ : Measure δ) [SFinite ρ] [SFinite σ]

/-- Amplification commutes with the transpose: `(Mᵗ)_{σ,ρ} = (M_{ρ,σ})ᵗ`. -/
theorem amplifySymbol_swapKernel (M : Lp 𝕜 ∞ (μ.prod ν)) :
    amplifySymbol σ ρ (swapKernel M) = swapKernel (amplifySymbol ρ σ M) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_amplifySymbol σ ρ (swapKernel M), coeFn_swapKernel (amplifySymbol ρ σ M),
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (coeFn_amplifySymbol ρ σ M),
    (Measure.quasiMeasurePreserving_prodMap_fst_fst ν μ σ ρ).ae (coeFn_swapKernel M)]
    with q h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  exact h₄.trans h₃.symm

omit [SFinite μ] in
/-- Amplification commutes with complex conjugation: `(conj M)_{ρ,σ} = conj M_{ρ,σ}`. -/
theorem amplifySymbol_star (M : Lp 𝕜 ∞ (μ.prod ν)) :
    amplifySymbol ρ σ (star M) = star (amplifySymbol ρ σ M) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_amplifySymbol ρ σ (star M), Lp.coeFn_star (amplifySymbol ρ σ M),
    coeFn_amplifySymbol ρ σ M,
    (Measure.quasiMeasurePreserving_prodMap_fst_fst μ ν ρ σ).ae (Lp.coeFn_star M)]
    with q h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.star_apply, h₃]
  exact h₄

/-- Amplification commutes with the conjugate transpose: `(M⋆)_{σ,ρ} = (M_{ρ,σ})⋆`. -/
theorem amplifySymbol_adjointKernel (M : Lp 𝕜 ∞ (μ.prod ν)) :
    amplifySymbol σ ρ (adjointKernel M) = adjointKernel (amplifySymbol ρ σ M) := by
  rw [adjointKernel_eq_star_swapKernel, amplifySymbol_star, amplifySymbol_swapKernel,
    ← adjointKernel_eq_star_swapKernel]

end Amplify

variable [SigmaFinite μ] [SigmaFinite ν] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-! ### Transpose and conjugate symbols -/

/-- **Transposing the symbol preserves the completely bounded norm**:
`‖S_{Mᵗ}‖_{cb,p} = ‖S_M‖_{cb,p}`. -/
@[simp]
theorem schurMultiplierCbNorm_swapKernel (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (swapKernel M) = schurMultiplierCbNorm p M := by
  simp_rw [schurMultiplierCbNorm_def, amplifySymbol_swapKernel, schurMultiplierNorm_swapKernel]

/-- The conjugate transpose does not increase the `S_p` norm of a Schur multiplier. -/
private theorem schurMultiplierNorm_adjointKernel_le (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p (adjointKernel M) ≤ schurMultiplierNorm p M := by
  refine schurMultiplierNorm_le fun B hB ↦ ?_
  -- `A` is the Hilbert–Schmidt operator `B†`.
  set A := kernelUnitary 𝕜 μ ν (adjointKernel (SchattenClass.kernel B))
  have hA : A.toContinuousLinearMap = ContinuousLinearMap.adjoint B.toContinuousLinearMap := by
    rw [← SchattenClass.integralOperatorL2_kernel B, adjoint_integralOperatorL2,
      ← SchattenClass.integralOperatorL2_kernel A, ← kernelUnitary_symm_apply,
      LinearIsometryEquiv.symm_apply_apply]
  have hB' : B.toContinuousLinearMap = ContinuousLinearMap.adjoint A.toContinuousLinearMap := by
    rw [hA, ContinuousLinearMap.adjoint_adjoint]
  have hA1 : schattenGauge p A.toContinuousLinearMap ≤ 1 := by rwa [hA, schattenGauge_adjoint]
  rw [← adjoint_schurMultiplierOperator M hB', schattenGauge_adjoint]
  exact (schattenGauge_schurMultiplierOperator_le M
    (ne_top_of_le_ne_top ENNReal.one_ne_top hA1)).trans (mul_le_of_le_one_right' hA1)

/-- **The conjugate transpose of the symbol preserves the `S_p` norm**: `‖S_{M⋆}‖_p = ‖S_M‖_p`,
where `M⋆ (y, x) = conj (M (x, y))`. -/
@[simp]
theorem schurMultiplierNorm_adjointKernel (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p (adjointKernel M) = schurMultiplierNorm p M := by
  refine (schurMultiplierNorm_adjointKernel_le p M).antisymm ?_
  simpa using schurMultiplierNorm_adjointKernel_le p (adjointKernel M)

/-- **The conjugate transpose of the symbol preserves the completely bounded norm**. -/
@[simp]
theorem schurMultiplierCbNorm_adjointKernel (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (adjointKernel M) = schurMultiplierCbNorm p M := by
  simp_rw [schurMultiplierCbNorm_def, amplifySymbol_adjointKernel,
    schurMultiplierNorm_adjointKernel]

/-- **Conjugating the symbol preserves the `S_p` norm**: `‖S_{conj M}‖_p = ‖S_M‖_p`. -/
@[simp]
theorem schurMultiplierNorm_star (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p (star M) = schurMultiplierNorm p M := by
  rw [← schurMultiplierNorm_swapKernel p (star M), swapKernel_star,
    ← adjointKernel_eq_star_swapKernel, schurMultiplierNorm_adjointKernel]

/-- **Conjugating the symbol preserves the completely bounded norm**. -/
@[simp]
theorem schurMultiplierCbNorm_star (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (star M) = schurMultiplierCbNorm p M := by
  simp_rw [schurMultiplierCbNorm_def, amplifySymbol_star, schurMultiplierNorm_star]

/-! ### Unimodular factors of one variable -/

section Unitary

variable {p}

omit [SigmaFinite μ] in
/-- A unitary element of `L^∞` has norm at most `1`; the norm is `0` for the zero measure. -/
private theorem enorm_le_one_of_mem_unitary {f : Lp 𝕜 ∞ μ} (hf : f ∈ unitary (Lp 𝕜 ∞ μ)) :
    ‖f‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ENNReal.ofReal_le_one]
  rcases subsingleton_or_nontrivial (Lp 𝕜 ∞ μ) with h | h
  · simp [Subsingleton.elim f 0]
  · exact (CStarRing.norm_of_mem_unitary hf).le

omit [SigmaFinite μ] [SigmaFinite ν] in
/-- For unitary `f` and `g`, the elementary symbol of `star f` and `star g` is inverse to that of
`f` and `g`. -/
private theorem prodMul_star_mul_prodMul {f : Lp 𝕜 ∞ μ} {g : Lp 𝕜 ∞ ν}
    (hf : f ∈ unitary (Lp 𝕜 ∞ μ)) (hg : g ∈ unitary (Lp 𝕜 ∞ ν)) :
    prodMul (star f) (star g) * prodMul f g = 1 := by
  refine Lp.ext ?_
  have hf' : ∀ᵐ x ∂μ, (star f) x * f x = 1 := by
    filter_upwards [coeFn_mul (star f) f, coeFn_one (E := 𝕜) (μ := μ)] with x h₁ h₂
    rw [Unitary.star_mul_self_of_mem hf, h₂, Pi.mul_apply, Pi.one_apply] at h₁
    exact h₁.symm
  have hg' : ∀ᵐ y ∂ν, (star g) y * g y = 1 := by
    filter_upwards [coeFn_mul (star g) g, coeFn_one (E := 𝕜) (μ := ν)] with y h₁ h₂
    rw [Unitary.star_mul_self_of_mem hg, h₂, Pi.mul_apply, Pi.one_apply] at h₁
    exact h₁.symm
  filter_upwards [coeFn_mul (prodMul (star f) (star g)) (prodMul f g), coeFn_one (E := 𝕜),
    coeFn_prodMul (star f) (star g), coeFn_prodMul f g, Measure.quasiMeasurePreserving_fst.ae hf',
    Measure.quasiMeasurePreserving_snd.ae hg'] with z h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, Pi.mul_apply, h₃, h₄, mul_mul_mul_comm, h₅, h₆, mul_one, Pi.one_apply]

/-- **Unimodular factors of one variable.** For unitary `f ∈ L^∞(μ)` and `g ∈ L^∞(ν)`, the symbol
`f(x) g(y) M(x, y)` has the `S_p` norm of `M`. -/
theorem schurMultiplierNorm_prodMul_mul_of_mem_unitary {f : Lp 𝕜 ∞ μ} {g : Lp 𝕜 ∞ ν}
    (hf : f ∈ unitary (Lp 𝕜 ∞ μ)) (hg : g ∈ unitary (Lp 𝕜 ∞ ν)) (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p (prodMul f g * M) = schurMultiplierNorm p M := by
  have key {f : Lp 𝕜 ∞ μ} {g : Lp 𝕜 ∞ ν} (hf : f ∈ unitary (Lp 𝕜 ∞ μ))
      (hg : g ∈ unitary (Lp 𝕜 ∞ ν)) (M : Lp 𝕜 ∞ (μ.prod ν)) :
      schurMultiplierNorm p (prodMul f g * M) ≤ schurMultiplierNorm p M :=
    (schurMultiplierNorm_mul_le _ _).trans <| mul_le_of_le_one_left' <|
      (schurMultiplierNorm_prodMul_le f g).trans <|
        mul_le_one (enorm_le_one_of_mem_unitary hf) (enorm_le_one_of_mem_unitary hg)
  refine (key hf hg M).antisymm ?_
  simpa [← mul_assoc, prodMul_star_mul_prodMul hf hg] using
    key (Unitary.star_mem hf) (Unitary.star_mem hg) (prodMul f g * M)

/-- **Unimodular factors of one variable**, for the completely bounded norm. -/
theorem schurMultiplierCbNorm_prodMul_mul_of_mem_unitary {f : Lp 𝕜 ∞ μ} {g : Lp 𝕜 ∞ ν}
    (hf : f ∈ unitary (Lp 𝕜 ∞ μ)) (hg : g ∈ unitary (Lp 𝕜 ∞ ν)) (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (prodMul f g * M) = schurMultiplierCbNorm p M := by
  have key {f : Lp 𝕜 ∞ μ} {g : Lp 𝕜 ∞ ν} (hf : f ∈ unitary (Lp 𝕜 ∞ μ))
      (hg : g ∈ unitary (Lp 𝕜 ∞ ν)) (M : Lp 𝕜 ∞ (μ.prod ν)) :
      schurMultiplierCbNorm p (prodMul f g * M) ≤ schurMultiplierCbNorm p M :=
    (schurMultiplierCbNorm_mul_le _ _).trans <| mul_le_of_le_one_left' <|
      (schurMultiplierCbNorm_prodMul_le f g).trans <|
        mul_le_one (enorm_le_one_of_mem_unitary hf) (enorm_le_one_of_mem_unitary hg)
  refine (key hf hg M).antisymm ?_
  simpa [← mul_assoc, prodMul_star_mul_prodMul hf hg] using
    key (Unitary.star_mem hf) (Unitary.star_mem hg) (prodMul f g * M)

end Unitary

end TauCeti
