/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Holomorphic
public import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.BivariatePolynomial
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.PointSeparation
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.IsAlgClosed.Factor
import TauCeti.FieldTheory.RatFunc.Polynomial.Relation

/-!
# Weight-zero weak forms as meromorphic functions on `X_H`

Let `H` be a subgroup of `SL(2, ℤ)`. A weak form `F` of weight `0` on `H` is a holomorphic
`H`-invariant function on `ℍ` of at most exponential growth at every cusp, so it extends to a
meromorphic function on the compactified modular curve `X_H`
(`TauCeti.IsWeakForm.meromorphicFunction`, by `Subgroup.meromorphicFunctionOfInvariant`). Its value
at the orbit of `τ` is `F τ`, so it has no pole on the image of `ℍ`.

Conversely, if `H` has finite index, the pullback to `ℍ` of a meromorphic function `Ψ` on `X_H`
without poles on the image of `ℍ` is a weak form of weight `0` on `H`
(`TauCeti.isWeakForm_finitePart_ofQuotient_mk`). At the cusp of `γ • ∞`, read in a cusp datum with
scaling `γ⁻¹`, the function `τ ↦ Ψ (γ τ)` is periodic and its cusp function is meromorphic at
`q = 0`, so it grows at most exponentially as `Im τ → ∞`. Extending this weak form to `X_H` gives
back `Ψ` (`TauCeti.meromorphicFunction_isWeakForm_finitePart_ofQuotient_mk`).

## Main declarations

* `TauCeti.IsWeakForm.meromorphicFunction`: a weight-zero weak form on `H` as a meromorphic
  function on `X_H`, with value `F τ` at the orbit of `τ`
  (`TauCeti.IsWeakForm.meromorphicFunction_ofQuotient_mk`) and the `q`-expansions of `F`
  (`TauCeti.IsWeakForm.laurentQExpansion_meromorphicFunction`).
* `TauCeti.IsWeakForm.meromorphicFunction_mem_holomorphicSubalgebra`: this function has no pole on
  the image of `ℍ`.
* `TauCeti.IsWeakForm.exists_isPrimitive_aevalAeval_eq_zero`: a weight-zero weak form satisfies a
  polynomial relation with every nonconstant one on the same group.
* `TauCeti.exists_isBigO_exp_finitePart_ofQuotient_mk_smul`: a meromorphic function on `X_H` grows
  at most exponentially at every cusp.
* `TauCeti.isWeakForm_finitePart_ofQuotient_mk`: a function on `X_H` without poles on the image
  of `ℍ` pulls back to a weight-zero weak form on `H`.
* `TauCeti.meromorphicFunction_isWeakForm_finitePart_ofQuotient_mk`: extending that weak form to
  `X_H` gives back the function.
-/

public noncomputable section

open UpperHalfPlane OnePoint Polynomial
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped IntermediateField MatrixGroups ModularForm Polynomial.Bivariate

namespace TauCeti

variable {H : Subgroup SL(2, ℤ)}

/-- A weight-zero weak form on a subgroup `H` of `SL(2, ℤ)` as a meromorphic function on the
compactified modular curve `X_H`. It has no pole on the image of `ℍ`
(`TauCeti.IsWeakForm.meromorphicFunction_ofQuotient_mk`). -/
def IsWeakForm.meromorphicFunction {F : ℍ → ℂ} (hF : IsWeakForm H 0 F) :
    MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
  H.meromorphicFunctionOfInvariant F hF.mdifferentiable
    (fun γ hγ τ ↦ by rw [← congrFun (ModularForm.SL_slash_zero F γ) τ, hF.slash_eq γ hγ])
    (fun γ ↦ by
      obtain ⟨c, hc⟩ := hF.exists_isBigO_exp γ
      exact ⟨c, by rwa [ModularForm.SL_slash_zero] at hc⟩)

/-- The meromorphic function on `X_H` of a weight-zero weak form `F` takes the value `F τ` at
the orbit of `τ`. -/
@[simp]
theorem IsWeakForm.meromorphicFunction_ofQuotient_mk {F : ℍ → ℂ} (hF : IsWeakForm H 0 F)
    (τ : ℍ) : hF.meromorphicFunction (ofQuotient (Quotient.mk _ τ)) = F τ :=
  Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk _ _ _ _ τ

/-- The finite part of the meromorphic function on `X_H` of a weight-zero weak form `F` at the
orbit of `τ` is `F τ`. -/
@[simp]
theorem IsWeakForm.finitePart_meromorphicFunction_ofQuotient_mk {F : ℍ → ℂ}
    (hF : IsWeakForm H 0 F) (τ : ℍ) :
    hF.meromorphicFunction.finitePart (ofQuotient (Quotient.mk _ τ)) = F τ :=
  finitePart_of_eq_coe (hF.meromorphicFunction_ofQuotient_mk τ)

/-- The meromorphic function on `X_H` of a weight-zero weak form has no pole on the image of `ℍ`. -/
theorem IsWeakForm.meromorphicFunction_mem_holomorphicSubalgebra {F : ℍ → ℂ}
    (hF : IsWeakForm H 0 F) :
    hF.meromorphicFunction ∈ holomorphicSubalgebra (Set.range ofQuotient) :=
  mem_holomorphicSubalgebra_range_ofQuotient_iff.2 fun τ ↦ by simp

/-- The Laurent `q`-expansion at a cusp datum `D` of the meromorphic function on `X_H` of a
weight-zero weak form `F` is the Laurent expansion at `i∞` of `F` read in the scaling of `D`. -/
@[simp]
theorem IsWeakForm.laurentQExpansion_meromorphicFunction {F : ℍ → ℂ} (hF : IsWeakForm H 0 F)
    (D : (H.map sl2zToPSL2R).CuspDatum) :
    laurentQExpansion D hF.meromorphicFunction =
      TauCeti.UpperHalfPlane.laurentQExpansion D.width fun τ ↦ F (D.scaling⁻¹ • τ) := by
  simp [laurentQExpansion_apply]

variable [H.FiniteIndex]

/-- **A weight-zero weak form is algebraic over every nonconstant one.** Let `F` and `G` be weak
forms of weight `0` on a finite-index subgroup of `SL(2, ℤ)`, with `G` not constant. Then
`P(G, F) = 0` on `ℍ` for a primitive polynomial `P` in two variables, primitive meaning that no
specialization `P(c, Y)` is the zero polynomial. -/
theorem IsWeakForm.exists_isPrimitive_aevalAeval_eq_zero {F G : ℍ → ℂ} (hF : IsWeakForm H 0 F)
    (hG : IsWeakForm H 0 G) (hG' : ∀ c : ℂ, G ≠ fun _ ↦ c) :
    ∃ P : ℂ[X][Y], P.IsPrimitive ∧ ∀ τ, aevalAeval (G τ) (F τ) P = 0 := by
  -- both are functions on `X_H`, whose function field is finite over `ℂ(G)`
  have htr : Transcendental ℂ hG.meromorphicFunction := fun halg ↦ by
    obtain ⟨c, hc⟩ := IsAlgClosed.isIntegral_iff_mem_range.mp halg.isIntegral
    refine hG' c (funext fun τ ↦ OnePoint.coe_injective ?_)
    rw [← hG.meromorphicFunction_ofQuotient_mk τ, ← hc, coe_algebraMap]
  have := (MeromorphicFunction.isFunctionField
    (X := (H.map sl2zToPSL2R).CompactifiedQuotient)).finiteDimensional_adjoin htr
  obtain ⟨P, hP, hPF⟩ := (IsAlgebraic.of_finite ℂ⟮hG.meromorphicFunction⟯
    hF.meromorphicFunction).exists_isPrimitive_aevalAeval_eq_zero
  refine ⟨P, hP, fun τ ↦ OnePoint.coe_injective ?_⟩
  rw [← aevalAeval_apply_of_eq_coe (hG.meromorphicFunction_ofQuotient_mk τ)
    (hF.meromorphicFunction_ofQuotient_mk τ), hPF, MeromorphicFunction.coe_zero]

/-- For a meromorphic function `Ψ` on `X_H` and `γ ∈ SL(2, ℤ)`, the finite part of `Ψ` at the orbit
of `γ • τ` grows at most exponentially in `Im τ` as `τ → i∞`. -/
theorem exists_isBigO_exp_finitePart_ofQuotient_mk_smul
    (Ψ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) (γ : SL(2, ℤ)) :
    ∃ C : ℝ, (fun τ : ℍ ↦ Ψ.finitePart (ofQuotient (Quotient.mk _ (γ • τ)))) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨D, -, hσ⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
    (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul _ _)
  simpa only [hσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul] using
    UpperHalfPlane.exists_isBigO_exp_of_meromorphicAt_cuspFunction D.width_pos
      (periodic_finitePart D Ψ) (meromorphicAt_cuspFunction_finitePart D Ψ)

omit [H.FiniteIndex] in
/-- The finite part of a meromorphic function `Ψ` on `X_H`, read on `ℍ`, is invariant under `H`. -/
theorem finitePart_ofQuotient_mk_smul
    (Ψ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) {γ : SL(2, ℤ)} (hγ : γ ∈ H)
    (τ : ℍ) : Ψ.finitePart (ofQuotient (Quotient.mk _ (γ • τ))) =
      Ψ.finitePart (ofQuotient (Quotient.mk _ τ)) := by
  rw [← UpperHalfPlane.sl2zToPSL2R_smul]
  exact apply_smul_of_forall_eq (F := Ψ.finitePart) (fun _ ↦ rfl)
    ⟨_, Subgroup.mem_map_of_mem _ hγ⟩ τ

/-- **Functions on `X_H` without poles on `ℍ` are weak forms.** The pullback to `ℍ` of a
meromorphic function on `X_H` without poles on the image of `ℍ` is a weak form of weight `0` on
`H`. -/
theorem isWeakForm_finitePart_ofQuotient_mk
    {Ψ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient}
    (hΨ : ∀ τ : ℍ, Ψ (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    IsWeakForm H 0 fun τ ↦ Ψ.finitePart (ofQuotient (Quotient.mk _ τ)) where
  mdifferentiable τ := (mdifferentiableAt_finitePart (hΨ τ)).comp τ
    ((mdifferentiable_ofQuotient _).comp τ (Subgroup.mdifferentiable_quotientMk _ τ))
  slash_eq γ hγ := by
    rw [ModularForm.SL_slash_zero]
    exact funext (finitePart_ofQuotient_mk_smul Ψ hγ)
  exists_isBigO_exp γ := by
    simpa only [ModularForm.SL_slash_zero] using exists_isBigO_exp_finitePart_ofQuotient_mk_smul Ψ γ

/-- Extending to `X_H` the weak form pulled back from a meromorphic function `Ψ` on `X_H` without
poles on the image of `ℍ` gives back `Ψ`. -/
@[simp]
theorem meromorphicFunction_isWeakForm_finitePart_ofQuotient_mk
    {Ψ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient}
    (hΨ : ∀ τ : ℍ, Ψ (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    (isWeakForm_finitePart_ofQuotient_mk hΨ).meromorphicFunction = Ψ :=
  meromorphicFunction_ext fun τ ↦
    ((isWeakForm_finitePart_ofQuotient_mk hΨ).meromorphicFunction_ofQuotient_mk τ).trans
      (coe_finitePart (hΨ τ))

end TauCeti
