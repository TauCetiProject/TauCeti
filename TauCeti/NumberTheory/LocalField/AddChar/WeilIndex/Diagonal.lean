/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.OrthogonalSum
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic

/-!
# The Weil index of diagonal forms

Let `K` be a nonarchimedean local field and `ψ` a nontrivial continuous additive character of `K`.
The Weil index of a diagonal form is the product of its one-dimensional indices,
`γ_ψ(∑ aᵢ xᵢ²) = ∏ γ_ψ(aᵢ x²)`. Together with `γ_{ψ_b}(Q) = γ_ψ(b Q)`
(`AddChar.weilIndex_mulShift`), this shows that every Weil index of a quadratic form over a field
with `2 ≠ 0` is a product of the numbers `γ_ψ(a x²)`, for one fixed `ψ`.

## Main results

* `AddChar.weilIndex_weightedSumSquares`: `γ_ψ(∑ aᵢ xᵢ²) = ∏ γ_ψ(aᵢ x²)`.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.4, pp. 17–18.
-/

public section

open ValuativeRel TauCeti

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace K] [BorelSpace K] {ψ : AddChar K Circle}

/-- **The Weil index of a diagonal form** is the product of its one-dimensional indices:
`γ_ψ(∑ aᵢ xᵢ²) = ∏ γ_ψ(aᵢ x²)`. -/
theorem weilIndex_weightedSumSquares (hψ : Continuous ψ) (h1 : ψ ≠ 1) (a : ι → K) :
    ψ.weilIndex (QuadraticMap.weightedSumSquares K a) =
      ∏ i, ψ.weilIndex (a i • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) := by
  classical
  -- Split off one coordinate at a time.
  suffices h : ∀ [DecidableEq ι] (w : ι → K),
      ψ.weilIndex (QuadraticMap.weightedSumSquares K w) =
        ∏ i, ψ.weilIndex (w i • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) from h a
  refine Fintype.induction_empty_option (P := fun α _ ↦ ∀ [DecidableEq α] (w : α → K),
    ψ.weilIndex (QuadraticMap.weightedSumSquares K w) =
      ∏ i, ψ.weilIndex (w i • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0)) ?_ ?_ ?_ ι
  · intro α β _ e ih _ w
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [weilIndex_eq_of_isometryEquiv hψ h1
      (QuadraticForm.isometryEquivWeightedSumSquaresReindex w e), ih, ← e.prod_comp]
    rfl
  · intro _ w
    simp
  · intro α _ ih _ w
    let e : α ⊕ Fin 1 ≃ Option α := ((Equiv.optionEquivSumPUnit.{0} α).trans
      (Equiv.sumCongr (Equiv.refl α) (Equiv.ofUnique PUnit (Fin 1)))).symm
    have hsum : QuadraticMap.weightedSumSquares K
        (w ∘ e) =
        (QuadraticMap.weightedSumSquares K fun i ↦ w (some i)).orthogonalSum
          (w none • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) := by
      ext x
      simp [e, QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type]
    rw [weilIndex_eq_of_isometryEquiv hψ h1
      (QuadraticForm.isometryEquivWeightedSumSquaresReindex w e), hsum,
      weilIndex_orthogonalSum hψ h1, ih, Fintype.prod_option, mul_comm]

end AddChar
