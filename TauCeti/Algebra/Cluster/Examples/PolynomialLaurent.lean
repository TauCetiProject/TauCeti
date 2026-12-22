/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Laurent.Classical
public import TauCeti.Algebra.Cluster.Seed.Regular

/-!
# A classical polynomial seed over `ZMod 6`

In rank one with zero exchange matrix and exchange polynomial `1 + 3T + T²`,
the value at one is the unit `5`. The generating seed is therefore admissible,
so every mutation word is defined and the cluster algebra lies in its upper algebra.
-/

noncomputable section

namespace TauCeti

private def zmod6ZeroExchangeMatrix : ExchangeMatrix (Function.Embedding.refl Unit) :=
  ⟨0, fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ by simp⟩⟩

private theorem zmod6ZeroExchangeMatrix_degree_dvd (i k : Unit) :
    ((2 : ℕ) : ℤ) ∣ zmod6ZeroExchangeMatrix.matrix i k := by
  simp [zmod6ZeroExchangeMatrix]

private def zmod6Coefficients : Fin 3 → ZMod 6 := ![1, 3, 1]

private theorem zmod6Coefficients_zero : IsUnit (zmod6Coefficients 0) := isUnit_one

private theorem zmod6Coefficients_last : IsUnit (zmod6Coefficients (Fin.last 2)) := isUnit_one

private def zmod6ZeroExchangeData : ExchangeData (ZMod 6) (Function.Embedding.refl Unit) :=
  ExchangeData.ofCoefficients zmod6ZeroExchangeMatrix
    (fun _ ↦ 2) (fun _ ↦ by decide) zmod6ZeroExchangeMatrix_degree_dvd
    (fun _ ↦ zmod6Coefficients) (fun _ ↦ zmod6Coefficients_zero)
    (fun _ ↦ zmod6Coefficients_last)

private theorem zmod6ZeroExchangeData_degree :
    (zmod6ZeroExchangeData.polynomial ()).degree = 2 := by
  rw [zmod6ZeroExchangeData, ExchangeData.ofCoefficients_polynomial,
    ExchangePolynomial.degree_ofCoefficients]

private theorem zmod6ZeroExchangeData_coeff (l : ℕ) :
    (zmod6ZeroExchangeData.polynomial ()).coeff l = match l with
      | 0 => 1
      | 1 => 3
      | 2 => 1
      | _ + 3 => 0 := by
  rw [zmod6ZeroExchangeData, ExchangeData.ofCoefficients_polynomial]
  obtain _ | _ | _ | l := l
  · exact ExchangePolynomial.coeff_ofCoefficients _ _ _ _ (0 : Fin 3)
  · exact ExchangePolynomial.coeff_ofCoefficients _ _ _ _ (1 : Fin 3)
  · exact ExchangePolynomial.coeff_ofCoefficients _ _ _ _ (2 : Fin 3)
  · apply ExchangePolynomial.coeff_eq_zero
    rw [ExchangePolynomial.degree_ofCoefficients]
    omega

private theorem zmod6_valueAtOne_isRegular :
    IsRegular (zmod6ZeroExchangeData.valueAtOne (CoefficientSystem.trivial _) ()) := by
  have hval : zmod6ZeroExchangeData.valueAtOne (CoefficientSystem.trivial _) () = (5 : ZMod 6) := by
    rw [ExchangeData.valueAtOne_def]
    simp only [zmod6ZeroExchangeData_degree, zmod6ZeroExchangeData_coeff,
      CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    decide
  rw [hval]
  exact (isUnit_iff_exists_inv.mpr ⟨5, by decide⟩).isRegular

/-- The rank-one classical seed with zero exchange matrix and polynomial `1 + 3T + T²`
over `ZMod 6`. -/
private def zmod6ZeroExchangeSeed :
    Seed (CoefficientSystem.trivial (ZMod 6)) (Function.Embedding.refl Unit) 1
      (TotalQuotient (LaurentRing (ZMod 6) Unit)) :=
  Seed.ofTotalQuotient zmod6ZeroExchangeData
    (ExchangeData.isNormalized_trivial zmod6ZeroExchangeData)

private theorem zmod6_seed_generating_admissible :
    zmod6ZeroExchangeSeed.IsGenerating ∧ zmod6ZeroExchangeSeed.Admissible := by
  unfold zmod6ZeroExchangeSeed
  refine ⟨Seed.isGenerating_ofTotalQuotient _ _, ?_⟩
  rw [(Seed.isGenerating_ofTotalQuotient zmod6ZeroExchangeData _).admissible_iff]
  intro _ _
  simpa only [Seed.ofTotalQuotient_state] using zmod6_valueAtOne_isRegular

/-- There is a generating zero-exchange seed over `ZMod 6` with polynomial `1 + 3T + T²`
that admits every mutation word and satisfies Laurent containment. -/
public theorem exists_zmod6_zeroExchangeSeed :
    ∃ s : Seed (CoefficientSystem.trivial (ZMod 6)) (Function.Embedding.refl Unit) 1
        (TotalQuotient (LaurentRing (ZMod 6) Unit)),
      s.state.exchange.matrix = 0 ∧ (s.state.polynomial ()).degree = 2 ∧
        (∀ l, (s.state.polynomial ()).coeff l = match l with
          | 0 => 1
          | 1 => 3
          | 2 => 1
          | _ + 3 => 0) ∧
        s.IsGenerating ∧ (∀ w : List Unit, ∃ t, s.IsMutationWord w t) ∧
        ∀ S, s.clusterAlgebra S ≤ s.upperClusterAlgebra S := by
  have hstate : zmod6ZeroExchangeSeed.state = zmod6ZeroExchangeData :=
    Seed.ofTotalQuotient_state _ _
  refine ⟨zmod6ZeroExchangeSeed, ?_, ?_, ?_, zmod6_seed_generating_admissible.1, ?_, ?_⟩
  · rw [hstate, zmod6ZeroExchangeData, ExchangeData.ofCoefficients_exchange,
      zmod6ZeroExchangeMatrix]
  · rw [hstate, zmod6ZeroExchangeData_degree]
  · rw [hstate]
    exact zmod6ZeroExchangeData_coeff
  · exact zmod6_seed_generating_admissible.1.exists_isMutationWord
      zmod6_seed_generating_admissible.2
  · exact zmod6ZeroExchangeSeed.clusterAlgebra_le_upperClusterAlgebra_of_commRing

end TauCeti
