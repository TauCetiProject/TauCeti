/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Cluster.Seed.UniversalCoefficients.ClassicalLaurent

/-!
# A classical polynomial seed over `ZMod 6`

In rank one with zero exchange matrix and exchange polynomial `1 + 3T + T²`,
the value at one is the unit `5`. The generating seed is therefore admissible,
so every mutation word is defined and the cluster algebra lies in its upper algebra.
-/

noncomputable section

namespace TauCeti

private def zmod6ZeroExchangePolynomial : ExchangePolynomial (ZMod 6) where
  degree := 2
  degree_pos := by decide
  coeff l := match l with
    | 0 => 1
    | 1 => 3
    | 2 => 1
    | _ + 3 => 0
  coeff_eq_zero l hl := by
    obtain _ | _ | _ | l := l <;> [omega; omega; omega; rfl]
  isUnit_coeff_zero := isUnit_one
  isUnit_coeff_degree := isUnit_one

private def zmod6ZeroExchangeData : ExchangeData (ZMod 6) (Function.Embedding.refl Unit) where
  exchange := ⟨0, fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ by simp⟩⟩
  polynomial _ := zmod6ZeroExchangePolynomial
  degree_dvd _ _ := by simp [zmod6ZeroExchangePolynomial]

private theorem zmod6_valueAtOne_isRegular :
    IsRegular (zmod6ZeroExchangeData.valueAtOne (CoefficientSystem.trivial _) ()) := by
  have hval : zmod6ZeroExchangeData.valueAtOne (CoefficientSystem.trivial _) () = (5 : ZMod 6) := by
    rw [ExchangeData.valueAtOne_def]
    simp only [zmod6ZeroExchangeData, zmod6ZeroExchangePolynomial,
      CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    decide
  rw [hval]
  exact (isUnit_iff_exists_inv.mpr ⟨5, by decide⟩).isRegular

/-- The rank-one classical seed with zero exchange matrix and polynomial `1 + 3T + T²`
over `ZMod 6`. -/
public def zmod6ZeroExchangeSeed :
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

example (w : List Unit)
    (S : Set {i : Unit // i ∉ Set.range (Function.Embedding.refl Unit)}) :
    (∃ t, zmod6ZeroExchangeSeed.IsMutationWord w t) ∧
      zmod6ZeroExchangeSeed.clusterAlgebra S ≤ zmod6ZeroExchangeSeed.upperClusterAlgebra S :=
  ⟨zmod6_seed_generating_admissible.1.exists_isMutationWord zmod6_seed_generating_admissible.2 w,
    zmod6ZeroExchangeSeed.clusterAlgebra_le_upperClusterAlgebra_of_commRing S⟩

end TauCeti
