/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.Effects
public import TauCeti.Analysis.Jordan.CompleteSystem

/-!
# Compactness of the effect interval

The effects of a Euclidean Jordan algebra form a compact set in any real vector
space topology. They are parametrized by complete systems and coefficients in
the unit interval, with the dimension bounding the number of parameters.
-/

public section

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

/-- The effects of a Euclidean Jordan algebra form a compact set. -/
theorem isCompact_effects (J : Type*) [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
    [IsCommJordan J] [Module.Finite ℝ J] [IsFormallyReal J] [TopologicalSpace J]
    [ContinuousAdd J] [ContinuousSMul ℝ J] : IsCompact (effects J) := by
  let params (n : ℕ) := {p : Fin n → J | IsCompleteSystem p} ×ˢ
    Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
  let eval (n : ℕ) (z : (Fin n → J) × (Fin n → ℝ)) := ∑ i, z.2 i • z.1 i
  have he : effects J = ⋃ n ∈ Set.Iic (Module.finrank ℝ J), eval n '' params n := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic]
    constructor
    · intro hx
      obtain ⟨n, p, a, hp, -, rfl⟩ := spectralResolution ℝ x
      have hn := (hp.linearIndependent (R := ℝ)).fintype_card_le_finrank
      rw [Fintype.card_fin] at hn
      exact ⟨n, hn, (p, a), ⟨hp, Set.mem_univ_pi.mpr
        ((hp.sum_smul_mem_effects_iff a).mp hx)⟩, rfl⟩
    · rintro ⟨n, _, ⟨p, a⟩, ⟨hp, ha⟩, rfl⟩
      exact (IsCompleteSystem.sum_smul_mem_effects_iff hp a).mpr (Set.mem_univ_pi.mp ha)
  rw [he]
  refine (Set.finite_Iic _).isCompact_biUnion fun n _ ↦ ?_
  have hp := isCompact_setOfPred_isCompleteSystem (Fin n)
    (fun x : J ↦ IsFormallyReal.eq_zero_of_mul_self_eq_zero)
  have ha := isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)
  exact (hp.prod ha).image (continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst))

end TauCeti.Jordan
