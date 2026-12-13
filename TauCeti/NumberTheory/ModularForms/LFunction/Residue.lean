/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LFunction
public import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.NumberTheory.LSeries.AbstractFuncEq

/-!
# The weight pole of a modular L-function

For a modular form of positive weight, `ModularForm.analyticAt_L_iff` detects the only
possible pole of its ordinary L-function from the constant term at the cusp represented by
inversion. `ModularForm.residue_L_weight` computes its residue. The value at zero belongs
to the holomorphic continuation even when the completed function has a pole there.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §§5.9–5.10.
-/

public section

open Complex Filter UpperHalfPlane Topology

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
  {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] (hk : 0 < k) (f : F)

/-- The ordinary L-function, with its value filled in at zero, is meromorphic on ℂ. -/
theorem meromorphic_L : Meromorphic (L hk f) := by
  intro s
  unfold L
  apply MeromorphicAt.update
  refine ((weakFEPair hk f).meromorphic_Λ s).mul ?_
  simpa only [div_eq_mul_inv] using
    ((differentiable_Gammaℂ_inv.const_mul 2).analyticAt s).meromorphicAt

/-- The residue of the ordinary L-function at the weight is the dual constant term times
the phase and the inverse archimedean factor. -/
theorem tendsto_sub_weight_mul_L :
    Tendsto (fun s : ℂ ↦ (s - k) * L hk f s) (𝓝[≠] (k : ℂ))
      (𝓝 (I ^ k * valueAtInfty (translate f ModularGroup.S) * (2 / Gammaℂ k))) := by
  have hΛ := (weakFEPair hk f).Λ_residue_k
  simp only [weakFEPair_k, ofReal_intCast, weakFEPair_ε, weakFEPair_g₀, smul_eq_mul] at hΛ
  have hfactor := (differentiable_Gammaℂ_inv.const_mul 2).continuous.tendsto (k : ℂ)
  simp only [div_eq_mul_inv]
  refine (hΛ.mul (hfactor.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [eventually_ne_nhds (show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne') |>.filter_mono
    nhdsWithin_le_nhds] with s hs
  simp only [L_apply_of_ne_zero hk f hs, div_eq_mul_inv, Λ, mul_assoc]

/-- The residue in the Laurent expansion of the ordinary L-function at its weight. -/
theorem residue_L_weight :
    TauCeti.Contour.residue (L hk f) k =
      I ^ k * valueAtInfty (translate f ModularGroup.S) * (2 / Gammaℂ k) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphic_L hk f k)
    (tendsto_sub_weight_mul_L hk f)

/-- A nonzero constant term at the cusp represented by inversion gives an exact simple pole
of the ordinary L-function at its weight. -/
theorem meromorphicOrderAt_L_weight (h : valueAtInfty (translate f ModularGroup.S) ≠ 0) :
    meromorphicOrderAt (L hk f) k = -1 := by
  apply (meromorphic_L hk f k).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul _
    (tendsto_sub_weight_mul_L hk f)
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ I_ne_zero) h)
    (div_ne_zero two_ne_zero (Gammaℂ_ne_zero_of_re_pos (by simpa using hk)))

/-- The ordinary L-function is holomorphic everywhere except for the weight pole detected
by the constant term at the cusp represented by inversion. Its value at zero is regular. -/
theorem analyticAt_L_iff (s : ℂ) :
    AnalyticAt ℂ (L hk f) s ↔ s ≠ k ∨ valueAtInfty (translate f ModularGroup.S) = 0 := by
  constructor
  · contrapose!
    rintro ⟨rfl, h⟩ han
    have hn := han.meromorphicOrderAt_nonneg
    rw [meromorphicOrderAt_L_weight hk f h] at hn
    exact (by decide : ¬ (0 : WithTop ℤ) ≤ -1) hn
  · intro h
    have hreg {z : ℂ} (hz : z ≠ 0)
        (hn : z ≠ k ∨ valueAtInfty (translate f ModularGroup.S) = 0) :
        AnalyticAt ℂ (L hk f) z := by
      have hΛ := ((weakFEPair hk f).analyticAt_Λ_iff z).mpr
        ⟨Or.inl hz, by simpa only [weakFEPair_k, ofReal_intCast, weakFEPair_g₀] using hn⟩
      refine (hΛ.mul ((differentiable_Gammaℂ_inv.const_mul 2).analyticAt z)).congr ?_
      filter_upwards [eventually_ne_nhds hz] with w hw
      simpa only [Pi.mul_apply, div_eq_mul_inv, Λ] using (L_apply_of_ne_zero hk f hw).symm
    obtain rfl | hs := eq_or_ne s 0
    · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
        (continuousAt_L_zero hk f)
      have hk' : (0 : ℂ) ≠ k := by exact_mod_cast hk.ne
      filter_upwards [self_mem_nhdsWithin,
        (eventually_ne_nhds hk').filter_mono nhdsWithin_le_nhds] with z hz hz'
      exact (hreg hz (Or.inl hz')).differentiableAt
    · exact hreg hs h

end ModularForm
