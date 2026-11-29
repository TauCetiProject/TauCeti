/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.Local.Norm
import TauCeti.Analysis.Complex.OperatorNorm

/-!
# Partial-derivative coordinates of local Sobolev maps on `ℂ`

For maps `ξ : ℂ → V` into a real normed space `V`, a weak derivative `D : ℂ → ℂ →L[ℝ] V` on
`interior U` is rebuilt from its two partial derivatives `z ↦ D z 1` and `z ↦ D z I` via
`ContinuousLinearMap.fun_eq_smulRightL_reCLM_add_smulRightL_imCLM`. Consequently:

* `TauCeti.MemLpLoc.memWkpLoc_succ_of_hasWeakFDerivOn`: a locally `L^q` map with weak derivative
  `D` on `interior U` whose two partial derivatives lie in `W^{k,q}_loc(U)` lies in
  `W^{k+1,q}_loc(U)`.
* `TauCeti.memWkpLoc_succ_iff_apply_one_apply_I`: characterization of `W^{k+1,q}_loc(U)` in terms
  of local `L^q` membership and the two partial derivatives lying in `W^{k,q}_loc(U)`.
* `TauCeti.eLpNormWkp_succ_le_eLpNorm_add_apply_one_add_apply_I`: norm form of the criterion,
  bounding `‖f‖_{W^{k+1,p}(U)}` by `‖f‖_{Lᵖ(U)}` plus the weighted `W^{k,p}(U)` norms of the
  two partial derivatives.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 and B.4.
-/

public noncomputable section

open Complex MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ENNReal} {U : Set ℂ} {k : ℕ}

/-- **Assembling a weak derivative from its partial derivatives.** A locally `L^q` map with a
weak derivative `D` on the interior of `U` whose partial derivatives `z ↦ D z 1` and `z ↦ D z I`
lie in `W^{k,q}_loc(U)` lies in `W^{k+1,q}_loc(U)`. The derivative `D` is rebuilt from its two
partial derivatives with `ContinuousLinearMap.smulRightL`. -/
theorem MemLpLoc.memWkpLoc_succ_of_hasWeakFDerivOn {ξ : ℂ → V} {D : ℂ → ℂ →L[ℝ] V}
    (hξ : MemLpLoc q U ξ) (hD : HasWeakFDerivOn volume (Opens.interior U) ξ D)
    (h1 : MemWkpLoc q U k fun z => D z 1) (hI : MemWkpLoc q U k fun z => D z I) :
    MemWkpLoc q U (k + 1) ξ := by
  have := hD.completeSpace
  refine memWkpLoc_succ_iff.2 ⟨hξ, D, hD, ?_⟩
  rw [ContinuousLinearMap.fun_eq_smulRightL_reCLM_add_smulRightL_imCLM D]
  exact (h1.clm_comp _).add (hI.clm_comp _)

/-- **Local Sobolev classes through partial derivatives.** A map lies in `W^{k+1,q}_loc(U)`
exactly when it is locally `L^q` on `U` and has a weak derivative on the interior of `U` whose
partial derivatives `z ↦ D z 1` and `z ↦ D z I` lie in `W^{k,q}_loc(U)`. -/
theorem memWkpLoc_succ_iff_apply_one_apply_I {ξ : ℂ → V} :
    MemWkpLoc q U (k + 1) ξ ↔ MemLpLoc q U ξ ∧ ∃ D : ℂ → ℂ →L[ℝ] V,
      HasWeakFDerivOn volume (Opens.interior U) ξ D ∧
        (MemWkpLoc q U k fun z => D z 1) ∧ MemWkpLoc q U k fun z => D z I := by
  refine ⟨fun h => ?_, fun ⟨hξ, D, hD, h1, hI⟩ =>
    hξ.memWkpLoc_succ_of_hasWeakFDerivOn hD h1 hI⟩
  obtain ⟨hξ, D, hD, hDk⟩ := memWkpLoc_succ_iff.1 h
  have := hD.completeSpace
  exact ⟨hξ, D, hD, hDk.clm_comp (ContinuousLinearMap.apply ℝ V 1),
    hDk.clm_comp (ContinuousLinearMap.apply ℝ V I)⟩

/-- **The `W^{k+1,p}` norm through partial derivatives.** If `D` is a weak derivative of `f` on the
interior of `U`, the `W^{k+1,p}(U)` norm of `f` is at most its `Lᵖ(U)` norm plus the
`W^{k,p}(U)` norms of the partial derivatives `z ↦ D z 1` and `z ↦ D z I`, weighted by the norms
of the maps `L₁`, `L₂` that reassemble `D` from them
(`ContinuousLinearMap.fun_eq_smulRightL_reCLM_add_smulRightL_imCLM`). This is the norm form of
`TauCeti.memWkpLoc_succ_iff_apply_one_apply_I`. -/
theorem eLpNormWkp_succ_le_eLpNorm_add_apply_one_add_apply_I (hp : 1 ≤ q)
    {f : ℂ → V} {D : ℂ → ℂ →L[ℝ] V} (hD : HasWeakFDerivOn volume (Opens.interior U) f D) :
    eLpNormWkp q U (k + 1) f ≤ eLpNorm f q (volume.restrict U) +
      (‖ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ V Complex.reCLM‖ₑ *
          eLpNormWkp q U k (fun z => D z 1) +
        ‖ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ V Complex.imCLM‖ₑ *
          eLpNormWkp q U k (fun z => D z Complex.I)) := by
  have := hD.completeSpace
  refine (eLpNormWkp_succ_le hD).trans ?_
  gcongr
  conv_lhs => rw [ContinuousLinearMap.fun_eq_smulRightL_reCLM_add_smulRightL_imCLM D]
  exact (eLpNormWkp_add_le hp).trans (add_le_add (ContinuousLinearMap.eLpNormWkp_comp_le _)
    (ContinuousLinearMap.eLpNormWkp_comp_le _))

end TauCeti
