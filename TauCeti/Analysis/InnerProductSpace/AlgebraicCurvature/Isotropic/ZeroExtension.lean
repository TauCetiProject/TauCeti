/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Isotropic.ComplexSectional
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.ODE
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# PIC2 as PIC of the zero extension

Let `r` be an algebraic curvature tensor on a real inner product space `V` of dimension at least
four. This file proves that the real four-frame condition `TauCeti.FourTensor.IsPIC2FourFrame r`
is **nonnegative isotropic curvature of the zero extension** of `r` to `V × U`, the pullback of `r`
along the projection `WithLp.fstL 2 ℝ V U`, for any `U` of dimension at least two (for instance
`U = ℝ²`). One direction is the pullback stability of PIC2
(`TauCeti.FourTensor.IsPIC2FourFrame.compContinuousLinearMap`), which rests on PIC2 being
nonnegative complex sectional curvature; the other evaluates the zero extension on a frame of
`V × U` built from an orthonormal four-frame of `V` and two orthonormal vectors of `U`.

The reaction `Q` commutes with zero extension
(`TauCeti.FourTensor.reactionTensor_compContinuousLinearMap_fstL`), so invariance of nonnegative
isotropic curvature under the ODE `R' = Q(R)` on `V × U` gives invariance of PIC2 on `V`.

## Main results

* `TauCeti.FourTensor.isPICFourFrame_compContinuousLinearMap_fstL_iff`: PIC2 is nonnegative
  isotropic curvature of the zero extension.
* `TauCeti.FourTensor.isReactionInvariant_isPIC2FourFrame_of_isReactionInvariant_isPICFourFrame`:
  PIC preservation by the reaction ODE gives PIC2 preservation.

## References

* S. Brendle and R. Schoen, *Manifolds with 1/4-pinched curvature are space forms*,
  J. Amer. Math. Soc. 22 (2009), 287–307, Proposition 21.
-/

public section

open Set

noncomputable section

namespace TauCeti.FourTensor

section ZeroExtension

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- If the zero extension of `r` from `V` to `V × U`, with `U` of dimension at least two, has
nonnegative isotropic curvature, then `r` satisfies PIC2. -/
theorem isPIC2FourFrame_of_isPICFourFrame_compContinuousLinearMap_fstL {r : FourTensor V}
    (hU : 2 ≤ Module.finrank ℝ U)
    (h : IsPICFourFrame (r.compContinuousLinearMap fun _ ↦ WithLp.fstL 2 ℝ V U)) :
    IsPIC2FourFrame r := by
  classical
  -- On the orthonormal frame `(f₀, m f₁ + √(1 - m²) e₁, f₂, l f₃ + √(1 - l²) e₂)` of `V × U`, for
  -- orthonormal `e₁, e₂` in `U`, the isotropic expression of the zero extension is
  -- `pic2Expression r f l m`.
  refine (isPIC2FourFrame_def r).2 fun f hf l hl m hm ↦ ?_
  obtain ⟨e₁, he₁, -⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ)
    (∅ : Finset U) (by simp; omega)
  obtain ⟨e₂, he₂, he₁₂⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ)
    {e₁} (by simp; omega)
  have hnorm (c : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1) (x : V) (hx : ‖x‖ = 1) (e : U) (he : ‖e‖ = 1) :
      ‖WithLp.toLp 2 (c • x, √(1 - c ^ 2) • e)‖ = 1 := by
    have hc' : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    rw [WithLp.prod_norm_eq_of_L2]
    simp [norm_smul, hx, he, sq_abs, Real.sq_sqrt hc']
  set F : Fin 4 → WithLp 2 (V × U) := ![WithLp.toLp 2 (f 0, 0),
    WithLp.toLp 2 (m • f 1, √(1 - m ^ 2) • e₁), WithLp.toLp 2 (f 2, 0),
    WithLp.toLp 2 (l • f 3, √(1 - l ^ 2) • e₂)]
  have hF : Orthonormal ℝ F := by
    rw [orthonormal_iff_ite]
    intro i j
    have hfij := orthonormal_iff_ite.1 hf
    fin_cases i <;> fin_cases j <;>
      simp [F, WithLp.prod_inner_apply, inner_smul_left, inner_smul_right, hfij, hf.1 0, hf.1 2,
        hnorm m hm (f 1) (hf.1 1) e₁ he₁, hnorm l hl (f 3) (hf.1 3) e₂ he₂, he₁₂ e₁ (by simp),
        real_inner_comm e₁ e₂]
  have hπF : (WithLp.fstL 2 ℝ V U) ∘ F = ![f 0, m • f 1, f 2, l • f 3] := by
    ext i; fin_cases i <;> simp [F]
  have := (isPICFourFrame_def _).1 h F hF
  rwa [isotropicExpression_def, pic2Expression_compContinuousLinearMap, hπF,
    ← isotropicExpression_def, ← pic2Expression_eq_isotropicExpression] at this

/-- **PIC2 is nonnegative isotropic curvature of the zero extension.** In dimension at least four,
an algebraic curvature tensor `r` on `V` satisfies PIC2 exactly when its zero extension to `V × U`,
for any `U` of dimension at least two, has nonnegative isotropic curvature. -/
theorem isPICFourFrame_compContinuousLinearMap_fstL_iff {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (hn : 4 ≤ Module.finrank ℝ V) (hU : 2 ≤ Module.finrank ℝ U) :
    IsPICFourFrame (r.compContinuousLinearMap fun _ ↦ WithLp.fstL 2 ℝ V U) ↔ IsPIC2FourFrame r :=
  ⟨isPIC2FourFrame_of_isPICFourFrame_compContinuousLinearMap_fstL hU,
    fun h ↦ (h.compContinuousLinearMap hr hn _).isPICFourFrame⟩

/-- **PIC preservation gives PIC2 preservation.** The reaction `Q` commutes with zero extension,
so if the algebraic curvature tensors with nonnegative isotropic curvature on `V × U` are
invariant under `R' = Q(R)`, for `U` of dimension at least two, then so are the algebraic curvature
tensors satisfying PIC2 on `V`, in dimension at least four. -/
theorem isReactionInvariant_isPIC2FourFrame_of_isReactionInvariant_isPICFourFrame
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] (hn : 4 ≤ Module.finrank ℝ V)
    (hU : 2 ≤ Module.finrank ℝ U)
    (h : IsReactionInvariant
      {q : FourTensor (WithLp 2 (V × U)) | IsAlgebraicCurvature q ∧ IsPICFourFrame q}) :
    IsReactionInvariant {r : FourTensor V | IsAlgebraicCurvature r ∧ IsPIC2FourFrame r} := by
  refine isReactionInvariant_iff.2 fun R a b hR hR' ha ↦ ?_
  set L : FourTensor V →L[ℝ] FourTensor (WithLp 2 (V × U)) :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ WithLp.fstL 2 ℝ V U
  have hL (r : FourTensor V) : L r = r.compContinuousLinearMap fun _ ↦ WithLp.fstL 2 ℝ V U :=
    ContinuousMultilinearMap.compContinuousLinearMapL_apply _ r
  -- The zero extension of a solution is a solution on `V × U`.
  have hmaps := h.mapsTo (R := fun t ↦ L (R t)) (L.continuous.comp_continuousOn hR)
    (fun t ht ↦ by
      have := L.hasFDerivAt.comp_hasDerivWithinAt t (hR' t ht)
      rwa [hL, ← reactionTensor_compContinuousLinearMap_fstL, ← hL] at this)
    ⟨hL _ ▸ ha.1.compContinuousLinearMap _,
      hL _ ▸ (isPICFourFrame_compContinuousLinearMap_fstL_iff ha.1 hn hU).2 ha.2⟩
  have halg := isReactionInvariant_algebraicCurvatureSubmodule.mapsTo hR hR'
    (mem_algebraicCurvatureSubmodule.2 ha.1)
  exact fun t ht ↦ ⟨mem_algebraicCurvatureSubmodule.1 (halg ht),
    isPIC2FourFrame_of_isPICFourFrame_compContinuousLinearMap_fstL hU (hL _ ▸ (hmaps ht).2)⟩

end ZeroExtension

end TauCeti.FourTensor
