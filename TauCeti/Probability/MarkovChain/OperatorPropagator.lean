/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Propagator
public import TauCeti.Analysis.ODE.Propagator

/-!
# Row-vector evolution as an operator propagator

`TauCeti.Probability.vecMul_propagator_eq_propagator_apply` identifies the Dyson evolution
of row vectors with the linear ODE propagator. This lets one apply operator estimates to
transition matrices. Right multiplication reverses the order of composition, so the matrix
equation `P' = P Q` gives the operator equation `X' = A ∘L X` for `A r v = v ᵥ* Q r`.
-/

public section

open Matrix Set

namespace TauCeti.Probability

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Acting by the matrix propagator from `s` to `t` agrees with applying the operator
propagator of right multiplication by the rates. The operator takes the final time first.
Continuity is needed only between the two times, in either order. -/
theorem vecMul_propagator_eq_propagator_apply {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {s t : ℝ} (hQ : ContinuousOn Q (uIcc s t)) (v : S → ℝ) :
    v ᵥ* propagator Q s t =
      TauCeti.propagator (fun r ↦ (Q r).vecMulLinear.toContinuousLinearMap) t s v := by
  -- Bundle the matrix argument too, to transport the matrix derivative by linearity.
  let L : Matrix S S ℝ →L[ℝ] (S → ℝ) →L[ℝ] (S → ℝ) :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (vecMulBilin ℝ ℝ).flip)
  have hL (M : Matrix S S ℝ) (x : S → ℝ) : L M x = x ᵥ* M := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.flip_apply, vecMulBilin_apply]
  -- Extend by endpoint values to use the two-sided derivative at both endpoints.
  let R := IccExtend (inf_le_sup : s ⊓ t ≤ s ⊔ t) ((Icc (s ⊓ t) (s ⊔ t)).domRestrict Q)
  have hR : Continuous R := hQ.domRestrict.Icc_extend'
  have he : EqOn Q R (uIcc s t) := fun r hr ↦ by
    unfold R
    rw [IccExtend_of_mem (inf_le_sup : s ⊓ t ≤ s ⊔ t) _ hr, domRestrict_apply]
  have hA : (fun r ↦ (Q r).vecMulLinear.toContinuousLinearMap) = L ∘ Q := by
    funext r
    ext1 x
    rw [Function.comp_apply, hL, LinearMap.coe_toContinuousLinearMap', vecMulLinear_apply]
  rw [hA, propagator_congr he, ← hL]
  have hi : MeasureTheory.IntegrableOn (L ∘ Q) (Icc (s ⊓ t) (s ⊔ t)) :=
    (L.continuous.comp_continuousOn hQ).integrableOn_Icc
  refine DFunLike.congr_fun (TauCeti.propagator_eq_of_hasDerivAt hi left_mem_uIcc
    right_mem_uIcc (X := fun r ↦ L (propagator R s r)) ?_ ?_).symm v
  · intro r hr
    have hm : (L ∘ Q) r ∘L L (propagator R s r) = L (propagator R s r * R r) := by
      ext1 x
      simp only [Function.comp_apply, he hr, ContinuousLinearMap.comp_apply, hL, vecMul_vecMul]
    rw [hm]
    exact L.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_propagator_right hR s r)
  · ext1 x
    simp [propagator_self, hL]

end TauCeti.Probability
