/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Bounded scalar actions and derivatives of pullbacks of alternating maps

A bounded scalar action on the coefficients induces a bounded scalar action on continuous
alternating maps, by the corresponding operator-norm estimate for multilinear maps.

For `f : F' [⋀^ι]→L[𝕜] G` and `A : F →L[𝕜] F'`, Mathlib's
`ContinuousAlternatingMap.fderivCompContinuousLinearMap f A` is the derivative of
`h ↦ f.compContinuousLinearMap h` at `A`. This derivative is natural under precomposition with
`g : E →L[𝕜] F`: at `A ∘ g`, in the direction `B ∘ g`, it is the pullback along `g` of the
derivative at `A` in the direction `B`,

`f.fderivCompContinuousLinearMap (A ∘ g) (B ∘ g) = (f.fderivCompContinuousLinearMap A B) ∘ g`.

For `A` the identity of `F`, the right-hand side pulls back along `g` the action of the endomorphism
`B` of `F` on `f` as a derivation. This is the form in which the derivation action of the
derivative of a vector field, the second term of the Lie derivative of a differential form,
appears when a pullback along a flow is differentiated in time.

The pullbacks of `f` along two continuous linear maps `L` and `L'` differ in norm by at most
`‖f‖ n max (‖L‖, ‖L'‖)^(n - 1) ‖L - L'‖`, where `n` is the number of arguments
(`ContinuousAlternatingMap.norm_compContinuousLinearMap_sub_compContinuousLinearMap_le`), and the
pullback of a continuous family of continuous alternating maps along a continuous family of
continuous linear maps is continuous (`Continuous.compContinuousLinearMap`).

A continuous alternating map of operator norm at most one has norm at most one on vectors of norm
at most one (`ContinuousAlternatingMap.norm_apply_le_one_of_norm_le_one`), and if the value has
norm one, every vector is a unit vector
(`ContinuousAlternatingMap.norm_eq_one_of_norm_apply_eq_one`). These are the equality-case inputs
for calibrations.
-/

public section

namespace ContinuousAlternatingMap

/-- A bounded scalar action on the coefficients induces one on continuous alternating maps. -/
instance instIsBoundedSMul {𝕜 R E F ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    [SeminormedRing R] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Module R F] [IsBoundedSMul R F]
    [SMulCommClass 𝕜 R F] : IsBoundedSMul R (E [⋀^ι]→L[𝕜] F) :=
  .of_norm_smul_le fun c f ↦ f.toContinuousMultilinearMap.opNorm_smul_le c

variable {𝕜 E F F' G ι : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup F']
  [NormedSpace 𝕜 F'] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [Fintype ι] [DecidableEq ι]

/-- The derivative of the pullback is natural under precomposition: at `A ∘ g`, in the direction
`B ∘ g`, it is the pullback along `g` of the derivative at `A` in the direction `B`. -/
theorem fderivCompContinuousLinearMap_comp_comp (f : F' [⋀^ι]→L[𝕜] G) (A B : F →L[𝕜] F')
    (g : E →L[𝕜] F) :
    f.fderivCompContinuousLinearMap (A ∘L g) (B ∘L g) =
      (f.fderivCompContinuousLinearMap A B).compContinuousLinearMap g := by
  ext v
  simp only [fderivCompContinuousLinearMap_apply, compContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg f (funext fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [Function.update_of_ne hj]

/-- The derivative of the pullback at `g` in the direction `B ∘ g` is the pullback along `g` of the
derivative at the identity in the direction `B`: the case `A = id` of
`fderivCompContinuousLinearMap_comp_comp`. -/
theorem fderivCompContinuousLinearMap_comp (f : F [⋀^ι]→L[𝕜] G) (g : E →L[𝕜] F)
    (B : F →L[𝕜] F) :
    f.fderivCompContinuousLinearMap g (B ∘L g) =
      (f.fderivCompContinuousLinearMap (.id 𝕜 F) B).compContinuousLinearMap g := by
  simpa using f.fderivCompContinuousLinearMap_comp_comp (.id 𝕜 F) B g

omit [DecidableEq ι] in
/-- The pullbacks of a continuous alternating map in `n` arguments along two continuous linear maps
`L` and `L'` differ in norm by at most `‖a‖ n max (‖L‖, ‖L'‖)^(n - 1) ‖L - L'‖`. -/
theorem norm_compContinuousLinearMap_sub_compContinuousLinearMap_le (a : F' [⋀^ι]→L[𝕜] G)
    (L L' : F →L[𝕜] F') :
    ‖a.compContinuousLinearMap L - a.compContinuousLinearMap L'‖ ≤
      ‖a‖ * Fintype.card ι * max ‖L‖ ‖L'‖ ^ (Fintype.card ι - 1) * ‖L - L'‖ := by
  -- The pullback is the continuous multilinear map `f ↦ a.compContinuousLinearMap f` evaluated at
  -- the constant families `L` and `L'`.
  refine ((ContinuousMultilinearMap.compContinuousLinearMapLRight (E := fun _ : ι ↦ F)
    a.toContinuousMultilinearMap).norm_image_sub_le (fun _ ↦ L) (fun _ ↦ L')).trans ?_
  gcongr
  · exact ContinuousMultilinearMap.norm_compContinuousLinearMapLRight_le _ _
  · exact pi_norm_const_le L
  · exact pi_norm_const_le L'
  · exact pi_norm_const_le (L - L')

omit [DecidableEq ι] in
/-- A continuous alternating map of operator norm at most one has norm at most one on vectors of
norm at most one. -/
theorem norm_apply_le_one_of_norm_le_one {f : F [⋀^ι]→L[𝕜] G} (hf : ‖f‖ ≤ 1) {v : ι → F}
    (hv : ∀ i, ‖v i‖ ≤ 1) : ‖f v‖ ≤ 1 :=
  (f.le_of_opNorm_le hf v).trans <| by
    simpa using Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg (v i)) fun i _ ↦ hv i

omit [DecidableEq ι] in
/-- If a continuous alternating map of operator norm at most one takes a value of norm one on
vectors of norm at most one, they are all unit vectors. -/
theorem norm_eq_one_of_norm_apply_eq_one {f : F [⋀^ι]→L[𝕜] G} (hf : ‖f‖ ≤ 1) {v : ι → F}
    (hv : ∀ i, ‖v i‖ ≤ 1) (h : ‖f v‖ = 1) (i : ι) : ‖v i‖ = 1 := by
  refine le_antisymm (hv i) ?_
  calc 1 = ‖f v‖ := h.symm
    _ ≤ ∏ i, ‖v i‖ := by simpa using f.le_of_opNorm_le hf v
    _ ≤ ‖v i‖ := by
      simpa using Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ {i})
        (fun i' _ ↦ norm_nonneg (v i')) fun i' _ _ ↦ hv i'

omit [Fintype ι] [DecidableEq ι] in
/-- The pullback `x ↦ (f x).compContinuousLinearMap (g x)` of a continuous family of continuous
alternating maps along a continuous family of continuous linear maps is continuous. -/
@[fun_prop]
theorem _root_.Continuous.compContinuousLinearMap [Finite ι] {X : Type*} [TopologicalSpace X]
    {f : X → F' [⋀^ι]→L[𝕜] G} {g : X → F →L[𝕜] F'} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ (f x).compContinuousLinearMap (g x) := by
  rcases nonempty_fintype ι
  exact (continuous_compContinuousLinearMapCLM.comp hg).clm_apply hf

end ContinuousAlternatingMap
