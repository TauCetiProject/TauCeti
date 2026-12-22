/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Bundle
public import TauCeti.Analysis.Fredholm.Manifold
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# The determinant line bundle of Fredholm operators is analytic

The determinant lines `det (ker T) ⊗ (det (F ⧸ range T))^*` of the Fredholm operators
`T : E →L[𝕜] F` form a vector bundle `TauCeti.FredholmDetLine 𝕜 E F` over the space of Fredholm
operators, whose local trivializations are the kernel charts of finite stabilizations
(`TauCeti.Analysis.Fredholm.DeterminantLine.Bundle`). The space of Fredholm operators is an open
subset of `E →L[𝕜] F`, hence an analytic manifold (`TauCeti.Analysis.Fredholm.Manifold`). This file
shows that the determinant line bundle is an analytic (`C^ω`) vector bundle over it, and so a `C^n`
vector bundle for every `n` (`TauCeti.FredholmDetLine.contMDiffVectorBundle`).

The transition between two kernel charts is multiplication by a nowhere-vanishing scalar, and at
every operator where both charts are defined this scalar is an analytic function of the operator,
relative to its value at a base operator
(`ContinuousLinearMap.exists_contDiffAt_detLineChartEquiv_symm_eq_smul`). Reading it through the
inclusion of the Fredholm operators into all operators, the transition is an analytic function on
the overlap of the two base sets, in the sense of manifolds
(`TauCeti.FredholmDetLine.contMDiffOn_pretrivialization_coordChange`). So the vector prebundle of
kernel charts has analytic coordinate changes
(`TauCeti.FredholmDetLine.isContMDiff_vectorPrebundle`), and Mathlib's
`VectorPrebundle.contMDiffVectorBundle` makes the determinant line bundle an analytic vector bundle.

Consequently the determinant line bundle of a `C^n` family of Fredholm operators
`T : M → E →L[𝕜] F` on a manifold `M`, the pullback along `TauCeti.fredholmContMDiffMap`, is a
`C^n` line bundle over `M` (`ContMDiffVectorBundle.pullback`): the determinant line bundle has the
regularity of the family.

## Main results

* `TauCeti.FredholmDetLine.contMDiffOn_pretrivialization_coordChange`: the transition between two
  kernel charts is analytic on the overlap of their base sets.
* `TauCeti.FredholmDetLine.isContMDiff_vectorPrebundle`: the kernel charts have analytic coordinate
  changes.
* `TauCeti.FredholmDetLine.contMDiffVectorBundle`: the determinant line bundle is an analytic vector
  bundle over the manifold of Fredholm operators.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. 118 (2016), 203–268, arXiv:1304.6368.
-/

public section

noncomputable section

open Bundle Set Filter Topology ContinuousLinearMap
open scoped Manifold ContDiff

namespace TauCeti

namespace FredholmDetLine

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {Λ G Λ₃ G₃ : Type*} [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [FiniteDimensional 𝕜 Λ]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup Λ₃] [NormedSpace 𝕜 Λ₃] [FiniteDimensional 𝕜 Λ₃]
  [NormedAddCommGroup G₃] [NormedSpace 𝕜 G₃] [FiniteDimensional 𝕜 G₃]
  {D₂ : Λ →L[𝕜] F} {q : E × Λ →L[𝕜] G} {D₃ : Λ₃ →L[𝕜] F} {q₃ : E × Λ₃ →L[𝕜] G₃}

/-- Near an operator in the overlap of two kernel charts, the transition coordinate is an analytic
function of the operator: it is `g` evaluated at the operator, for a function `g` on all operators
that is analytic at the given one. -/
private theorem exists_contDiffAt_pretrivialization_coordChange
    {T₀ : {T : E →L[𝕜] F // T.IsFredholm}}
    (hT₀ : T₀ ∈ (pretrivialization D₂ q).baseSet ∩ (pretrivialization D₃ q₃).baseSet) :
    ∃ g : (E →L[𝕜] F) → 𝕜, ContDiffAt 𝕜 ω g T₀.val ∧
      ∀ T ∈ (pretrivialization D₂ q).baseSet ∩ (pretrivialization D₃ q₃).baseSet,
        (pretrivialization D₃ q₃ ⟨T, (pretrivialization D₂ q).symm T 1⟩).2 = g T.val := by
  have h₀ := (mem_pretrivialization_baseSet_iff D₂ q).1 hT₀.1
  have h₀₃ := (mem_pretrivialization_baseSet_iff D₃ q₃).1 hT₀.2
  -- The transition from the chart of `(D₂, q)` to that of `(D₃, q₃)` at `T` is `c T` times the
  -- transition at `T₀`, with `c` analytic.
  obtain ⟨c, hc⟩ := exists_contDiffAt_detLineChartEquiv_symm_eq_smul h₀₃ h₀
  refine ⟨fun A ↦ c A • chartCoord D₃ q₃ h₀₃ ((chartCoord D₂ q h₀).symm 1),
    (hc _ h₀₃ h₀).1.smul contDiffAt_const, fun T hT ↦ ?_⟩
  have h := (mem_pretrivialization_baseSet_iff D₂ q).1 hT.1
  have h₃ := (mem_pretrivialization_baseSet_iff D₃ q₃).1 hT.2
  rw [pretrivialization_symm_apply h, pretrivialization_apply_mk h₃]
  simp only [chartCoord_def, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.apply_symm_apply]
  rw [← map_smul]
  exact congrArg _ ((hc _ h₃ h).2.2 _)

/-- **Transitions between kernel charts are analytic.** The coordinate in the chart of `(D₃, q₃)`
of the point with coordinate `1` in the chart of `(D₂, q)` is an analytic function of the Fredholm
operator on the overlap of the two base sets. By linearity it determines the whole transition
(`TauCeti.FredholmDetLine.pretrivialization_coordChange_apply`). -/
theorem contMDiffOn_pretrivialization_coordChange :
    ContMDiffOn 𝓘(𝕜, E →L[𝕜] F) 𝓘(𝕜) ω
      (fun T ↦ (pretrivialization D₃ q₃ ⟨T, (pretrivialization D₂ q).symm T 1⟩).2)
      ((pretrivialization D₂ q).baseSet ∩ (pretrivialization D₃ q₃).baseSet) := by
  intro T₀ hT₀
  obtain ⟨g, hg, hgT⟩ := exists_contDiffAt_pretrivialization_coordChange hT₀
  have hU : IsOpen ((pretrivialization D₂ q).baseSet ∩ (pretrivialization D₃ q₃).baseSet) :=
    (pretrivialization D₂ q).open_baseSet.inter (pretrivialization D₃ q₃).open_baseSet
  refine ContMDiffAt.contMDiffWithinAt ?_
  exact (hg.comp_contMDiffAt contMDiff_subtypeVal_isFredholm.contMDiffAt).congr_of_eventuallyEq
    (eventually_of_mem (hU.mem_nhds hT₀) hgT)

variable (𝕜 E F) [CompleteSpace F]

/-- **The kernel charts have analytic coordinate changes.** The transition between any two kernel
charts of the atlas of the determinant line bundle is an analytic function of the Fredholm operator
on the overlap of their base sets, with values in `𝕜 →L[𝕜] 𝕜`. -/
instance isContMDiff_vectorPrebundle :
    (vectorPrebundle 𝕜 E F).IsContMDiff 𝓘(𝕜, E →L[𝕜] F) ω where
  exists_contMDiffCoordChange := by
    intro e he e₃ he₃
    obtain ⟨n, m, D₂, q, rfl⟩ := (mem_pretrivializationAtlas_iff 𝕜 E F e).1 he
    obtain ⟨n₃, m₃, D₃, q₃, rfl⟩ := (mem_pretrivializationAtlas_iff 𝕜 E F e₃).1 he₃
    refine ⟨fun T ↦ (pretrivialization D₃ q₃ ⟨T, (pretrivialization D₂ q).symm T 1⟩).2 •
      ContinuousLinearMap.id 𝕜 𝕜,
      fun T hT ↦ (contDiff_id.smul contDiff_const).comp_contMDiffWithinAt
        (contMDiffOn_pretrivialization_coordChange T hT), fun T hT v ↦ ?_⟩
    rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]
    exact (pretrivialization_coordChange_apply hT v).symm

/-- **The determinant line bundle is analytic.** The determinant lines of the Fredholm operators
from `E` to `F` form an analytic vector bundle of rank one over the manifold of Fredholm operators,
and hence a `C^n` vector bundle for every `n`. -/
instance contMDiffVectorBundle :
    ContMDiffVectorBundle ω 𝕜 (FredholmDetLine 𝕜 E F) 𝓘(𝕜, E →L[𝕜] F) :=
  (vectorPrebundle 𝕜 E F).contMDiffVectorBundle 𝓘(𝕜, E →L[𝕜] F)

end FredholmDetLine

end TauCeti
