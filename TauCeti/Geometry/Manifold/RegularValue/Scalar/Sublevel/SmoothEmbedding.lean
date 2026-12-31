/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
import TauCeti.Geometry.Manifold.Immersion.Interior
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Smooth embeddings onto a regular sublevel

Let `f : M → ℝ` be a `C^m` function, `m ≥ 1`, on a boundaryless manifold and `a` a regular value of
`f`. The sublevel `{f ≤ a}` is a manifold with boundary for the atlas
`TauCeti.scalarRegularSublevelChartedSpace`. If `j : N → M` is a `C^m` embedding with range
`{f ≤ a}`, for instance the inclusion of a manifold with boundary into a larger manifold without
boundary, then `j` is a `C^m` diffeomorphism from `N` onto the sublevel
(`Manifold.IsSmoothEmbedding.scalarRegularSublevelDiffeomorph`). So the smooth structure of the
sublevel is the only one for which its inclusion into `M` is a smooth embedding, and a manifold
with boundary that is described as a regular sublevel keeps its own smooth structure.

The inclusion of the sublevel is itself a smooth embedding
(`TauCeti.isSmoothEmbedding_subtypeVal_scalarRegularSublevel`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 5.47 (regular sublevel sets are regular domains).
-/

public section

open Module Set TauCeti
open scoped ContDiff Manifold

namespace Manifold.IsSmoothEmbedding

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {f : M → ℝ} {a : ℝ} {m : ℕ∞ω} [IsManifold I m M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {j : N → M}
  (hj : IsSmoothEmbedding J I m j) (hrange : range j = {x | f x ≤ a})
  (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
  (hf : ContMDiff I 𝓘(ℝ) m f)

/-- **A smooth embedding onto a regular sublevel is a diffeomorphism onto it.** If `a` is a regular
value of a `C^m` function `f`, `m ≥ 1`, and `j : N → M` is a `C^m` embedding with range `{f ≤ a}`,
then `j` is a `C^m` diffeomorphism from `N` onto the sublevel, with its atlas
`TauCeti.scalarRegularSublevelChartedSpace`. -/
noncomputable def scalarRegularSublevelDiffeomorph :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    N ≃ₘ^m⟮J, 𝓡∂ (n + 1)⟯ {x | f x ≤ a} :=
  letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  { toEquiv := (Equiv.ofInjective j hj.isEmbedding.injective).trans (Set.equivOfEq hrange)
    contMDiff_toFun := contMDiffOn_univ.1 <|
      (contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff hreg hn hm hf le_rfl).1 <|
        contMDiffOn_univ.2 hj.isImmersion.contMDiff
    contMDiff_invFun := hj.contMDiff_iff_comp.2 <|
      (contMDiff_subtypeVal_scalarRegularSublevel hreg hn hm hf).congr fun y ↦
        Equiv.apply_ofInjective_symm hj.isEmbedding.injective ((Set.equivOfEq hrange).symm y) }

/-- The diffeomorphism onto the sublevel is the embedding on points. -/
@[simp]
theorem coe_scalarRegularSublevelDiffeomorph_apply (x : N) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    (hj.scalarRegularSublevelDiffeomorph hrange hreg hn hm hf x : M) = j x :=
  (rfl)

/-- The inverse of the diffeomorphism onto the sublevel inverts the embedding. -/
theorem apply_scalarRegularSublevelDiffeomorph_symm (y : {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    j ((hj.scalarRegularSublevelDiffeomorph hrange hreg hn hm hf).symm y) = y :=
  Equiv.apply_ofInjective_symm hj.isEmbedding.injective ((Set.equivOfEq hrange).symm y)

end Manifold.IsSmoothEmbedding

namespace TauCeti

open _root_.Manifold

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {f : M → ℝ} {a : ℝ} {m : ℕ∞ω} [IsManifold I m M]

/-- **The inclusion of a regular sublevel is a smooth embedding.** -/
theorem isSmoothEmbedding_subtypeVal_scalarRegularSublevel (hreg : IsRegularValue I 𝓘(ℝ) f a)
    (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m) (hf : ContMDiff I 𝓘(ℝ) m f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    IsSmoothEmbedding (𝓡∂ (n + 1)) I m (Subtype.val : {x | f x ≤ a} → M) := by
  have hf1 := hf.of_le hm
  let := scalarRegularSublevelChartedSpace hf1 hreg hn
  have := isManifold_scalarRegularSublevel hreg hn hm hf
  have : IsManifold I 1 M := .of_le hm
  refine ⟨isImmersion_iff_forall_isImmersionAt.2 fun x ↦ ?_, .subtypeVal⟩
  rcases (show f x ≤ a from x.property).lt_or_eq with hx | hx
  · refine (contMDiff_subtypeVal_scalarRegularSublevel hreg hn hm
      hf).contMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint isOpen_univ
      (mem_univ x) hm ?_ BoundarylessManifold.isInteriorPoint
      (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel hf1 hreg hn x).injective
    exact (interior_scalarRegularSublevel hreg hn hm hf).ge hx
  · -- at a point of the level the inclusion is linear in the chart and the submersion chart
    have hr := hreg.isRegularPoint hx
    let ψ := scalarRegularSublevelChartAt hf1 hreg hn x
    let φ := scalarSubmersionChartAt hf1.contMDiffAt hr
    let e := scalarRegularSublevelFaceEquiv hn hr
    refine IsImmersionAt.mk_of_charts (F := PUnit.{1})
      ((ContinuousLinearEquiv.prodUnique ℝ _ _).trans e.symm)
      ψ φ (mem_scalarRegularSublevelChartAt_source hf1 hreg hn x) ?_ ?_ ?_ ?_ fun v hv ↦ ?_
    · exact (scalarRegularSublevelChartAt_source_of_eq hf1 hreg hn hx).le
        (mem_scalarRegularSublevelChartAt_source hf1 hreg hn x)
    · have h := IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ (n + 1)) (n := m) x
      rwa [scalarRegularSublevelChartedSpace_chartAt] at h
    · exact scalarSubmersionChartAt_mem_maximalAtlas _ _ fun _ _ ↦ hf.contMDiffAt
    · exact (scalarRegularSublevelChartAt_source_of_eq hf1 hreg hn hx).le
    · have hv' := (ψ.extend (𝓡∂ (n + 1))).map_target hv
      have h := scalarRegularSublevelChartAt_apply_of_eq hf1 hreg hn hx
        (w := (ψ.extend (𝓡∂ (n + 1))).symm v) (by simpa using hv')
      have h' : (ψ.extend (𝓡∂ (n + 1))) ((ψ.extend (𝓡∂ (n + 1))).symm v) = v :=
        (ψ.extend _).right_inv hv
      refine e.eq_symm_apply.2 ?_
      exact h.symm.trans h'

end TauCeti
