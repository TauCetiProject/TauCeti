/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass
public import TauCeti.Geometry.Manifold.SmoothSingular.Torus

/-!
# The degree of a map from a surface to the torus

Let `f`, `f' : M → ℝ / ℤ` be smooth maps on a closed oriented surface `M`. The integral
`∫_M f^* dt ∧ f'^* dt` is the degree of `(f, f') : M → ℝ / ℤ × ℝ / ℤ`: the integer `n` such that
`(f, f')` carries the fundamental class of `M` to `n` times the fundamental class of the torus. In
particular it is an integer. Here the degree is read off in singular homology. The same integral in
terms of the differential-topological degree `TauCeti.degree` is
`TauCeti.integralTopForm_mpullback_wedge_timeForm_eq_degree_mul`.

## Main results

* `TauCeti.exists_integralTopForm_wedge_mpullback_timeForm`: the integral of `f^* dt ∧ f'^* dt` is
  the degree of `(f, f')`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §4 (the degree of a map as an integral).
-/

public section

noncomputable section

open CategoryTheory Function MonoidalCategory Module AlgebraicTopology
open TauCeti.TopCat
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [ChartedSpace E M]

/-- **The integral of `f^* dt ∧ f'^* dt` is the degree of `(f, f')`** as a map from a closed
oriented surface to the torus: it is the integer `n` with `(f, f')_* [M] = n [ℝ / ℤ × ℝ / ℤ]`. -/
theorem exists_integralTopForm_wedge_mpullback_timeForm (hE : finrank ℝ E = 1 + 1)
    (o : Manifold.Orientation I M (Fin 2)) {f f' : C(M, AddCircle (1 : ℝ))}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf' : ContMDiff I 𝓘(ℝ) ∞ f') :
    ∃ n : ℤ, integralTopForm o (SmoothForm.wedge
        (SmoothForm.mpullback f hf (AddCircle.timeForm 1))
        (SmoothForm.mpullback f' hf' (AddCircle.timeForm 1))).val = n ∧
      ContinuousMap.singularHomologyMap ℤ 2 (f.prodMk f')
        ((o.toHomologicalOrientation hE).intFundamentalClass hE) =
          n • addCircleProdFundamentalClass 1 1 := by
  -- The model of a product of manifolds is `ModelProd ℝ ℝ`, which is `ℝ × ℝ` by definition.
  let _ : ChartedSpace (ℝ × ℝ) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    inferInstanceAs (ChartedSpace (ModelProd ℝ ℝ) _)
  have hk : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (f.prodMk f') := hf.prodMk hf'
  obtain ⟨n, hn, -⟩ := (isFundamentalClass_addCircleProdFundamentalClass 1 1).existsUnique_eq_smul
    (E := ℝ × ℝ) (by simp) (ContinuousMap.singularHomologyMap ℤ 2 (f.prodMk f')
      ((o.toHomologicalOrientation hE).intFundamentalClass hE))
  have hn' := hn.trans (int_smul_eq_zsmul _ n _)
  refine ⟨n, ?_, hn'⟩
  have hw : SmoothForm.wedge (SmoothForm.mpullback f hf (AddCircle.timeForm 1))
      (SmoothForm.mpullback f' hf' (AddCircle.timeForm 1)) =
        (closedForms.mpullback _ hk 2 (AddCircle.wedgeTimeForm 1 1)).val := by
    rw [closedForms.coe_mpullback, AddCircle.coe_wedgeTimeForm]
    refine Eq.trans ?_ (SmoothForm.mpullback_wedge _ hk _ _).symm
    have hfst : Prod.fst ∘ f.prodMk f' = f := funext fun _ ↦ rfl
    have hsnd : Prod.snd ∘ f.prodMk f' = f' := funext fun _ ↦ rfl
    simp only [SmoothForm.mpullback_mpullback, hfst, hsnd]
  have h := closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass hE o hk
    (AddCircle.wedgeTimeForm 1 1)
  have h' := congrArg (closedFormHomologyPeriod (AddCircle.wedgeTimeForm 1 1)) hn'
  have h'' := map_zsmul (closedFormHomologyPeriod (AddCircle.wedgeTimeForm 1 1)) n
    (addCircleProdFundamentalClass 1 1)
  rw [AddCircle.closedFormHomologyPeriod_wedgeTimeForm_addCircleProdFundamentalClass] at h''
  rw [hw, closedForms.coe_mpullback, SmoothForm.coe_mpullback]
  exact h.symm.trans (h'.trans (h''.trans (by simp)))

end TauCeti
