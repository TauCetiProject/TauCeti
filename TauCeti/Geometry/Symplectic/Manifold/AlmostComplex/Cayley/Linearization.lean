/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Analysis.Calculus.FDeriv.CayleyRelation
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.Endomorphism

/-!
# First-order change of an almost complex structure in the Cayley chart

Let `J` and `J'` be almost complex structures on `X` which agree at a point `p`. Then `J' - J` is a
section of `End(TX)` that vanishes at `p`, so it has an intrinsic linearization there
(`TauCeti.sectionLinearization`). This file computes it.

* In the chart at `p` it is the difference of the derivatives of the coordinate expressions of `J'`
  and `J` (`TauCeti.SmoothAlmostComplexStructure.fderiv_inChart_sub_fderiv_inChart`), because the
  linearization of any section of `End(TX)` is the derivative of its coordinate expression
  (`TauCeti.sectionLinearization_endomorphism_eq_fderiv_inCoordinates`).
* Suppose that near `p` the structure `J'` is the Cayley parametrization `(1 + η)⁻¹ J (1 + η)`,
  where `η` anticommutes with `J` and `η p = 0`. Then `∂_w (J' - J) = 2 J ∂_w η` at `p`
  (`TauCeti.SmoothAlmostComplexStructure.sectionLinearization_sub_of_one_add_mul_eq`). The relation
  is assumed in the form `(1 + η) J' = J (1 + η)`, which does not mention inverses.

So the first derivative of `J' - J` at a point where the structures agree can be prescribed through
that of the Cayley coordinate.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Section 2.5
  (Proposition 2.5.13, the Cayley parametrization of the compatible linear complex structures).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {V H X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [I.Boundaryless]

namespace SmoothAlmostComplexStructure

variable (J J' : SmoothAlmostComplexStructure I X) {p : X}

/-- The derivatives at the chart centre of two almost complex structures read in the chart at `p`
differ by the linearization at `p` of the section `J' - J` of `End(TX)`. This is intrinsic when
`J'` and `J` agree at `p`, so that the section vanishes there. -/
theorem fderiv_inChart_sub_fderiv_inChart (w : TangentSpace I p) :
    fderiv ℝ (J'.inChart p) (extChartAt I p p) w - fderiv ℝ (J.inChart p) (extChartAt I p p) w =
      sectionLinearization (F := V →L[ℝ] V)
        (E := fun y : X ↦ TangentSpace I y →L[ℝ] TangentSpace I y) I id
        (fun y ↦ J'.toEndomorphism y - J.toEndomorphism y) p w := by
  have hd (K : SmoothAlmostComplexStructure I X) :
      DifferentiableAt ℝ (K.inChart p) (extChartAt I p p) :=
    (K.contDiffAt_inChart p (mem_extChartAt_target p)).differentiableAt (by simp)
  have hcoord : (fun z : V ↦ ContinuousLinearMap.inCoordinates V (TangentSpace I) V
      (TangentSpace I) p ((extChartAt I p).symm z) p ((extChartAt I p).symm z)
      (J'.toEndomorphism ((extChartAt I p).symm z) - J.toEndomorphism ((extChartAt I p).symm z))) =
      J'.inChart p - J.inChart p := by
    funext z
    simp only [Pi.sub_apply, inChart_def, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  rw [sectionLinearization_endomorphism_eq_fderiv_inCoordinates, hcoord,
    fderiv_sub (hd J') (hd J)]
  -- `rw [sub_apply]` cannot match: `w` is a vector of `TangentSpace I p`, which is `V` only up to
  -- unfolding, so the lemma is applied up to that identification.
  exact (sub_apply _ _ w).symm

variable {J J'}

/-- **The first-order change in the Cayley chart.** Let `η` vanish at `p` and anticommute with `J`
near `p`, and let `J'` satisfy `(1 + η) J' = J (1 + η)` near `p`. Then the linearization of `J' - J`
at `p` is `2 J` composed with the linearization of `η`. -/
theorem sectionLinearization_sub_of_one_add_mul_eq
    {η : Cₛ^∞⟮I; V →L[ℝ] V, fun y : X ↦ TangentSpace I y →L[ℝ] TangentSpace I y⟯}
    (h0 : η p = 0)
    (hη : ∀ᶠ y in 𝓝 p, η y * J.toEndomorphism y = -(J.toEndomorphism y * η y))
    (hJ : ∀ᶠ y in 𝓝 p, (1 + η y) * J'.toEndomorphism y = J.toEndomorphism y * (1 + η y))
    (w : TangentSpace I p) :
    sectionLinearization (F := V →L[ℝ] V)
        (E := fun y : X ↦ TangentSpace I y →L[ℝ] TangentSpace I y) I id
        (fun y ↦ J'.toEndomorphism y - J.toEndomorphism y) p w =
      (2 : ℝ) • (J.toEndomorphism p).comp (sectionLinearization (F := V →L[ℝ] V)
        (E := fun y : X ↦ TangentSpace I y →L[ℝ] TangentSpace I y) I id η p w) := by
  -- Read everything in the chart at `p`: `a` is the coordinate expression of `η`.
  set c := extChartAt I p p
  let a : V → V →L[ℝ] V := fun z ↦ ContinuousLinearMap.inCoordinates V (TangentSpace I) V
    (TangentSpace I) p ((extChartAt I p).symm z) p ((extChartAt I p).symm z)
    (η ((extChartAt I p).symm z))
  have hd (K : SmoothAlmostComplexStructure I X) : DifferentiableAt ℝ (K.inChart p) c :=
    (K.contDiffAt_inChart p (mem_extChartAt_target p)).differentiableAt (by simp)
  have hcp : (extChartAt I p).symm c = p := extChartAt_to_inv p
  have hsymm : Tendsto (extChartAt I p).symm (𝓝 c) (𝓝 p) := by
    have h := (continuousAt_extChartAt_symm (I := I) p).tendsto
    rwa [extChartAt_to_inv] at h
  have had : DifferentiableAt ℝ a c := by
    have h := ((contMDiffAt_hom_bundle _).1 (η.contMDiff p)).2.mdifferentiableAt (by simp)
    exact h.differentiableAt_comp_extChartAt_symm
  have ha0 : a c = 0 := by
    have h : η ((extChartAt I p).symm c) = 0 := by rw [hcp, h0]
    simp only [a, h, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  -- Coordinate expressions are multiplicative over the domain of the trivialization at `p`.
  have hbase : ∀ᶠ y in 𝓝 p, y ∈ (trivializationAt V (TangentSpace I) p).baseSet :=
    (trivializationAt V (TangentSpace I) p).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt V (TangentSpace I) p)
  have hη' : ∀ᶠ z in 𝓝 c, a z * J.inChart p z = -(J.inChart p z * a z) := by
    filter_upwards [hsymm.eventually hη, hsymm.eventually hbase] with z hz hzb
    simp only [a, inChart_def, ContinuousLinearMap.mul_def] at hz ⊢
    rw [← ContinuousLinearMap.inCoordinates_comp _ _ hzb, hz,
      ← ContinuousLinearMap.inCoordinates_comp _ _ hzb]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_neg]
  have hJ' : ∀ᶠ z in 𝓝 c, (1 + a z) * J'.inChart p z = J.inChart p z * (1 + a z) := by
    filter_upwards [hsymm.eventually hJ, hsymm.eventually hbase] with z hz hzb
    simp only [a, inChart_def, ContinuousLinearMap.mul_def, add_mul, mul_add, one_mul, mul_one]
      at hz ⊢
    rw [← ContinuousLinearMap.inCoordinates_comp _ _ hzb,
      ← ContinuousLinearMap.inCoordinates_comp _ _ hzb]
    simpa only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add] using congrArg (ContinuousLinearMap.inCoordinates V
        (TangentSpace I) V (TangentSpace I) p _ p _) hz
  -- Differentiating `(1 + a) J' = J (1 + a)` and `a J = -J a` at the zero `c` of `a`.
  have key := (hd J).hasFDerivAt.sub_eq_two_smul_of_one_add_mul_eq (hd J').hasFDerivAt
    had.hasFDerivAt ha0 hη' hJ' w
  rw [← fderiv_inChart_sub_fderiv_inChart]
  refine key.trans ?_
  rw [J.inChart_extChartAt_self, sectionLinearization_endomorphism_eq_fderiv_inCoordinates]
  -- `J.toEndomorphism p` is an endomorphism of `TangentSpace I p`, which is `V` only up to
  -- unfolding, so the product is identified with the composition up to that identification.
  exact congrArg _ (ContinuousLinearMap.mul_def _ _)

end SmoothAlmostComplexStructure

end TauCeti
