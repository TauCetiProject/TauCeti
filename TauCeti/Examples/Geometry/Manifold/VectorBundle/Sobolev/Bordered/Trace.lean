/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Atlas.ClosedDisc
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.BoundaryCondition.Trace

/-!
# The real trace condition at exponent two on the closed disc

On the trivial complex line over the closed unit disc, the real trace domain at order one
and exponent two contains the constant section `1`, and the constant section `i` fails
the condition. The chart frames are those of the trivial bundle. These checks use traces
at the Sobolev exponent at which the order-one Morrey embedding does not give pointwise
boundary values for every section.
-/

public noncomputable section

open Bundle Set
open scoped ENNReal Manifold

namespace TauCeti.Examples.BorderedTraceDisc

open BorderedSobolevSection CenteredClosedDisc

private def constantSection (a : ℂ) :
    Cₛ^(1 : ℕ)⟮closedUpperHalfPlaneModel; ℂ, Trivial CenteredClosedDisc ℂ⟯ :=
  ⟨fun _ ↦ a, fun x ↦ (contMDiffAt_section_iff x).2 contMDiffAt_const⟩

private theorem constantSection_apply (a : ℂ) (x : CenteredClosedDisc) :
    constantSection a x = a :=
  (rfl)

private theorem halfCoord_constantSection (a : ℂ) (i : Fin (fiveChartAtlas ℂ).n) (z : ℂ) :
    (fiveChartAtlas ℂ).halfCoord i (constantSection a) z = a := by
  rw [FiniteBundleAtlas.halfCoord_def, FiniteBundleAtlas.coord_def,
    Trivial.eq_trivialization CenteredClosedDisc ℂ ((fiveChartAtlas ℂ).triv i)]
  simp only [Trivial.trivialization_apply, constantSection_apply]

/-- On the closed disc at exponent two, a constant section of the trivial complex line
satisfies the real boundary condition exactly when its value is real. -/
theorem exists_constSection_mem_realTrace_iff (a : ℂ) :
    ∃ s : Cₛ^(1 : ℕ)⟮closedUpperHalfPlaneModel; ℂ, Trivial CenteredClosedDisc ℂ⟯,
      (∀ x, s x = a) ∧
        (ofContMDiffSection (fiveChartAtlas ℂ) 2 1 s ∈
          withBoundaryTraceIn (fiveChartAtlas ℂ) (by simp)
            (fun _ ↦ (⊥ : ClosedSubmodule ℝ ℝ).comap Complex.imCLM) ↔ a.im = 0) := by
  refine ⟨constantSection a, constantSection_apply a, ?_⟩
  rw [ofContMDiffSection_mem_withBoundaryTraceIn_iff]
  constructor
  · intro h
    let j : Fin (fiveChartAtlas ℂ).n := (1 : Fin 5)
    have hImage : ((fiveChartAtlas ℂ).image j : Set ClosedUpperHalfPlane) =
        {y : ClosedUpperHalfPlane | ‖(y : ℂ)‖ < 1} :=
          fiveChartAtlas_image_of_ne_zero ℂ (1 : Fin 5) (by decide)
    have hmem : (⟨0, by simp⟩ : ClosedUpperHalfPlane) ∈
        ((fiveChartAtlas ℂ).image j : Set ClosedUpperHalfPlane) := by
      rw [hImage]
      simp
    have hzero : (0 : ℂ) ∈ (fiveChartAtlas ℂ).halfClosedImage j :=
      ((fiveChartAtlas ℂ).coe_mem_halfClosedImage (y := ⟨0, by simp⟩)).2 hmem
    have ha := h j 0 hzero (by simp)
    rw [halfCoord_constantSection a j 0] at ha
    simpa using ha
  · intro ha i z _ _
    simpa [halfCoord_constantSection] using ha

end TauCeti.Examples.BorderedTraceDisc
