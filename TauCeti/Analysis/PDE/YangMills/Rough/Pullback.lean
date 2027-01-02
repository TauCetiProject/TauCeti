/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Curvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Pullback
import TauCeti.MeasureTheory.Measure.Haar.Submersion

/-!
# Pullbacks of rough potentials

Let `Φ` be a `C²` map with invertible derivative from an open set `Ω'` into an open set `Ω`. The
pullback of a one-form `A` on `Ω` is the one-form `x ↦ A (Φ x) ∘ DΦ(x)` on `Ω'`. If `A` is a
potential with weak curvature `F`, then the weak curvature of the pullback is the pullback
`x ↦ F_{Φ x} (DΦ(x) ·, DΦ(x) ·)` of the curvature: the terms with second derivatives of `Φ` cancel,
as they are symmetric. If `A` is of class `W^{1,d/2}_loc(Ω)`, then its pullback is of class
`W^{1,d/2}_loc(Ω')`.

The map `Φ` need not be injective, and no bound on its derivatives is assumed. Translations and
dilations are the cases `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.comp_add_right` and
`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.dilate`.

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `HasCurvatureOn.comp_fderiv_contDiffOn_diffeo`: the curvature of the pullback.
* `IsRoughPotential.comp_fderiv_contDiffOn_diffeo`: pullbacks of rough potentials are rough
  potentials.
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

namespace CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The curvature of a pullback at a point**: the symmetric term `a (H v w)`, which comes from the
second derivative of the map, does not contribute. -/
theorem curvatureOfFDeriv_comp {a : E →L[ℝ] S.NormedLieAlgebra}
    {D : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} {L : E →L[ℝ] E} {H : E →L[ℝ] E →L[ℝ] E}
    (hH : ∀ v w, H v w = H w v) :
    S.curvatureOfFDeriv (a ∘L L)
        (D.bilinearComp L L + ContinuousLinearMap.compL ℝ E E _ a ∘L H) =
      (S.curvatureOfFDeriv a D).bilinearComp L L := by
  ext1 v; ext1 w
  simp [hH w v]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {Ω Ω' : Opens E} {A : E → E →L[ℝ] S.NormedLieAlgebra}
  {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} {Φ : E → E}

/-- **The curvature of a pullback is the pullback of the curvature**: if `A` has curvature `F` on
`Ω`, then `x ↦ A (Φ x) ∘ DΦ(x)` has the curvature `x ↦ F_{Φ x} (DΦ(x) ·, DΦ(x) ·)` on `Ω'`, for a
`C²` map `Φ` from `Ω'` to `Ω` with invertible derivative. -/
theorem HasCurvatureOn.comp_fderiv_contDiffOn_diffeo (hF : S.HasCurvatureOn Ω A F μ)
    (hΦ : ContDiffOn ℝ 2 Φ Ω') (hdet : ∀ x ∈ (Ω' : Set E), (fderiv ℝ Φ x).det ≠ 0)
    (hmaps : MapsTo Φ Ω' Ω) :
    S.HasCurvatureOn Ω' (fun x => A (Φ x) ∘L fderiv ℝ Φ x)
      (fun x => (F (Φ x)).bilinearComp (fderiv ℝ Φ x) (fderiv ℝ Φ x)) μ := by
  obtain ⟨D, hD, hFD⟩ := hasCurvatureOn_iff.1 hF
  refine hasCurvatureOn_iff.2 ⟨_, hD.comp_fderiv_contDiffOn_diffeo hΦ hdet hmaps, ?_⟩
  have hq := (hΦ.of_le one_le_two).quasiMeasurePreserving_restrict_of_surjective_fderiv μ μ
    Ω'.isOpen (fun x hx => ((fderiv ℝ Φ x).toContinuousLinearEquivOfDetNeZero
      (hdet x hx)).surjective) hmaps
  filter_upwards [hq.ae hFD, ae_restrict_mem Ω'.isOpen.measurableSet] with x hx hxΩ
  rw [hx, curvatureOfFDeriv_comp fun v w => ?_]
  exact ((hΦ.contDiffAt (Ω'.isOpen.mem_nhds hxΩ)).isSymmSndFDerivAt (by simp)).eq v w

/-- **Pullbacks of rough potentials** under `C²` maps with invertible derivative are rough
potentials. -/
theorem IsRoughPotential.comp_fderiv_contDiffOn_diffeo (hA : S.IsRoughPotential Ω A μ)
    (hΦ : ContDiffOn ℝ 2 Φ Ω') (hdet : ∀ x ∈ (Ω' : Set E), (fderiv ℝ Φ x).det ≠ 0)
    (hmaps : MapsTo Φ Ω' Ω) :
    S.IsRoughPotential Ω' (fun x => A (Φ x) ∘L fderiv ℝ Φ x) μ :=
  isRoughPotential_iff.2 ((isRoughPotential_iff.1 hA).comp_fderiv_contDiffOn_diffeo hΦ hdet hmaps)

end CompactMatrixStructureGroup

end TauCeti
