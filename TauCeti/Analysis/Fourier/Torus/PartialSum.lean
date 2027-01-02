/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.TrigonometricSeries
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
import TauCeti.Analysis.Fourier.FourierType.Operator
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Finite Fourier projections on the torus

The Fourier modes on a finite product of unit circles give a projection family on
Bochner `Lᵖ`. Its finite projections restrict the spectrum to any prescribed finite
set. Under the bilinear Bochner pairing their transposes project onto the reflected
frequency sets. At finite exponents the finite sums of ranges are dense, so estimates
on these projections can be tested on trigonometric polynomials.

This is the higher-dimensional counterpart of `TauCeti.fourierProjectionFamily`
on the circle. It uses the coefficient operator `TauCeti.TorusBound.mFourierCoeffCLM`
at target exponent infinity and the mode isometries `TauCeti.UnitAddTorus.mFourierModeLp`.
-/

public noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal Pointwise

namespace TauCeti.UnitAddTorus

variable {d E : Type*} [Fintype d] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The projections onto individual Fourier modes of a Banach-valued function on the torus. -/
def mFourierProjectionFamily (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ProjectionFamily (d → ℤ) ℂ (Lp E p (volume : Measure (UnitAddTorus d))) where
  component n := (mFourierModeLp p n).toContinuousLinearMap.comp
    ((lp.evalCLM ℂ (fun _ : d → ℤ ↦ E) ∞ n).comp (torusBound_top Fact.out).mFourierCoeffCLM)
  orthogonal := by
    classical
    refine OrthogonalIdempotents.iff_mul_eq.mpr fun i j ↦ ContinuousLinearMap.ext fun f ↦ ?_
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap,
      lp.evalCLM_apply, TorusBound.coeFn_mFourierCoeffCLM, mFourierCoeff_mFourierModeLp]
    split_ifs with h
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]

/-- Each component is the corresponding mode with amplitude given by the Fourier coefficient. -/
@[simp]
theorem mFourierProjectionFamily_component (n : d → ℤ)
    (f : Lp E p (volume : Measure (UnitAddTorus d))) :
    (mFourierProjectionFamily p).component n f = mFourierModeLp p n (mFourierCoeff f n) := by
  simp only [mFourierProjectionFamily, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap,
    lp.evalCLM_apply, TorusBound.coeFn_mFourierCoeffCLM]

/-- A finite projection is represented by the Fourier polynomial on its frequency set. -/
theorem coeFn_mFourierProjectionFamily_partialSum (s : Finset (d → ℤ))
    (f : Lp E p (volume : Measure (UnitAddTorus d))) :
    ⇑((mFourierProjectionFamily p).partialSum s f) =ᵐ[volume]
      fun t ↦ ∑ n ∈ s, mFourier n t • mFourierCoeff f n := by
  simp only [ProjectionFamily.partialSum_apply, mFourierProjectionFamily_component]
  exact s.coeFn_sum_mFourierModeLp id (mFourierCoeff f)

/-- A finite Fourier projection retains exactly the modes in the given set. -/
@[simp↓] -- Read the frequency before partialSum_apply expands the projection.
theorem partialSum_mFourierModeLp (s : Finset (d → ℤ)) (n : d → ℤ) (x : E) :
    (mFourierProjectionFamily p).partialSum s (mFourierModeLp p n x) =
      if n ∈ s then mFourierModeLp p n x else 0 := by
  classical
  simpa only [mFourierProjectionFamily_component, mFourierCoeff_mFourierModeLp,
    Pi.single_eq_same] using (mFourierProjectionFamily p).partialSum_component s n
      (mFourierModeLp p n x)

/-- A finite projection zeroes precisely the coefficients outside its frequency set. -/
@[simp↓] -- Read the frequency before partialSum_apply expands the projection.
theorem mFourierCoeff_mFourierProjectionFamily_partialSum (s : Finset (d → ℤ)) (n : d → ℤ)
    (f : Lp E p (volume : Measure (UnitAddTorus d))) :
    mFourierCoeff ((mFourierProjectionFamily p).partialSum s f) n =
      if n ∈ s then mFourierCoeff f n else 0 := by
  classical
  apply (mFourierModeLp p n).injective
  simpa only [mFourierProjectionFamily_component, apply_ite, map_zero] using
    (mFourierProjectionFamily p).component_partialSum s n f

/-- Under the bilinear pairing, a Fourier projection transposes to the projection
onto the reflected set of frequencies. -/
theorem bochnerDualMap_mFourierProjectionFamily_partialSum [Fact (1 ≤ q)] [q.HolderConjugate p]
    (s : Finset (d → ℤ)) (g : Lp (StrongDual ℂ E) q (volume : Measure (UnitAddTorus d)))
    (f : Lp E p (volume : Measure (UnitAddTorus d))) :
    bochnerDualMap ℂ E volume p q g ((mFourierProjectionFamily p).partialSum s f) =
      bochnerDualMap ℂ E volume p q ((mFourierProjectionFamily q).partialSum (-s) g) f := by
  classical
  simp only [ProjectionFamily.partialSum_apply, mFourierProjectionFamily_component, map_sum,
    sum_apply, Lp.bochnerDualMap_mFourierModeLp_right,
    bochnerDualMap_mFourierModeLp_left]
  rw [Finset.neg_def, Finset.sum_image (neg_injective.injOn)]
  simp

/-- The finite Fourier projections have densely spanning ranges at every finite exponent. -/
theorem dense_finiteSumsOfRanges_mFourierProjectionFamily (hp : p ≠ ∞) :
    Dense (mFourierProjectionFamily (d := d) (E := E) p).finiteSumsOfRanges := by
  have hd : (Submodule.span ℂ (Set.range fun n : d → ℤ ↦
      ContinuousMap.toLp (E := ℂ) p volume ℂ (mFourier n))).topologicalClosure = ⊤ := by
    -- Transport the finite-measure instance along with the measure in the scalar density theorem.
    suffices ∀ μ : Measure (UnitAddTorus d), μ = Measure.pi (fun _ ↦ AddCircle.haarAddCircle) →
        ∀ [IsFiniteMeasure μ], (Submodule.span ℂ (Set.range fun n : d → ℤ ↦
          ContinuousMap.toLp (E := ℂ) p μ ℂ (mFourier n))).topologicalClosure = ⊤ from
      this volume volume_eq_pi_haarAddCircle
    rintro μ rfl _
    exact span_mFourierLp_closure_eq_top hp
  rw [ProjectionFamily.finiteSumsOfRanges_eq_iSup_range]
  refine Dense.mono ?_ (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top_of_span_closure_eq_top
      (E := E) hp hd))
  apply SetLike.coe_subset_coe.mpr
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, ⟨n, rfl⟩, x, rfl⟩
  rw [← mFourierModeLp_apply]
  exact Submodule.mem_iSup_of_mem n ⟨mFourierModeLp p n x, by classical simp⟩

end TauCeti.UnitAddTorus
