/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.Complex.AppellHumbert.GaussianLattice
public import TauCeti.Geometry.Manifold.Instances.ComplexTorus.AppellHumbert.FirstChernClass

/-!
# Checks for the line bundle of an Appell–Humbert datum on the Gaussian torus

For the datum `(H, α)` on `L = ℤ + iℤ` with `H (z, w) = z conj(w)` and
`α (a + b i) = (-1) ^ (a b) exp (2πi (s a + t b))` (`TauCeti.AppellHumbertExamples.datum`):

* a section of the line bundle `L(H, α)` with function `f` on `ℂ` has squared length
  `exp (-π |z|²) |f z|²`;
* the normalized curvature `(i / 2π) Θ` is `dx ∧ dy`;
* the first Chern class has the value `1 = -E(1, i)` on the class `[1, i]` of the positively
  oriented periods, whatever `s` and `t`: the sign is that of an ample line bundle of degree one,
  while `E(1, i) = -1`.

The line bundle of the zero datum has first Chern class zero on every class `[a, b]`.
-/

public section

noncomputable section

open Bundle CategoryTheory Complex Module MonoidalCategory
open scoped ContDiff Manifold Real TauCeti.ComplexManifold

namespace TauCeti.AppellHumbertExamples

/-- The invariant metric of the line bundle of the datum is `exp (-π |z|²) |w|²`. -/
theorem norm_sq_lineBundle_datum (s t : ℝ) (σ : ∀ x, (datum s t).LineBundle x) (z : ℂ) :
    ‖σ (_root_.Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) z)‖ ^ 2 =
      Real.exp (-(π * ‖z‖ ^ 2)) * ‖((datum s t).lineBundleSectionEquiv σ : ℂ → ℂ) z‖ ^ 2 := by
  rw [(datum s t).norm_sq_lineBundle, form_datum, mul_conj, re_ofReal_mul, ofReal_re,
    normSq_eq_norm_sq]

/-- **The normalized curvature is `dx ∧ dy`.** With `Θ = i f`, the form `(i / 2π) Θ` is
`-f / 2π`. -/
theorem neg_lineCurvatureForm_lineBundleConnection_datum (s t : ℝ)
    (x : AddAction.orbitRel.Quotient gaussianLattice ℂ) (u v : ℂ) :
    -((datum s t).lineBundleConnection.lineCurvatureForm
        (fun x ↦ (Complex.smulIEquiv ((datum s t).LineBundle x)).toContinuousLinearMap) x
          ![u, v]) / (2 * π) = u.re * v.im - u.im * v.re := by
  rw [(datum s t).lineCurvatureForm_lineBundleConnection_apply, riemannForm_datum]
  have := Real.pi_ne_zero
  simp only [mul_im, conj_re, conj_im]
  field_simp
  ring

attribute [local instance 1100] ModuleCat.instLinear in
/-- **The sign check on `ℤ + iℤ`**: the first Chern class of the line bundle of the datum has the
value `1` on the class `[1, i]`, for every semicharacter. -/
theorem singularKronecker_lineFirstChernClass_datum_one_I (s t : ℝ) :
    ((TopCat.of (AddAction.orbitRel.Quotient gaussianLattice ℂ)).singularKronecker ℤ 2
        ((TopCat.of (AddAction.orbitRel.Quotient gaussianLattice ℂ)).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (datum s t).LineBundle (finrank_self ℂ)))
        (ContinuousMap.singularHomologyMap ℤ 2
          (ContinuousMap.ofClass (gaussianLattice.orbitRelQuotientPeriodTorus
            ⟨1, mem_gaussianLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩⟩
            ⟨I, mem_gaussianLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩⟩))
          (addCircleProdFundamentalClass 1 1)) : ℤ) = 1 := by
  have h := (datum s t).singularKronecker_lineFirstChernClass_lineBundle
    ⟨1, mem_gaussianLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩⟩
    ⟨I, mem_gaussianLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩⟩
  rw [riemannForm_datum_one_I, neg_neg] at h
  exact_mod_cast h

attribute [local instance 1100] ModuleCat.instLinear in
/-- The line bundle of the zero datum has first Chern class zero on every torus of two periods. -/
theorem singularKronecker_lineFirstChernClass_zero (a b : gaussianLattice) :
    ((TopCat.of (AddAction.orbitRel.Quotient gaussianLattice ℂ)).singularKronecker ℤ 2
        ((TopCat.of (AddAction.orbitRel.Quotient gaussianLattice ℂ)).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (0 : AppellHumbertData gaussianLattice).LineBundle
            (finrank_self ℂ)))
        (ContinuousMap.singularHomologyMap ℤ 2
          (ContinuousMap.ofClass (gaussianLattice.orbitRelQuotientPeriodTorus a b))
          (addCircleProdFundamentalClass 1 1)) : ℤ) = 0 := by
  have h := (0 : AppellHumbertData gaussianLattice).singularKronecker_lineFirstChernClass_lineBundle
    a b
  rw [map_zero, LinearMap.zero_apply, LinearMap.zero_apply, neg_zero] at h
  exact_mod_cast h

end TauCeti.AppellHumbertExamples
