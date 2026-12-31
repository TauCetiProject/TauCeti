/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.SurfaceIntegral
import TauCeti.AlgebraicTopology.Cohomology.Cup.Pairing
import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.Integral

/-!
# The curvature integral of a Hermitian line over a torus

Let `(V, J, ∇)` be a Hermitian line over a manifold `M` with real curvature form `f`, so that
`i F_∇ = -f`, and let `g : ℝ / pℤ × ℝ / qℤ → M` be a smooth map. Then

`∫ g^* f = -2π ⟨c₁(V), g_*([ℝ / pℤ] × [ℝ / qℤ])⟩`,

where the first Chern class is the Euler class of `V` oriented as a complex line, read in `H²(M; ℤ)`
with unit coefficients, and the torus has the product orientation. This is the curvature integral
over closed surfaces
(`CovariantDerivative.IsHermitianLine.`
`integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`)
for the Riemann surface `ℂ ⧸ (pℤ + qiℤ)`, whose fundamental class is carried to
`[ℝ / pℤ] × [ℝ / qℤ]` by `[z] ↦ ([Re z], [Im z])`
(`TauCeti.singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass`).

## Main results

* `CovariantDerivative.IsHermitianLine.`
  `integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_singularKronecker_addCircleProd`:
  the curvature integral over a torus.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §11 (the global angular form and the Euler class).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module TauCeti
open scoped ContDiff Manifold Real

namespace CovariantDerivative.IsHermitianLine

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x}

/- Cohomology with unit coefficients, the target of `TopCat.uliftIntegralCohomologyEquiv`, is taken
with the `ℤ`-linear structure `ModuleCat.instLinear` of a category of modules. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- **The curvature integral of a Hermitian line over a torus.** Let `(V, J, ∇)` be a Hermitian line
over `M` with real curvature form `f` (so that `i F_∇ = -f`), oriented by `o` as a complex line, and
let `g : ℝ / pℤ × ℝ / qℤ → M` be a smooth map. Then
`∫ g^* f = -2π ⟨e(V), g_*([ℝ / pℤ] × [ℝ / qℤ])⟩`. -/
theorem
    integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_singularKronecker_addCircleProd
    (hL : cov.IsHermitianLine J) (o : VectorBundleOrientation F V (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (V x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    (g : C^∞⟮𝓘(ℝ).prod 𝓘(ℝ), AddCircle p × AddCircle q; I, M⟯) :
    integralTopForm ((AddCircle.orientation p).prod (AddCircle.orientation q))
        (mpullback (𝓘(ℝ).prod 𝓘(ℝ)) I g (cov.lineCurvatureForm J)) =
      -(2 * π * (((TopCat.of M).singularKronecker ℤ 2
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2 (o.eulerClass hL.finrank_eq_two))
        (ContinuousMap.singularHomologyMap ℤ 2 (ContinuousMap.ofClass g)
          (addCircleProdFundamentalClass p q)) : ℤ) : ℝ)) := by
  -- The torus `ℂ ⧸ (pℤ + qiℤ) ≃ (ℝ / pℤ) × (ℝ / qℤ)` with its complex orientation.
  let Φ := rectangularLatticeQuotientDiffeomorph p q ∞
  let oN : Manifold.Orientation 𝓘(ℝ, ℂ) (ℂ ⧸ rectangularLattice p q) (Fin 2) :=
    (complexManifoldOrientation ℂ (ℂ ⧸ rectangularLattice p q)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))
  let G : C^∞⟮𝓘(ℝ, ℂ), ℂ ⧸ rectangularLattice p q; I, M⟯ := ⟨g ∘ Φ, g.contMDiff.comp Φ.contMDiff⟩
  -- By construction, `G` is `g` after `Φ`, as a function and as a continuous map.
  have hG : (G : ℂ ⧸ rectangularLattice p q → M) = g ∘ Φ := rfl
  have hGc : (ContinuousMap.ofClass g : C(AddCircle p × AddCircle q, M)).comp
      Φ.toHomeomorph.toContinuousMap = ContinuousMap.ofClass G := rfl
  have hpull : mpullback 𝓘(ℝ, ℂ) I G (cov.lineCurvatureForm J) =
      mpullback 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) Φ
        (mpullback (𝓘(ℝ).prod 𝓘(ℝ)) I g (cov.lineCurvatureForm J)) := by
    funext z
    rw [hG, mpullback_comp_at (Φ.contMDiff.mdifferentiable (by simp) z)
      (g.contMDiff.mdifferentiable (by simp) _)]
  rw [← integralTopForm_mpullback_rectangularLatticeQuotientDiffeomorph p q ∞, ← hpull,
    integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
      Complex.finrank_real_complex oN hL o hJo G]
  congr 2
  norm_cast
  -- The class of the torus is `G_*[ℂ ⧸ (pℤ + qiℤ)]` for the complex orientation.
  have hcx : oN.toHomologicalOrientation Complex.finrank_real_complex =
      complexHomologicalOrientation (ℂ ⧸ rectangularLattice p q) :=
    complexHomologicalOrientation_def.symm
  have htorus := congrArg (ContinuousMap.singularHomologyMap ℤ 2 (ContinuousMap.ofClass g))
    (singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass p q ∞)
  have htorus' := (ContinuousMap.singularHomologyMap_comp _ _ _).trans htorus
  rw [hcx, ← htorus', hGc, ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
    TopCat.uliftIntegralCohomologyEquiv_apply]
  -- Evaluating with unit coefficients on `G_*[N]` is evaluating the class itself.
  refine Eq.trans ?_
    (HomologicalOrientation.evalFundamentalClass_eq_singularKronecker_integralCohomologyEquiv
      _ _ _ _)
  rw [HomologicalOrientation.evalFundamentalClass_singularCohomologyValueMap,
    integralCoeffIso_hom_apply]

end CovariantDerivative.IsHermitianLine
