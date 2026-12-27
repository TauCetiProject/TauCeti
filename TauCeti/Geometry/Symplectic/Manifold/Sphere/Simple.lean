/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.SimpleSphere
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.RiemannSurface.MappingDegree
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Sphere

/-!
# Pseudoholomorphic spheres of small area are simple

Let `form` be a closed two-form on a closed manifold `M` with an almost complex structure `J`, and
suppose that every nonconstant `J`-holomorphic sphere has area at least `a > 0`. A nonconstant
`J`-holomorphic sphere `u` factors as `u = v ∘ φ` through a simple `J`-holomorphic sphere `v` and a
holomorphic map `φ` of the Riemann sphere to itself, and the area of `u` is the degree of `φ` times
the area of `v`, so it is at least `deg(φ) a`. Hence a nonconstant sphere of area less than `2 a`
is simple (`TauCeti.SmoothTwoForm.isSimpleSphere_of_sphereIntegral_lt`).

This applies in particular to the spheres of minimal area, such as the spheres of the class
`[S² × pt]` in the products `S² × T` and `S² × S²` of Gromov's theorems. Their moduli spaces are
compact (`TauCeti.SmoothTwoForm.isCompact_areaMarkedSphereModuli`), and by the result of this file
they consist of simple spheres, to which the transversality theory applies.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, §2.5 (simple curves and multiple covers).
-/

public section

open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {a : ℝ}

/-- **Pseudoholomorphic spheres of area less than twice the minimal area are simple.** Let `form` be
a closed two-form on a closed manifold `M`, let `J` be an almost complex structure for which every
nonconstant `J`-holomorphic sphere has area at least `a > 0`, and let `u` be a nonconstant
`J`-holomorphic sphere of area less than `2 a`. Then `u` does not factor through a holomorphic map
of the Riemann sphere to itself of degree greater than one. -/
theorem isSimpleSphere_of_sphereIntegral_lt (hform : form.IsClosed) (ha : 0 < a)
    (hmin : ∀ (v : OnePoint ℂ → M) (hv : ContMDiff 𝓘(ℝ, ℂ) I ∞ v),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J v →
        (¬ ∀ z z', v z = v z') → a ≤ sphereIntegral form.val (v OnePoint.infty)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧))
    {u : OnePoint ℂ → M} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J u)
    (hne : ∃ z z', u z ≠ u z')
    (hlt : sphereIntegral form.val (u OnePoint.infty)
      (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) < 2 * a) :
    IsSimpleSphere u := by
  obtain ⟨φ, v, rfl, hv, hvhol, hvs, -⟩ :=
    exists_finiteHolomorphicMap_eq_comp_and_isSimpleSphere (hu.of_le (by simp)) hhol hne
  have hav := hmin v hv hvhol (by simpa using hvs.nonconstant)
  have harea := sphereIntegral_comp_eq_degree_mul_of_mdifferentiable hform hv φ.holomorphic
  -- The area `deg(φ) · area(v) ≥ deg(φ) a` is less than `2 a`, so `φ` has degree one.
  have hdeg : RiemannSurface.degree φ = 1 := by
    have hpos : 1 ≤ RiemannSurface.degree φ := RiemannSurface.degree_pos φ
    by_contra hd
    have h2 : (2 : ℝ) ≤ RiemannSurface.degree φ := by exact_mod_cast (by omega)
    rw [harea] at hlt
    nlinarith
  -- A holomorphic map of degree one is a Möbius transformation, which preserves simplicity.
  obtain ⟨g, hg⟩ := φ.holomorphic.degree_reindex_complexManifoldOrientation_eq_one_iff_exists_smul.1
    (by rw [φ.degree_reindex_complexManifoldOrientation, hdeg, Nat.cast_one])
  obtain ⟨h, hh⟩ := Matrix.GeneralLinearGroup.exists_psl_forall_smul_eq_smul g
  rw [hg]
  simpa only [Function.comp_def, hh] using hvs.comp_smul h

end TauCeti.SmoothTwoForm
