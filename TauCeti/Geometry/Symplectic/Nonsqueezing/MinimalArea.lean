/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.MinimalArea
public import TauCeti.Geometry.Symplectic.Manifold.Torus.SphericalArea
public import TauCeti.Geometry.Symplectic.Nonsqueezing.Embedding
import TauCeti.Geometry.Symplectic.Nonsqueezing.ProductCurve

/-!
# The class `[S² × pt]` has minimal area in `S²(a) × T`

Gromov's proof of the nonsqueezing theorem counts pseudoholomorphic spheres in the class
`A = [S² × pt]` of the product `S²(a) × T` of the Riemann sphere `OnePoint ℂ`, with `a` times its
Fubini–Study form `ω_FS`, and a torus `T = ∀ i : ι ⊕ ι, AddCircle (p i)` with its standard
symplectic form `ω_T`, for an arbitrary almost complex structure `J` tamed by the product form
`σ = pr₁^*(a • ω_FS) + pr₂^*ω_T`. The compactness of the moduli space of these spheres rests on
the fact that `A` has minimal area among the classes of nonconstant `J`-spheres.

This file proves that minimality for every `σ`-tame `J`: a nonconstant smooth `J`-holomorphic
sphere has area at least `a`
(`TauCeti.le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm`). Indeed its area is
positive, since `σ` tames `J` (`TauCeti.SmoothTwoForm.Tames.sphereIntegral_pos`), and
every positive spherical area of `S²(a) × T` is at least `a`, the area of the first factor
(`TauCeti.integralTopForm_le_integralTopForm_mpullback_prod_torusSymplecticForm`).

A sphere of the class `A`, that is, one whose sphere component has mapping degree one, has area
exactly `a`, so by minimality it is not a multiple cover
(`TauCeti.isSimpleSphere_of_degree_fst_eq_one`).

The results of `TauCeti.Geometry.Symplectic.Manifold.PrestableMap.MinimalArea` thus apply to
`S²(a) × T` with the bound `a`. For instance a genus-zero map, pseudoholomorphic on every component,
whose class is the class of a sphere of area `a`, such as a horizontal sphere `z ↦ (z, t)` of the
class `A`, has exactly one nonconstant component
(`TauCeti.existsUnique_not_forall_eq_of_sphereIntegral_prod_torusSymplecticForm_eq`). This alone
does not exclude constant components or nodes; if moreover the curve carries at most one mark, its
Serre graph is a tree and every constant component carries at least three special points, then the
curve is a single sphere (`TauCeti.subsingleton_of_normalizationClass_eq_of_lt`).

## Main results

* `TauCeti.le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm`: for a tame `J`, a
  nonconstant `J`-sphere in `S²(a) × T` has area at least `a`.
* `TauCeti.isSimpleSphere_of_degree_fst_eq_one`: for a tame `J`, a `J`-sphere in `S²(a) × T` whose
  sphere component has degree one is simple.
* `TauCeti.existsUnique_not_forall_eq_of_sphereIntegral_prod_torusSymplecticForm_eq`: a
  genus-zero `J`-holomorphic map in a class of area `a` has exactly one nonconstant component.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §0.3.A (the nonsqueezing theorem, proved through `S² × T^(2n-2)`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.3 (the proof of the nonsqueezing theorem).
-/

public section

open HomotopyGroup
open scoped Manifold ContDiff Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

section MinimalArea

variable {ι : Type*} [Fintype ι] {p : ι ⊕ ι → ℝ} [∀ i, Fact (0 < p i)] {a : ℝ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
    (OnePoint ℂ × ∀ i, AddCircle (p i))}

/-- **The class `[S² × pt]` has minimal area in `S²(a) × T`.** Let `J` be an almost complex
structure on `S²(a) × T` tamed by the product form `σ = pr₁^*(a • ω_FS) + pr₂^*ω_T`. A smooth
`J`-holomorphic sphere `w : OnePoint ℂ → S²(a) × T` which is not constant has area at least `a`:
the integral of `σ` over its class `w_*[S²] ∈ π₂` is at least `a`. -/
theorem le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Tames J)
    {w : OnePoint ℂ → OnePoint ℂ × ∀ i, AddCircle (p i)}
    (hw : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞ w)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J w)
    (hnc : ¬ ∀ z z', w z = w z') :
    a ≤ sphereIntegral ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).val
      (w OnePoint.infty) (map ⟨w, hw.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  have hσ := isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p
  -- The area is positive, since `σ` tames `J` and `w` is not constant.
  have hpos := hJ.sphereIntegral_pos hσ hw hhol hnc
  rw [← integralTopForm_mpullback_eq_sphereIntegral hσ hw, ← SmoothForm.coe_mpullback w hw]
    at hpos ⊢
  -- A positive spherical area of `S²(a) × T` is at least the area `a` of the first factor.
  have h := integralTopForm_le_integralTopForm_mpullback_prod_torusSymplecticForm _
    ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)) hw hpos
  rwa [SmoothForm.smul_toRoughForm, integralTopForm_smul, OnePoint.integralTopForm_fubiniStudyForm,
    mul_one] at h

/-- **The class-`A` spheres of `S²(a) × T` are simple.** Let `J` be an almost complex structure on
`S²(a) × T` tamed by the product form `pr₁^*(a • ω_FS) + pr₂^*ω_T`. A smooth `J`-holomorphic sphere
whose sphere component has degree one does not factor through a holomorphic map of the Riemann
sphere to itself of degree greater than one. -/
theorem isSimpleSphere_of_degree_fst_eq_one
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Tames J)
    {u : OnePoint ℂ → OnePoint ℂ × ∀ i, AddCircle (p i)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞ u)
    (hhol : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hdeg : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (Prod.fst ∘ u) = 1) : IsSimpleSphere u := by
  have hσ := isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p
  -- A sphere all of whose values coincide has sphere component of degree zero.
  have hne : ∃ z z', u z ≠ u z' := by
    by_contra! hc
    have h0 := (degree_eq_zero_of_forall_eq (f := Prod.fst ∘ u) (by simp)
      fun z z' ↦ congrArg Prod.fst (hc z z')).symm.trans hdeg
    exact zero_ne_one h0
  -- The area is `a`, and it is positive, so it is less than twice the minimal area `a`.
  have harea :=
    integralTopForm_mpullback_smul_fubiniStudyForm_prod_torusSymplecticForm_eq_degree_mul a hu
  rw [SmoothForm.coe_mpullback, integralTopForm_mpullback_eq_sphereIntegral hσ hu, hdeg,
    Int.cast_one, one_mul] at harea
  have hpos : 0 < a := harea ▸ hJ.sphereIntegral_pos hσ hu hhol fun h ↦
    hne.elim fun z ⟨z', hz⟩ ↦ hz (h z z')
  exact SmoothTwoForm.isSimpleSphere_of_sphereIntegral_lt hJ hσ
    (fun _ ↦ le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm hJ) hu hhol hne
    (by rw [harea]; linarith)

end MinimalArea

variable {ι : Type} [Fintype ι] {p : ι ⊕ ι → ℝ} [∀ i, Fact (0 < p i)] {a : ℝ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
    (OnePoint ℂ × ∀ i, AddCircle (p i))}

/-- **A genus-zero `J`-holomorphic map in a class of area `a` of `S²(a) × T` has exactly one
nonconstant component.** Let `a > 0`, let `J` be an almost complex structure on `S²(a) × T` tamed
by `pr₁^*(a • ω_FS) + pr₂^*ω_T`, and let `u` be a map from the normalization of a nodal curve whose
components are Riemann spheres, through biholomorphisms `e i`, smooth and `J`-holomorphic on every
component. If the class of `u` is the class `v_*[S²]` of a sphere `v` of area `a`, such as a
horizontal sphere of the class `[S² × pt]`, then exactly one component of `u` is not constant. -/
theorem existsUnique_not_forall_eq_of_sphereIntegral_prod_torusSymplecticForm_eq
    (ha : 0 < a) (hJ : ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Tames J)
    {κ : Type} [Finite κ] {C : κ → Type} [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
    [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ∞ (C i)] [∀ i, CompactSpace (C i)]
    {k : ℕ∞ω} [NeZero k] (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
    {u : C((Σ i, C i), OnePoint ℂ × ∀ i, AddCircle (p i))}
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞
      fun z : C i ↦ u ⟨i, z⟩)
    (hhol : ∀ i, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
      fun z : C i ↦ u ⟨i, z⟩)
    {v : C(OnePoint ℂ, OnePoint ℂ × ∀ i, AddCircle (p i))}
    (h : normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
      Complex.finrank_real_complex v)
    (hv : sphereIntegral ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).val
      (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧) = a) :
    ∃! i, ¬ ∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩ :=
  existsUnique_not_forall_eq_of_normalizationClass_eq_of_lt e hu hhol hJ
    (isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p)
    (fun _ ↦ le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm hJ)
    h (by rw [hv]; linarith) (by rw [hv]; exact ha)

end TauCeti
