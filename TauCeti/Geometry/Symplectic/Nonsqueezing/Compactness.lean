/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.MinimalArea.Moduli
public import TauCeti.Geometry.Symplectic.Nonsqueezing.MarkedModuli
public import TauCeti.Geometry.Symplectic.Nonsqueezing.MinimalArea

/-!
# Compactness of the moduli space of class-`A` spheres in `S²(a) × T`

Gromov's proof of the nonsqueezing theorem studies the pseudoholomorphic spheres in the class
`A = [S² × pt]` of the product `S²(a) × T` of the Riemann sphere of area `a > 0` and a torus `T`
with its standard symplectic form. For an almost complex structure `J` tamed by the product form
`σ = pr₁^*(a • ω_FS) + pr₂^*ω_T`, the one-marked moduli space
`TauCeti.degreeOneMarkedSphereModuli J` of these spheres is compact
(`TauCeti.isCompact_degreeOneMarkedSphereModuli`). For the product structures this is known from the
explicit description of the spheres (`TauCeti.isCompact_degreeOneMarkedSphereModuli_prod`); here `J`
is an arbitrary tame structure.

Moreover, let the structures `J q` be `C²` jointly in the point and a parameter `q` in an open
subset `U` of a finite-dimensional space, and tame for `q` in a compact set `K ⊆ U`. Then the total
space of the moduli spaces of the `J q`, `q ∈ K`, is compact
(`TauCeti.isCompact_setOf_mem_degreeOneMarkedSphereModuli`). For such a family joining the product
structure to a given `J`, Gromov compares the evaluation maps of the two structures through this
space.

The area of a sphere in `S²(a) × T` is `a` times the degree of its sphere component, so the spheres
of degree one are those of area `a`
(`TauCeti.degreeOneMarkedSphereModuli_eq_areaMarkedSphereModuli`), and every nonconstant
`J`-holomorphic sphere has area at least `a`
(`TauCeti.le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm`). So the compactness of
the moduli spaces of spheres of minimal area applies.

## Main results

* `TauCeti.degreeOneMarkedSphereModuli_eq_areaMarkedSphereModuli`: the class-`A` spheres are those
  of area `a`.
* `TauCeti.isCompact_setOf_mem_degreeOneMarkedSphereModuli`: compactness over a compact set of
  parameters, for a jointly `C²` family of structures tame there.
* `TauCeti.isCompact_degreeOneMarkedSphereModuli`: compactness for one tame structure.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §0.3.A and §1.5.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 9.3.
-/

public section

open Function Set
open scoped ContDiff Manifold MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

/-- **The class-`A` spheres of `S²(a) × T` are those of area `a`.** For `a ≠ 0` and any almost
complex structure `J` on `S²(a) × T`, the one-marked moduli space of the `J`-holomorphic spheres
whose sphere component has degree one is that of the `J`-holomorphic spheres of area `a` for the
product form. -/
theorem degreeOneMarkedSphereModuli_eq_areaMarkedSphereModuli {ι : Type*} [Fintype ι]
    {p : ι ⊕ ι → ℝ} [∀ i, Fact (0 < p i)] {a : ℝ} (ha : a ≠ 0)
    (J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
      (OnePoint ℂ × ∀ i, AddCircle (p i))) :
    degreeOneMarkedSphereModuli J =
      ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).areaMarkedSphereModuli J a := by
  have hσ := isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p
  ext x
  induction x using Quotient.inductionOn with | h x =>
  obtain ⟨u, z⟩ := x
  rw [mk_mem_degreeOneMarkedSphereModuli_iff, SmoothTwoForm.mk_mem_areaMarkedSphereModuli_iff hσ]
  refine and_congr_right fun hu ↦ and_congr_right fun _ ↦ ?_
  have h := integralTopForm_mpullback_smul_fubiniStudyForm_prod_torusSymplecticForm_eq_degree_mul
    a hu
  rw [SmoothForm.coe_mpullback, integralTopForm_mpullback_eq_sphereIntegral hσ hu] at h
  refine ⟨fun hdeg ↦ h.trans (by rw [hdeg, Int.cast_one, one_mul]), fun harea ↦ ?_⟩
  exact_mod_cast mul_right_cancel₀ ha ((h.symm.trans harea).trans (one_mul a).symm)

variable {ι : Type*} [Fintype ι] {p : ι ⊕ ι → ℝ} [∀ i, Fact (0 < p i)] {a : ℝ}

/-- **Compactness of the class-`A` moduli spaces over a compact family.** Let `J q` be almost
complex structures on `S²(a) × T`, `a ≠ 0`, which are `C²` jointly in the point and a parameter `q`
in an open subset `U` of a finite-dimensional space, and tamed by the product form for `q` in a
compact set `K ⊆ U`. Then the space of pairs of `q ∈ K` and a one-marked unparametrized
`J q`-holomorphic sphere of the class `[S² × pt]` is compact. -/
theorem isCompact_setOf_mem_degreeOneMarkedSphereModuli {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {J : Q → SmoothAlmostComplexStructure
      (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
      (OnePoint ℂ × ∀ i, AddCircle (p i))} {U K : Set Q} (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (fun q : Q × (ℂ × (ι ⊕ ι → ℝ)) ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) α).target))
    (hK : IsCompact K) (hKU : K ⊆ U) (ha : a ≠ 0)
    (hJt : ∀ q ∈ K, ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Tames (J q)) :
    IsCompact {q : Q × MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ)
      (OnePoint ℂ × ∀ i, AddCircle (p i)) |
        q.1 ∈ K ∧ q.2 ∈ degreeOneMarkedSphereModuli (J q.1)} := by
  simp only [degreeOneMarkedSphereModuli_eq_areaMarkedSphereModuli ha]
  exact SmoothTwoForm.isCompact_setOf_mem_areaMarkedSphereModuli
    (isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p) hU hJ hK hKU hJt
    fun q hq _ hv hhol hnc ↦
      le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm (hJt q hq) hv hhol hnc

/-- **Compactness of the class-`A` moduli space.** For `a ≠ 0` and every almost complex structure
`J` on `S²(a) × T` tamed by the product form, the space of one-marked unparametrized `J`-holomorphic
spheres of the class `[S² × pt]` is compact. -/
theorem isCompact_degreeOneMarkedSphereModuli
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
      (OnePoint ℂ × ∀ i, AddCircle (p i))} (ha : a ≠ 0)
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Tames J) :
    IsCompact (degreeOneMarkedSphereModuli J) := by
  rw [degreeOneMarkedSphereModuli_eq_areaMarkedSphereModuli ha]
  exact SmoothTwoForm.isCompact_areaMarkedSphereModuli
    (isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p) hJ fun _ hv hhol hnc ↦
      le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm hJ hv hhol hnc

end TauCeti
