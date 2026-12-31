/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import TauCeti.Geometry.Symplectic.Manifold.Torus.AlmostComplex
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Regularity
import TauCeti.Geometry.Symplectic.Nonsqueezing.ProductCurve

/-!
# Regularity of the product structure on `S² × T`

Gromov's proof of the nonsqueezing theorem deforms a product almost complex structure on `S² × T`,
where `T = ∀ i : ι ⊕ ι, AddCircle (p i)` is a torus with its standard symplectic form `ω_T`, and
follows the pseudoholomorphic spheres of the class `A = [S² × pt]`. The argument starts from a
structure for which these spheres are known and regular. This file proves the regularity: for the
product `i × K` of the complex structure of the Riemann sphere and an `ω_T`-tame almost complex
structure `K` on `T`, such as the standard one, the linearized Cauchy–Riemann operator `D_u` of
every pseudoholomorphic sphere `u : S² → S² × T` is onto, on smooth sections and as an operator
`W^{1,p} → Lᵖ`, `1 < p < ∞`. Moreover the solutions of `D_u ξ = 0` take every value at every
point, so that the linearized evaluation at a marked point is onto the tangent space of `S² × T`.

The torus component of `u` is constant
(`TauCeti.snd_apply_eq_of_isPseudoholomorphic_prod_of_tames_torusSymplecticForm`), so these are
instances of the regularity of the horizontal spheres in `S² × M`
(`TauCeti.linearizedCauchyRiemannSmoothL_surjective_of_snd_eq`). No condition on the degree of the
sphere component is needed. In particular the results apply to all representatives of the points of
the one-marked moduli space of class-`A` spheres, `TauCeti.degreeOneMarkedSphereModuli`, by
`TauCeti.mk_mem_degreeOneMarkedSphereModuli_iff`.

## Main results

* `TauCeti.linearizedCauchyRiemannSmoothL_surjective_of_tames_torusSymplecticForm`,
  `TauCeti.sobolevL_linearizedCauchyRiemannOperator_surjective_of_tames_torusSymplecticForm`: the
  pseudoholomorphic spheres in `S² × T` for a product structure are regular.
* `TauCeti.exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_tames_torusSymplecticForm`:
  evaluation of the kernel of `D_u` at a point is onto.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §0.3.A (the nonsqueezing theorem, proved through `S² × T^(2n-2)`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.3 (the proof of the nonsqueezing theorem, and the
  product-structure spheres of class `A`).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {ι : Type*} [Fintype ι] {p : ι ⊕ ι → ℝ} [∀ i, Fact (0 < p i)]
  {K : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
    (∀ i, AddCircle (p i))}
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (ℂ × (ι ⊕ ι → ℝ)) = 2 * finrank ℂ G)]
  {u : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)),
    OnePoint ℂ × ∀ i, AddCircle (p i)⟯}

/-- The product structure `i × K` on `S² × T`. -/
local notation "iK" => (prod (ofComplexManifold ℂ (OnePoint ℂ)) K)

/-- `u^*(T(S² × T), i × K)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackTorus :
    VectorBundle ℝ G ((iK).pullbackComplexStructure u).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

/-- **The pseudoholomorphic spheres in `S² × T` for a product structure are regular.** Let `K` be
an almost complex structure on the torus `T` tamed by `ω_T`, such as the standard one, and let
`u : S² → S² × T` be pseudoholomorphic for the product `i × K`. Then the linearized operator `D_u`
is onto from the smooth sections to the smooth `(0,1)`-forms. -/
theorem linearizedCauchyRiemannSmoothL_surjective_of_tames_torusSymplecticForm
    (hK : (torusSymplecticForm p).Tames K)
    (hu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) iK u) :
    Function.Surjective (linearizedCauchyRiemannSmoothL G hu) :=
  linearizedCauchyRiemannSmoothL_surjective_of_snd_eq G hu fun z ↦
    snd_apply_eq_of_isPseudoholomorphic_prod_of_tames_torusSymplecticForm u.contMDiff hK hu z
      OnePoint.infty

/-- **The pseudoholomorphic spheres in `S² × T` for a product structure are regular, on Sobolev
sections.** Let `K` be an almost complex structure on the torus `T` tamed by `ω_T`, let
`u : S² → S² × T` be pseudoholomorphic for the product `i × K`, and let `1 < q < ∞`. Then the
linearized operator `D_u : W^{1,q} → L^q` is onto. -/
theorem sobolevL_linearizedCauchyRiemannOperator_surjective_of_tames_torusSymplecticForm
    (hK : (torusSymplecticForm p).Tames K)
    (hu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) iK u)
    (A : FiniteBundleAtlas ℂ (OnePoint ℂ) G ((iK).pullbackComplexStructure u).Fiber)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤) :
    Function.Surjective
      ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u iK G hu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u iK G hu) volume q) :=
  sobolevL_linearizedCauchyRiemannOperator_surjective_of_snd_eq G hu (fun z ↦
    snd_apply_eq_of_isPseudoholomorphic_prod_of_tames_torusSymplecticForm u.contMDiff hK hu z
      OnePoint.infty) A hq hq_top

/-- **The linearized evaluation for a product structure on `S² × T` is onto.** Let `K` be an almost
complex structure on the torus `T` tamed by `ω_T`, and let `u : S² → S² × T` be pseudoholomorphic
for the product `i × K`. The smooth solutions of `D_u ξ = 0` take every value at every point. -/
theorem exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_tames_torusSymplecticForm
    (hK : (torusSymplecticForm p).Tames K)
    (hu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) iK u) (z : OnePoint ℂ)
    (v : ((iK).pullbackComplexStructure u).Fiber z) :
    ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hu), ξ z = v :=
  exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_snd_eq G hu (fun z ↦
    snd_apply_eq_of_isPseudoholomorphic_prod_of_tames_torusSymplecticForm u.contMDiff hK hu z
      OnePoint.infty) z v

end TauCeti
