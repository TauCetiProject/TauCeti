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
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.Geometry.Manifold.Instances.OnePoint.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Constant
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Holomorphic
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Prod

/-!
# Regularity of horizontal spheres in `S² × M`

Let `S² = OnePoint ℂ` be the Riemann sphere, let `(M, L)` be an almost complex manifold and give
`S² × M` the product structure `i × L` (`TauCeti.SmoothAlmostComplexStructure.prod`). A
pseudoholomorphic sphere `u : S² → S² × M` is *horizontal* if its component in `M` is constant; the
leaf maps `z ↦ (g • z, t)` for a Möbius transformation `g` are of this form. This file proves that
every horizontal sphere is **regular**: its linearized Cauchy–Riemann operator `D_u` is onto, on
smooth sections and as an operator `W^{1,p} → Lᵖ`, `1 < p < ∞`. The structure `L` need not be
integrable, and the component in `S²` may be any holomorphic map, of any degree.

The operator `D_u` is the direct sum of the linearized operators of the two components
(`TauCeti.linearizedCauchyRiemannSmoothL_prodMk_surjective`). The one of the component in `S²` is
onto because the holomorphic vector fields on the Riemann sphere take every value at every point
(`OnePoint.evalLinearMap_tangentSpace_surjective`), and the one of the constant component is `∂bar`
on functions with values in a complex vector space, which is onto in genus zero
(`TauCeti.linearizedCauchyRiemannSmoothL_surjective_of_forall_eq`).

For the same reasons the solutions of `D_u ξ = 0` take every value at every point. So the linearized
evaluation `ξ ↦ ξ z` at a marked point is onto the tangent space of `S² × M` at `u z`.

## Main results

* `TauCeti.linearizedCauchyRiemannSmoothL_surjective_of_snd_eq`,
  `TauCeti.sobolevL_linearizedCauchyRiemannOperator_surjective_of_snd_eq`: horizontal spheres are
  regular.
* `TauCeti.exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_snd_eq`: evaluation of the
  kernel at a point is onto.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Section 3.3 (regularity) and Section 9.3 (the spheres
  `S² × pt`).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {F H' M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  {L : SmoothAlmostComplexStructure I' M}
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (ℂ × F) = 2 * finrank ℂ G)]
  {u : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ).prod I', OnePoint ℂ × M⟯}

/-- The product structure `i × L` on `S² × M`. -/
local notation "iL" => (prod (ofComplexManifold ℂ (OnePoint ℂ)) L)

/-- `u^*(T(S² × M), i × L)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackHorizontal :
    VectorBundle ℝ G ((iL).pullbackComplexStructure u).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

include G in
omit [FiniteDimensional ℂ G] in
/-- If `ℂ × F` has the real dimension of `G`, then `F` has the real dimension of `ℂᵏ` for
`k = dim_ℂ G - 1`. -/
private theorem finrank_eq_two_mul_finrank_pi :
    Fact (finrank ℝ F = 2 * finrank ℂ (Fin (finrank ℂ G - 1) → ℂ)) := by
  have h := Fact.out (p := finrank ℝ (ℂ × F) = 2 * finrank ℂ G)
  rw [finrank_prod, Complex.finrank_real_complex] at h
  exact ⟨by rw [finrank_fin_fun]; omega⟩

omit [FiniteDimensional ℝ F] [I'.Boundaryless] [IsManifold I' ∞ M] in
/-- A curve in a product is the pair of its components. This replaces `u` by `f₁.prodMk f₂` in the
types of the bundles and operators along `u`, where the results on products apply. -/
private theorem exists_eq_prodMk (u : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ).prod I', OnePoint ℂ × M⟯) :
    ∃ (f₁ : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ), OnePoint ℂ⟯)
      (f₂ : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I', M⟯), u = f₁.prodMk f₂ :=
  ⟨ContMDiffMap.fst.comp u, ContMDiffMap.snd.comp u, ContMDiffMap.ext fun _ ↦ rfl⟩

private theorem finrank_complex_eq : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by rw [Complex.finrank_real_complex, finrank_self]⟩

private theorem eulerChar_onePoint_complex_pos : 0 < eulerChar (OnePoint ℂ) := by
  rw [eulerChar_onePoint, Complex.finrank_real_complex]
  norm_num

/-- **Horizontal spheres in `S² × M` are regular.** Let `u : S² → S² × M` be a pseudoholomorphic
sphere for the product of the complex structure of the Riemann sphere and an almost complex
structure `L` on `M`, with constant component in `M`. Then the linearized operator `D_u` is onto
from the smooth sections of `u^*(T(S² × M), i × L)` to the smooth `(0,1)`-forms with values in
it. -/
theorem linearizedCauchyRiemannSmoothL_surjective_of_snd_eq
    (hu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) iL u) {t : M}
    (ht : ∀ z, (u z).2 = t) :
    Function.Surjective (linearizedCauchyRiemannSmoothL G hu) := by
  have := finrank_eq_two_mul_finrank_pi (F := F) G
  have := finrank_complex_eq
  obtain ⟨f₁, f₂, rfl⟩ := exists_eq_prodMk u
  obtain ⟨h₁, h₂⟩ := isPseudoholomorphic_prod_iff.1 hu
  exact linearizedCauchyRiemannSmoothL_prodMk_surjective ℂ (Fin (finrank ℂ G - 1) → ℂ) G h₁ h₂ hu
    (linearizedCauchyRiemannSmoothL_surjective_of_evalLinearMap_surjective ℂ
      eulerChar_onePoint_complex_pos h₁ fun z ↦ OnePoint.evalLinearMap_tangentSpace_surjective ∞ _)
    (linearizedCauchyRiemannSmoothL_surjective_of_forall_eq _ eulerChar_onePoint_complex_pos h₂ ht)

/-- **Horizontal spheres in `S² × M` are regular, on Sobolev sections.** For a pseudoholomorphic
sphere `u : S² → S² × M` for the product structure `i × L`, with constant component in `M`, and
`1 < p < ∞`, the linearized operator `D_u : W^{1,p} → Lᵖ` is onto. -/
theorem sobolevL_linearizedCauchyRiemannOperator_surjective_of_snd_eq
    (hu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) iL u) {t : M}
    (ht : ∀ z, (u z).2 = t)
    (A : FiniteBundleAtlas ℂ (OnePoint ℂ) G ((iL).pullbackComplexStructure u).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective
      ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u iL G hu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u iL G hu) volume p) := by
  rw [← IsRealCauchyRiemannOperator.smoothL_surjective_iff_sobolevL_surjective A _ _ hp hp_top,
    ← linearizedCauchyRiemannSmoothL_def]
  exact linearizedCauchyRiemannSmoothL_surjective_of_snd_eq G hu ht

/-- **The linearized evaluation at a horizontal sphere is onto.** For a pseudoholomorphic sphere
`u : S² → S² × M` for the product structure `i × L`, with constant component in `M`, the smooth
solutions of `D_u ξ = 0` take every value at every point. -/
theorem exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_snd_eq
    (hu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) iL u) {t : M}
    (ht : ∀ z, (u z).2 = t) (z : OnePoint ℂ) (v : ((iL).pullbackComplexStructure u).Fiber z) :
    ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hu), ξ z = v := by
  have := finrank_eq_two_mul_finrank_pi (F := F) G
  have := finrank_complex_eq
  obtain ⟨f₁, f₂, rfl⟩ := exists_eq_prodMk u
  obtain ⟨h₁, h₂⟩ := isPseudoholomorphic_prod_iff.1 hu
  exact exists_mem_ker_linearizedCauchyRiemannSmoothL_prodMk_apply_eq ℂ
    (Fin (finrank ℂ G - 1) → ℂ) G h₁ h₂ hu
    (exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq ℂ h₁
      (OnePoint.evalLinearMap_tangentSpace_surjective ∞ _))
    (exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_forall_eq _ h₂ ht z) v

end TauCeti
