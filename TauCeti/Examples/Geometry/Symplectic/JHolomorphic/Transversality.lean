/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.PowerMap
public import TauCeti.Analysis.Complex.RiemannSurface.SomewhereInjective
public import TauCeti.Examples.Geometry.Manifold.Projectivization.SimpleSphere
public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Sphere
import TauCeti.Data.Set.Image

/-!
# Checks of the injective-point hypothesis of transversality

The surjectivity of the universal linearized Cauchy–Riemann operator
(`TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top`)
assumes that the curve `u` is somewhere injective: some point `z` has injective differential and
is the only point with image `u z` (`TauCeti.IsInjectivePoint`). Near the image of such a point,
a variation of the almost complex structure `J` localized there is felt by `u` only near `z`. This
file checks the hypothesis on three curves.

* **An embedded line.** The line `ι : z ↦ [1 : z : 0]` of `ℂℙ²`
  (`TauCeti.Examples.SimpleSphere.line`) is injective, so the preimage of every image point is a
  single point (`preimage_singleton_line`), and its injective points are exactly its regular points
  (`isInjectivePoint_line_iff`, from `Function.Injective.isInjectivePoint_iff`). It is somewhere
  injective (`isSomewhereInjective_line`), so a variation of `J` near any regular image point can
  be isolated.
* **A double cover.** The squaring map `z ↦ z²` of the Riemann sphere has two preimages `±w` over
  every point `w²` with `w ≠ 0` (`preimage_sq_coe_sq`, `ncard_preimage_sq_coe_sq`), and is not
  somewhere injective (`not_isSomewhereInjective_sq`): over the two remaining points `0` and `∞`
  it is not immersed. A variation of `J` near a generic image point is felt near both preimages.
* **A constant map.** The general library covers this case. A constant map has `du = 0`, so its
  variation forms `½ Y(u) ∘ du ∘ j` vanish
  (`TauCeti.structureVariationForm_eq_zero_of_mfderiv_eq_zero`) and span nothing
  (`TauCeti.span_structureVariations_const_eq_bot`): varying `J` adds nothing to the range of the
  linearized operator. It is not somewhere injective either
  (`TauCeti.not_isSomewhereInjective_const`), so the injective-point argument supplies no
  surjectivity for it.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, §2.5 (somewhere injective curves) and §3.2 (Proposition 3.2.1,
  the surjectivity of the universal operator).
-/

public section

open Function Set
open scoped LinearAlgebra.Projectivization Manifold ContDiff

namespace TauCeti.Examples.Transversality

open RiemannSurface SimpleSphere SmoothAlmostComplexStructure

/-! ### An embedded line -/

/-- The projective plane is a smooth real manifold, with its holomorphic charts. -/
local instance : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ (ℙ ℂ (Fin 3 → ℂ)) :=
  IsManifold.restrictScalars_of_ne_zero ∞ (m := ω) (by simp) inferInstance

/-- The preimage of every point of the line `z ↦ [1 : z : 0]` of `ℂℙ²` is a single point. -/
theorem preimage_singleton_line (z : OnePoint ℂ) : line ⁻¹' {line z} = {z} :=
  injective_line.preimage_singleton z

/-- **The regular points of the line are injective points**: since the line is injective, a point
of `ℂℙ¹` is an injective point of the line `z ↦ [1 : z : 0]` of `ℂℙ²` exactly when the line is
immersed there. -/
theorem isInjectivePoint_line_iff (z : OnePoint ℂ) :
    IsInjectivePoint 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) line z ↔
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) line z) :=
  injective_line.isInjectivePoint_iff

/-- **The line of `ℂℙ²` is somewhere injective**: it is a simple holomorphic sphere
(`TauCeti.Examples.SimpleSphere.isSimpleSphere_line`), and simple spheres have injective points. -/
theorem isSomewhereInjective_line : IsSomewhereInjective 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) line :=
  (isSimpleSphere_iff_isSomewhereInjective (J := ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ)))
    (contMDiff_line.mdifferentiable (by simp)).contMDiff_real
    (isPseudoholomorphic_ofComplexManifold_iff.2
      (contMDiff_line.mdifferentiable (by simp)))).1 isSimpleSphere_line

/-! ### A double cover of the sphere -/

/-- The preimage of `w²` under the squaring map of the Riemann sphere is `{w, -w}`. -/
theorem preimage_sq_coe_sq (w : ℂ) :
    OnePoint.map (fun z : ℂ ↦ z ^ 2) ⁻¹' {((w ^ 2 : ℂ) : OnePoint ℂ)} =
      {(w : OnePoint ℂ), ((-w : ℂ) : OnePoint ℂ)} := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => simp [sq_eq_sq_iff_eq_or_eq_neg]

/-- **A generic point has two preimages under the squaring map**: over `w²` with `w ≠ 0` the
squaring map of the Riemann sphere has the two preimages `±w`. -/
theorem ncard_preimage_sq_coe_sq {w : ℂ} (hw : w ≠ 0) :
    (OnePoint.map (fun z : ℂ ↦ z ^ 2) ⁻¹' {((w ^ 2 : ℂ) : OnePoint ℂ)}).ncard = 2 := by
  rw [preimage_sq_coe_sq, ncard_pair]
  rw [Ne, OnePoint.coe_eq_coe, eq_neg_iff_add_eq_zero, ← two_mul]
  simpa using hw

/-- **The squaring map of the Riemann sphere is not somewhere injective**: it is a cover of degree
two of the sphere, composed with the identity. -/
theorem not_isSomewhereInjective_sq :
    ¬IsSomewhereInjective 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map fun z : ℂ ↦ z ^ 2) := by
  have hdeg : 1 < RiemannSurface.degree
      (FiniteHolomorphicMap.spherePow (two_ne_zero : (2 : ℕ) ≠ 0)) := by
    rw [FiniteHolomorphicMap.coe_spherePow, degree_onePointMap_pow]
    norm_num
  rw [← FiniteHolomorphicMap.coe_spherePow two_ne_zero, ← id_comp
    (FiniteHolomorphicMap.spherePow two_ne_zero : OnePoint ℂ → OnePoint ℂ)]
  exact not_isSomewhereInjective_comp hdeg (FiniteHolomorphicMap.holomorphic _).contMDiff_real

end TauCeti.Examples.Transversality
