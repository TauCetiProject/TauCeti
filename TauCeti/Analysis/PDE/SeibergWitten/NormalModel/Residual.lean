/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.PhysicalScale
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.PhysicalSection
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Postcomposition
import TauCeti.Analysis.Sobolev.Semiclassical.Mixed
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic

/-!
# The residual of the physical section at a moving family of plane vortices

Near a pseudoholomorphic curve, Taubes's approximate Seiberg–Witten solutions in a flat chart
`V = ℂ_base × ℂ_normal` are moving families of plane vortices: for a family `Φ : ℂ × ℂ → ℝ⁴` of
plane fields over the base, the pair at scale `h = (2r)^(-1/2)`
(`TauCeti.SeibergWitten.scaledFamilyConnection`, `TauCeti.SeibergWitten.scaledFamilySpinor`) has
at `y` the connection `h⁻¹ (Φ₀ e² + Φ₁ e³)` and the spinor `α_Φ u₀`, read at the vortex coordinates
`(w(y), z(y) / h)`. The correction of such a pair to an actual solution is driven by the value
`S(0, 0)` of Taubes's physical section (`TauCeti.SeibergWitten.flatPhysicalSection`) at the pair,
its residual. This file computes that residual exactly, whether or not the slices `Φ (w, ·)` are
plane vortices, and measures it in the rescaled target norms `F_(r,s-1)`
(`TauCeti.SeibergWitten.rescaledTargetNormSq`).

**The defect of a base coupling.** Let `P = pairedBaseCoupling (D_w Φ) = ∂_s Φ + J ∂_t Φ` be the
base coupling of the family. With `μ = P₀ e₀ ∧ e₂ + P₁ e₀ ∧ e₃`, whose self-dual part is
`(μ + ⋆μ) / 2`, the continuous linear map `TauCeti.SeibergWitten.baseCouplingDefect` sends `P` to

`(0, -(μ + ⋆μ), 2 (P₂ + i P₃) c(e₀) u₀)`
`  = (0, -(P₀ (e₀ ∧ e₂ - e₁ ∧ e₃) + P₁ (e₀ ∧ e₃ + e₁ ∧ e₂)), 2 (P₂ + i P₃) c(e₀) u₀)`

in the gauge, curvature and Dirac target of the section
(`TauCeti.SeibergWitten.fst_snd_baseCouplingDefect`). For a unit spinor `u₀` its curvature and
Dirac components have norms `√2 √(P₀² + P₁²)` and `2 √(P₂² + P₃²)`
(`TauCeti.SeibergWitten.norm_sq_fst_snd_baseCouplingDefect`,
`TauCeti.SeibergWitten.norm_snd_snd_baseCouplingDefect`), so
`‖P‖ ≤ ‖baseCouplingDefect P‖ ≤ 2 ‖P‖` (`TauCeti.SeibergWitten.norm_le_norm_baseCouplingDefect`,
`TauCeti.SeibergWitten.norm_baseCouplingDefect_le`).

**The defect of a slice.** Let `E ∈ ℝ³` be the defects of the normalized plane vortex equations
(`TauCeti.Vortex.equation`) of a slice. The continuous linear map
`TauCeti.SeibergWitten.sliceEquationDefect` sends `E` to

`(0, E₀ (e₀ ∧ e₁ + e₂ ∧ e₃), 2 (E₁ + i E₂) c(e₂) u₀)`,

which for a unitary frame is `(0, E₀ ω, 2 (E₁ + i E₂) c(e₂) u₀)`: the base-independent pullback of
a plane field has flat curvature side `(1 / 8 + E₀) ω` and Dirac operator `2 (E₁ + i E₂) c(e₂) u₀`
(`TauCeti.SeibergWitten.flatCurvature_normalModel_eq`,
`TauCeti.SeibergWitten.flatDirac_normalModel_eq`). Its components have norms `√2 |E₀|` and
`2 √(E₁² + E₂²)` for a unit spinor, so `‖E‖ ≤ ‖sliceEquationDefect E‖ ≤ 2 ‖E‖`
(`TauCeti.SeibergWitten.norm_le_norm_sliceEquationDefect`,
`TauCeti.SeibergWitten.norm_sliceEquationDefect_le`).

**The residual at the unit scale.** On the pullback of the family at the unit scale, the normal
model `TauCeti.SeibergWitten.familyNormalModelConnection`,
`TauCeti.SeibergWitten.familyNormalModelSpinor`, the physical section at `(0, 0)` with forcing `η`
is the defect of the slice over the base point plus the defect of the base coupling plus the
forcing (`TauCeti.SeibergWitten.flatPhysicalSection_one_familyNormalModel_zero_zero`):

`S₁(0, 0)(y) = sliceEquationDefect (E (w(y), z(y))) + baseCouplingDefect (P (w(y), z(y)))`
`  + (0, η, 0)`,

where `E (w, z)` are the defects of the slice `Φ (w, ·)` at `z`. When the slices are vortices,
only the base coupling remains.

**The residual at scale `h`.** At scale `h ≠ 0` with forcing `η`, the residual at `y` is

`S_h(0, 0)(y) = sliceEquationDefect (E (w(y), z(y) / h)) +`
`  h • (baseCouplingDefect (P (w(y), z(y) / h)) + (0, h η, 0))`

(`TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero_eq_add`): the slice defects
enter at order one and the base coupling at order `h`. With no forcing it is the profile
`sliceEquationDefect ∘ E + h • baseCouplingDefect ∘ P`, read at the normal dilation `N y` of `y` by
`h⁻¹` along the normal plane `span {e₂, e₃}`, whose frame coordinates are `(w(y), z(y) / h)`
(`TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero_eq_comp`). When the slice over
the base point is a vortex, the residual at `y` is `h` times
the unit-scale residual with forcing `h η`, read at `N y`
(`TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero`):

`S_h(0, 0)(y) = h • S₁(0, 0)(N y)`.

So the residual of a moving family of vortices is `O(h)` pointwise, and with no forcing it is
`h • baseCouplingDefect (P ∘ (w, z)) ∘ N`
(`TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero_eq_smul_comp`), the same
profile at every scale. For the moving normalized vortices `(w, z) ↦ y_{σ w}(z)` the slices are
vortices, so this residual formula holds for every differentiable family `σ` of divisor
coordinates
(`TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_normalizedVortex_zero_zero_eq_smul_comp`).

**Norms.** The normal dilation contributes the area factor `h²` of the normal plane, so for
`0 < h ≤ 1` the residual of any moving family of plane fields has rescaled target norm

`‖S_h(0, 0)‖_(F_(r,s-1)) ≤ 2 h (‖E ∘ (w, z)‖_(F_(1,s-1)) + h ‖P ∘ (w, z)‖_(F_(1,s-1)))`

(`TauCeti.SeibergWitten.`
`sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_zero_zero_le`). For a moving family of
vortices the slice defects vanish, and the residual has rescaled target norm

`‖S_h(0, 0)‖_(F_(r,s-1))² ≤ 4 h⁴ ‖P ∘ (w, z)‖_(F_(1,s-1))²`

(`TauCeti.SeibergWitten.rescaledTargetNormSq_flatPhysicalSection_scaledFamily_zero_zero_le`), and
in order zero, the physical `L²` norm, it is for every `h > 0` exactly `h⁴` times the squared
`L²` norm of the unit-scale profile
(`TauCeti.SeibergWitten.rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero`), so
`h⁴ ‖P ∘ (w, z)‖₂² ≤ ‖S_h(0, 0)‖_(F_(r,0))² ≤ 4 h⁴ ‖P ∘ (w, z)‖₂²`
(`TauCeti.SeibergWitten.`
`mul_sq_lpNorm_le_rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero`,
`TauCeti.SeibergWitten.rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero_le`).
The pointwise size `h` of the residual gains a further factor `h` from the normal volume `h²` in
the physical `L²` norm, and no more: the derivatives along the dilated normal plane cost `h⁻¹`
each, which the weights `h^(2j)` of the rescaled norms absorb. These bounds apply to any such
family, including the moving normalized vortices, once its base coupling has the stated
regularity and integrability.

The statements are in a flat chart; the curvature of the normal tube, the background connection
and the cutoffs, which enter the section on a four-manifold, are not treated here.

## Main definitions

* `TauCeti.SeibergWitten.baseCouplingDefect`: the defect in the target of the physical section
  carried by a base coupling.
* `TauCeti.SeibergWitten.sliceEquationDefect`: the defect in the target of the physical section
  carried by the defects of the plane vortex equations of a slice.

## Main results

* `TauCeti.SeibergWitten.flatPhysicalSection_one_familyNormalModel_zero_zero`: the residual of a
  moving family of plane fields at the unit scale.
* `TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero_eq_add`,
  `TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero_eq_comp`: the residual of a
  moving family of plane fields at scale `h`, and its dilated profile.
* `TauCeti.SeibergWitten.`
  `sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_zero_zero_le`: its rescaled target
  norms, with the slice defects at order `h` and the base coupling at order `h²`.
* `TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero`,
  `TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero_eq_smul_comp`: the residual at
  scale `h` of a moving family of vortices is `h` times the unit-scale residual in the dilated
  normal coordinate.
* `TauCeti.SeibergWitten.rescaledTargetNormSq_flatPhysicalSection_scaledFamily_zero_zero_le`:
  its rescaled target norms are `O(h²)`.
* `TauCeti.SeibergWitten.rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero`,
  `TauCeti.SeibergWitten.`
  `mul_sq_lpNorm_le_rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero`,
  `TauCeti.SeibergWitten.rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero_le`:
  in the physical `L²` norm it is exactly of order `h²`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower MeasureTheory CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### The defect of a base coupling -/

section Defect

variable [Fact (finrank ℝ V = 4)]

variable (ρ e) in
/-- The **defect of a base coupling** in the gauge, curvature and Dirac target of the physical
section: the continuous linear map sending `P ∈ ℝ⁴` to
`(0, -(P₀ (e₀ ∧ e₂ - e₁ ∧ e₃) + P₁ (e₀ ∧ e₃ + e₁ ∧ e₂)), 2 (P₂ + i P₃) c(e₀) u₀)`
(`baseCouplingDefect_apply`). For a positively oriented frame its curvature component is
`-(μ + ⋆μ)` with `μ = P₀ e₀ ∧ e₂ + P₁ e₀ ∧ e₃` (`fst_snd_baseCouplingDefect`). For the base
coupling `P = ∂_s Φ + J ∂_t Φ` of a moving family of plane vortices it is the residual of the
physical section at the unit scale (`flatPhysicalSection_one_familyNormalModel_zero_zero`). -/
def baseCouplingDefect (u₀ : W) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ⋀[ℝ]^2 V × W :=
  (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).prod
    ((-((EuclideanSpace.proj (0 : Fin 4)).smulRight
          (ιMulti ℝ 2 ![e 0, e 2] - ιMulti ℝ 2 ![e 1, e 3]) +
        (EuclideanSpace.proj (1 : Fin 4)).smulRight
          (ιMulti ℝ 2 ![e 0, e 3] + ιMulti ℝ 2 ![e 1, e 2]))).prod
      ((2 : ℝ) • ((EuclideanSpace.proj (2 : Fin 4)).smulRight (ρ (ι Q (e 0)) u₀) +
        (EuclideanSpace.proj (3 : Fin 4)).smulRight (I • ρ (ι Q (e 0)) u₀))))

/-- The defect of a base coupling `P`:
`(0, -(P₀ (e₀ ∧ e₂ - e₁ ∧ e₃) + P₁ (e₀ ∧ e₃ + e₁ ∧ e₂)), 2 (P₂ + i P₃) c(e₀) u₀)`. -/
@[simp]
theorem baseCouplingDefect_apply (u₀ : W) (P : EuclideanSpace ℝ (Fin 4)) :
    baseCouplingDefect ρ e u₀ P =
      (0, -(P 0 • (ιMulti ℝ 2 ![e 0, e 2] - ιMulti ℝ 2 ![e 1, e 3]) +
          P 1 • (ιMulti ℝ 2 ![e 0, e 3] + ιMulti ℝ 2 ![e 1, e 2])),
        (2 * ((P 2 : ℂ) + P 3 * I)) • ρ (ι Q (e 0)) u₀) := by
  simp only [baseCouplingDefect, ContinuousLinearMap.prod_apply, zero_apply, neg_apply, smul_apply,
    add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, Prod.mk.injEq, true_and]
  rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul]
  module

/-- The squared norm of the curvature component of the defect of a base coupling is
`2 (P₀² + P₁²)`. -/
theorem norm_sq_fst_snd_baseCouplingDefect (u₀ : W) (P : EuclideanSpace ℝ (Fin 4)) :
    ‖(baseCouplingDefect ρ e u₀ P).2.1‖ ^ 2 = 2 * (P 0 ^ 2 + P 1 ^ 2) := by
  rw [baseCouplingDefect_apply, norm_neg, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_ιMulti_two, orthonormal_iff_ite.1 e.orthonormal]
  norm_num
  ring

/-- For a positively oriented frame, the curvature component of the defect of a base coupling `P`
is `-(μ + ⋆μ)`, twice the negative of the self-dual part of `μ = P₀ e₀ ∧ e₂ + P₁ e₀ ∧ e₃`. -/
theorem fst_snd_baseCouplingDefect (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
    (u₀ : W) (P : EuclideanSpace ℝ (Fin 4)) :
    (baseCouplingDefect ρ e u₀ P).2.1 =
      -((P 0 • ιMulti ℝ 2 ![e 0, e 2] + P 1 • ιMulti ℝ 2 ![e 0, e 3]) +
        o.hodgeStar hkl (P 0 • ιMulti ℝ 2 ![e 0, e 2] + P 1 • ιMulti ℝ 2 ![e 0, e 3])) := by
  rw [baseCouplingDefect_apply, map_add, map_smul, map_smul, o.hodgeStar_ιMulti_zero_two hkl he,
    o.hodgeStar_ιMulti_zero_three hkl he]
  module

variable (ρ e) in
/-- The **defect of a slice** in the gauge, curvature and Dirac target of the physical section: the
continuous linear map sending the defects `E ∈ ℝ³` of the normalized plane vortex equations
(`TauCeti.Vortex.equation`) to `(0, E₀ (e₀ ∧ e₁ + e₂ ∧ e₃), 2 (E₁ + i E₂) c(e₂) u₀)`
(`sliceEquationDefect_apply`). For a unitary frame, `e₀ ∧ e₁ + e₂ ∧ e₃` is the Kähler form `ω`. For
the defects `E` of the slice of a moving family of plane fields over the base point, it is the part
of the residual of the physical section that does not come from the base coupling
(`flatPhysicalSection_one_familyNormalModel_zero_zero`). -/
def sliceEquationDefect (u₀ : W) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ⋀[ℝ]^2 V × W :=
  (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
    (((EuclideanSpace.proj (0 : Fin 3)).smulRight
        (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).prod
      ((2 : ℝ) • ((EuclideanSpace.proj (1 : Fin 3)).smulRight (ρ (ι Q (e 2)) u₀) +
        (EuclideanSpace.proj (2 : Fin 3)).smulRight (I • ρ (ι Q (e 2)) u₀))))

/-- The defect of a slice with defects `E`:
`(0, E₀ (e₀ ∧ e₁ + e₂ ∧ e₃), 2 (E₁ + i E₂) c(e₂) u₀)`. -/
@[simp]
theorem sliceEquationDefect_apply (u₀ : W) (E : EuclideanSpace ℝ (Fin 3)) :
    sliceEquationDefect ρ e u₀ E =
      (0, E 0 • (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3]),
        (2 * ((E 1 : ℂ) + E 2 * I)) • ρ (ι Q (e 2)) u₀) := by
  simp only [sliceEquationDefect, ContinuousLinearMap.prod_apply, zero_apply, smul_apply,
    add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, Prod.mk.injEq, true_and]
  rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul]
  module

/-- The squared norm of the curvature component of the defect of a slice is `2 E₀²`. -/
theorem norm_sq_fst_snd_sliceEquationDefect (u₀ : W) (E : EuclideanSpace ℝ (Fin 3)) :
    ‖(sliceEquationDefect ρ e u₀ E).2.1‖ ^ 2 = 2 * E 0 ^ 2 := by
  rw [sliceEquationDefect_apply, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_ιMulti_two, orthonormal_iff_ite.1 e.orthonormal]
  norm_num
  ring

/-- A triple `(0, a, b)` with `r² = ‖a‖² / 2 + ‖b‖² / 4` has norm at most `2 r`. -/
private theorem norm_le_two_mul_of_sq_eq {A B : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] {x : ℝ × A × B} (hx : x.1 = 0) {r : ℝ} (hr : 0 ≤ r)
    (h : r ^ 2 = ‖x.2.1‖ ^ 2 / 2 + ‖x.2.2‖ ^ 2 / 4) : ‖x‖ ≤ 2 * r := by
  refine norm_prod_le_iff.2 ⟨by simp [hx, hr], norm_prod_le_iff.2 ⟨?_, ?_⟩⟩ <;>
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ‖x.2.1‖, sq_nonneg ‖x.2.2‖]

/-- A triple `(t, a, b)` with `r² = ‖a‖² / 2 + ‖b‖² / 4` has norm at least `r`. -/
private theorem le_norm_of_sq_eq {A B : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] {x : ℝ × A × B} {r : ℝ} (hr : 0 ≤ r)
    (h : r ^ 2 = ‖x.2.1‖ ^ 2 / 2 + ‖x.2.2‖ ^ 2 / 4) : r ≤ ‖x‖ := by
  have ha : ‖x.2.1‖ ≤ ‖x‖ := (norm_fst_le _).trans (norm_snd_le _)
  have hb : ‖x.2.2‖ ≤ ‖x‖ := (norm_snd_le _).trans (norm_snd_le _)
  refine (pow_le_pow_iff_left₀ hr (norm_nonneg _) two_ne_zero).1 ?_
  rw [h]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2, pow_le_pow_left₀ (norm_nonneg _) hb 2]

variable [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
include hQ hρ

/-- The Dirac component of the defect of a base coupling has norm `2 √(P₂² + P₃²) ‖u₀‖`. -/
theorem norm_snd_snd_baseCouplingDefect (u₀ : W) (P : EuclideanSpace ℝ (Fin 4)) :
    ‖(baseCouplingDefect ρ e u₀ P).2.2‖ = 2 * √(P 2 ^ 2 + P 3 ^ 2) * ‖u₀‖ := by
  rw [baseCouplingDefect_apply, norm_smul, norm_map_ι_apply hQ hρ, e.orthonormal.1, one_mul,
    norm_mul, norm_add_mul_I, Complex.norm_two, mul_assoc]

/-- The squared norms of the two nonzero components of the defect of a base coupling, for a unit
spinor `u₀`, against the squared norm of the coupling. -/
private theorem norm_sq_baseCouplingDefect_components {u₀ : W} (hu₀ : ‖u₀‖ = 1)
    (P : EuclideanSpace ℝ (Fin 4)) :
    ‖P‖ ^ 2 = ‖(baseCouplingDefect ρ e u₀ P).2.1‖ ^ 2 / 2 +
      ‖(baseCouplingDefect ρ e u₀ P).2.2‖ ^ 2 / 4 := by
  rw [norm_sq_fst_snd_baseCouplingDefect, norm_snd_snd_baseCouplingDefect hQ hρ, hu₀, mul_one,
    mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- **The defect of a base coupling is at most twice the coupling**, for a unit spinor `u₀`. -/
theorem norm_baseCouplingDefect_le {u₀ : W} (hu₀ : ‖u₀‖ = 1) (P : EuclideanSpace ℝ (Fin 4)) :
    ‖baseCouplingDefect ρ e u₀ P‖ ≤ 2 * ‖P‖ :=
  norm_le_two_mul_of_sq_eq (by simp) (norm_nonneg P)
    (norm_sq_baseCouplingDefect_components hQ hρ hu₀ P)

/-- **The defect of a base coupling is at least the coupling**, for a unit spinor `u₀`. -/
theorem norm_le_norm_baseCouplingDefect {u₀ : W} (hu₀ : ‖u₀‖ = 1) (P : EuclideanSpace ℝ (Fin 4)) :
    ‖P‖ ≤ ‖baseCouplingDefect ρ e u₀ P‖ :=
  le_norm_of_sq_eq (norm_nonneg P) (norm_sq_baseCouplingDefect_components hQ hρ hu₀ P)

/-- The defect of a base coupling has operator norm at most `2`, for a unit spinor `u₀`. -/
theorem opNorm_baseCouplingDefect_le {u₀ : W} (hu₀ : ‖u₀‖ = 1) :
    ‖baseCouplingDefect ρ e u₀‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two (norm_baseCouplingDefect_le hQ hρ hu₀)

/-- The Dirac component of the defect of a slice has norm `2 √(E₁² + E₂²) ‖u₀‖`. -/
theorem norm_snd_snd_sliceEquationDefect (u₀ : W) (E : EuclideanSpace ℝ (Fin 3)) :
    ‖(sliceEquationDefect ρ e u₀ E).2.2‖ = 2 * √(E 1 ^ 2 + E 2 ^ 2) * ‖u₀‖ := by
  rw [sliceEquationDefect_apply, norm_smul, norm_map_ι_apply hQ hρ, e.orthonormal.1, one_mul,
    norm_mul, norm_add_mul_I, Complex.norm_two, mul_assoc]

/-- The squared norms of the two nonzero components of the defect of a slice, for a unit spinor
`u₀`, against the squared norm of the defects. -/
private theorem norm_sq_sliceEquationDefect_components {u₀ : W} (hu₀ : ‖u₀‖ = 1)
    (E : EuclideanSpace ℝ (Fin 3)) :
    ‖E‖ ^ 2 = ‖(sliceEquationDefect ρ e u₀ E).2.1‖ ^ 2 / 2 +
      ‖(sliceEquationDefect ρ e u₀ E).2.2‖ ^ 2 / 4 := by
  rw [norm_sq_fst_snd_sliceEquationDefect, norm_snd_snd_sliceEquationDefect hQ hρ, hu₀, mul_one,
    mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- **The defect of a slice is at most twice the defects**, for a unit spinor `u₀`. -/
theorem norm_sliceEquationDefect_le {u₀ : W} (hu₀ : ‖u₀‖ = 1) (E : EuclideanSpace ℝ (Fin 3)) :
    ‖sliceEquationDefect ρ e u₀ E‖ ≤ 2 * ‖E‖ :=
  norm_le_two_mul_of_sq_eq (by simp) (norm_nonneg E)
    (norm_sq_sliceEquationDefect_components hQ hρ hu₀ E)

/-- **The defect of a slice is at least the defects**, for a unit spinor `u₀`. -/
theorem norm_le_norm_sliceEquationDefect {u₀ : W} (hu₀ : ‖u₀‖ = 1) (E : EuclideanSpace ℝ (Fin 3)) :
    ‖E‖ ≤ ‖sliceEquationDefect ρ e u₀ E‖ :=
  le_norm_of_sq_eq (norm_nonneg E) (norm_sq_sliceEquationDefect_components hQ hρ hu₀ E)

/-- The defect of a slice has operator norm at most `2`, for a unit spinor `u₀`. -/
theorem opNorm_sliceEquationDefect_le {u₀ : W} (hu₀ : ‖u₀‖ = 1) :
    ‖sliceEquationDefect ρ e u₀‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two (norm_sliceEquationDefect_le hQ hρ hu₀)

end Defect

/-! ### The residual of a moving family of vortices -/

section Residual

variable [Fact (finrank ℝ V = 4)]

/-- The curvature row of the residual: two self-dual two-vectors `F` and `G` whose coordinates
along `e₀ ∧ e₁`, `e₀ ∧ e₂` and `e₀ ∧ e₃` differ by `0`, `-a` and `-b` satisfy
`F = G - (a (e₀ ∧ e₂ - e₁ ∧ e₃) + b (e₀ ∧ e₃ + e₁ ∧ e₂))`. -/
private theorem eq_sub_of_inner_of_hodgeStar_eq_self (hkl : 2 + 2 = finrank ℝ V)
    (he : e.toBasis.orientation = o) {F G : ⋀[ℝ]^2 V} (hF : o.hodgeStar hkl F = F)
    (hG : o.hodgeStar hkl G = G) {a b : ℝ}
    (h₁ : ⟪F, ιMulti ℝ 2 ![e 0, e 1]⟫ = ⟪G, ιMulti ℝ 2 ![e 0, e 1]⟫)
    (h₂ : ⟪F, ιMulti ℝ 2 ![e 0, e 2]⟫ = ⟪G, ιMulti ℝ 2 ![e 0, e 2]⟫ - a)
    (h₃ : ⟪F, ιMulti ℝ 2 ![e 0, e 3]⟫ = ⟪G, ιMulti ℝ 2 ![e 0, e 3]⟫ - b) :
    F = G - (a • (ιMulti ℝ 2 ![e 0, e 2] - ιMulti ℝ 2 ![e 1, e 3]) +
      b • (ιMulti ℝ 2 ![e 0, e 3] + ιMulti ℝ 2 ![e 1, e 2])) := by
  have hμ := o.eq_inner_smul_add_of_hodgeStar_eq_self hkl he (F := F - G)
    (by rw [map_sub, hF, hG])
  rw [inner_sub_left, inner_sub_left, inner_sub_left, h₁, h₂, h₃, sub_self, zero_smul, zero_add,
    sub_sub_cancel_left, sub_sub_cancel_left] at hμ
  rw [← sub_add_cancel F G, hμ]
  module

variable [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂ : J (e 2) = e 3) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
  {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {h : ℝ} {y : V}

include hQ hkl he h₀ h₂ hρ hu₀

/-- **The residual of a moving family of plane fields at the unit scale.** Let `Φ` be a family of
plane fields over the base, differentiable at the coordinates `(w(y), z(y))` of `y`, and let `E` be
the defects of the normalized plane vortex equations of its slice `Φ (w(y), ·)` at `z(y)`. Then
Taubes's physical section at the unit scale, with forcing `η`, at the pullback of `Φ` and the
increments `(0, 0)` is, at `y`, the defect of the slice plus the defect of the base coupling
`P = pairedBaseCoupling (D_w Φ)` at `(w(y), z(y))` plus the forcing:
`(0, E₀ ω - (P₀ (e₀ ∧ e₂ - e₁ ∧ e₃) + P₁ (e₀ ∧ e₃ + e₁ ∧ e₂)) + η,`
`  2 (E₁ + i E₂) c(e₂) u₀ + 2 (P₂ + i P₃) c(e₀) u₀)`. -/
theorem flatPhysicalSection_one_familyNormalModel_zero_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) (η : ⋀[ℝ]^2 V)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    flatPhysicalSection o ρ e hkl 1 J.kahlerForm η (familyNormalModelConnection e Φ 0)
        (familyNormalModelSpinor e u₀ Φ 0) 0 0 y =
      sliceEquationDefect ρ e (u₀ : W)
          (Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e y)) +
        baseCouplingDefect ρ e (u₀ : W)
          (pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) +
        (0, η, 0) := by
  have hx := hΦ.hasFDerivAt_slice_snd.differentiableAt
  rw [flatPhysicalSection_zero_zero, sliceEquationDefect_apply, baseCouplingDefect_apply]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · -- The curvature row is the flat curvature side, which differs from that of the frozen slice,
    -- `(1 / 8 + E₀) ω`, by a self-dual two-vector with coordinates `0`, `-P₀` and `-P₁`.
    simp only [one_pow, one_smul, Prod.snd_add, Prod.fst_add]
    rw [eq_sub_of_inner_of_hodgeStar_eq_self hkl he (hodgeStar_flatCurvature ..)
      (hodgeStar_flatCurvature ..)
      (inner_flatCurvature_familyNormalModel_zero_one hQ hkl he h₀ h₂ hρ hu₀ hu₀₁ hΦ)
      (inner_flatCurvature_familyNormalModel_zero_two hQ hkl he h₀ h₂ hρ hu₀ hu₀₁ hΦ)
      (inner_flatCurvature_familyNormalModel_zero_three hQ hkl he h₀ h₂ hρ hu₀ hu₀₁ hΦ),
      flatCurvature_normalModel_eq hQ hkl he h₀ h₂ hρ hu₀ hW hu₀₁ hx,
      AlmostComplexStructure.kahlerForm_eq_ιMulti_add_ιMulti h₀ h₂]
    module
  · simp only [Prod.snd_add, add_zero, Complex.ofReal_one, one_smul]
    rw [flatDirac_familyNormalModel_eq_add hQ h₀ h₂ hu₀ hΦ,
      flatDirac_normalModel_eq hQ h₀ h₂ hu₀ hx]

/-- **The residual of a moving family of plane fields at scale `h`.** Let `h ≠ 0`, let `Φ` be a
family of plane fields over the base, differentiable at `(w(y), z(y) / h)`, and let `E` be the
defects of the normalized plane vortex equations of its slice `Φ (w(y), ·)` at `z(y) / h`. Then
Taubes's physical section at scale `h` with forcing `η`, at the pair of `Φ` at scale `h` and the
increments `(0, 0)`, is at `y` the defect of the slice plus `h` times the defect of the base
coupling `P = pairedBaseCoupling (D_w Φ)` at `(w(y), z(y) / h)` and the forcing `h η`. The slice
defect enters at order one and the base coupling at order `h`. -/
theorem flatPhysicalSection_scaledFamily_zero_zero_eq_add (hh : h ≠ 0)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) (η : ⋀[ℝ]^2 V)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, h⁻¹ • normalCoord e y)) :
    flatPhysicalSection o ρ e hkl h J.kahlerForm η (scaledFamilyConnection e h Φ)
        (scaledFamilySpinor e u₀ h Φ) 0 0 y =
      sliceEquationDefect ρ e (u₀ : W)
          (Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (h⁻¹ • normalCoord e y)) +
        h • (baseCouplingDefect ρ e (u₀ : W) (pairedBaseCoupling
            (fderiv ℝ (fun w ↦ Φ (w, h⁻¹ • normalCoord e y)) (baseCoord e y))) +
          (0, h • η, 0)) := by
  have hz : normalCoord e (h⁻¹ • y) = h⁻¹ • normalCoord e y := map_smul _ _ _
  have hx : DifferentiableAt ℝ (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e (h⁻¹ • y)) := by
    rw [hz]
    exact hΦ.hasFDerivAt_slice_snd.differentiableAt
  rw [flatPhysicalSection_zero_zero, sliceEquationDefect_apply, baseCouplingDefect_apply]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · -- The curvature row is the curvature side of the pair at scale `h` minus `ω / 8`; it differs
    -- from that of the frozen slice at `y / h` by a self-dual two-vector with coordinates `0`,
    -- `-h P₀` and `-h P₁`.
    have hcurv : flatCurvature o ρ hkl (h ^ 2 • scaledFamilyConnection e h Φ)
        (scaledFamilySpinor e u₀ h Φ) y = scaledFamilyCurvature e hkl u₀ h Φ y := by
      rw [flatCurvature_def, scaledFamilyCurvature_def, extDeriv_smul, ← smul_neg, map_smul,
        map_smul, smul_add]
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
    rw [hcurv, eq_sub_of_inner_of_hodgeStar_eq_self hkl he
      (by rw [scaledFamilyCurvature_eq hkl hh, hodgeStar_flatCurvature])
      (hodgeStar_flatCurvature ..)
      (inner_scaledFamilyCurvature_zero_one hQ hkl he h₀ h₂ hρ hu₀ hh hu₀₁ hΦ)
      (inner_scaledFamilyCurvature_zero_two hQ hkl he h₀ h₂ hρ hu₀ hh hu₀₁ hΦ)
      (inner_scaledFamilyCurvature_zero_three hQ hkl he h₀ h₂ hρ hu₀ hh hu₀₁ hΦ),
      flatCurvature_normalModel_eq hQ hkl he h₀ h₂ hρ hu₀ hW hu₀₁ hx, hz,
      AlmostComplexStructure.kahlerForm_eq_ιMulti_add_ιMulti h₀ h₂]
    module
  · simp only [Prod.snd_add, add_zero, Prod.smul_snd]
    rw [flatDirac_scaledFamily_eq_add hQ h₀ h₂ hu₀ hh hΦ, flatDirac_normalModel_eq hQ h₀ h₂ hu₀ hx,
      hz, Complex.coe_smul, smul_add, smul_inv_smul₀ hh]

/-- **The residual of a moving family of vortices at scale `h`.** Let `h ≠ 0`, and let `Φ` be a
family of plane fields over the base, differentiable at `(w(y), z(y) / h)`, whose slice
`Φ (w(y), ·)` solves the normalized plane vortex equations at `z(y) / h`. Then Taubes's physical
section at scale `h` with forcing `η`, at the pair of `Φ` at scale `h` and the increments `(0, 0)`,
is at `y` the physical section at the unit scale with forcing `h η`, at the pullback of `Φ`, read at
the normal dilation of `y` by `h⁻¹` along the normal plane `span {e₂, e₃}`, times `h`. -/
theorem flatPhysicalSection_scaledFamily_zero_zero (hh : h ≠ 0)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) (η : ⋀[ℝ]^2 V)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, h⁻¹ • normalCoord e y))
    (hx : Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (h⁻¹ • normalCoord e y) = 0) :
    flatPhysicalSection o ρ e hkl h J.kahlerForm η (scaledFamilyConnection e h Φ)
        (scaledFamilySpinor e u₀ h Φ) 0 0 y =
      h • flatPhysicalSection o ρ e hkl 1 J.kahlerForm (h • η) (familyNormalModelConnection e Φ 0)
        (familyNormalModelSpinor e u₀ Φ 0) 0 0
        ((Submodule.span ℝ {e 2, e 3}).normalDilation h⁻¹ y) := by
  have hw := baseCoord_normalDilation (e := e) h⁻¹ y
  have hz := normalCoord_normalDilation (e := e) h⁻¹ y
  rw [flatPhysicalSection_scaledFamily_zero_zero_eq_add hQ hkl he h₀ h₂ hρ hu₀ hh hW hu₀₁ η hΦ,
    flatPhysicalSection_one_familyNormalModel_zero_zero hQ hkl he h₀ h₂ hρ hu₀ hW hu₀₁ _
      (by rwa [hw, hz]), hw, hz, hx, map_zero, zero_add, zero_add]

/-- **The residual of a moving family of plane fields at scale `h` is a dilated profile.** Let
`h ≠ 0` and let `Φ` be a differentiable family of plane fields over the base. With no forcing, the
physical section at scale `h` at the pair of `Φ` and the increments `(0, 0)` is the profile
`D_slice (E ∘ (w, z)) + h D_base (P ∘ (w, z))` composed with the normal dilation by `h⁻¹` along the
normal plane `span {e₂, e₃}`, where `E` are the defects of the normalized plane vortex equations
of the slices of `Φ`, `P = pairedBaseCoupling (D_w Φ)` its base coupling, and `D_slice`, `D_base`
the defects of a slice and of a base coupling. -/
theorem flatPhysicalSection_scaledFamily_zero_zero_eq_comp (hh : h ≠ 0)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) (hΦ : Differentiable ℝ Φ) :
    (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0 (scaledFamilyConnection e h Φ)
        (scaledFamilySpinor e u₀ h Φ) 0 0 y) =
      (sliceEquationDefect ρ e (u₀ : W) ∘ (fun y ↦
          Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e y)) +
        h • (baseCouplingDefect ρ e (u₀ : W) ∘ fun y ↦
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)))) ∘
        (Submodule.span ℝ {e 2, e 3}).normalDilation h⁻¹ := by
  funext y
  rw [flatPhysicalSection_scaledFamily_zero_zero_eq_add hQ hkl he h₀ h₂ hρ hu₀ hh hW hu₀₁ 0 (hΦ _),
    smul_zero, Prod.mk_zero_zero, Prod.mk_zero_zero, add_zero]
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, baseCoord_normalDilation,
    normalCoord_normalDilation]

/-- **The residual of a moving family of vortices at scale `h` is a dilated profile.** Let `h ≠ 0`
and let `Φ` be a differentiable family of plane fields over the base all of whose slices are
plane vortices. With no forcing, the physical section at scale `h` at the pair of `Φ` and the
increments `(0, 0)` is `h` times the defect of the base coupling `P = pairedBaseCoupling (D_w Φ)`
read at the coordinates `(w, z)`, composed with the normal dilation by `h⁻¹` along the normal plane
`span {e₂, e₃}`: at `y` it is `h` times the defect of `P` at `(w(y), z(y) / h)`. -/
theorem flatPhysicalSection_scaledFamily_zero_zero_eq_smul_comp (hh : h ≠ 0)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) (hΦ : Differentiable ℝ Φ)
    (hx : ∀ p : ℂ × ℂ, Vortex.equation (fun z ↦ Φ (p.1, z)) p.2 = 0) :
    (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0 (scaledFamilyConnection e h Φ)
        (scaledFamilySpinor e u₀ h Φ) 0 0 y) =
      h • (baseCouplingDefect ρ e (u₀ : W) ∘ fun y ↦
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) ∘
        (Submodule.span ℝ {e 2, e 3}).normalDilation h⁻¹ := by
  have hx' (w z : ℂ) : Vortex.equation (fun z' ↦ Φ (w, z')) z = 0 := hx (w, z)
  rw [flatPhysicalSection_scaledFamily_zero_zero_eq_comp hQ hkl he h₀ h₂ hρ hu₀ hh hW hu₀₁ hΦ]
  funext y
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, hx', map_zero, zero_add]

/-- **The residual of moving normalized vortices at scale `h`.** For `m ≥ 1` and a differentiable
family `σ : ℂ → ℂᵐ` of divisor coordinates over the base, the physical section at scale `h ≠ 0`,
with no forcing, at the pair of the moving normalized vortices `(w, z) ↦ y_{σ w}(z)` and the
increments `(0, 0)` is `h` times the defect of their base coupling, read in the normal coordinate
dilated by `h⁻¹`. -/
theorem flatPhysicalSection_scaledFamily_normalizedVortex_zero_zero_eq_smul_comp {m : ℕ}
    (hm : 0 < m) {σ : ℂ → Fin m → ℂ} (hσ : Differentiable ℝ σ) (hh : h ≠ 0)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) :
    (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) 0 0 y) =
      h • (baseCouplingDefect ρ e (u₀ : W) ∘ fun y ↦ pairedBaseCoupling
          (fderiv ℝ (fun w ↦ Vortex.normalizedVortex (σ w) (normalCoord e y)) (baseCoord e y))) ∘
        (Submodule.span ℝ {e 2, e 3}).normalDilation h⁻¹ :=
  flatPhysicalSection_scaledFamily_zero_zero_eq_smul_comp hQ hkl he h₀ h₂ hρ hu₀ hh hW hu₀₁
    ((Vortex.contDiff_normalizedVortex_uncurry.differentiable (by simp)).comp
      ((hσ.comp differentiable_fst).prodMk differentiable_snd))
    fun p ↦ Vortex.equation_normalizedVortex hm (σ p.1) p.2

/-! ### Norms of the residual -/

variable [MeasurableSpace V] [BorelSpace V]

/-- **The rescaled target norms of the residual of a moving family of plane fields.** Let
`0 < h ≤ 1`, and let `Φ` be a differentiable family of plane fields over the base. Suppose that the
defects `E` of the normalized plane vortex equations of its slices and its base coupling
`P = pairedBaseCoupling (D_w Φ)`, read at the coordinates `(w, z)`, are of class `C^(s-1)` with
square-integrable derivatives through order `s - 1`. With no forcing, the physical section at scale
`h` at the pair of `Φ` and the increments `(0, 0)` satisfies
`‖S_h(0, 0)‖_(F_(r,s-1)) ≤ 2 h (‖E‖_(F_(1,s-1)) + h ‖P‖_(F_(1,s-1)))`: the normal dilation
contributes the area factor `h²` to the squared norms, and the base coupling enters the residual
with a further factor `h`. -/
theorem sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_zero_zero_le (s : ℕ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : Differentiable ℝ Φ)
    (hE : ContDiff ℝ (s - 1 : ℕ) fun y ↦
      Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e y))
    (hEm : ∀ j < s, MemLp (iteratedFDeriv ℝ j fun y ↦
      Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e y)) 2)
    (hP : ContDiff ℝ (s - 1 : ℕ) fun y ↦
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)))
    (hPm : ∀ j < s, MemLp (iteratedFDeriv ℝ j fun y ↦
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2) :
    √(rescaledTargetNormSq s h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h Φ) (scaledFamilySpinor e u₀ h Φ) 0 0 y)) ≤
      2 * h * (√(rescaledTargetNormSq s 1 fun y ↦
          Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e y)) +
        h * √(rescaledTargetNormSq s 1 fun y ↦
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)))) := by
  set E := fun y ↦ Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e y)
  set P := fun y ↦ pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))
  set DE := sliceEquationDefect ρ e (u₀ : W)
  set DP := baseCouplingDefect ρ e (u₀ : W)
  set N := (Submodule.span ℝ {e 2, e 3}).normalDilation h⁻¹
  have hu : ‖(u₀ : W)‖ = 1 := by simpa using hu₀₁
  -- The normal dilation contributes the area factor `h²`.
  have hN := rescaledTargetNormSq_comp_normalDilation_inv_le (Submodule.span ℝ {e 2, e 3}) s hh
    hh₁ (DE ∘ E + h • (DP ∘ P))
  rw [finrank_span_normal] at hN
  -- Minkowski's inequality splits the profile into its slice and base coupling parts.
  have hDEm : ∀ j < s, MemLp (iteratedFDeriv ℝ j (DE ∘ E)) 2 := fun j hj ↦
    DE.memLp_iteratedFDeriv_comp_left hE (by exact_mod_cast Nat.le_sub_one_of_lt hj) (hEm j hj)
  have hadd := sqrt_rescaledTargetNormSq_add_le (y' := h • (DP ∘ P)) (DE.contDiff.comp hE)
    ((DP.contDiff.comp hP).const_smul h) hDEm zero_le_one
  -- Each defect map costs at most a factor `2`.
  have hDE : √(rescaledTargetNormSq s 1 (DE ∘ E)) ≤ 2 * √(rescaledTargetNormSq s 1 E) := by
    have h₁ := (rescaledTargetNormSq_clm_comp_le DE hE hEm 1).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _)
        (opNorm_sliceEquationDefect_le hQ hρ hu) 2) (rescaledTargetNormSq_nonneg s 1 E))
    calc √(rescaledTargetNormSq s 1 (DE ∘ E)) ≤ √(2 ^ 2 * rescaledTargetNormSq s 1 E) :=
          Real.sqrt_le_sqrt h₁
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hDP : √(rescaledTargetNormSq s 1 (DP ∘ P)) ≤ 2 * √(rescaledTargetNormSq s 1 P) := by
    have h₁ := (rescaledTargetNormSq_clm_comp_le DP hP hPm 1).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _)
        (opNorm_baseCouplingDefect_le hQ hρ hu) 2) (rescaledTargetNormSq_nonneg s 1 P))
    calc √(rescaledTargetNormSq s 1 (DP ∘ P)) ≤ √(2 ^ 2 * rescaledTargetNormSq s 1 P) :=
          Real.sqrt_le_sqrt h₁
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [flatPhysicalSection_scaledFamily_zero_zero_eq_comp hQ hkl he h₀ h₂ hρ hu₀ hh.ne' hW hu₀₁ hΦ]
  calc √(rescaledTargetNormSq s h ((DE ∘ E + h • (DP ∘ P)) ∘ N))
      ≤ √(h ^ 2 * rescaledTargetNormSq s 1 (DE ∘ E + h • (DP ∘ P))) := Real.sqrt_le_sqrt hN
    _ = h * √(rescaledTargetNormSq s 1 (DE ∘ E + h • (DP ∘ P))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]
    _ ≤ h * (√(rescaledTargetNormSq s 1 (DE ∘ E)) +
        h * √(rescaledTargetNormSq s 1 (DP ∘ P))) := by
        rw [rescaledTargetNormSq_smul, Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le] at hadd
        gcongr
    _ ≤ h * (2 * √(rescaledTargetNormSq s 1 E) + h * (2 * √(rescaledTargetNormSq s 1 P))) := by
        gcongr
    _ = _ := by ring

/-- **The rescaled target norms of the residual of a moving family of vortices.** Let
`0 < h ≤ 1`, and let `Φ` be a differentiable family of plane fields over the base all of whose
slices are plane vortices, with base coupling `P = pairedBaseCoupling (D_w Φ)` read at the
coordinates `(w, z)` of class `C^(s-1)` with square-integrable derivatives through order `s - 1`.
With no forcing, the physical section at scale `h` at the pair of `Φ` and the increments `(0, 0)`
satisfies `‖S_h(0, 0)‖_(F_(r,s-1))² ≤ 4 h⁴ ‖P‖_(F_(1,s-1))²`: the factor `h²` of the residual
itself and the area factor `h²` of the dilated normal plane. -/
theorem rescaledTargetNormSq_flatPhysicalSection_scaledFamily_zero_zero_le (s : ℕ) (hh : 0 < h)
    (hh₁ : h ≤ 1) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : Differentiable ℝ Φ) (hx : ∀ p : ℂ × ℂ, Vortex.equation (fun z ↦ Φ (p.1, z)) p.2 = 0)
    (hP : ContDiff ℝ (s - 1 : ℕ) fun y ↦
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)))
    (hPm : ∀ j < s, MemLp (iteratedFDeriv ℝ j fun y ↦
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2) :
    rescaledTargetNormSq s h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h Φ) (scaledFamilySpinor e u₀ h Φ) 0 0 y) ≤
      4 * h ^ 4 * rescaledTargetNormSq s 1 fun y ↦
        pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)) := by
  set P := fun y ↦ pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))
  have hN := rescaledTargetNormSq_comp_normalDilation_inv_le (Submodule.span ℝ {e 2, e 3}) s hh
    hh₁ (baseCouplingDefect ρ e (u₀ : W) ∘ P)
  rw [finrank_span_normal] at hN
  have hL := rescaledTargetNormSq_clm_comp_le (baseCouplingDefect ρ e (u₀ : W)) hP hPm 1
  have hL₂ : ‖baseCouplingDefect ρ e (u₀ : W)‖ ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _)
      (opNorm_baseCouplingDefect_le hQ hρ (e := e) (u₀ := (u₀ : W)) (by simpa using hu₀₁)) 2
  rw [flatPhysicalSection_scaledFamily_zero_zero_eq_smul_comp hQ hkl he h₀ h₂ hρ hu₀ hh.ne' hW hu₀₁
    hΦ hx, rescaledTargetNormSq_smul]
  have h₀' := rescaledTargetNormSq_nonneg s 1 P
  calc h ^ 2 * rescaledTargetNormSq s h ((baseCouplingDefect ρ e (u₀ : W) ∘ P) ∘
        (Submodule.span ℝ {e 2, e 3}).normalDilation h⁻¹)
      ≤ h ^ 2 * (h ^ 2 * (2 ^ 2 * rescaledTargetNormSq s 1 P)) := by
        gcongr
        exact hN.trans (by gcongr; exact hL.trans (by gcongr))
    _ = 4 * h ^ 4 * rescaledTargetNormSq s 1 P := by ring

/-- **The physical `L²` norm of the residual of a moving family of vortices.** Let `0 < h`, and
let `Φ` be a differentiable family of plane fields over the base all of whose slices are plane
vortices, with base coupling `P` read at the coordinates `(w, z)`. With no forcing, the physical
section at scale `h` at the pair of `Φ` and the increments `(0, 0)` has squared `L²` norm `h⁴`
times that of the defect of `P`. -/
theorem rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero (hh : 0 < h)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : Differentiable ℝ Φ) (hx : ∀ p : ℂ × ℂ, Vortex.equation (fun z ↦ Φ (p.1, z)) p.2 = 0) :
    rescaledTargetNormSq 1 h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h Φ) (scaledFamilySpinor e u₀ h Φ) 0 0 y) =
      h ^ 4 * lpNorm (baseCouplingDefect ρ e (u₀ : W) ∘ fun y ↦
        pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2
          volume ^ 2 := by
  set F := baseCouplingDefect ρ e (u₀ : W) ∘ fun y ↦
    pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))
  -- In order zero the normal dilation changes the `L²` norm by exactly the factor `h`.
  have hN : lpNorm (F ∘ (Submodule.span ℝ {e 2, e 3}).normalDilation h⁻¹) 2 volume =
      h * lpNorm F 2 volume := by
    rw [Submodule.lpNorm_comp_normalDilation _ _ (inv_pos.2 hh), finrank_span_normal,
      ENNReal.toReal_ofNat]
    norm_num [Real.rpow_neg_one]
  rw [flatPhysicalSection_scaledFamily_zero_zero_eq_smul_comp hQ hkl he h₀ h₂ hρ hu₀ hh.ne' hW hu₀₁
    hΦ hx, rescaledTargetNormSq_smul, rescaledTargetNormSq_one, hN]
  ring

/-- **The physical `L²` norm of the residual of a moving family of vortices, from below.** Let
`0 < h`, and let `Φ` be a differentiable family of plane fields over the base all of whose
slices are plane vortices, with square-integrable base coupling `P` read at the coordinates
`(w, z)`. With no forcing, the physical section at scale `h` at the pair of `Φ` and the increments
`(0, 0)` satisfies `h⁴ ‖P‖₂² ≤ ‖S_h(0, 0)‖_(F_(r,0))²`. -/
theorem mul_sq_lpNorm_le_rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero
    (hh : 0 < h) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : Differentiable ℝ Φ) (hx : ∀ p : ℂ × ℂ, Vortex.equation (fun z ↦ Φ (p.1, z)) p.2 = 0)
    (hPm : MemLp (fun y ↦
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2) :
    h ^ 4 * lpNorm (fun y ↦
        pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2
          volume ^ 2 ≤
      rescaledTargetNormSq 1 h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h Φ) (scaledFamilySpinor e u₀ h Φ) 0 0 y) := by
  rw [rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero hQ hkl he h₀ h₂ hρ hu₀ hh
    hW hu₀₁ hΦ hx]
  have hF := (baseCouplingDefect ρ e (u₀ : W)).comp_memLp' hPm
  have hle := lpNorm_mono_real hF.norm fun y ↦
    norm_le_norm_baseCouplingDefect hQ hρ (e := e) (by simpa using hu₀₁) _
  rw [lpNorm_norm hF.aestronglyMeasurable] at hle
  gcongr
  exact lpNorm_nonneg

/-- **The physical `L²` norm of the residual of a moving family of vortices, from above.** Let
`0 < h`, and let `Φ` be a differentiable family of plane fields over the base all of whose
slices are plane vortices, with square-integrable base coupling `P` read at the coordinates
`(w, z)`. With no forcing, the physical section at scale `h` at the pair of `Φ` and the increments
`(0, 0)` satisfies `‖S_h(0, 0)‖_(F_(r,0))² ≤ 4 h⁴ ‖P‖₂²`. -/
theorem rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero_le (hh : 0 < h)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : Differentiable ℝ Φ) (hx : ∀ p : ℂ × ℂ, Vortex.equation (fun z ↦ Φ (p.1, z)) p.2 = 0)
    (hPm : MemLp (fun y ↦
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2) :
    rescaledTargetNormSq 1 h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h Φ) (scaledFamilySpinor e u₀ h Φ) 0 0 y) ≤
      4 * h ^ 4 * lpNorm (fun y ↦
        pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2
          volume ^ 2 := by
  rw [rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero hQ hkl he h₀ h₂ hρ hu₀ hh
    hW hu₀₁ hΦ hx]
  set P := fun y ↦ pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))
  have hle := lpNorm_mono_real (hPm.norm.const_smul (2 : ℝ))
    (f := baseCouplingDefect ρ e (u₀ : W) ∘ P) fun y ↦ by
      simpa using norm_baseCouplingDefect_le hQ hρ (e := e) (by simpa using hu₀₁) (P y)
  rw [lpNorm_const_smul, lpNorm_norm hPm.aestronglyMeasurable] at hle
  calc h ^ 4 * lpNorm (baseCouplingDefect ρ e (u₀ : W) ∘ P) 2 volume ^ 2
      ≤ h ^ 4 * (2 * lpNorm P 2 volume) ^ 2 := by
        gcongr
        · exact lpNorm_nonneg
        · simpa using hle
    _ = _ := by ring

end Residual

end TauCeti.SeibergWitten
