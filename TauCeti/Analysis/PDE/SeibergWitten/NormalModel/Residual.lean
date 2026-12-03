/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.PhysicalScale
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.PhysicalSection
import TauCeti.Analysis.Calculus.FDeriv.Prod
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
its residual. This file computes that residual exactly when every slice `Φ (w, ·)` is a plane
vortex, and measures it in the rescaled target norms `F_(r,s-1)`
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

**The residual at the unit scale.** On the pullback of the family at the unit scale, the normal
model `TauCeti.SeibergWitten.familyNormalModelConnection`,
`TauCeti.SeibergWitten.familyNormalModelSpinor`, the physical section at `(0, 0)` with forcing `η`
is the defect of the base coupling plus the forcing, wherever the slice over the base point is a
vortex (`TauCeti.SeibergWitten.flatPhysicalSection_one_familyNormalModel_zero_zero`):

`S₁(0, 0)(y) = baseCouplingDefect (P (w(y), z(y))) + (0, η, 0)`.

The frozen slice solves the flat limiting equations, so only the base coupling remains.

**The residual at scale `h`.** At scale `h ≠ 0` with forcing `η`, the residual at `y` is `h` times
the unit-scale residual with forcing `h η`, read at the normal dilation `N y` of `y` by `h⁻¹`
along the normal plane `span {e₂, e₃}`, whose frame coordinates are `(w(y), z(y) / h)`
(`TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero`):

`S_h(0, 0)(y) = h • S₁(0, 0)(N y)`.

So the residual of a moving family of vortices is `O(h)` pointwise, and with no forcing it is
`h • baseCouplingDefect (P ∘ (w, z)) ∘ N`
(`TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero_eq_smul_comp`), the same
profile at every scale.

**Norms.** The normal dilation contributes the area factor `h²` of the normal plane, so for
`0 < h ≤ 1` the residual has rescaled target norm

`‖S_h(0, 0)‖_(F_(r,s-1))² ≤ 4 h⁴ ‖P ∘ (w, z)‖_(F_(1,s-1))²`

(`TauCeti.SeibergWitten.rescaledTargetNormSq_flatPhysicalSection_scaledFamily_zero_zero_le`), and
in order zero, the physical `L²` norm, it is exactly `h⁴` times the squared `L²` norm of the
unit-scale profile
(`TauCeti.SeibergWitten.rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero`), so
`h⁴ ‖P ∘ (w, z)‖₂² ≤ ‖S_h(0, 0)‖_(F_(r,0))² ≤ 4 h⁴ ‖P ∘ (w, z)‖₂²`
(`TauCeti.SeibergWitten.`
`mul_sq_lpNorm_le_rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero`,
`TauCeti.SeibergWitten.rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero_le`).
The pointwise size `h` of the residual gains a further factor `h` from the normal volume `h²` in
the physical `L²` norm, and no more: the derivatives along the dilated normal plane cost `h⁻¹`
each, which the weights `h^(2j)` of the rescaled norms absorb. For the moving normalized vortices
`(w, z) ↦ y_{σ w}(z)` the slices are vortices, so these statements hold for every differentiable
family `σ` of divisor coordinates
(`TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_normalizedVortex_zero_zero_eq_smul_comp`).

The statements are in a flat chart; the curvature of the normal tube, the background connection
and the cutoffs, which enter the section on a four-manifold, are not treated here.

## Main definitions

* `TauCeti.SeibergWitten.baseCouplingDefect`: the defect in the target of the physical section
  carried by a base coupling.

## Main results

* `TauCeti.SeibergWitten.flatPhysicalSection_one_familyNormalModel_zero_zero`: the residual of a
  moving family of vortices at the unit scale.
* `TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero`,
  `TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero_eq_smul_comp`: the residual at
  scale `h` is `h` times the unit-scale residual in the dilated normal coordinate.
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
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [baseCouplingDefect, ContinuousLinearMap.prod_apply, smul_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
  rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul,
    smul_smul]
  push_cast
  ring_nf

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
    ‖baseCouplingDefect ρ e u₀ P‖ ≤ 2 * ‖P‖ := by
  have hP := norm_sq_baseCouplingDefect_components hQ hρ (e := e) hu₀ P
  have hP₀ : 0 ≤ ‖P‖ := norm_nonneg P
  refine norm_prod_le_iff.2 ⟨by simp [hP₀], norm_prod_le_iff.2 ⟨?_, ?_⟩⟩ <;>
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ‖(baseCouplingDefect ρ e u₀ P).2.1‖,
      sq_nonneg ‖(baseCouplingDefect ρ e u₀ P).2.2‖]

/-- **The defect of a base coupling is at least the coupling**, for a unit spinor `u₀`. -/
theorem norm_le_norm_baseCouplingDefect {u₀ : W} (hu₀ : ‖u₀‖ = 1) (P : EuclideanSpace ℝ (Fin 4)) :
    ‖P‖ ≤ ‖baseCouplingDefect ρ e u₀ P‖ := by
  have hP := norm_sq_baseCouplingDefect_components hQ hρ (e := e) hu₀ P
  have ha : ‖(baseCouplingDefect ρ e u₀ P).2.1‖ ≤ ‖baseCouplingDefect ρ e u₀ P‖ :=
    (norm_fst_le _).trans (norm_snd_le _)
  have hb : ‖(baseCouplingDefect ρ e u₀ P).2.2‖ ≤ ‖baseCouplingDefect ρ e u₀ P‖ :=
    (norm_snd_le _).trans (norm_snd_le _)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [hP]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2, pow_le_pow_left₀ (norm_nonneg _) hb 2]

/-- The defect of a base coupling has operator norm at most `2`, for a unit spinor `u₀`. -/
theorem opNorm_baseCouplingDefect_le {u₀ : W} (hu₀ : ‖u₀‖ = 1) :
    ‖baseCouplingDefect ρ e u₀‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two (norm_baseCouplingDefect_le hQ hρ hu₀)

end Defect

/-! ### The residual of a moving family of vortices -/

section Residual

variable [Fact (finrank ℝ V = 4)] [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂ : J (e 2) = e 3) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
  {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {h : ℝ} {y : V}

include hQ hkl he h₀ h₂ hρ hu₀

/-- **The residual of a moving family of vortices at the unit scale.** Let `Φ` be a family of plane
fields over the base, differentiable at the coordinates `(w(y), z(y))` of `y`, whose slice
`Φ (w(y), ·)` solves the normalized plane vortex equations at `z(y)`. Then Taubes's physical
section at the unit scale, with forcing `η`, at the pullback of `Φ` and the increments `(0, 0)` is,
at `y`, the defect of the base coupling `P = pairedBaseCoupling (D_w Φ)` at `(w(y), z(y))` plus the
forcing: `(0, -(P₀ (e₀ ∧ e₂ - e₁ ∧ e₃) + P₁ (e₀ ∧ e₃ + e₁ ∧ e₂)) + η, 2 (P₂ + i P₃) c(e₀) u₀)`. -/
theorem flatPhysicalSection_one_familyNormalModel_zero_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) (η : ⋀[ℝ]^2 V)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hx : Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e y) = 0) :
    flatPhysicalSection o ρ e hkl 1 J.kahlerForm η (familyNormalModelConnection e Φ 0)
        (familyNormalModelSpinor e u₀ Φ 0) 0 0 y =
      baseCouplingDefect ρ e (u₀ : W)
          (pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) +
        (0, η, 0) := by
  obtain ⟨hfD, hfC⟩ := (flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero hQ hkl he h₀
    h₂ hρ hu₀ hW hu₀₁ hΦ.hasFDerivAt_slice_snd.differentiableAt).2 hx
  rw [flatPhysicalSection_zero_zero, baseCouplingDefect_apply]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · -- The curvature row is the flat curvature side minus that of the frozen slice, which is
    -- `ω / 8`; the difference is self-dual with coordinates `0`, `-P₀` and `-P₁`.
    have hμ := o.eq_inner_smul_add_of_hodgeStar_eq_self hkl he (F :=
      flatCurvature o ρ hkl (familyNormalModelConnection e Φ 0) (familyNormalModelSpinor e u₀ Φ 0)
          y -
        flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y)
      (by rw [map_sub, hodgeStar_flatCurvature, hodgeStar_flatCurvature])
    rw [inner_sub_left, inner_sub_left, inner_sub_left,
      inner_flatCurvature_familyNormalModel_zero_one hQ hkl he h₀ h₂ hρ hu₀ hu₀₁ hΦ,
      inner_flatCurvature_familyNormalModel_zero_two hQ hkl he h₀ h₂ hρ hu₀ hu₀₁ hΦ,
      inner_flatCurvature_familyNormalModel_zero_three hQ hkl he h₀ h₂ hρ hu₀ hu₀₁ hΦ, sub_self,
      zero_smul, zero_add, sub_sub_cancel_left, sub_sub_cancel_left, hfC] at hμ
    simp only [one_pow, one_smul, Prod.snd_add, Prod.fst_add]
    rw [hμ]
    module
  · simp only [Prod.snd_add, add_zero, Complex.ofReal_one, one_smul]
    rw [flatDirac_familyNormalModel_eq_add hQ h₀ h₂ hu₀ hΦ, hfD, zero_add]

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
  rw [flatPhysicalSection_one_familyNormalModel_zero_zero hQ hkl he h₀ h₂ hρ hu₀ hW hu₀₁ _
    (by rwa [hw, hz]) (by rwa [hw, hz]), hw, hz, flatPhysicalSection_zero_zero,
    baseCouplingDefect_apply]
  -- The frozen slice solves the flat limiting equations at `y / h`.
  obtain ⟨hfD, hfC⟩ := (flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero hQ hkl he h₀
    h₂ hρ hu₀ hW hu₀₁ (y := h⁻¹ • y) (by
      rw [map_smul]
      exact hΦ.hasFDerivAt_slice_snd.differentiableAt)).2 (by rwa [map_smul])
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · -- The curvature row is the curvature side of the pair at scale `h` minus that of the frozen
    -- slice at `y / h`; the difference is self-dual with coordinates `0`, `-h P₀` and `-h P₁`.
    have hcurv : flatCurvature o ρ hkl (h ^ 2 • scaledFamilyConnection e h Φ)
        (scaledFamilySpinor e u₀ h Φ) y = scaledFamilyCurvature e hkl u₀ h Φ y := by
      rw [flatCurvature_def, scaledFamilyCurvature_def, extDeriv_smul, ← smul_neg, map_smul,
        map_smul, smul_add]
    have hμ := o.eq_inner_smul_add_of_hodgeStar_eq_self hkl he (F :=
      scaledFamilyCurvature e hkl u₀ h Φ y -
        flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) (h⁻¹ • y))
      (by rw [map_sub, scaledFamilyCurvature_eq hkl hh, hodgeStar_flatCurvature,
        hodgeStar_flatCurvature])
    rw [inner_sub_left, inner_sub_left, inner_sub_left,
      inner_scaledFamilyCurvature_zero_one hQ hkl he h₀ h₂ hρ hu₀ hh hu₀₁ hΦ,
      inner_scaledFamilyCurvature_zero_two hQ hkl he h₀ h₂ hρ hu₀ hh hu₀₁ hΦ,
      inner_scaledFamilyCurvature_zero_three hQ hkl he h₀ h₂ hρ hu₀ hh hu₀₁ hΦ, sub_self,
      zero_smul, zero_add, sub_sub_cancel_left, sub_sub_cancel_left, hfC] at hμ
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
    rw [hcurv, hμ]
    module
  · simp only [Prod.snd_add, add_zero, Prod.smul_snd]
    rw [flatDirac_scaledFamily_eq_add hQ h₀ h₂ hu₀ hh hΦ, hfD, smul_zero, zero_add,
      Complex.coe_smul]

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
  funext y
  rw [flatPhysicalSection_scaledFamily_zero_zero hQ hkl he h₀ h₂ hρ hu₀ hh hW hu₀₁ 0 (hΦ _)
    (hx (_, _)), smul_zero, flatPhysicalSection_one_familyNormalModel_zero_zero hQ hkl he h₀ h₂ hρ
    hu₀ hW hu₀₁ 0 (hΦ _) (hx (_, _))]
  simp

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

/-- **The physical `L²` norm of the residual of a moving family of vortices.** Let `0 < h ≤ 1`,
and let `Φ` be a differentiable family of plane fields over the base all of whose slices are plane
vortices, with base coupling `P` read at the coordinates `(w, z)`. With no forcing, the physical
section at scale `h` at the pair of `Φ` and the increments `(0, 0)` has squared `L²` norm `h⁴`
times that of the defect of `P`. -/
theorem rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero (hh : 0 < h)
    (hh₁ : h ≤ 1) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : Differentiable ℝ Φ) (hx : ∀ p : ℂ × ℂ, Vortex.equation (fun z ↦ Φ (p.1, z)) p.2 = 0) :
    rescaledTargetNormSq 1 h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h Φ) (scaledFamilySpinor e u₀ h Φ) 0 0 y) =
      h ^ 4 * lpNorm (baseCouplingDefect ρ e (u₀ : W) ∘ fun y ↦
        pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2
          volume ^ 2 := by
  set F := baseCouplingDefect ρ e (u₀ : W) ∘ fun y ↦
    pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))
  -- In order zero the normal dilation changes the norm by exactly the area factor `h²`.
  have hup := rescaledTargetNormSq_comp_normalDilation_inv_le (Submodule.span ℝ {e 2, e 3}) 1 hh
    hh₁ F
  have hlo := pow_mul_rescaledTargetNormSq_le_rescaledTargetNormSq_comp_normalDilation_inv
    (Submodule.span ℝ {e 2, e 3}) 1 hh hh₁ F
  rw [finrank_span_normal, rescaledTargetNormSq_one, rescaledTargetNormSq_one] at hup hlo
  rw [flatPhysicalSection_scaledFamily_zero_zero_eq_smul_comp hQ hkl he h₀ h₂ hρ hu₀ hh.ne' hW hu₀₁
    hΦ hx, rescaledTargetNormSq_smul, rescaledTargetNormSq_one, le_antisymm hup hlo]
  ring

/-- **The physical `L²` norm of the residual of a moving family of vortices, from below.** Let
`0 < h ≤ 1`, and let `Φ` be a differentiable family of plane fields over the base all of whose
slices are plane vortices, with square-integrable base coupling `P` read at the coordinates
`(w, z)`. With no forcing, the physical section at scale `h` at the pair of `Φ` and the increments
`(0, 0)` satisfies `h⁴ ‖P‖₂² ≤ ‖S_h(0, 0)‖_(F_(r,0))²`. -/
theorem mul_sq_lpNorm_le_rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero
    (hh : 0 < h) (hh₁ : h ≤ 1) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : Differentiable ℝ Φ) (hx : ∀ p : ℂ × ℂ, Vortex.equation (fun z ↦ Φ (p.1, z)) p.2 = 0)
    (hPm : MemLp (fun y ↦
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2) :
    h ^ 4 * lpNorm (fun y ↦
        pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2
          volume ^ 2 ≤
      rescaledTargetNormSq 1 h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h Φ) (scaledFamilySpinor e u₀ h Φ) 0 0 y) := by
  rw [rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero hQ hkl he h₀ h₂ hρ hu₀ hh
    hh₁ hW hu₀₁ hΦ hx]
  have hF := (baseCouplingDefect ρ e (u₀ : W)).comp_memLp' hPm
  have hle := lpNorm_mono_real hF.norm fun y ↦
    norm_le_norm_baseCouplingDefect hQ hρ (e := e) (by simpa using hu₀₁) _
  rw [lpNorm_norm hF.aestronglyMeasurable] at hle
  gcongr
  exact lpNorm_nonneg

/-- **The physical `L²` norm of the residual of a moving family of vortices, from above.** Let
`0 < h ≤ 1`, and let `Φ` be a differentiable family of plane fields over the base all of whose
slices are plane vortices, with square-integrable base coupling `P` read at the coordinates
`(w, z)`. With no forcing, the physical section at scale `h` at the pair of `Φ` and the increments
`(0, 0)` satisfies `‖S_h(0, 0)‖_(F_(r,0))² ≤ 4 h⁴ ‖P‖₂²`. -/
theorem rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero_le (hh : 0 < h)
    (hh₁ : h ≤ 1) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : Differentiable ℝ Φ) (hx : ∀ p : ℂ × ℂ, Vortex.equation (fun z ↦ Φ (p.1, z)) p.2 = 0)
    (hPm : MemLp (fun y ↦
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2) :
    rescaledTargetNormSq 1 h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h Φ) (scaledFamilySpinor e u₀ h Φ) 0 0 y) ≤
      4 * h ^ 4 * lpNorm (fun y ↦
        pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2
          volume ^ 2 := by
  rw [rescaledTargetNormSq_one_flatPhysicalSection_scaledFamily_zero_zero hQ hkl he h₀ h₂ hρ hu₀ hh
    hh₁ hW hu₀₁ hΦ hx]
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
