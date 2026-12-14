/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.MovingVortex
public import TauCeti.Analysis.PDE.SeibergWitten.RescaledNorm
public import TauCeti.Analysis.PDE.SeibergWitten.Rescaling
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Moving families of plane vortices at the physical scale

Near a pseudoholomorphic curve, Taubes's large-parameter Seiberg–Witten fields are modelled on
plane vortices in the normal directions whose zero divisors move with the point of the curve. In
the physical coordinates of a flat chart `V = ℂ_base × ℂ_normal` the vortices have size
`h = (2r)^(-1/2)` in the normal directions, while their divisors vary on the unit scale along the
base. This file computes the large-parameter equations on such a family exactly, and shows that
after Taubes's normalization by `h⁻¹` the defect of a moving family of vortices is the base
coupling of the family at the unit scale, with no dependence on `h`.

**Dilations of the flat operators.** Pulling a pair `(b, ψ)` back along `z ↦ x₀ + c • z`, which
turns the connection form into `z ↦ c • b (x₀ + c • z)`, multiplies the flat Dirac operator by `c`
(`TauCeti.SeibergWitten.flatDirac_comp_add_smul`) and the curvature `F = -db` by `c²`, so that the
curvature side `F + ⋆F + q(ψ) / 2` of the flat limiting equations becomes
`c² (F + ⋆F) + q(ψ) / 2` (`TauCeti.SeibergWitten.flatCurvature_comp_add_smul`).

**The family at scale `h`.** For a family `Φ : ℂ × ℂ → ℝ⁴` of plane fields over the base, the
pair at scale `h` (`TauCeti.SeibergWitten.scaledFamilyConnection`,
`TauCeti.SeibergWitten.scaledFamilySpinor`) has at `y` the connection
`h⁻¹ (Φ₀ e² + Φ₁ e³)` and the spinor `α_Φ u₀`, both evaluated at `(w(y), z(y) / h)`, where
`w = baseCoord e` and `z = normalCoord e` are the frame coordinates. So the normal profile over the
base point `w(y)` is the plane field `Φ (w(y), ·)` dilated to size `h`, and its connection
components carry the factor `h⁻¹` of a one-form under this dilation: pointwise, the connection has
norm `|h|⁻¹ √(Φ₀² + Φ₁²)` and the spinor `|α_Φ| |u₀|`
(`TauCeti.SeibergWitten.norm_scaledFamilyConnection`,
`TauCeti.SeibergWitten.norm_scaledFamilySpinor`). Blowing this pair up by `h`
about `0` gives the pullback of the family `(w, z) ↦ Φ (h w, z)` to the unit scale, whose base
coupling is `h` times that of `Φ`. Let `P = pairedBaseCoupling (D_w Φ) = ∂_s Φ + J ∂_t Φ` at
`(w(y), z(y) / h)`, and let `x = Φ (w(y), ·)` be the slice of the family over the base point of `y`.

* The Dirac operator of the pair at scale `h` is `h⁻¹` times the flat Dirac operator of the
  base-independent pullback of `x` at `y / h`, plus `2 (P₂ + i P₃) c(e₀) u₀`
  (`TauCeti.SeibergWitten.flatDirac_scaledFamily_eq_add`).
* The curvature side `h² (F + ⋆F) + q(ψ) / 2` of the large-parameter curvature equation at
  `r = 1 / (2 h²)` (`TauCeti.SeibergWitten.scaledFamilyCurvature`) is the flat curvature side of
  the base-independent pullback of `x` at `y / h`, minus `h P₀` along `e₀ ∧ e₂` and `h P₁` along
  `e₀ ∧ e₃`
  (`TauCeti.SeibergWitten.scaledFamilyCurvature_eq`,
  `TauCeti.SeibergWitten.inner_scaledFamilyCurvature_zero_one` and its companions).

In Taubes's section the Dirac row is `h D ψ`, and the curvature row is a constant multiple of
`h² (F + ⋆F) + q(ψ) / 2 - ω / 8`. When the slice `x` is a plane vortex, the frozen terms vanish,
and the normalized rows `h⁻¹ (h D ψ)` and `h⁻¹ (h² (F + ⋆F) + q(ψ) / 2 - ω / 8)` are exactly
`2 (P₂ + i P₃) c(e₀) u₀` and `-P₀`, `-P₁` along `e₀ ∧ e₂`, `e₀ ∧ e₃`: the unit-scale defect of the
moving family, at every scale `h`. In particular the pair at scale `h` solves the large-parameter
Seiberg–Witten equations `D_b ψ = 0`, `F + ⋆F = (r / 4) ω - q(√r ψ)` at `y` exactly when `P`
vanishes there
(`TauCeti.SeibergWitten.`
`flatDirac_scaledFamily_eq_zero_and_add_hodgeStar_eq_iff_pairedBaseCoupling_eq_zero`).

**Moving normalized vortices.** For the family `Φ (w, z) = y_{σ w} (z)` of normalized plane
vortices with divisor coordinates `σ w` (`TauCeti.Vortex.normalizedVortex`), the base coupling over
a base point `w` is the kernel field with divisor coordinates `2 ∂bar σ (w)` up to terms
`L²`-orthogonal to the kernel of the gauge-fixed operator
(`TauCeti.SeibergWitten.integral_inner_pairedBaseCoupling_fderiv_normalizedVortex`). Hence, at
every scale `h ≠ 0`, the pair at scale `h` can solve the large-parameter equations along the whole
normal plane over `w` only if `∂_s σ + i ∂_t σ = 0` there (for differentiable `σ`, the
Cauchy–Riemann equation)
(`TauCeti.SeibergWitten.fderiv_one_add_I_smul_fderiv_I_eq_zero_of_scaledFamily_normalizedVortex`):
Taubes's leading slow equation `∂bar σ = 0` is the same at every scale.

**Rescaled norms.** The pair at scale `h` is the normal model of `Φ`
(`TauCeti.SeibergWitten.familyNormalModelConnection`,
`TauCeti.SeibergWitten.familyNormalModelSpinor`) read through the normal dilation by `h⁻¹` along
the normal plane `span {e₂, e₃}`, which sends `y` to the point with frame coordinates
`(w(y), z(y) / h)`, with the factor `h⁻¹` on the connection
(`TauCeti.SeibergWitten.scaledFamilyConnection_eq_smul_comp_normalDilation`,
`TauCeti.SeibergWitten.scaledFamilySpinor_eq_comp_normalDilation`). Hence, for `0 < h ≤ 1`, its
rescaled norm `E_(r,s)` (`TauCeti.SeibergWitten.rescaledFieldNormSq`) is at most `h²`, the area
factor of the normal plane, times the unit-scale norm of the normal model, and at least `h²` times
the rescaled norm of the normal model
(`TauCeti.SeibergWitten.rescaledFieldNormSq_scaledFamily_le`,
`TauCeti.SeibergWitten.sq_mul_rescaledFieldNormSq_le_rescaledFieldNormSq_scaledFamily`).

**The pair varies on the scale `h`.** The vortex coordinates `y ↦ (w(y), z(y) / h)` are linear of
norm at most `h⁻¹` when `h ≤ 1`: they dilate only the normal plane. The pair at scale `h` is a
fixed linear map of `Φ` read through them, times `h⁻¹` for the connection, the factor of a one-form
under the dilation. So a derivative of order `i` costs at most `h⁻ⁱ`, and if `Φ` has derivatives
bounded by `B` through order `k`, then `h^(i+1) ‖Dⁱ b‖` and `hⁱ ‖Dⁱ χ‖` are bounded by a constant
times `B`, independent of `h`
(`TauCeti.SeibergWitten.exists_pow_succ_mul_norm_iteratedFDeriv_scaledFamilyConnection_le`,
`TauCeti.SeibergWitten.exists_pow_mul_norm_iteratedFDeriv_scaledFamilySpinor_le`, and both with one
constant, `TauCeti.SeibergWitten.exists_pow_mul_norm_iteratedFDeriv_scaledFamily_le`). The bound
fails for `h > 1`, where the base derivatives are not absorbed by the weights `hⁱ`.

## Main definitions

* `TauCeti.SeibergWitten.scaledFamilyConnection`, `TauCeti.SeibergWitten.scaledFamilySpinor`: the
  pair of a moving family of plane fields at scale `h`.
* `TauCeti.SeibergWitten.scaledFamilyCurvature`: the curvature side `h² (F + ⋆F) + q(ψ) / 2` of
  that pair.
* `TauCeti.SeibergWitten.scaledPairedConnection`: the connection at scale `h` of a paired family,
  the increment carrying a fast correction.

## Main results

* `TauCeti.SeibergWitten.flatDirac_scaledFamily_eq_add`: the Dirac operator of a moving family at
  scale `h`.
* `TauCeti.SeibergWitten.scaledFamilyCurvature_eq`,
  `TauCeti.SeibergWitten.inner_scaledFamilyCurvature_zero_one`,
  `TauCeti.SeibergWitten.inner_scaledFamilyCurvature_zero_two`,
  `TauCeti.SeibergWitten.inner_scaledFamilyCurvature_zero_three`: its curvature side.
* `TauCeti.SeibergWitten.`
  `flatDirac_scaledFamily_eq_zero_and_add_hodgeStar_eq_iff_pairedBaseCoupling_eq_zero`:
  a moving family of vortices at scale `h` solves the large-parameter equations exactly where its
  unit-scale base coupling vanishes.
* `TauCeti.SeibergWitten.fderiv_one_add_I_smul_fderiv_I_eq_zero_of_scaledFamily_normalizedVortex`:
  moving normalized vortices at scale `h` solving the equations over a normal plane have
  `∂bar σ = 0` there.
* `TauCeti.SeibergWitten.rescaledFieldNormSq_scaledFamily_le`,
  `TauCeti.SeibergWitten.sq_mul_rescaledFieldNormSq_le_rescaledFieldNormSq_scaledFamily`: the
  rescaled norm of a moving family at scale `h` against the norms of its normal model.
* `TauCeti.SeibergWitten.contDiff_scaledFamilyConnection`,
  `TauCeti.SeibergWitten.contDiff_scaledFamilySpinor`: the pair at scale `h` of a `Cⁿ` family is
  `Cⁿ`.
* `TauCeti.SeibergWitten.exists_pow_succ_mul_norm_iteratedFDeriv_scaledFamilyConnection_le`,
  `TauCeti.SeibergWitten.exists_pow_mul_norm_iteratedFDeriv_scaledFamilySpinor_le`,
  `TauCeti.SeibergWitten.exists_pow_mul_norm_iteratedFDeriv_scaledFamily_le`: the pair of a family
  with bounded derivatives varies on the scale `h ∈ (0, 1]`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### Moving families at scale `h` -/

section ScaledFamily

variable {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {h : ℝ} {y : V}

variable (e) in
/-- The **connection of a moving family at scale `h`**: for a family `Φ` of plane fields over the
base, the connection at `y` of the pullback of the family `(w, z) ↦ Φ (h w, z)` at `y / h`, times
`h⁻¹`. On a vector `v` it is `h⁻¹ (Φ₀ ⟪e₂, v⟫ + Φ₁ ⟪e₃, v⟫)` evaluated at `(w(y), z(y) / h)`
(`scaledFamilyConnection_apply`): the normal profile `Φ (w(y), ·)` dilated to size `h`, over a base
varying on the unit scale. -/
def scaledFamilyConnection (h : ℝ) (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    V [⋀^Fin 1]→L[ℝ] ℝ :=
  h⁻¹ • familyNormalModelConnection e (fun p ↦ Φ (h • p.1, p.2)) 0 (h⁻¹ • y)

theorem scaledFamilyConnection_def (h : ℝ) (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    scaledFamilyConnection e h Φ y =
      h⁻¹ • familyNormalModelConnection e (fun p ↦ Φ (h • p.1, p.2)) 0 (h⁻¹ • y) :=
  (rfl)

/-- The connection of a moving family at scale `h` on a vector `v`:
`h⁻¹ (Φ₀ ⟪e₂, v⟫ + Φ₁ ⟪e₃, v⟫)` at `(w(y), z(y) / h)`. -/
@[simp]
theorem scaledFamilyConnection_apply (h : ℝ) (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y v : V) :
    scaledFamilyConnection e h Φ y (fun _ ↦ v) =
      h⁻¹ * (Φ (baseCoord e y, h⁻¹ • normalCoord e y) 0 * ⟪e 2, v⟫ +
        Φ (baseCoord e y, h⁻¹ • normalCoord e y) 1 * ⟪e 3, v⟫) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [scaledFamilyConnection_def]
  · simp only [scaledFamilyConnection_def, _root_.smul_apply,
      familyNormalModelConnection_apply, map_smul, smul_smul, mul_inv_cancel₀ hh, one_smul,
      Pi.zero_apply, PiLp.zero_apply, zero_mul, sub_zero, zero_add, smul_eq_mul]

/-- The covector `v ↦ c (a ⟪e₂, v⟫ + b ⟪e₃, v⟫)` has norm `|c| √(a² + b²)`. -/
private theorem norm_ofSubsingletonLIE_innerSL (c a b : ℝ) :
    ‖ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)
        (innerSL ℝ (c • (a • e 2 + b • e 3)))‖ = |c| * √(a ^ 2 + b ^ 2) := by
  have h₂₃ : ⟪e 2, e 3⟫ = 0 := e.orthonormal.inner_eq_zero (by decide)
  have hsq : ‖a • e 2 + b • e 3‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, e.orthonormal.norm_eq_one,
      e.orthonormal.norm_eq_one, real_inner_smul_left, real_inner_smul_right, h₂₃]
    simp
  rw [LinearIsometryEquiv.norm_map, innerSL_apply_norm, norm_smul, Real.norm_eq_abs, ← hsq,
    Real.sqrt_sq (norm_nonneg _)]

/-- The connection of a moving family at scale `h` at `y` is the covector of
`h⁻¹ (Φ₀ e₂ + Φ₁ e₃)`, evaluated at `(w(y), z(y) / h)`. -/
theorem scaledFamilyConnection_eq_ofSubsingletonLIE (y : V) :
    scaledFamilyConnection e h Φ y = ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
      (innerSL ℝ (h⁻¹ • (Φ (baseCoord e y, h⁻¹ • normalCoord e y) 0 • e 2 +
        Φ (baseCoord e y, h⁻¹ • normalCoord e y) 1 • e 3))) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [show v = fun _ ↦ v 0 from funext fun i ↦ by rw [Subsingleton.elim i 0]]
  simp only [scaledFamilyConnection_apply, ContinuousAlternatingMap.ofSubsingletonLIE_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, coe_innerSL_apply, smul_add,
    inner_add_left, real_inner_smul_left]
  ring

/-- **The norm of the connection of a moving family at scale `h`**: at `y` it is
`|h|⁻¹ √(Φ₀² + Φ₁²)`, evaluated at `(w(y), z(y) / h)`. The factor `|h|⁻¹` is that of a one-form
under the dilation of the normal plane by `h⁻¹`. -/
theorem norm_scaledFamilyConnection (y : V) :
    ‖scaledFamilyConnection e h Φ y‖ =
      |h|⁻¹ * √(Φ (baseCoord e y, h⁻¹ • normalCoord e y) 0 ^ 2 +
        Φ (baseCoord e y, h⁻¹ • normalCoord e y) 1 ^ 2) := by
  rw [scaledFamilyConnection_eq_ofSubsingletonLIE, norm_ofSubsingletonLIE_innerSL, abs_inv]

/-- **Blowing up the connection of a moving family at scale `h`.** Pulling the connection at scale
`h` back along `z ↦ h • z` gives the connection of the family `(w, z) ↦ Φ (h w, z)` at the unit
scale. -/
theorem scaledFamilyConnection_blowUp (hh : h ≠ 0) :
    (fun z ↦ h • scaledFamilyConnection e h Φ (h • z)) =
      familyNormalModelConnection e (fun p ↦ Φ (h • p.1, p.2)) 0 := by
  funext z
  rw [scaledFamilyConnection_def, inv_smul_smul₀ hh, smul_inv_smul₀ hh]

variable {Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}

variable (e) in
/-- The **connection at scale `h` of a paired family**: for a family `Η` of paired fields over the
base, the connection at `y` of the paired family `(w, z) ↦ Η (h w, z)` at `y / h`. On a vector `v`
it is `Η₀ ⟪e₀, v⟫ - Η₁ ⟪e₁, v⟫` evaluated at `(w(y), z(y) / h)`
(`scaledPairedConnection_apply`): a connection along the base whose normal profile is dilated to
size `h`. Added as an increment to the pair of a moving family at scale `h`
(`scaledFamilyConnection`), it is the correction `h f₁` of the rescaled fields by the paired family
`f₁ = Η`, written in the physical coordinates. -/
def scaledPairedConnection (h : ℝ) (Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    V [⋀^Fin 1]→L[ℝ] ℝ :=
  familyNormalModelConnection e 0 (fun p ↦ Η (h • p.1, p.2)) (h⁻¹ • y)

theorem scaledPairedConnection_def (h : ℝ) (Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    scaledPairedConnection e h Η y =
      familyNormalModelConnection e 0 (fun p ↦ Η (h • p.1, p.2)) (h⁻¹ • y) :=
  (rfl)

/-- The connection at scale `h ≠ 0` of a paired family on a vector `v`:
`Η₀ ⟪e₀, v⟫ - Η₁ ⟪e₁, v⟫` at `(w(y), z(y) / h)`. -/
@[simp]
theorem scaledPairedConnection_apply (hh : h ≠ 0) (Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4))
    (y v : V) :
    scaledPairedConnection e h Η y (fun _ ↦ v) =
      Η (baseCoord e y, h⁻¹ • normalCoord e y) 0 * ⟪e 0, v⟫ -
        Η (baseCoord e y, h⁻¹ • normalCoord e y) 1 * ⟪e 1, v⟫ := by
  rw [scaledPairedConnection_def, familyNormalModelConnection_apply, map_smul, map_smul,
    smul_inv_smul₀ hh]
  simp

/-- **Blowing up the connection at scale `h` of a paired family.** Pulling it back along
`z ↦ h • z`, as a connection, gives the connection of the paired family `(w, z) ↦ h Η (h w, z)` at
the unit scale. -/
theorem scaledPairedConnection_blowUp (hh : h ≠ 0) :
    (fun z ↦ h • scaledPairedConnection e h Η (h • z)) =
      familyNormalModelConnection e 0 (fun p ↦ h • Η (h • p.1, p.2)) := by
  have hc := familyNormalModelConnection_smul (e := e) h 0 fun p ↦ Η (h • p.1, p.2)
  rw [smul_zero] at hc
  funext z
  rw [scaledPairedConnection_def, inv_smul_smul₀ hh, ← Pi.smul_def, hc, Pi.smul_apply]

/-- The slice of the dilated family over the base point of `y / h` is the slice of `Φ` over the
base point of `y`. -/
private theorem slice_dilate (hh : h ≠ 0) :
    (fun z ↦ Φ (h • baseCoord e (h⁻¹ • y), z)) = fun z ↦ Φ (baseCoord e y, z) := by
  simp only [map_smul, smul_inv_smul₀ hh]

/-- The base coupling of the dilated family over `y / h` is `h` times the base coupling of `Φ` at
`(w(y), z(y) / h)`. -/
private theorem pairedBaseCoupling_dilate (hh : h ≠ 0) :
    pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (h • w, normalCoord e (h⁻¹ • y)))
        (baseCoord e (h⁻¹ • y))) =
      h • pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, h⁻¹ • normalCoord e y)) (baseCoord e y)) := by
  rw [fderiv_comp_smul (f := fun w ↦ Φ (w, normalCoord e (h⁻¹ • y))),
    map_smul (baseCoord e), smul_inv_smul₀ hh, map_smul (normalCoord e), map_smul]

/-- The dilated family is differentiable at the coordinates of `y / h` where `Φ` is
differentiable at `(w(y), z(y) / h)`. -/
private theorem differentiableAt_dilate (hh : h ≠ 0)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, h⁻¹ • normalCoord e y)) :
    DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ Φ (h • p.1, p.2))
      (baseCoord e (h⁻¹ • y), normalCoord e (h⁻¹ • y)) := by
  refine DifferentiableAt.comp (g := Φ) _ ?_ ((differentiableAt_fst.const_smul h).prodMk
    differentiableAt_snd)
  simpa only [map_smul, smul_inv_smul₀ hh] using hΦ

variable [Fact (finrank ℝ V = 4)]

variable (e) in
/-- The **spinor of a moving family at scale `h`**: for a family `Φ` of plane fields over the base,
the spinor at `y` of the pullback of the family `(w, z) ↦ Φ (h w, z)` at `y / h`. For `h ≠ 0` it
is `α_Φ u₀` evaluated at `(w(y), z(y) / h)` (`scaledFamilySpinor_apply`). -/
def scaledFamilySpinor (u₀ : positiveHalfSpinors o ρ) (h : ℝ)
    (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) : positiveHalfSpinors o ρ :=
  familyNormalModelSpinor e u₀ (fun p ↦ Φ (h • p.1, p.2)) 0 (h⁻¹ • y)

theorem scaledFamilySpinor_def (u₀ : positiveHalfSpinors o ρ) (h : ℝ)
    (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    scaledFamilySpinor e u₀ h Φ y =
      familyNormalModelSpinor e u₀ (fun p ↦ Φ (h • p.1, p.2)) 0 (h⁻¹ • y) :=
  (rfl)

/-- The spinor of a moving family at scale `h ≠ 0`: `α_Φ u₀` at `(w(y), z(y) / h)`. -/
@[simp]
theorem scaledFamilySpinor_apply (hh : h ≠ 0) (u₀ : positiveHalfSpinors o ρ)
    (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    scaledFamilySpinor e u₀ h Φ y =
      Vortex.sectionValue (fun z ↦ Φ (baseCoord e y, z)) (h⁻¹ • normalCoord e y) • u₀ := by
  simp only [scaledFamilySpinor_def, familyNormalModelSpinor_apply, map_smul, smul_inv_smul₀ hh,
    Pi.zero_apply]
  rw [← Pi.zero_def, Vortex.sectionValue_zero, zero_smul, add_zero]

/-- **The norm of the spinor of a moving family at scale `h ≠ 0`**: at `y` it is `|α_Φ| |u₀|`,
with the section `α_Φ` of the slice of `Φ` over `w(y)` evaluated at `z(y) / h`. -/
theorem norm_scaledFamilySpinor (hh : h ≠ 0) (u₀ : positiveHalfSpinors o ρ) (y : V) :
    ‖scaledFamilySpinor e u₀ h Φ y‖ =
      ‖Vortex.sectionValue (fun z ↦ Φ (baseCoord e y, z)) (h⁻¹ • normalCoord e y)‖ * ‖u₀‖ := by
  rw [scaledFamilySpinor_apply hh, norm_smul]

/-- **Blowing up the spinor of a moving family at scale `h`.** Pulling the spinor at scale `h`
back along `z ↦ h • z` gives the spinor of the family `(w, z) ↦ Φ (h w, z)` at the unit scale. -/
theorem scaledFamilySpinor_blowUp (hh : h ≠ 0) (u₀ : positiveHalfSpinors o ρ) :
    (fun z ↦ scaledFamilySpinor e u₀ h Φ (h • z)) =
      familyNormalModelSpinor e u₀ (fun p ↦ Φ (h • p.1, p.2)) 0 := by
  funext z
  rw [scaledFamilySpinor_def, inv_smul_smul₀ hh]

/-- `scaledFamilySpinor_blowUp` for the underlying fields into `W`. -/
private theorem scaledFamilySpinor_blowUp_coe (hh : h ≠ 0) (u₀ : positiveHalfSpinors o ρ) :
    (fun z ↦ (scaledFamilySpinor e u₀ h Φ (h • z) : W)) =
      fun z ↦ (familyNormalModelSpinor e u₀ (fun p ↦ Φ (h • p.1, p.2)) 0 z : W) := by
  funext z
  rw [scaledFamilySpinor_def, inv_smul_smul₀ hh]

/-- The flat Dirac operator of a moving family at scale `h` is `h⁻¹` times that of the dilated
family at the unit scale, at `y / h`. -/
theorem flatDirac_scaledFamily (hh : h ≠ 0) (u₀ : positiveHalfSpinors o ρ) :
    flatDirac ρ (scaledFamilyConnection e h Φ) (fun y' ↦ (scaledFamilySpinor e u₀ h Φ y' : W)) y =
      h⁻¹ • flatDirac ρ (familyNormalModelConnection e (fun p ↦ Φ (h • p.1, p.2)) 0)
        (fun y' ↦ (familyNormalModelSpinor e u₀ (fun p ↦ Φ (h • p.1, p.2)) 0 y' : W))
          (h⁻¹ • y) := by
  have h₁ := flatDirac_comp_add_smul (ρ := ρ) 0 h (scaledFamilyConnection e h Φ)
    (fun y' ↦ (scaledFamilySpinor e u₀ h Φ y' : W)) (h⁻¹ • y)
  simp only [zero_add] at h₁
  rw [scaledFamilyConnection_blowUp hh, smul_inv_smul₀ hh] at h₁
  rw [← scaledFamilySpinor_blowUp_coe hh u₀, h₁, inv_smul_smul₀ hh]

variable [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)

include hQ h₀ h₂ hu₀ in
/-- **The Dirac operator of a moving family at scale `h`.** Let `Φ` be a family of plane fields over
the base, differentiable at `(w(y), z(y) / h)`, and `x = Φ (w(y), ·)` its slice over the base point
of `y`. For `h ≠ 0` the flat Dirac operator of the pair at scale `h` at `y` is `h⁻¹` times that of
the base-independent pullback of `x` at `y / h`, plus `2 (P₂ + i P₃) c(e₀) u₀`, where
`P = pairedBaseCoupling (D_w Φ) = ∂_s Φ + J ∂_t Φ` is the base coupling of `Φ` at
`(w(y), z(y) / h)`. The defect term carries no power of `h`. -/
theorem flatDirac_scaledFamily_eq_add (hh : h ≠ 0)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, h⁻¹ • normalCoord e y)) :
    flatDirac ρ (scaledFamilyConnection e h Φ) (fun y' ↦ (scaledFamilySpinor e u₀ h Φ y' : W)) y =
      h⁻¹ • flatDirac ρ (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (fun y' ↦ (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0 y' : W)) (h⁻¹ • y) +
        (2 * ((pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, h⁻¹ • normalCoord e y))
            (baseCoord e y)) 2 : ℂ) + pairedBaseCoupling (fderiv ℝ
              (fun w ↦ Φ (w, h⁻¹ • normalCoord e y)) (baseCoord e y)) 3 * I)) •
          ρ (ι Q (e 0)) u₀ := by
  set P := pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, h⁻¹ • normalCoord e y)) (baseCoord e y))
  have hc : 2 * ((((h • P) 2 : ℝ) : ℂ) + ((h • P) 3 : ℝ) * I) =
      (h : ℂ) * (2 * ((P 2 : ℂ) + P 3 * I)) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [flatDirac_scaledFamily hh u₀,
    flatDirac_familyNormalModel_eq_add hQ h₀ h₂ hu₀ (differentiableAt_dilate hh hΦ),
    slice_dilate hh, pairedBaseCoupling_dilate hh, smul_add, hc, mul_smul, Complex.coe_smul,
    inv_smul_smul₀ hh]

variable (e) in
/-- The **curvature side of a moving family at scale `h`**: `h² (F + ⋆F) + q(ψ) / 2` at `y` for
the pair `(b, ψ)` at scale `h`, where `F = -db` is the curvature of its connection. With
`h² r = 1 / 2` it is `h²` times the curvature side `F + ⋆F + q(√r ψ)` of the large-parameter
curvature equation at parameter `r`. -/
def scaledFamilyCurvature (u₀ : positiveHalfSpinors o ρ) (h : ℝ)
    (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) : ⋀[ℝ]^2 V :=
  h ^ 2 • ((alternatingFormEquiv V 2).symm (-extDeriv (scaledFamilyConnection e h Φ) y) +
      o.hodgeStar hkl
        ((alternatingFormEquiv V 2).symm (-extDeriv (scaledFamilyConnection e h Φ) y))) +
    (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (scaledFamilySpinor e u₀ h Φ y) : ⋀[ℝ]^2 V)

theorem scaledFamilyCurvature_def (u₀ : positiveHalfSpinors o ρ) (h : ℝ)
    (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    scaledFamilyCurvature e hkl u₀ h Φ y =
      h ^ 2 • ((alternatingFormEquiv V 2).symm (-extDeriv (scaledFamilyConnection e h Φ) y) +
          o.hodgeStar hkl
            ((alternatingFormEquiv V 2).symm (-extDeriv (scaledFamilyConnection e h Φ) y))) +
        (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (scaledFamilySpinor e u₀ h Φ y) : ⋀[ℝ]^2 V) :=
  (rfl)

/-- **The curvature side of a moving family at scale `h`.** For `h ≠ 0`, the curvature side
`h² (F + ⋆F) + q(ψ) / 2` of the pair at scale `h` at `y` is the flat curvature side of the dilated
family `(w, z) ↦ Φ (h w, z)` at `y / h`. -/
theorem scaledFamilyCurvature_eq (hh : h ≠ 0) (u₀ : positiveHalfSpinors o ρ) :
    scaledFamilyCurvature e hkl u₀ h Φ y =
      flatCurvature o ρ hkl (familyNormalModelConnection e (fun p ↦ Φ (h • p.1, p.2)) 0)
        (familyNormalModelSpinor e u₀ (fun p ↦ Φ (h • p.1, p.2)) 0) (h⁻¹ • y) := by
  rw [scaledFamilyCurvature_def]
  have h₁ := flatCurvature_comp_add_smul o ρ hkl 0 h (scaledFamilyConnection e h Φ)
    (scaledFamilySpinor e u₀ h Φ) (h⁻¹ • y)
  simp only [zero_add] at h₁
  rw [scaledFamilyConnection_blowUp hh, scaledFamilySpinor_blowUp hh, smul_smul,
    mul_inv_cancel₀ hh, one_smul] at h₁
  exact h₁.symm

include hQ hkl he h₀ h₂ hρ hu₀

/-- **The curvature side of a moving family at scale `h`, along `e₀ ∧ e₁`.** For `h ≠ 0` and `Φ`
differentiable at `(w(y), z(y) / h)`, the curvature side `h² (F + ⋆F) + q(ψ) / 2` of the pair at
scale `h` pairs with `e₀ ∧ e₁` at `y` as the flat curvature side of the base-independent pullback of
the slice `Φ (w(y), ·)` at `y / h`. -/
theorem inner_scaledFamilyCurvature_zero_one (hh : h ≠ 0) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, h⁻¹ • normalCoord e y)) :
    ⟪scaledFamilyCurvature e hkl u₀ h Φ y, ιMulti ℝ 2 ![e 0, e 1]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) (h⁻¹ • y),
        ιMulti ℝ 2 ![e 0, e 1]⟫ := by
  rw [scaledFamilyCurvature_eq hkl hh u₀,
    inner_flatCurvature_familyNormalModel_zero_one hQ hkl he h₀ h₂ hρ hu₀ hu₀₁
      (differentiableAt_dilate hh hΦ), slice_dilate hh]

/-- **The curvature side of a moving family at scale `h`, along `e₀ ∧ e₂`.** For `h ≠ 0` and `Φ`
differentiable at `(w(y), z(y) / h)`, the curvature side `h² (F + ⋆F) + q(ψ) / 2` of the pair at
scale `h` pairs with `e₀ ∧ e₂` at `y` as the flat curvature side of the base-independent pullback of
the slice `Φ (w(y), ·)` at `y / h`, minus `h P₀`, where `P₀ = ∂_s Φ₀ - ∂_t Φ₁` is the component of
the base coupling `P = pairedBaseCoupling (D_w Φ)` at `(w(y), z(y) / h)`. -/
theorem inner_scaledFamilyCurvature_zero_two (hh : h ≠ 0) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, h⁻¹ • normalCoord e y)) :
    ⟪scaledFamilyCurvature e hkl u₀ h Φ y, ιMulti ℝ 2 ![e 0, e 2]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) (h⁻¹ • y),
        ιMulti ℝ 2 ![e 0, e 2]⟫ -
        h * pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, h⁻¹ • normalCoord e y))
          (baseCoord e y)) 0 := by
  rw [scaledFamilyCurvature_eq hkl hh u₀,
    inner_flatCurvature_familyNormalModel_zero_two hQ hkl he h₀ h₂ hρ hu₀ hu₀₁
      (differentiableAt_dilate hh hΦ), slice_dilate hh, pairedBaseCoupling_dilate hh,
    PiLp.smul_apply, smul_eq_mul]

/-- **The curvature side of a moving family at scale `h`, along `e₀ ∧ e₃`.** For `h ≠ 0` and `Φ`
differentiable at `(w(y), z(y) / h)`, the curvature side `h² (F + ⋆F) + q(ψ) / 2` of the pair at
scale `h` pairs with `e₀ ∧ e₃` at `y` as the flat curvature side of the base-independent pullback of
the slice `Φ (w(y), ·)` at `y / h`, minus `h P₁`, where `P₁ = ∂_s Φ₁ + ∂_t Φ₀` is the component of
the base coupling `P = pairedBaseCoupling (D_w Φ)` at `(w(y), z(y) / h)`. -/
theorem inner_scaledFamilyCurvature_zero_three (hh : h ≠ 0) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, h⁻¹ • normalCoord e y)) :
    ⟪scaledFamilyCurvature e hkl u₀ h Φ y, ιMulti ℝ 2 ![e 0, e 3]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) (h⁻¹ • y),
        ιMulti ℝ 2 ![e 0, e 3]⟫ -
        h * pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, h⁻¹ • normalCoord e y))
          (baseCoord e y)) 1 := by
  rw [scaledFamilyCurvature_eq hkl hh u₀,
    inner_flatCurvature_familyNormalModel_zero_three hQ hkl he h₀ h₂ hρ hu₀ hu₀₁
      (differentiableAt_dilate hh hΦ), slice_dilate hh, pairedBaseCoupling_dilate hh,
    PiLp.smul_apply, smul_eq_mul]

/-- **A moving family of plane vortices at scale `h` solves the large-parameter equations exactly
where its unit-scale base coupling vanishes.** Let `h² r = 1 / 2`, and let `Φ` be a family of plane
fields over the base, differentiable at `(w(y), z(y) / h)`, whose slice `Φ (w(y), ·)` solves the
normalized plane vortex equations `∂bar_a α = 0`, `*iF_a = (1 - |α|²) / 8` at `z(y) / h`. Then the
pair `(b, ψ)` at scale `h` solves the large-parameter Seiberg–Witten equations
`D_b ψ = 0`, `F + ⋆F = (r / 4) ω - q(√r ψ)` at `y`, with `F = -db`, exactly when the base coupling
`pairedBaseCoupling (D_w Φ) = ∂_s Φ + J ∂_t Φ` of `Φ` vanishes at `(w(y), z(y) / h)`. -/
theorem flatDirac_scaledFamily_eq_zero_and_add_hodgeStar_eq_iff_pairedBaseCoupling_eq_zero {r : ℝ}
    (hr : h ^ 2 * r = 1 / 2) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, h⁻¹ • normalCoord e y))
    (hx : Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (h⁻¹ • normalCoord e y) = 0) :
    (flatDirac ρ (scaledFamilyConnection e h Φ)
          (fun y' ↦ (scaledFamilySpinor e u₀ h Φ y' : W)) y = 0 ∧
        (alternatingFormEquiv V 2).symm (-extDeriv (scaledFamilyConnection e h Φ) y) +
            o.hodgeStar hkl
              ((alternatingFormEquiv V 2).symm (-extDeriv (scaledFamilyConnection e h Φ) y)) =
          (r / 4) • J.kahlerForm -
            (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • scaledFamilySpinor e u₀ h Φ y) :
              ⋀[ℝ]^2 V)) ↔
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, h⁻¹ • normalCoord e y)) (baseCoord e y)) = 0 := by
  have hh : h ≠ 0 := by
    rintro rfl
    norm_num at hr
  -- Blown up by `h`, the pair at scale `h` is the dilated family at the unit scale.
  have hC := add_hodgeStar_extDeriv_comp_add_smul_eq_iff (o := o) (ρ := ρ) hkl hr J.kahlerForm 0
    (scaledFamilySpinor e u₀ h Φ y) (scaledFamilyConnection e h Φ) 0 (h⁻¹ • y)
  simp only [zero_add] at hC
  rw [scaledFamilyConnection_blowUp hh, smul_zero, sub_zero, sub_zero, smul_smul,
    mul_inv_cancel₀ hh, one_smul] at hC
  rw [← hC, scaledFamilySpinor_def, ← flatCurvature_eq_iff, flatDirac_scaledFamily hh u₀,
    smul_eq_zero, or_iff_right (inv_ne_zero hh),
    flatDirac_eq_zero_and_flatCurvature_eq_iff_pairedBaseCoupling_eq_zero hQ hkl he h₀ h₂ hρ hu₀
      hW hu₀₁ (differentiableAt_dilate hh hΦ) (by rwa [slice_dilate hh, map_smul]),
    pairedBaseCoupling_dilate hh, smul_eq_zero, or_iff_right hh]

/-- **Moving normalized vortices at scale `h` solve the equations over a normal plane only where
`∂bar σ = 0`.** Let `σ : ℂ → ℂᵐ` describe a moving divisor and consider the
family `Φ (w', z) = y_{σ w'} (z)` of normalized plane vortices with divisor coordinates `σ w'`
(`TauCeti.Vortex.normalizedVortex`). If, for some `r` with `h² r = 1 / 2`, the pair at scale `h`
solves the large-parameter Seiberg–Witten equations `D_b ψ = 0`, `F + ⋆F = (r / 4) ω - q(√r ψ)` at
every point `y` of the normal plane over `w`, then `∂_s σ + i ∂_t σ = 0` there. This is the
Cauchy–Riemann equation when `σ` is real differentiable at `w`. Otherwise the identity holds
by the zero convention for `fderiv`. -/
theorem fderiv_one_add_I_smul_fderiv_I_eq_zero_of_scaledFamily_normalizedVortex {m : ℕ}
    {σ : ℂ → Fin m → ℂ} {w : ℂ} {r : ℝ}
    (hr : h ^ 2 * r = 1 / 2) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hsol : ∀ y : V, baseCoord e y = w →
      flatDirac ρ (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
          (fun y' ↦ (scaledFamilySpinor e u₀ h (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) y' :
            W)) y = 0 ∧
        (alternatingFormEquiv V 2).symm (-extDeriv
              (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) y) +
            o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv
              (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) y)) =
          (r / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) •
            scaledFamilySpinor e u₀ h (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) y) :
              ⋀[ℝ]^2 V)) :
    fderiv ℝ σ w 1 + I • fderiv ℝ σ w I = 0 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact Subsingleton.elim _ _
  by_cases hσ : ¬ DifferentiableAt ℝ σ w
  · simp [fderiv_zero_of_not_differentiableAt hσ]
  push Not at hσ
  have hh : h ≠ 0 := by
    rintro rfl
    norm_num at hr
  -- Over every point `z` of the normal plane the unit-scale base coupling vanishes.
  have hP (z : ℂ) :
      pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w) = 0 := by
    set y := (baseNormalCoordHomeomorph e).symm (w, h • z)
    have hy : baseNormalCoordHomeomorph e y = (w, h • z) := Homeomorph.apply_symm_apply _ _
    rw [baseNormalCoordHomeomorph_apply, Prod.mk.injEq] at hy
    have hz : h⁻¹ • normalCoord e y = z := by rw [hy.2, inv_smul_smul₀ hh]
    have hΦ : DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (baseCoord e y, h⁻¹ • normalCoord e y) := by
      rw [hy.1, hz]
      exact Vortex.differentiableAt_normalizedVortex_comp hσ
    have := (flatDirac_scaledFamily_eq_zero_and_add_hodgeStar_eq_iff_pairedBaseCoupling_eq_zero hQ
      hkl he h₀ h₂ hρ hu₀ hr hW hu₀₁ hΦ
        (Vortex.equation_normalizedVortex hm (σ (baseCoord e y)) _)).1 (hsol y hy.1)
    rwa [hy.1, hz] at this
  refine (forall_integral_inner_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff hσ).1
    fun κ _ ↦ ?_
  simp [hP]

end ScaledFamily

/-! ### Moving families in the rescaled normal coordinate and their rescaled norms -/

section RescaledNorm

variable {h : ℝ}

/-- **The connection of a moving family at scale `h` in the rescaled normal coordinate.** It is
`h⁻¹` times the connection of the normal model of the family, read through the normal dilation by
`h⁻¹` along the normal plane `span {e₂, e₃}`, which sends `y` to the point with frame coordinates
`(w(y), z(y) / h)`. -/
theorem scaledFamilyConnection_eq_smul_comp_normalDilation [FiniteDimensional ℝ V] (h : ℝ)
    (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    scaledFamilyConnection e h Φ y = h⁻¹ • familyNormalModelConnection e Φ 0
      ((Submodule.span ℝ {e 2, e 3}).normalDilation h⁻¹ y) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [show v = fun _ ↦ v 0 from funext fun i ↦ congrArg v (Subsingleton.elim i 0)]
  simp only [scaledFamilyConnection_apply, _root_.smul_apply,
    familyNormalModelConnection_apply, baseCoord_normalDilation, normalCoord_normalDilation,
    Pi.zero_apply, PiLp.zero_apply, zero_mul, sub_zero, zero_add, smul_eq_mul]

variable [Fact (finrank ℝ V = 4)]

/-- **The spinor of a moving family at scale `h` in the rescaled normal coordinate.** For `h ≠ 0`
it is the spinor of the normal model of the family, read through the normal dilation by `h⁻¹`
along the normal plane `span {e₂, e₃}`. -/
theorem scaledFamilySpinor_eq_comp_normalDilation (hh : h ≠ 0) (u₀ : positiveHalfSpinors o ρ)
    (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    scaledFamilySpinor e u₀ h Φ y = familyNormalModelSpinor e u₀ Φ 0
      ((Submodule.span ℝ {e 2, e 3}).normalDilation h⁻¹ y) := by
  simp only [scaledFamilySpinor_apply hh, familyNormalModelSpinor_apply, baseCoord_normalDilation,
    normalCoord_normalDilation, Pi.zero_apply]
  rw [← Pi.zero_def, Vortex.sectionValue_zero, zero_smul, add_zero]

variable [MeasurableSpace V] [BorelSpace V]

/-- **The rescaled norm of a moving family at scale `h`.** For `0 < h ≤ 1`, the pair of a moving
family `Φ` at scale `h`, which varies on the scale `h` in the normal plane and on the unit scale
along the base, has rescaled norm at most `h²`, the area factor of the normal plane, times the
unit-scale norm `∑_{j ≤ s} (‖Dʲ b‖₂² + ‖Dʲ ζ‖₂² / 4)` of the normal model `(b, ζ)` of `Φ`:
`‖(b_h, ζ_h)‖_(E_(r,s))² ≤ h² ‖(b, ζ)‖²`. -/
theorem rescaledFieldNormSq_scaledFamily_le (s : ℕ) (hh : 0 < h) (hh₁ : h ≤ 1)
    (u₀ : positiveHalfSpinors o ρ) (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    rescaledFieldNormSq s h (scaledFamilyConnection e h Φ) (scaledFamilySpinor e u₀ h Φ) ≤
      h ^ 2 * rescaledFieldNormSq s 1 (familyNormalModelConnection e Φ 0)
        (familyNormalModelSpinor e u₀ Φ 0) := by
  have := rescaledFieldNormSq_comp_normalDilation_inv_le (Submodule.span ℝ {e 2, e 3}) s hh hh₁
    (familyNormalModelConnection e Φ 0) (familyNormalModelSpinor e u₀ Φ 0)
  rwa [finrank_span_normal, ← funext (scaledFamilyConnection_eq_smul_comp_normalDilation h Φ),
    Function.comp_def, ← funext (scaledFamilySpinor_eq_comp_normalDilation hh.ne' u₀ Φ)] at this

/-- **The rescaled norm of a moving family at scale `h`, from below.** For `0 < h ≤ 1`, the
normal model `(b, ζ)` of `Φ`, measured at the scale `h`, controls the pair of `Φ` at scale `h`
from below: `h² ‖(b, ζ)‖_(E_(r,s))² ≤ ‖(b_h, ζ_h)‖_(E_(r,s))²`. -/
theorem sq_mul_rescaledFieldNormSq_le_rescaledFieldNormSq_scaledFamily (s : ℕ) (hh : 0 < h)
    (hh₁ : h ≤ 1) (u₀ : positiveHalfSpinors o ρ) (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    h ^ 2 * rescaledFieldNormSq s h (familyNormalModelConnection e Φ 0)
        (familyNormalModelSpinor e u₀ Φ 0) ≤
      rescaledFieldNormSq s h (scaledFamilyConnection e h Φ) (scaledFamilySpinor e u₀ h Φ) := by
  have := pow_mul_rescaledFieldNormSq_le_rescaledFieldNormSq_comp_normalDilation_inv
    (Submodule.span ℝ {e 2, e 3}) s hh hh₁ (familyNormalModelConnection e Φ 0)
    (familyNormalModelSpinor e u₀ Φ 0)
  rwa [finrank_span_normal, ← funext (scaledFamilyConnection_eq_smul_comp_normalDilation h Φ),
    Function.comp_def, ← funext (scaledFamilySpinor_eq_comp_normalDilation hh.ne' u₀ Φ)] at this

end RescaledNorm

/-! ### The pair at scale `h` through the vortex coordinates -/

variable (e)

section Coordinates

/-- The vortex coordinates `y ↦ (w(y), z(y) / h)` of the pair at scale `h`. -/
private def scaledCoord (h : ℝ) : V →L[ℝ] ℂ × ℂ :=
  (baseCoord e).prod (h⁻¹ • normalCoord e)

private theorem scaledCoord_apply (h : ℝ) (y : V) :
    scaledCoord e h y = (baseCoord e y, h⁻¹ • normalCoord e y) :=
  (rfl)

/-- For `0 < h ≤ 1` the vortex coordinates at scale `h` have norm at most `h⁻¹`: the normal
coordinate is dilated by `h⁻¹` and the base coordinate is not. -/
private theorem norm_scaledCoord_le {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) :
    ‖scaledCoord e h‖ ≤ h⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hh.le) fun y ↦ ?_
  rw [scaledCoord_apply, Prod.norm_def, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
  exact max_le ((norm_baseCoord_le y).trans
      (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hh).2 hh₁)))
    (mul_le_mul_of_nonneg_left (norm_normalCoord_le y) (inv_nonneg.2 hh.le))

/-- The covector `x₀ ⟪e₂, ·⟫ + x₁ ⟪e₃, ·⟫` of the connection coefficients of a plane field value
`x`, as a one-form. -/
private def connectionL : EuclideanSpace ℝ (Fin 4) →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1) :
      (V →L[ℝ] ℝ) ≃L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ) : (V →L[ℝ] ℝ) →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ).comp
    ((EuclideanSpace.proj (0 : Fin 4)).smulRight (innerSL ℝ (e 2)) +
      (EuclideanSpace.proj (1 : Fin 4)).smulRight (innerSL ℝ (e 3)))

/-- The connection of the pair at scale `h` is `h⁻¹` times the covector of the connection
coefficients of `Φ`, read in the vortex coordinates. -/
private theorem scaledFamilyConnection_eq_comp (h : ℝ) (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    scaledFamilyConnection e h Φ = (h⁻¹ • connectionL e) ∘ Φ ∘ scaledCoord e h := by
  funext y
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [show v = fun _ ↦ v 0 from funext fun i ↦ by rw [Subsingleton.elim i 0]]
  simp [connectionL, scaledCoord_apply, mul_add]

variable [Fact (finrank ℝ V = 4)]

/-- The spinor `α u₀ = 2 (x₂ + i x₃) u₀` of the section of a plane field value `x`. -/
private def spinorL (u₀ : positiveHalfSpinors o ρ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] positiveHalfSpinors o ρ :=
  ContinuousLinearMap.smulRight ((2 : ℝ) • ((EuclideanSpace.proj (2 : Fin 4)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (3 : Fin 4)).smulRight I) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) u₀

/-- The spinor of the pair at scale `h ≠ 0` is the spinor of the section of `Φ`, read in the
vortex coordinates. -/
private theorem scaledFamilySpinor_eq_comp {h : ℝ} (hh : h ≠ 0) (u₀ : positiveHalfSpinors o ρ)
    (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    scaledFamilySpinor e u₀ h Φ = spinorL u₀ ∘ Φ ∘ scaledCoord e h := by
  funext y
  rw [scaledFamilySpinor_apply hh]
  simp [spinorL, scaledCoord_apply, Vortex.sectionValue_apply, mul_add]

end Coordinates

/-! ### Derivative bounds at scale `h` -/

section Bounds

/-- A family with bounded derivatives, read through a linear map `L` in the vortex coordinates
at scale `h ∈ (0, 1]`, has its `i`-th derivative bounded by `‖L‖ B h⁻ⁱ`. -/
private theorem norm_iteratedFDeriv_comp_scaledCoord_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] G) {k : ℕ} {B h : ℝ} (hh : 0 < h)
    (hh₁ : h ≤ 1) {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hΦ : ContDiff ℝ k Φ)
    (hB : ∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i Φ p‖ ≤ B) {i : ℕ} (hi : i ≤ k) (y : V) :
    h ^ i * ‖iteratedFDeriv ℝ i (L ∘ Φ ∘ scaledCoord e h) y‖ ≤ ‖L‖ * B := by
  have hik : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast hi
  have hLΦ : ContDiff ℝ k (L ∘ Φ) := L.contDiff.comp hΦ
  have h₁ := (scaledCoord e h).norm_iteratedFDeriv_comp_right_le hLΦ y hik
  have h₂ := L.norm_iteratedFDeriv_comp_left (hΦ.contDiffAt (x := scaledCoord e h y)) hik
  have hA : h * ‖scaledCoord e h‖ ≤ 1 := by
    calc h * ‖scaledCoord e h‖ ≤ h * h⁻¹ := by gcongr; exact norm_scaledCoord_le e hh hh₁
      _ = 1 := mul_inv_cancel₀ hh.ne'
  have hAi : h ^ i * ‖scaledCoord e h‖ ^ i ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hA
  have hLB : ‖L‖ * ‖iteratedFDeriv ℝ i Φ (scaledCoord e h y)‖ ≤ ‖L‖ * B :=
    mul_le_mul_of_nonneg_left (hB i hi _) (norm_nonneg _)
  calc h ^ i * ‖iteratedFDeriv ℝ i (L ∘ Φ ∘ scaledCoord e h) y‖
      ≤ h ^ i * (‖L‖ * ‖iteratedFDeriv ℝ i Φ (scaledCoord e h y)‖ * ‖scaledCoord e h‖ ^ i) := by
        gcongr
        exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = (h ^ i * ‖scaledCoord e h‖ ^ i) *
          (‖L‖ * ‖iteratedFDeriv ℝ i Φ (scaledCoord e h y)‖) := by ring
    _ ≤ 1 * (‖L‖ * B) := mul_le_mul hAi hLB (by positivity) zero_le_one
    _ = ‖L‖ * B := one_mul _

/-- The connection of the pair at scale `h` of a `Cⁿ` family is `Cⁿ`. -/
theorem contDiff_scaledFamilyConnection {n : WithTop ℕ∞} {h : ℝ}
    {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hΦ : ContDiff ℝ n Φ) :
    ContDiff ℝ n (scaledFamilyConnection e h Φ) := by
  rw [scaledFamilyConnection_eq_comp]
  exact (h⁻¹ • connectionL e).contDiff.comp (hΦ.comp (scaledCoord e h).contDiff)

/-- **The connection of a moving family varies on the scale `h`.** If a family `Φ` of plane fields
over the base has derivatives bounded by `B` through order `k`, then for `0 < h ≤ 1` the
connection `b` of the pair at scale `h` satisfies `h^(i+1) ‖Dⁱ b‖ ≤ M` for `i ≤ k`, with `M`
depending only on `B` (and the frame), not on `h` or `Φ`. The normal derivatives cost `h⁻¹` each,
the base derivatives nothing, and the connection carries the factor `h⁻¹` of a one-form. -/
theorem exists_pow_succ_mul_norm_iteratedFDeriv_scaledFamilyConnection_le (k : ℕ) (B : ℝ) :
    ∃ M, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ k Φ →
      (∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i Φ p‖ ≤ B) →
      ∀ i ≤ k, ∀ y, h ^ (i + 1) * ‖iteratedFDeriv ℝ i (scaledFamilyConnection e h Φ) y‖ ≤ M := by
  refine ⟨‖connectionL e‖ * B, fun h hh hh₁ Φ hΦ hB i hi y ↦ ?_⟩
  have := norm_iteratedFDeriv_comp_scaledCoord_le e (h⁻¹ • connectionL e) hh hh₁ hΦ hB hi y
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le] at this
  rw [scaledFamilyConnection_eq_comp, pow_succ, mul_comm (h ^ i) h, mul_assoc]
  calc _ ≤ h * (h⁻¹ * ‖connectionL e‖ * B) := mul_le_mul_of_nonneg_left this hh.le
    _ = ‖connectionL e‖ * B := by field_simp

variable [Fact (finrank ℝ V = 4)]

/-- The spinor of the pair at scale `h ≠ 0` of a `Cⁿ` family is `Cⁿ`. -/
theorem contDiff_scaledFamilySpinor {n : WithTop ℕ∞} {h : ℝ} (hh : h ≠ 0)
    (u₀ : positiveHalfSpinors o ρ) {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hΦ : ContDiff ℝ n Φ) : ContDiff ℝ n (scaledFamilySpinor e u₀ h Φ) := by
  rw [scaledFamilySpinor_eq_comp e hh]
  exact (spinorL u₀).contDiff.comp (hΦ.comp (scaledCoord e h).contDiff)

/-- **The spinor of a moving family varies on the scale `h`.** If a family `Φ` of plane fields over
the base has derivatives bounded by `B` through order `k`, then for `0 < h ≤ 1` the spinor `χ` of
the pair at scale `h` satisfies `hⁱ ‖Dⁱ χ‖ ≤ M` for `i ≤ k`, with `M` depending only on `B` and
`u₀`, not on `h` or `Φ`. -/
theorem exists_pow_mul_norm_iteratedFDeriv_scaledFamilySpinor_le (u₀ : positiveHalfSpinors o ρ)
    (k : ℕ) (B : ℝ) :
    ∃ M, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ k Φ →
      (∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i Φ p‖ ≤ B) →
      ∀ i ≤ k, ∀ y, h ^ i * ‖iteratedFDeriv ℝ i (scaledFamilySpinor e u₀ h Φ) y‖ ≤ M := by
  refine ⟨‖spinorL u₀‖ * B, fun h hh hh₁ Φ hΦ hB i hi y ↦ ?_⟩
  rw [scaledFamilySpinor_eq_comp e hh.ne']
  exact norm_iteratedFDeriv_comp_scaledCoord_le e (spinorL u₀) hh hh₁ hΦ hB hi y

/-- **The pair of a moving family varies on the scale `h`.** If a family `Φ` of plane fields over
the base has derivatives bounded by `B` through order `k`, then for `0 < h ≤ 1` the pair `(b, χ)`
at scale `h` satisfies `h^(i+1) ‖Dⁱ b‖ ≤ M` and `hⁱ ‖Dⁱ χ‖ ≤ M` for `i ≤ k`, with one constant `M`
depending only on `B`, `u₀` and the frame, not on `h` or `Φ`. -/
theorem exists_pow_mul_norm_iteratedFDeriv_scaledFamily_le (u₀ : positiveHalfSpinors o ρ) (k : ℕ)
    (B : ℝ) :
    ∃ M, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ k Φ →
      (∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i Φ p‖ ≤ B) →
      (∀ i ≤ k, ∀ y, h ^ (i + 1) * ‖iteratedFDeriv ℝ i (scaledFamilyConnection e h Φ) y‖ ≤ M) ∧
        ∀ i ≤ k, ∀ y, h ^ i * ‖iteratedFDeriv ℝ i (scaledFamilySpinor e u₀ h Φ) y‖ ≤ M := by
  obtain ⟨M₁, hM₁⟩ := exists_pow_succ_mul_norm_iteratedFDeriv_scaledFamilyConnection_le e k B
  obtain ⟨M₂, hM₂⟩ := exists_pow_mul_norm_iteratedFDeriv_scaledFamilySpinor_le e u₀ k B
  exact ⟨max M₁ M₂, fun h hh hh₁ Φ hΦ hB ↦
    ⟨fun i hi y ↦ (hM₁ h hh hh₁ Φ hΦ hB i hi y).trans (le_max_left _ _),
      fun i hi y ↦ (hM₂ h hh hh₁ Φ hΦ hB i hi y).trans (le_max_right _ _)⟩⟩

end Bounds

end TauCeti.SeibergWitten
