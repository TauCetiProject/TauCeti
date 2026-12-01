/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.PhysicalScale
public import TauCeti.Analysis.PDE.SeibergWitten.RescaledNorm
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.PulledBackVortex

/-!
# The volume factors of moving families of plane vortices at the physical scale

Near a pseudoholomorphic curve, Taubes's large-parameter Seiberg–Witten fields are modelled, in a
flat chart `V = ℂ_base × ℂ_normal` with frame coordinates `w = baseCoord e` and
`z = normalCoord e`, on families `Φ : ℂ × ℂ → ℝ⁴` of plane fields over the base, placed at the
scale `h = (2r)^(-1/2)` in the normal directions only: the pair at scale `h`
(`TauCeti.SeibergWitten.scaledFamilyConnection`, `TauCeti.SeibergWitten.scaledFamilySpinor`) has
at `y` the connection `h⁻¹ (Φ₀ e² + Φ₁ e³)` and the spinor `α_Φ u₀`, evaluated at the vortex
coordinates `(w(y), z(y) / h)`. This file computes the factors by which `L²` norms and integrals
in the physical coordinate `y` and in the vortex coordinates `(w, z / h)` differ.

**The volume factor.** For `h ≠ 0`, the vortex coordinates carry the volume of `V` to `h²` times
the volume of `ℂ × ℂ`, so `∫_V F(w(y), z(y) / h) dy = h² ∫ F`
(`TauCeti.SeibergWitten.map_baseCoord_inv_smul_normalCoord_volume` and
`TauCeti.SeibergWitten.integral_comp_baseCoord_inv_smul_normalCoord`, beside the frame coordinates'
`TauCeti.SeibergWitten.measurePreserving_baseNormalCoordHomeomorph`). Only the two normal
directions are dilated, so the factor is `h²`, not the `h⁴` of a dilation of all of `V`
(`TauCeti.SeibergWitten.rescaledFieldNormSq_eq_rpow_mul`). For a field of the vortex coordinates
the target norm of order zero is therefore
`‖F(w, z / h)‖_(F_(r,0))² = h² ∫ |F|²`
(`TauCeti.SeibergWitten.rescaledTargetNormSq_one_comp_baseCoord_inv_smul_normalCoord`).

**The pair at scale `h`.** The connection has pointwise norm `|h|⁻¹ √(Φ₀² + Φ₁²)`
(`TauCeti.SeibergWitten.norm_scaledFamilyConnection`), the factor `h⁻¹` of a one-form under the
normal dilation, and the spinor has norm `|α_Φ| |u₀|`
(`TauCeti.SeibergWitten.norm_scaledFamilySpinor`). In the rescaled norm the weight `h²` on the
connection cancels the factor `h⁻²` of its square, so both components see the same volume factor:

`‖(b, ζ)‖_(E_(r,0))² = h² (∫ (Φ₀² + Φ₁²) + |u₀|² ∫ |α_Φ|² / 4)`

(`TauCeti.SeibergWitten.rescaledFieldNormSq_zero_scaledFamily`). For a unit spinor `u₀` this is
`h²` times the integral over `ℂ × ℂ` of the coefficient metric `|b|² + |δα|² / 4` of the plane
vortex equations, the metric for which their gauge-fixed operator is formed.

## Main results

* `TauCeti.SeibergWitten.norm_scaledFamilyConnection`,
  `TauCeti.SeibergWitten.norm_scaledFamilySpinor`: the pointwise norms of the pair at scale `h`.
* `TauCeti.SeibergWitten.rescaledTargetNormSq_one_comp_baseCoord_inv_smul_normalCoord`: the target
  norm of order zero of a field of the vortex coordinates.
* `TauCeti.SeibergWitten.rescaledFieldNormSq_zero_scaledFamily`: the rescaled norm of order zero
  of the pair at scale `h`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open CliffordAlgebra MeasureTheory Module Complex
open scoped RealInnerProductSpace

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {h : ℝ}

/-! ### Pointwise norms -/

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
private theorem scaledFamilyConnection_eq_ofSubsingletonLIE (y : V) :
    scaledFamilyConnection e h Φ y = ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
      (innerSL ℝ (h⁻¹ • (Φ (baseCoord e y, h⁻¹ • normalCoord e y) 0 • e 2 +
        Φ (baseCoord e y, h⁻¹ • normalCoord e y) 1 • e 3))) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [show v = fun _ ↦ v 0 from funext fun i ↦ by rw [Subsingleton.elim i 0]]
  simp
  ring

/-- **The norm of the connection of a moving family at scale `h`**: at `y` it is
`|h|⁻¹ √(Φ₀² + Φ₁²)`, evaluated at `(w(y), z(y) / h)`. The factor `|h|⁻¹` is that of a one-form
under the dilation of the normal plane by `h⁻¹`. -/
theorem norm_scaledFamilyConnection (y : V) :
    ‖scaledFamilyConnection e h Φ y‖ =
      |h|⁻¹ * √(Φ (baseCoord e y, h⁻¹ • normalCoord e y) 0 ^ 2 +
        Φ (baseCoord e y, h⁻¹ • normalCoord e y) 1 ^ 2) := by
  rw [scaledFamilyConnection_eq_ofSubsingletonLIE, norm_ofSubsingletonLIE_innerSL, abs_inv]

section Spinor

variable [Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-- **The norm of the spinor of a moving family at scale `h ≠ 0`**: at `y` it is `|α_Φ| |u₀|`,
with the section `α_Φ` of the slice of `Φ` over `w(y)` evaluated at `z(y) / h`. -/
theorem norm_scaledFamilySpinor (hh : h ≠ 0) (u₀ : positiveHalfSpinors o ρ) (y : V) :
    ‖scaledFamilySpinor e u₀ h Φ y‖ =
      ‖Vortex.sectionValue (fun z ↦ Φ (baseCoord e y, z)) (h⁻¹ • normalCoord e y)‖ * ‖u₀‖ := by
  rw [scaledFamilySpinor_apply hh, norm_smul]

end Spinor

/-! ### Norms of order zero -/

section TargetNorm

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **The target norm of order zero in the vortex coordinates.** For `h ≠ 0` and an almost
everywhere strongly measurable field `F` on `ℂ × ℂ`, the field `y ↦ F(w(y), z(y) / h)` on `V` has
`‖F(w, z / h)‖_(F_(r,0))² = h² ∫ |F|²`: its squared `L²` norm in the physical coordinate is `h²`,
the area element of the dilated normal plane, times that in the vortex coordinates. -/
theorem rescaledTargetNormSq_one_comp_baseCoord_inv_smul_normalCoord {T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] (hh : h ≠ 0) {F : ℂ × ℂ → T}
    (hF : AEStronglyMeasurable F volume) :
    rescaledTargetNormSq 1 h (fun y ↦ F (baseCoord e y, h⁻¹ • normalCoord e y)) =
      h ^ 2 * ∫ p, ‖F p‖ ^ 2 := by
  have hT := hF.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_baseCoord_inv_smul_normalCoord e hh)
  rw [rescaledTargetNormSq_one_eq_integral (y := fun y ↦ F (baseCoord e y, h⁻¹ • normalCoord e y))
      h hT,
    integral_comp_baseCoord_inv_smul_normalCoord e hh (fun p ↦ ‖F p‖ ^ 2), smul_eq_mul]

end TargetNorm

variable [Fact (finrank ℝ V = 4)] [MeasurableSpace V] [BorelSpace V]

attribute [local instance] finiteDimensional_of_finrank_four

/-- **The rescaled norm of order zero of a moving family at scale `h`.** For `h ≠ 0` and an almost
everywhere strongly measurable family `Φ`, the pair at scale `h` has

`‖(b, ζ)‖_(E_(r,0))² = h² (∫ (Φ₀² + Φ₁²) + |u₀|² ∫ |α_Φ|² / 4)`,

the integrals being over `ℂ × ℂ` and `α_Φ (w, z)` the section of the slice `Φ (w, ·)` at `z`. The
weight `h²` of the connection in the rescaled norm cancels the factor `h⁻²` of its square, so for a
unit spinor `u₀` this is `h²` times the integral of the coefficient metric `|b|² + |δα|² / 4` of
the plane vortex equations over the vortex coordinates. -/
theorem rescaledFieldNormSq_zero_scaledFamily (hh : h ≠ 0) (u₀ : positiveHalfSpinors o ρ)
    (hΦ : AEStronglyMeasurable Φ volume) :
    rescaledFieldNormSq 0 h (scaledFamilyConnection e h Φ) (scaledFamilySpinor e u₀ h Φ) =
      h ^ 2 * ((∫ p, (Φ p 0 ^ 2 + Φ p 1 ^ 2)) +
        ‖u₀‖ ^ 2 * (∫ p : ℂ × ℂ, ‖Vortex.sectionValue (fun z ↦ Φ (p.1, z)) p.2‖ ^ 2) / 4) := by
  -- Both components are fields of the vortex coordinates.
  set Fb : ℂ × ℂ → V [⋀^Fin 1]→L[ℝ] ℝ := fun p ↦
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (innerSL ℝ (h⁻¹ • (Φ p 0 • e 2 +
      Φ p 1 • e 3)))
  set Fζ : ℂ × ℂ → positiveHalfSpinors o ρ := fun p ↦
    Vortex.sectionValue (fun z ↦ Φ (p.1, z)) p.2 • u₀
  have hb : scaledFamilyConnection e h Φ = fun y ↦ Fb (baseCoord e y, h⁻¹ • normalCoord e y) :=
    funext scaledFamilyConnection_eq_ofSubsingletonLIE
  have hζ : scaledFamilySpinor e u₀ h Φ = fun y ↦ Fζ (baseCoord e y, h⁻¹ • normalCoord e y) :=
    funext (scaledFamilySpinor_apply hh u₀ Φ)
  have hFb : AEStronglyMeasurable Fb volume := by
    refine Continuous.comp_aestronglyMeasurable (g := fun v : EuclideanSpace ℝ (Fin 4) ↦
      ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
        (innerSL ℝ (h⁻¹ • (v 0 • e 2 + v 1 • e 3)))) ?_ hΦ
    exact (LinearIsometryEquiv.continuous _).comp ((innerSL ℝ).continuous.comp (by fun_prop))
  have hFζ : AEStronglyMeasurable Fζ volume := by
    rw [show Fζ = fun p ↦ (2 * ((Φ p 2 : ℂ) + (Φ p 3 : ℂ) * I)) • u₀ from
      funext fun p ↦ by simp only [Fζ, Vortex.sectionValue_apply]]
    refine Continuous.comp_aestronglyMeasurable (g := fun v : EuclideanSpace ℝ (Fin 4) ↦
      (2 * ((v 2 : ℂ) + (v 3 : ℂ) * I)) • u₀) (by fun_prop) hΦ
  rw [rescaledFieldNormSq_eq_rescaledTargetNormSq, hb, hζ,
    rescaledTargetNormSq_one_comp_baseCoord_inv_smul_normalCoord hh hFb,
    rescaledTargetNormSq_one_comp_baseCoord_inv_smul_normalCoord hh hFζ]
  simp only [Fb, Fζ, norm_ofSubsingletonLIE_innerSL, norm_smul, mul_pow, abs_inv, inv_pow,
    sq_abs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), integral_const_mul,
    integral_mul_const]
  rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hh)]
  ring

end TauCeti.SeibergWitten
