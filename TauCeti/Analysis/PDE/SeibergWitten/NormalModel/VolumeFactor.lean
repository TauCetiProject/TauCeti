/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.PhysicalScale
public import TauCeti.Analysis.PDE.SeibergWitten.RescaledNorm
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.PulledBackVortex
import TauCeti.MeasureTheory.Integral.Exp.Decay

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
(`TauCeti.SeibergWitten.norm_scaledFamilyConnection`, beside its definition), the factor `h⁻¹` of a
one-form under the normal dilation, and the spinor has norm `|α_Φ| |u₀|`
(`TauCeti.SeibergWitten.norm_scaledFamilySpinor`). In the rescaled norm the weight `h²` on the
connection cancels the factor `h⁻²` of its square, so both components see the same volume factor:

`‖(b, ζ)‖_(E_(r,0))² = h² (∫ (Φ₀² + Φ₁²) + |u₀|² ∫ |α_Φ|² / 4)`

(`TauCeti.SeibergWitten.rescaledFieldNormSq_zero_scaledFamily`). For a unit spinor `u₀` this is
`h²` times the integral over `ℂ × ℂ` of the coefficient metric `|b|² + |δα|² / 4` of the plane
vortex equations, the metric for which their gauge-fixed operator is formed.

**Fields over a compact part of the base.** A field on `V` that vanishes unless `w(y)` lies in a
compact set `T` and is at most `K exp (-κ |z(y)|)` over `T`, `κ > 0`, is square-integrable
(`TauCeti.SeibergWitten.memLp_two_of_norm_le_mul_exp_normalCoord`): in the frame coordinates it is
dominated by the indicator of `T` in the base times the integrable `exp (-κ |z|)` in the normal
plane. This is how the decay of plane vortex profiles in the normal direction, over a compact part
of the curve, gives finite `L²` norms.

## Main results

* `TauCeti.SeibergWitten.rescaledTargetNormSq_one_comp_baseCoord_inv_smul_normalCoord`: the target
  norm of order zero of a field of the vortex coordinates.
* `TauCeti.SeibergWitten.rescaledFieldNormSq_zero_scaledFamily`: the rescaled norm of order zero
  of the pair at scale `h`.
* `TauCeti.SeibergWitten.memLp_two_of_norm_le_mul_exp_normalCoord`: fields over a compact part of
  the base decaying in the normal plane are in `L²`.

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

/-- **Fields over a compact part of the base that decay in the normal plane are
square-integrable.** Let `f` be an almost everywhere strongly measurable field on `V` vanishing at
the points whose base coordinate `w(y)` lies outside a compact set `T`, and bounded over `T` by
`K exp (-κ |z(y)|)` in the normal coordinate `z`, for a rate `κ > 0`. Then `f` is in `L²`: in the
frame coordinates it is dominated by the product of `K` times the indicator of `T` in the base and
the integrable `exp (-κ |z|)` in the normal plane. -/
theorem memLp_two_of_norm_le_mul_exp_normalCoord {F : Type*} [NormedAddCommGroup F] {f : V → F}
    (hf : AEStronglyMeasurable f volume) {T : Set ℂ} (hT : IsCompact T) {K κ : ℝ}
    (hκ : 0 < κ) (hfT : ∀ y, baseCoord e y ∉ T → f y = 0)
    (hfK : ∀ y, baseCoord e y ∈ T → ‖f y‖ ≤ K * Real.exp (-(κ * ‖normalCoord e y‖))) :
    MemLp f 2 volume := by
  -- The dominating field on `ℂ × ℂ` and its square.
  set G : ℂ × ℂ → ℝ := fun p ↦ T.indicator (fun _ ↦ |K|) p.1 * Real.exp (-(κ * ‖p.2‖))
  have hGsq (p : ℂ × ℂ) : ‖G p‖ ^ 2 =
      T.indicator (fun _ ↦ K ^ 2) p.1 * Real.exp (-((2 * κ) * ‖p.2‖)) := by
    by_cases hp : p.1 ∈ T
    · simp only [G, Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_abs,
        Real.abs_exp, mul_pow, sq_abs, ← Real.exp_natCast_mul]
      ring_nf
    · simp [G, Set.indicator_of_notMem hp]
  have hGm : AEStronglyMeasurable G volume :=
    ((measurable_const.indicator hT.measurableSet).comp measurable_fst).aestronglyMeasurable.mul
      (by fun_prop)
  have hG : MemLp G 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hGm, Measure.volume_eq_prod]
    simp_rw [hGsq]
    exact Integrable.mul_prod
      ((integrableOn_const hT.measure_lt_top.ne).integrable_indicator hT.measurableSet)
      (TauCeti.integrable_exp_neg_mul_norm volume (by positivity))
  have hGΦ := hG.comp_measurePreserving (measurePreserving_baseNormalCoordHomeomorph e)
  refine hGΦ.of_le hf (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : baseCoord e y ∈ T
  · simp only [Function.comp_apply, baseNormalCoordHomeomorph_apply, G,
      Set.indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_abs, Real.abs_exp]
    exact (hfK y hy).trans (by gcongr; exact le_abs_self K)
  · rw [hfT y hy, norm_zero]
    exact norm_nonneg _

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
  -- The spinor is a field of the vortex coordinates.
  set Fζ : ℂ × ℂ → positiveHalfSpinors o ρ := fun p ↦
    Vortex.sectionValue (fun z ↦ Φ (p.1, z)) p.2 • u₀
  have hζ : scaledFamilySpinor e u₀ h Φ = fun y ↦ Fζ (baseCoord e y, h⁻¹ • normalCoord e y) :=
    funext (scaledFamilySpinor_apply hh u₀ Φ)
  have hFζ : AEStronglyMeasurable Fζ volume := by
    rw [show Fζ = fun p ↦ (2 * ((Φ p 2 : ℂ) + (Φ p 3 : ℂ) * I)) • u₀ from
      funext fun p ↦ by simp only [Fζ, Vortex.sectionValue_apply]]
    refine Continuous.comp_aestronglyMeasurable (g := fun v : EuclideanSpace ℝ (Fin 4) ↦
      (2 * ((v 2 : ℂ) + (v 3 : ℂ) * I)) • u₀) (by fun_prop) hΦ
  -- The connection is a continuous function of `Φ` at the vortex coordinates.
  have hb : AEStronglyMeasurable (scaledFamilyConnection e h Φ) volume := by
    rw [funext (scaledFamilyConnection_eq_ofSubsingletonLIE (e := e) (h := h) (Φ := Φ))]
    refine Continuous.comp_aestronglyMeasurable (g := fun v : EuclideanSpace ℝ (Fin 4) ↦
      ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
        (innerSL ℝ (h⁻¹ • (v 0 • e 2 + v 1 • e 3)))) ?_
      (hΦ.comp_quasiMeasurePreserving (quasiMeasurePreserving_baseCoord_inv_smul_normalCoord e hh))
    exact (LinearIsometryEquiv.continuous _).comp ((innerSL ℝ).continuous.comp (by fun_prop))
  rw [rescaledFieldNormSq_eq_rescaledTargetNormSq, rescaledTargetNormSq_one_eq_integral h hb, hζ,
    rescaledTargetNormSq_one_comp_baseCoord_inv_smul_normalCoord hh hFζ]
  simp_rw [norm_scaledFamilyConnection]
  rw [integral_comp_baseCoord_inv_smul_normalCoord e hh
    (fun p ↦ (|h|⁻¹ * √(Φ p 0 ^ 2 + Φ p 1 ^ 2)) ^ 2)]
  simp only [Fζ, norm_smul, mul_pow, inv_pow, sq_abs,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), integral_const_mul, integral_mul_const,
    smul_eq_mul]
  rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hh)]
  ring

end TauCeti.SeibergWitten
