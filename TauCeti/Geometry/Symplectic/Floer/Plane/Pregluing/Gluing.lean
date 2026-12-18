/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Error
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport

/-!
# Gluing a Floer cylinder to the end of a PSS plane

Let `u` be a solution of the Floer equation on the positive PSS plane `ℂ`, in the real coordinates
`ℝ × ℝ ≃ ℂ`, whose end, read in the end lift `φ(s, t) = exp (2π (s + i t))`, converges
exponentially to a one-periodic orbit `x`, and let `v` be a Floer cylinder breaking off that end at
`x`. Gluing the broken plane `(u, v)` corrects the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, which is `u` up to the height `R - 1` of the end
and the translate `v(s - 2R, t)` beyond `R + 1`, to an actual solution, by the Newton iteration
for the cylindrical metric `ρ |dw|²` of the plane
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`, for the weight
`ρ = TauCeti.Floer.PSSPlane.cylindricalWeight`, which has bounded geometry, and `2 < p < ∞`). Its
inputs must be uniform in `R`:

* **a small defect**: `ρ^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(ℂ, ρ ds dt)` (in the namespace
  `TauCeti.Floer.PSSPlane`,
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`);
* **a bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded independently of `R`
  (`TauCeti.Floer.PSSPlane.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`),
  which this file proves;
* **uniformly bounded right inverses** of the linearized operator
  `D_{w_R} : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` (`TauCeti.SymplecticForm.floerConformalW1pOperator`),
  which is a hypothesis of the conditional theorems below. They exist when the linearized
  operators along `u` and `v` have bounded right inverses on `W^{1,p}`
  (`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`, in the namespace
  `TauCeti.Floer.PSSPlane`, in `TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Linearization`).

The main result,
`TauCeti.Floer.PSSPlane.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, is the
resulting conditional gluing theorem: if `D_{w_R}` has right inverses of norm at most `C₁` for every
large `R`, then for every large `R` some `ξ ∈ W^{1,p}(ℂ)` of norm at most `C' e^{-κ R}` makes
`w_R + ξ` a solution of the Floer equation in jet form, read in the orthonormal frame of the
cylindrical metric, almost everywhere on the plane. Unlike the pair of pants, the plane has no
puncture in the real coordinates, so the iteration applies on the whole plane as it stands. Every
PSS plane is the positive plane for the Hamiltonian `ε H(ε t)`
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the theorem covers the negative plane as
well.

**Classical glued planes.** By elliptic regularity for the Floer equation in the orthonormal frame
(`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_ae_floerConformal`), which needs no
equation for the reference map `w_R`, these weak solutions are classical: for data of class `C^ℓ`,
`1 ≤ ℓ ≤ ∞`, with Hamiltonians of class `C^(ℓ+1)`, the map `w_R + ξ` is of class `C^ℓ` on the
plane, solves the Floer equation at every point, and is within `C'' e^{-κ R}` of `w_R` at every
point, by the bound of the continuous representative of `ξ` by its `W^{1,p}` norm
(`TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`). This is the
plane counterpart of the pair-of-pants theorem
`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`.

**Regular pieces.** When the plane `u` and the cylinder `v` are regular, that is, their linearized
operators on `W^{1,p}` have bounded right inverses, the uniformly bounded right inverses along `w_R`
follow, and with them the classical glued planes, with no hypothesis on the pre-glued planes
(`TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`).
Here the data on the plane are the perturbation of the plane for `H` everywhere, and the family
`J_e` of the end is as regular as `J`, since it is `J` far out on the end.

**The derivative in the end lift.** The derivative in the cylindrical metric and the derivative in
the end lift control each other on the end `s ≥ 0`: the end lift is conformal of scale `λ` with
`1 ≤ λ √ρ ≤ 2π` there (`TauCeti.Floer.PSSPlane.one_le_endLiftScale_mul_sqrt_cylindricalWeight`,
`TauCeti.Floer.PSSPlane.endLiftBandChart_scale_mul_sqrt_cylindricalWeight_le_two_mul_pi`), so
`ρ^(-1/2) ‖∂t w‖ ≤ ‖d(w ∘ φ)‖`
(`norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_realChart_cylindricalEndLift`, in the
namespace `TauCeti.Floer.PSSPlane`), and a derivative bounded by `B` in the metric gives
`‖d(w ∘ φ)‖ ≤ 4π B` (`TauCeti.Floer.PSSPlane.norm_fderiv_comp_realChart_cylindricalEndLift_le`).

**The bound on the derivative.** Below the height `R - 1` the pre-glued plane is `u`, near the pole
included, whose derivative is bounded in the metric by hypothesis. Beyond it, read `w_R` in the end
lift at a point with angular coordinate in `[0, 1)`: there it is the pre-glued map
`TauCeti.Floer.preglue x (u ∘ φ) v R` translated by `R`, whose derivative is bounded independently
of `R` by the convergence of `u ∘ φ` and `v` to `x`
(`TauCeti.Floer.exists_eventually_forall_norm_fderiv_preglue_le`).

## Main results

* `TauCeti.Floer.PSSPlane.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`:
  the `t`-derivative of the pre-glued plane in the cylindrical metric is bounded uniformly in the
  gluing parameter.
* `TauCeti.Floer.PSSPlane.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`:
  given uniformly bounded right inverses of `D_{w_R}` on `W^{1,p}(ℂ)`, the pre-glued plane is
  within `C' e^{-κ R}` of a solution of the Floer equation, for every large `R`.
* `TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`: under the
  same hypotheses and for `C^ℓ` data, for every large `R` a classical `C^ℓ` Floer plane lies within
  `C' e^{-κ R}` of the pre-glued plane at every point.
* `TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`:
  the same conclusion when the plane and the cylinder are regular, without the hypothesis on the
  right inverses along the pre-glued planes.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap Real TauCeti.ConformalSobolev
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal

namespace TauCeti.Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The derivative of the pre-glued plane -/

/-- **The `t`-derivative of the pre-glued plane is bounded uniformly in the gluing parameter.** Let
`u` be differentiable on the plane with derivative at most `B` in the cylindrical metric
`ρ |dw|²`, let `v` be differentiable with derivative at most `B`, of period one in `t`, and let `x`
be a loop of period one with derivative `X`. Suppose that `u ∘ φ` converges to `x` in `C¹` as
`s → ∞`, and `v` to `x` in `C⁰` as `s → -∞`, at an exponential rate, uniformly for `t ∈ [0, 1]`.
Then the `t`-derivative of the pre-glued plane `w_R = preglueEnd x u v R`, measured in the
cylindrical metric, is bounded on the plane by a constant independent of every large gluing
parameter `R`. This is the bound on `ρ^(-1/2) ∂t w` that the Newton iteration
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`) takes. -/
theorem exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le {x X : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ} (hκ : 0 ≤ κ)
    (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1)‖ ≤ B' := by
  -- On the end, `u ∘ φ` is differentiable with derivative at most `4π B`.
  have huφ (ζ : ℝ × ℝ) :
      DifferentiableAt ℝ (u ∘ realChart positive.cylindricalEndLift) ζ ∧
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) ζ‖ ≤ 4 * π * B :=
    ⟨(hu _).comp ζ ((contDiff_realChart positive.contDiff_cylindricalEndLift
      (n := 1)).differentiable one_ne_zero ζ),
      norm_fderiv_comp_realChart_cylindricalEndLift_le (hu _) (huB _)⟩
  obtain ⟨D', hD'⟩ := Floer.exists_eventually_forall_norm_fderiv_preglue_le hx
    (fun ζ _ ↦ (huφ ζ).1) hv hκ (fun ζ _ ↦ (huφ ζ).2) hvB hux hdux hvx
  refine ⟨max B D', ?_⟩
  filter_upwards [hD', eventually_ge_atTop 2] with R hR hR2 z
  rcases lt_or_ge (positive.endCoord (Complex.equivRealProdCLM.symm z)).re (R - 1) with hlt | hge
  · -- Below the neck, the pole included, the pre-glued plane is `u`.
    refine le_max_of_le_left ?_
    rw [(preglueEnd_eventuallyEq_of_lt hlt).fderiv_eq, ← smul_apply]
    refine (le_opNorm _ _).trans ?_
    simpa using huB z
  · -- Beyond it, read `z` in the end lift at a point `ζ` with angular coordinate in `[0, 1)`.
    refine le_max_of_le_right ?_
    have hz : Complex.equivRealProdCLM.symm z ≠ 0 := fun h ↦ by
      rw [h, endCoord_zero, Complex.zero_re] at hge
      linarith
    set ζ := endBandCoord z with hζ
    have hζ1 : ζ.1 = (positive.endCoord (Complex.equivRealProdCLM.symm z)).re := by
      rw [hζ, endBandCoord_apply, endLiftCoord_apply]
    rw [← realChart_positive_endBandCoord hz]
    refine (norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_realChart_cylindricalEndLift _
      (by rw [hζ1]; linarith)).trans ?_
    -- In the end lift the pre-glued plane is the translated pre-glued map of `u ∘ φ` and `v`.
    rw [preglueEnd_comp_realChart hxp hvp (by linarith), fderiv_comp_sub]
    exact hR ζ (by rw [hζ1]; exact hge) (Ico_subset_Icc_self (endBandCoord_mem z).2)

/-! ### Gluing -/

variable [FiniteDimensional ℝ V] {H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {r : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **Gluing a Floer cylinder to the end of a PSS plane, given uniformly bounded right inverses.**
Let `H` be a jointly `C²` Hamiltonian of period one, and let `(J, K_s, K_t)` be Floer data on the
positive PSS plane which, beyond the height `r` of the end lift `φ(s, t) = exp (2π (s + i t))`, are
a continuous family `J_e(t)` of almost complex structures and the perturbation of the plane for
`H`. Let `u` be a `C¹` solution of the Floer equation on the plane, with `u ∘ φ` converging in `C¹`
at the exponential rate `κ > 0` to a one-periodic orbit `x` of `H`, and let `v` be a `C¹` Floer
cylinder for `(J_e, H)`, of period one in `t`, converging to `x` at the same rate as `s → -∞`; let
the derivatives of `u` in the cylindrical metric `ρ |dw|²` and of `v` be bounded. Let `2 < p < ∞`,
and let the data satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`: `J` is bounded, and the
derivatives `J'` of `J` and `G'` of the zeroth-order term `ρ^(-1/2) G` in the target point are
bounded and Lipschitz in the target point, uniformly on the plane. Suppose that for every large `R`
the linearized operator `D_{w_R} : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` along the pre-glued plane
`w_R = preglueEnd x u v R` has a right inverse of norm at most `C₁`. Then for every large `R` there
is `ξ ∈ W^{1,p}(ℂ)` of norm at most `C' e^{-κ R}` such that `w_R + ξ` solves the Floer equation in
jet form, read in the orthonormal frame of the cylindrical metric, almost everywhere on the
plane. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, r < ζ.1 →
      Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
      Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    (hGc : Continuous (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ]
        W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V univ cylindricalWeight p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
          (J z (preglueEnd x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (preglueEnd x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) =
          0 := by
  -- The `t`-derivative of `w_R` in the cylindrical metric is bounded uniformly in `R`, and its
  -- defect is `O(e^{-κ R})`, so the smallness condition of the iteration holds for large `R`.
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le hx
    hxp (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux
    hvx
  obtain ⟨CF, hCF⟩ := exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le
    ω hH hHs hJeq hK hJe hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx hp.le hpt
  set Λ := ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
    (2 * K + M * B' + N)
  have hsmall : ∀ᶠ R in atTop, 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R))) < 1 := by
    have h : Tendsto (fun R ↦ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul CF).const_mul (2 * C₁ ^ 2 * Λ)
    exact h.eventually (gt_mem_nhds one_pos)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨2 * C₁ * CF, ?_⟩
  filter_upwards [hB', hCF, hQ, hsmall, eventually_ge_atTop 1] with R hBR ⟨hFm, hFn⟩
    ⟨Q, hQR, hQn⟩ hsm hR1
  -- The pre-glued plane is continuous, hence measurable for the area measure.
  have hw : AEStronglyMeasurable (preglueEnd x u v R) (areaMeasure univ cylindricalWeight) :=
    (contDiff_preglueEnd (n := 0) (contDiff_zero.2 hxc) hxp (hu.of_le (by norm_num))
      (hv.of_le (by norm_num)) hvp hR1).continuous.aestronglyMeasurable
  have hQ0 : 0 ≤ ‖Q‖ := opNorm_nonneg Q
  have hC₁ : 0 ≤ C₁ := hQ0.trans hQn
  have hΛ : 0 ≤ Λ := by
    have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hBR 0)
    positivity
  obtain ⟨ξ, -, hξn, hξ⟩ := SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add
    hasBoundedGeometry_cylindricalWeight hp hpt hJc.continuousOn hGc.continuousOn
    hJ'c.continuousOn hG'c.continuousOn hw hBR hJC hJ hJ'K hJ'L hG hG'K hG'L (fun z ↦ hKs z _)
    (fun z ↦ hKt z _) hQR hFm
    ((by gcongr : 2 * ‖Q‖ ^ 2 * Λ * _ ≤ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))).trans_lt hsm)
  refine ⟨ξ, hξn.trans ?_, hξ⟩
  calc 2 * ‖Q‖ * _ ≤ 2 * C₁ * (CF * exp (-(κ * R))) := by gcongr
    _ = 2 * C₁ * CF * exp (-(κ * R)) := by ring

/-- Where the structures `J` on the plane are, beyond the height `r` of the end lift, the family
`J_e(t)` of the end, `J_e` is as regular as `J`. -/
theorem contDiff_uncurry_endStructure_of_eq {n : WithTop ℕ∞}
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ n (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)) :
    ContDiff ℝ n (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) := by
  have h : (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) =
      (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) ∘
        fun q : ℝ × V ↦ (realChart positive.cylindricalEndLift (r + 1, q.1), q.2) := by
    ext1 ⟨t, y⟩
    simp [hJeq (r + 1, t) (lt_add_one r)]
  rw [h]
  exact hJ.comp (((contDiff_realChart positive.contDiff_cylindricalEndLift).comp
    (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd)

/-- **The derivatives of the data in the target point are continuous.** For structures `J` of
class `C¹` and Hamiltonians `K_s`, `K_t` of class `C²` on the plane, the derivatives `J'` of `J`
and `G'` of the zeroth-order term `ρ^(-1/2) G` of the Floer section, for the cylindrical weight
`ρ`, in the target point are continuous jointly in the domain and the target point: they are the
derivatives of the `y`-slices of the `C¹` maps `J` and `ρ^(-1/2) G`. -/
theorem continuous_fderiv_structure_and_floerConformalZerothOrder (ω : SymplecticForm V)
    (hJ1 : ContDiff ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y) :
    Continuous (uncurry J') ∧ Continuous (uncurry G') := by
  have hG1 := ω.contDiff_uncurry_floerZerothOrder hJ1 hKs hKt
  refine ⟨(continuous_fderiv_slice_right
    (f := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) hJ1).congr fun q ↦
      (hJ q.1 q.2).fderiv, ?_⟩
  exact (((continuous_cylindricalWeight.comp continuous_fst).sqrt.inv₀ fun q ↦
    (sqrt_pos.2 (isWeight_cylindricalWeight.pos q.1 (mem_univ _))).ne').smul
      (continuous_fderiv_slice_right (f := ω.floerZerothOrder
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt) hG1)).congr fun q ↦
    ((ω.hasFDerivAt_floerConformalZerothOrder cylindricalWeight
      (hG1.contDiffAt.uncurry_left.differentiableAt one_ne_zero).hasFDerivAt).unique (hG q.1 q.2))

/-- **Gluing a Floer cylinder to the end of a PSS plane gives classical Floer planes.** Under the
hypotheses of
`TauCeti.Floer.PSSPlane.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, with
`1 ≤ ℓ ≤ ∞`, let moreover `u` and `v` be of class `C^ℓ`, the Hamiltonian `H` of class
`C^(ℓ+1)`, and on `ℂ × V` the structures `J` of class `C^ℓ` and the Hamiltonians `K_s`, `K_t` of
class `C^(ℓ+1)`; the continuity of `J`, `J_e`, the zeroth-order term and the derivatives `J'`
and `G'`, and the differentiability of `X_{K_s}` and `X_{K_t}`, which that theorem assumes, then
follow. Suppose
that for every large `R` the linearized operator `D_{w_R} : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` along
the pre-glued plane `w_R = preglueEnd x u v R` has a right inverse of norm at most `C₁`. Then for
every large `R` there is a map `w` of class `C^ℓ` on the plane which solves the Floer equation
`∂s w - X_{K_s}(w) + J(w) (∂t w - X_{K_t}(w)) = 0` at every point and lies within `C' e^{-κ R}`
of `w_R` at every point. For smooth data the glued planes are smooth. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd (ω : SymplecticForm V)
    {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : Periodic H 1) (hHs : ContDiff ℝ (ℓ + 1) (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, r < ζ.1 →
      Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
      Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ ℓ u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiff ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    (hKsℓ : ContDiff ℝ (ℓ + 1) (uncurry Ks)) (hKtℓ : ContDiff ℝ (ℓ + 1) (uncurry Kt))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z)) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ]
        W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧
      (∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z = 0) ∧
      ∀ z, ‖w z - preglueEnd x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  have hρ := hasBoundedGeometry_cylindricalWeight
  have hJℓ' := hJℓ.contDiffOn (s := univ ×ˢ univ)
  have hKsℓ' := hKsℓ.contDiffOn (s := univ ×ˢ univ)
  have hKtℓ' := hKtℓ.contDiffOn (s := univ ×ˢ univ)
  -- The continuity hypotheses of the Newton iteration follow from the regularity of the data.
  have hGc : Continuous (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt)) := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact ω.continuousOn_floerConformalZerothOrder hρ.isWeight.continuousOn hρ.isWeight.pos
      (ω.contDiffOn_uncurry_floerZerothOrder isOpen_univ hJℓ' hKsℓ' hKtℓ').continuousOn
  -- So do those on the derivatives `J'` and `G'` in the target point.
  obtain ⟨hJ'c, hG'c⟩ := continuous_fderiv_structure_and_floerConformalZerothOrder ω
    (hJℓ.of_le hℓ') (hKsℓ.of_le (WithTop.coe_le_coe.2 h2)) (hKtℓ.of_le (WithTop.coe_le_coe.2 h2))
    hJ hG
  obtain ⟨C', hC'⟩ := exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add ω hH
    (hHs.of_le (WithTop.coe_le_coe.2 h2)) hJeq hK
    (contDiff_uncurry_endStructure_of_eq hJeq hJℓ).continuous hx hxp (hu.of_le hℓ') huF
    (hv.of_le hℓ') hvp hvF hκ hux hdux hvx hdvx huB hvB hp hpt hJℓ.continuous hGc hJ'c hG'c hJC hJ
    hJ'K hJ'L hG hG'K hG'L (fun z y ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry
      (hKsℓ.of_le (WithTop.coe_le_coe.2 h2)) z y)
    (fun z y ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry
      (hKtℓ.of_le (WithTop.coe_le_coe.2 h2)) z y) hQ
  -- The orbit `x` is as regular as the Hamiltonian, so `w_R` is `C^ℓ`.
  have hxℓ : ContDiff ℝ ℓ x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField hHs hx).of_le le_self_add
  refine ⟨‖continuousValue (V := V) p hρ‖ * C', ?_⟩
  filter_upwards [hC', eventually_ge_atTop 1] with R ⟨ξ, hξn, hξ⟩ hR1
  -- Elliptic regularity: the weak solution `w_R + ξ` is a classical `C^ℓ` solution on the plane.
  obtain ⟨w, hwℓ, hwF, hwn⟩ :=
    SymplecticForm.exists_contDiffOn_floerOperator_eq_zero_norm_sub_le_of_ae_floerConformal hρ hp
      hpt hℓ hJℓ' hKsℓ' hKtℓ' (contDiff_preglueEnd hxℓ hxp hu hv hvp hR1).contDiffOn hξn hξ
  exact ⟨w, contDiffOn_univ.1 hwℓ, fun z ↦ hwF z (mem_univ z),
    fun z ↦ (hwn z).trans_eq (mul_assoc _ _ _).symm⟩


/-- **Gluing a Floer cylinder to the end of a regular PSS plane.** Let `H` be a period-one
Hamiltonian of class `C^(ℓ+1)`, `1 ≤ ℓ ≤ ∞`, and let `J` be a family of almost complex structures
on the positive PSS plane, of class `C^ℓ` jointly in the domain point and the target point, equal
beyond a height `R₁ ≥ 2` of the end lift `φ(s, t) = exp (2π (s + i t))` to a family `J_e(t)` of the
end. Let `u` be a `C^ℓ` solution of the Floer equation on the plane for `J` and the perturbation of
the plane for `H`, with `u ∘ φ` converging in `C¹` at the exponential rate `κ > 0` to a one-periodic
orbit `x` of `H`, and let `v` be a `C^ℓ` Floer cylinder for `(J_e, H)`, of period one in `t`,
converging to `x` at the same rate as `s → -∞`. Let the derivatives of `u` in the cylindrical metric
`ρ |dw|²` and of `v` be bounded, the coefficients of the linearized operators along `u` and `v`
essentially bounded, `2 < p < ∞`, and let the data satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`.

Suppose, instead of uniformly bounded right inverses along the pre-glued planes, that `u` and `v`
are regular: the linearized operators `D_u : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` of the cylindrical metric
and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses. Then for every large `R` there is a
map `w` of class `C^ℓ` on the plane which solves the Floer equation at every point and lies within
`C' e^{-κ R}` of the pre-glued plane `w_R = preglueEnd x u v R` at every point. The right inverses
along `w_R` are those of
`TauCeti.Floer.PSSPlane.exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`.
This is the plane counterpart of the pair-of-pants theorem
`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : Periodic H 1)
    (hHs : ContDiff ℝ (ℓ + 1) (uncurry H)) {R₁ : ℝ} (hR₁ : 2 ≤ R₁)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ ℓ u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiff ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z)
        (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    {Qu : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧
      (∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) w z =
          0) ∧
      ∀ z, ‖w z - preglueEnd x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 := by
    have : (2 : ℕ∞) ≤ ℓ + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ ℓ + 1 := by gcongr
    exact_mod_cast this
  have hJeq' (ζ : ℝ × ℝ) (hζ : R₁ < ζ.1) := hJeq ζ hζ.le
  -- The regular pieces give uniformly bounded right inverses along the pre-glued plane; the end
  -- family `J_e` is as regular as `J`, since it is `J` beyond the height `R₁`.
  obtain ⟨C₁, hQ⟩ := exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd ω
    hH (hHs.of_le h2) ((contDiff_uncurry_endStructure_of_eq hJeq' hJℓ).of_le hℓ')
    (hJℓ.of_le hℓ') hR₁ hJeq hx hxp (hu.of_le hℓ')
    (fun ζ _ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _)) (hv.of_le hℓ') hvp hvF hvBv hκ
    hux hdux hvx hdvx hM hp.le hpt hQu hQv
  exact exists_eventually_exists_floerOperator_eq_zero_preglueEnd ω hℓ hH hHs hJeq'
    (fun _ _ ↦ ⟨rfl, rfl⟩) hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hp hpt hJℓ
    (contDiff_uncurry_perturbation (p := positive) hH hHs 1)
    (contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I) hJC
    hJ hJ'K hJ'L hG hG'K hG'L hQ

end TauCeti.Floer.PSSPlane
