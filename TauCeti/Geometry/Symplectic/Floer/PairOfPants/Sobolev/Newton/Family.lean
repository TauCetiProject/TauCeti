/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Puncture
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# The Newton iteration along a family of approximate solutions on the pair of pants

Gluing on the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, corrects a
family of approximate solutions `w_R` of the Floer equation, indexed by a gluing parameter `R`, to
actual solutions by the Newton iteration for the cylindrical metric `ρ (ds² + dt²)` of `S`
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`, for the
cylindrical weight `ρ = TauCeti.Floer.cylindricalWeight` and `2 < p < ∞`). Its inputs must be
uniform in `R`, for Floer data `(J, K_s^R, K_t^R)` whose Hamiltonians may depend on `R`:

* **a small defect**: `ρ^(-1/2) F_R(w_R)` is `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)`;
* **a bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded on `S` independently
  of `R`;
* **uniformly bounded right inverses** of the linearized operator
  `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`
  (`TauCeti.SymplecticForm.floerConformalW1pOperator`).

Under these hypotheses, for every large `R` some `ξ ∈ W^{1,p}_0(S)` of norm at most `C' e^{-κ R}`
makes `w_R + ξ` a solution of the Floer equation in jet form almost everywhere on `S`. By elliptic
regularity for the Floer equation in the orthonormal frame
(`TauCeti.SymplecticForm.exists_contDiffOn_floerOperator_eq_zero_norm_sub_le_of_ae_floerConformal`),
which needs no equation for the reference map `w_R`, these weak solutions are classical for data of
class `C^ℓ`, `1 ≤ ℓ ≤ ∞`, with Hamiltonians of class `C^(ℓ+1)`, and they lie within `C'' e^{-κ R}`
of `w_R` at every point, by the bound of the continuous representative of `ξ` by its `W^{1,p}`
norm.

The same uniform inputs make the solutions near `w_R` transversal and locally unique, with
constants independent of `R`. There is a radius `r > 0` such that for every large `R` the derivative
of the conformal Floer section around `w_R` (`TauCeti.SymplecticForm.floerConformalSection`) has a
right inverse of norm at most `2 C₁` on the ball of radius `r`, which contains the Newton
correction; and some right inverse `Q` of `D_{w_R}` of norm at most `C₁` parametrizes the solutions
`w_R + ξ` with `‖ξ‖ ≤ r` by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`, every kernel
element of norm at most `r / 2` being attained. These are the single-map statements, in the
namespace `TauCeti.SymplecticForm`,
`exists_rightInverse_fderiv_floerConformalSection_of_finite_compl`,
`one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_finite_compl` and
`exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_finite_compl`, applied to `S`
(`TauCeti.Floer.finite_compl_thricePuncturedSphereReal`), at a radius chosen once for the whole
family.

The pre-glued pair of pants (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing`), also
with a continuation cylinder on its end
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Gluing`), and the map
pre-glued at the recentred output end of the input-exchange family
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Gluing`) are such families.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_exists_norm_le_ae_floerConformal_add`: given uniformly bounded right
  inverses, a family of approximate solutions with a bounded `t`-derivative and an exponentially
  small defect is within `C' e^{-κ R}` of weak solutions.
* `exists_eventually_exists_floerOperator_eq_zero`: for `C^ℓ` data and families, it is within
  `C' e^{-κ R}` of classical `C^ℓ` solutions at every point.
* `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection`: the
  solutions within a fixed radius of `w_R` are transversal zeros, uniformly in `R`.
* `exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq`: near `w_R` the
  solutions form a graph over a ball in `ker D_{w_R}`, uniformly in `R`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near an approximate solution.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer Real ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ → ℝ × ℝ → V → ℝ}

/-- **The Newton iteration along a family of approximate solutions.** Let `w_R`, for `R` in a
neighbourhood of `∞`, be maps continuous on `S` whose `t`-derivatives in the cylindrical metric
`ρ (ds² + dt²)` are bounded on `S` by a constant `B'` independent of `R`, and whose defects
`ρ^(-1/2) F_R(w_R)` for Floer data `(J, K_s^R, K_t^R)`, whose Hamiltonians may depend on `R`, lie
in `Lᵖ(S, ρ ds dt)` with norm at most `CF e^{-κ R}`, `κ > 0`. Let `2 < p < ∞`, and let the data
satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add` uniformly in `R`. Suppose
that for every large `R` the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the
data at `R` has a right inverse of norm at most `C₁`. Then for every large `R` there is
`ξ ∈ W^{1,p}_0(S)` of norm at most `C' e^{-κ R}` such that `w_R + ξ` solves the Floer equation of
the data at `R` in jet form, read in the orthonormal frame of the cylindrical metric, almost
everywhere on `S`. The pre-glued pair of pants is such a
family of approximate solutions, and so is the map pre-glued at the recentred output end of the
input-exchange family. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_add (ω : SymplecticForm V)
    {w : ℝ → ℝ × ℝ → V} {B' CF κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ᶠ R in atTop, ContinuousOn (w R) thricePuncturedSphereReal)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          (J z (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
            (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 := by
  -- The defect is `O(e^{-κ R})` and the `t`-derivative is bounded uniformly in `R`, so the
  -- smallness condition of the iteration holds for large `R`.
  set Λ := ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
    (2 * K + M * max B' 0 + N)
  have hsmall : ∀ᶠ R in atTop, 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R))) < 1 := by
    have h : Tendsto (fun R ↦ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul CF).const_mul (2 * C₁ ^ 2 * Λ)
    exact h.eventually (gt_mem_nhds one_pos)
  refine ⟨2 * C₁ * CF, ?_⟩
  filter_upwards [hw, hwB, hF, hQ, hsmall] with R hwR hBR ⟨hFm, hFn⟩ ⟨Q, hQR, hQn⟩ hsm
  -- A map continuous on `S` is measurable for the area measure on `S`.
  have hwm : AEStronglyMeasurable (w R)
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) :=
    (hwR.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous
  have hQ0 : 0 ≤ ‖Q‖ := opNorm_nonneg Q
  have hC₁ : 0 ≤ C₁ := hQ0.trans hQn
  obtain ⟨ξ, hξn, hξ⟩ := exists_norm_le_ae_floerConformal_add_of_finite_compl
    hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt hJc (hGc R)
    hJ'c (hG'c R) hwm hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R)
    hQR hFm
    ((by gcongr : 2 * ‖Q‖ ^ 2 * Λ * _ ≤ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))).trans_lt hsm)
  refine ⟨ξ, hξn.trans ?_, hξ⟩
  calc 2 * ‖Q‖ * _ ≤ 2 * C₁ * (CF * exp (-(κ * R))) := by gcongr
    _ = 2 * C₁ * CF * exp (-(κ * R)) := by ring

/-- **Classical solutions near a family of approximate solutions.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`, with
`1 ≤ ℓ ≤ ∞`, let moreover the maps `w_R` be of class `C^ℓ` on `S`, and on `S × V` the structures
`J` of class `C^ℓ` and, for every `R`, the Hamiltonians `K_s^R`, `K_t^R` of class `C^(ℓ+1)`. Then
for every large `R` there is a map `w`, of class `C^ℓ` on `S`, which solves the Floer equation
`∂s w - X_{K_s^R}(w) + J(w) (∂t w - X_{K_t^R}(w)) = 0` at every point of `S` and lies within
`C' e^{-κ R}` of `w_R` at every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero (ω : SymplecticForm V) {ℓ : ℕ∞}
    (hℓ : 1 ≤ ℓ) {w : ℝ → ℝ × ℝ → V} {B' CF κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ᶠ R in atTop, ContDiffOn ℝ ℓ (w R) thricePuncturedSphereReal)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKsℓ : ∀ R, ContDiffOn ℝ (ℓ + 1) (uncurry (Ks R)) (thricePuncturedSphereReal ×ˢ univ))
    (hKtℓ : ∀ R, ContDiffOn ℝ (ℓ + 1) (uncurry (Kt R)) (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w' : ℝ × ℝ → V, ContDiffOn ℝ ℓ w' thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) w' z =
          0) ∧
      ∀ z, ‖w' z - w R z‖ ≤ C' * exp (-(κ * R)) := by
  have hρ := hasBoundedGeometry_cylindricalWeight
  -- The continuity hypotheses of the Newton iteration follow from the regularity of the data.
  have hGc (R : ℝ) : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)))
      (thricePuncturedSphereReal ×ˢ univ) :=
    ω.continuousOn_floerConformalZerothOrder hρ.isWeight.continuousOn hρ.isWeight.pos
      (ω.contDiffOn_uncurry_floerZerothOrder hρ.isWeight.isOpen hJℓ (hKsℓ R)
        (hKtℓ R)).continuousOn
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floerConformal_add hκ
    (hw.mono fun _ h ↦ h.continuousOn) hwB hp hpt hF hJℓ.continuousOn hGc hJ'c hG'c hJC hJ hJ'K
    hJ'L hG hG'K hG'L hKs hKt hQ
  refine ⟨‖continuousValue (V := V) p hρ‖ * C', ?_⟩
  filter_upwards [hC', hw] with R ⟨ξ, hξn, hξ⟩ hwR
  -- Elliptic regularity: the weak solution `w_R + ξ` is a classical `C^ℓ` solution on `S`.
  obtain ⟨w', hw'ℓ, hw'F, hw'n⟩ :=
    exists_contDiffOn_floerOperator_eq_zero_norm_sub_le_of_ae_floerConformal hρ hp hpt hℓ hJℓ
      (hKsℓ R) (hKtℓ R) hwR hξn hξ
  exact ⟨w', hw'ℓ, hw'F, fun z ↦ (hw'n z).trans_eq (mul_assoc _ _ _).symm⟩

/-- The radius of the Newton contraction, chosen once for a family: there is `r > 0` with
`2 c Λ r ≤ 1` for every `c ≤ C₁`, where `Λ = ‖e‖ (2 K + M max(B', 0) + N)` with `e` the Sobolev
embedding. -/
private theorem exists_pos_forall_two_mul_mul_le_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (K M N : ℝ≥0)
    (B' C₁ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ≤ C₁,
      2 * c * (‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
        (2 * K + M * max B' 0 + N)) * r ≤ 1 := by
  set Λ := ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
    (2 * K + M * max B' 0 + N)
  refine ⟨1 / (2 * max C₁ 0 * Λ + 1), by positivity, fun c hc ↦ ?_⟩
  calc 2 * c * Λ * (1 / (2 * max C₁ 0 * Λ + 1))
      ≤ 2 * max C₁ 0 * Λ * (1 / (2 * max C₁ 0 * Λ + 1)) := by
        gcongr
        exact hc.trans (le_max_left _ _)
    _ ≤ 1 := by
        rw [mul_one_div]
        exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- **Transversality along a family of approximate solutions.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`, there are `C'`
and `r > 0` such that for every large `R` the following hold, for the conformal Floer section `S_R`
of the data at `R` around `w_R` (`TauCeti.SymplecticForm.floerConformalSection`):

* at every `y ∈ W^{1,p}_0(S)` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right
  inverse of norm at most `2 C₁`, so it is onto;
* some `ξ ∈ W^{1,p}_0(S)` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a solution of the
  Floer equation of the data at `R` in jet form, as in
  `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`.

The solutions `w_R + y` in jet form are the zeros of `y ↦ c_R + S_R(y)`, with `c_R` the defect of
`w_R` (`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`), whose derivative is that of
`S_R`. So the solution given by the Newton iteration is a transversal zero, and so is every zero
within `r` of `0`; the radius `r` and the bound on the right inverses do not depend on `R`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection
    (ω : SymplecticForm V) {w : ℝ → ℝ × ℝ → V} {B' CF κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ᶠ R in atTop, ContinuousOn (w R) thricePuncturedSphereReal)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
            W1p V thricePuncturedSphereReal cylindricalWeight p,
          (fderiv ℝ (ω.floerConformalSection cylindricalWeight
              (continuousValue p hasBoundedGeometry_cylindricalWeight)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)) y).comp
              Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 2 * C₁) ∧
      ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
        ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          (J z (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
            (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 := by
  -- The Newton corrections of norm `O(e^{-κ R})`, and a radius `r` independent of `R`.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floerConformal_add hκ hw hwB hp hpt hF
    hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  obtain ⟨r, hr0, hrΛ⟩ := exists_pos_forall_two_mul_mul_le_one (V := V) p K M N B' C₁
  have hexp := tendsto_const_mul_exp_neg_mul_atTop C' hκ
  refine ⟨C', r, hr0, ?_⟩
  filter_upwards [hC', hQ, hw, hwB, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨ξ, hξn, hξ⟩ ⟨Q, hQR, hQn⟩ hwR hBR hRr
  refine ⟨fun y hy ↦ ?_, ξ, hξn, hξn.trans hRr.le, hξ⟩
  -- `‖y‖ ≤ r` is small against `‖Q‖ ≤ C₁` and the coefficient bounds.
  have hsmall := (mul_le_mul_of_nonneg_left hy (by positivity)).trans (hrΛ ‖Q‖ hQn)
  -- The right inverse `Q` of `D_{w_R}` gives one of the derivative of the section at `y`.
  obtain ⟨Q', hQ', hQ'n⟩ :=
    exists_rightInverse_fderiv_floerConformalSection_of_finite_compl
      hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt hJc
      (hGc R) hJ'c (hG'c R)
      ((hwR.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
        areaMeasure_absolutelyContinuous)
      hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) hQR hsmall
  exact ⟨Q', hQ', hQ'n.trans (by gcongr)⟩

/-- **Near a family of approximate solutions, the solutions form a graph over the kernel.** Under
the hypotheses of `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`,
there is `r > 0` such that for every large `R` the linearized operator `D_{w_R}` of the data at `R`
has a right inverse `Q` of norm at most `C₁` for which the solutions `w_R + ξ` of the Floer equation
of the data at `R` in jet form with `‖ξ‖ ≤ r` are parametrized by their kernel components
`ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. So every solution within `r` of `w_R` whose kernel component
has norm at most `r / 2` is reached from the solution with kernel component `0` by moving its kernel
component in `ker D_{w_R}`: this is the local form of the surjectivity of the gluing map. -/
theorem exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq
    (ω : SymplecticForm V) {w : ℝ → ℝ × ℝ → V} {B' CF κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ᶠ R in atTop, ContinuousOn (w R) thricePuncturedSphereReal)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        (∀ ξ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) →
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                ((η : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal
              cylindricalWeight p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R)
              (Kt R) (w R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal
              cylindricalWeight p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R)
              (Kt R) (w R) η))‖) ∧
        ∀ k : W1p V thricePuncturedSphereReal cylindricalWeight p,
          ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) k = 0 →
          ‖k‖ ≤ r / 2 →
          ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖ξ‖ ≤ r ∧
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (w R z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                  (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) ξ) =
              k := by
  -- The radius `r` makes the contraction constant `‖Q‖ Λ r` at most `1 / 2`, and the defect
  -- `O(e^{-κ R})` is eventually small against it.
  obtain ⟨r, hr0, hrΛ⟩ := exists_pos_forall_two_mul_mul_le_one (V := V) p K M N B' C₁
  have hexp := tendsto_const_mul_exp_neg_mul_atTop (8 * max C₁ 0 * CF) hκ
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hF, hQ, hw, hwB, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨hFm, hFn⟩ ⟨Q, hQR, hQn⟩ hwR hBR hRr
  have hwm : AEStronglyMeasurable (w R)
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) :=
    (hwR.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous
  have hQ₁ : ‖Q‖ ≤ max C₁ 0 := hQn.trans (le_max_left _ _)
  have hQΛ := hrΛ ‖Q‖ hQn
  refine ⟨Q, hQR, hQn, fun ξ η hξ hη hξF hηF ↦ ?_, fun k hk hkr ↦ ?_⟩
  · -- Two solutions in the ball of radius `r` are compared through their kernel components.
    have h :=
      one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_finite_compl
        hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt hJc
        (hGc R) hJ'c (hG'c R) hwm hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) Q
        hξ hη hξF hηF
    nlinarith [norm_nonneg (ξ - η)]
  · -- The defect is small against `r`, so the kernel element `k` is attained.
    have hc : 8 * ‖Q‖ * (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
          (w R) z) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤ r :=
      calc _ ≤ 8 * max C₁ 0 * (CF * exp (-(κ * R))) := by gcongr
        _ = 8 * max C₁ 0 * CF * exp (-(κ * R)) := by ring
        _ ≤ r := hRr.le
    obtain ⟨ξ, hξk, hξF, hξ⟩ :=
      exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_finite_compl
        hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt hJc
        (hGc R) hJ'c (hG'c R) hwm hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) hQR
        hFm hk hkr (r := r / 2) (by linarith) (by nlinarith [norm_nonneg Q])
    refine ⟨ξ, ?_, hξF, hξ⟩
    calc ‖ξ‖ = ‖(ξ - k) + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖ξ - k‖ + ‖k‖ := norm_add_le _ _
      _ ≤ r := by linarith

end TauCeti.SymplecticForm
