/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Newton
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# The Newton iteration along a family of approximate solutions on the pair of pants

Gluing on the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, corrects a
family of approximate solutions `w_R` of the Floer equation, indexed by a gluing parameter `R`, to
actual solutions by the Newton iteration for the cylindrical metric `ρ (ds² + dt²)` of `S`
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal`, for
the cylindrical weight `ρ = TauCeti.Floer.cylindricalWeight` and `2 < p < ∞`). Its inputs must be
uniform in `R`:

* **a small defect**: `ρ^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)`;
* **a bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded on `S` independently
  of `R`;
* **uniformly bounded right inverses** of the linearized operator
  `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`
  (`TauCeti.SymplecticForm.floerConformalW1pOperator`).

Under these hypotheses, for every large `R` some `ξ ∈ W^{1,p}_0(S)` of norm at most `C' e^{-κ R}`
makes `w_R + ξ` a solution of the Floer equation in jet form almost everywhere on `S`. By elliptic
regularity for the Floer equation in the orthonormal frame
(`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_ae_floerConformal`), which needs no
equation for the reference map `w_R`, these weak solutions are classical for data of class `C^ℓ`,
`1 ≤ ℓ ≤ ∞`, with Hamiltonians of class `C^(ℓ+1)`, and they lie within `C'' e^{-κ R}` of `w_R` at
every point, by the bound of the continuous representative of `ξ` by its `W^{1,p}` norm. The
pre-glued pair of pants (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing`) and the
map pre-glued at the recentred output end of the input-exchange family
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Gluing`) are such families.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_exists_norm_le_ae_floerConformal_add`: given uniformly bounded right
  inverses, a family of approximate solutions with a bounded `t`-derivative and an exponentially
  small defect is within `C' e^{-κ R}` of weak solutions.
* `exists_eventually_exists_floerOperator_eq_zero`: for `C^ℓ` data and families, it is within
  `C' e^{-κ R}` of classical `C^ℓ` solutions at every point.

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
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **The Newton iteration along a family of approximate solutions.** Let `w_R`, for `R` in a
neighbourhood of `∞`, be maps continuous on `S` whose `t`-derivatives in the cylindrical metric
`ρ (ds² + dt²)` are bounded on `S` by a constant `B'` independent of `R`, and whose defects
`ρ^(-1/2) F(w_R)` lie in `Lᵖ(S, ρ ds dt)` with norm at most `CF e^{-κ R}`, `κ > 0`. Let `2 < p < ∞`,
and let the data satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`. Suppose that for every
large `R` the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` has a right inverse of
norm at most `C₁`. Then for every large `R` there is `ξ ∈ W^{1,p}_0(S)` of norm at most
`C' e^{-κ R}` such that `w_R + ξ` solves the Floer equation in jet form, read in the orthonormal
frame of the cylindrical metric, almost everywhere on `S`. The pre-glued pair of pants is such a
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
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w R)).comp Q =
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
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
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
  obtain ⟨ξ, hξn, hξ⟩ := exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal hp hpt
    hJc hGc hJ'c hG'c hwm hBR hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQR hFm
    ((by gcongr : 2 * ‖Q‖ ^ 2 * Λ * _ ≤ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))).trans_lt hsm)
  refine ⟨ξ, hξn.trans ?_, hξ⟩
  calc 2 * ‖Q‖ * _ ≤ 2 * C₁ * (CF * exp (-(κ * R))) := by gcongr
    _ = 2 * C₁ * CF * exp (-(κ * R)) := by ring

/-- **Classical solutions near a family of approximate solutions.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`, with
`1 ≤ ℓ ≤ ∞`, let moreover the maps `w_R` be of class `C^ℓ` on `S`, and on `S × V` the structures
`J` of class `C^ℓ` and the Hamiltonians `K_s`, `K_t` of class `C^(ℓ+1)`. Then for every large `R`
there is a map `w`, of class `C^ℓ` on `S`, which solves the Floer equation
`∂s w - X_{K_s}(w) + J(w) (∂t w - X_{K_t}(w)) = 0` at every point of `S` and lies within
`C' e^{-κ R}` of `w_R` at every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero (ω : SymplecticForm V) {ℓ : ℕ∞}
    (hℓ : 1 ≤ ℓ) {w : ℝ → ℝ × ℝ → V} {B' CF κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ᶠ R in atTop, ContDiffOn ℝ ℓ (w R) thricePuncturedSphereReal)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKsℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKtℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w' : ℝ × ℝ → V, ContDiffOn ℝ ℓ w' thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w' z = 0) ∧
      ∀ z, ‖w' z - w R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  have hρ := hasBoundedGeometry_cylindricalWeight
  -- The continuity hypotheses of the Newton iteration follow from the regularity of the data.
  have hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ) :=
    ω.continuousOn_floerConformalZerothOrder hρ.isWeight.continuousOn hρ.isWeight.pos
      (ω.contDiffOn_uncurry_floerZerothOrder hρ.isWeight.isOpen hJℓ hKsℓ hKtℓ).continuousOn
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floerConformal_add hκ
    (hw.mono fun _ h ↦ h.continuousOn) hwB hp hpt hF hJℓ.continuousOn hGc hJ'c hG'c hJC hJ hJ'K
    hJ'L hG hG'K hG'L hKs hKt hQ
  refine ⟨‖continuousValue (V := V) p hρ‖ * C', ?_⟩
  filter_upwards [hC', hw] with R ⟨ξ, hξn, hξ⟩ hwR
  have hJ2 (z : ℝ × ℝ) (y : V) := (J z y).toContinuousLinearMap_mul_self
  -- The Newton iteration applies `J` as a linear map; the regularity theorems take it as a
  -- continuous linear map.
  have hξ' : ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
      (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
          ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
            z).2.1 +
        (J z (w R z + continuousValue p hρ ξ z)).toLinearMap.toContinuousLinearMap
          ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.2) +
        ω.floerConformalZerothOrder cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
          (w R z + continuousValue p hρ ξ z) = 0 :=
    hξ.mono fun z hz ↦ by rwa [LinearMap.coe_toContinuousLinearMap']
  -- Elliptic regularity: the weak solution `w_R + ξ` is a classical `C^ℓ` solution on `S`.
  refine ⟨fun z ↦ w R z + continuousValue p hρ ξ z,
    contDiffOn_add_continuousValue_of_ae_floerConformal hρ hp hpt hJℓ hKsℓ hKtℓ (hwR.of_le hℓ')
      (.of_forall fun z ↦ hJ2 z _) hξ',
    fun z hz ↦ floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal hρ hp hpt
      (hJℓ.of_le hℓ') (hKsℓ.of_le (WithTop.coe_le_coe.2 h2))
      (hKtℓ.of_le (WithTop.coe_le_coe.2 h2)) (hwR.of_le hℓ') (.of_forall fun z ↦ hJ2 z _) hξ' hz,
    fun z ↦ ?_⟩
  rw [add_sub_cancel_left, mul_assoc]
  calc ‖continuousValue p hρ ξ z‖ ≤ ‖continuousValue (V := V) p hρ‖ * ‖ξ‖ :=
        ((continuousValue p hρ ξ).norm_coe_le_norm z).trans ((continuousValue p hρ).le_opNorm ξ)
    _ ≤ _ := by gcongr

end TauCeti.SymplecticForm
