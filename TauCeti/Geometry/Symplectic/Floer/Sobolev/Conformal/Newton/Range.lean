/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Puncture
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# The unique solution in the range of a right inverse, along a family of approximate solutions

Gluing corrects approximate solutions `w_R` of the Floer equation on an open set `U ⊆ ℝ × ℝ` with
finite complement, for a conformal metric `ρ (ds² + dt²)` of bounded geometry, to solutions
`w_R + ξ` with `ξ ∈ W^{1,p}_0(U)`, `2 < p < ∞`. When the linearized operators `D_{w_R}` have
kernels, the solutions near `w_R` form a family over them, and a normalization picks out one: the
solution whose correction lies in the range of a chosen right inverse `Q` of `D_{w_R}`, a
complement of the kernel.

This file proves that this solution exists and is unique in a ball whose radius depends neither on
`R` nor on the right inverse, among those of norm at most a given constant
(`TauCeti.SymplecticForm.exists_eventually_forall_exists_mem_range_ae_floerConformal_add`). The
right inverse is quantified after the constants, so for each `R` it can be chosen to suit a
geometric normalization. This is the counterpart, for punctured surfaces, of
`TauCeti.SymplecticForm.exists_eventually_forall_exists_mem_range_ae_floer_preglue_add` for Floer
cylinders.

The usual choice is a right inverse whose range is the kernel of a bounded linear constraint `ℓ_R`
on `W^{1,p}_0(U)`. It exists, with a bound independent of `R`, when the pair `(D_{w_R}, ℓ_R)` is
invertible with an inverse bounded independently of `R`, and the theorem then gives the unique
solution near `w_R` whose correction satisfies the constraint
(`TauCeti.SymplecticForm.exists_eventually_exists_apply_eq_zero_ae_floerConformal_add`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.5 and Chapter 10, on the Newton iteration with a
  uniformly bounded right inverse.
-/

public section

open Filter Set Topology Function MeasureTheory Real TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {Ks Kt : ℝ → ℝ × ℝ → V → ℝ}
  {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}

/-- **The unique solution in the range of a right inverse, along a family of approximate
solutions.** Let `ρ` be a weight of bounded geometry on an open set `U` with finite complement, and
let `w_R` be approximate solutions of the Floer equation for data `(J, K_s^R, K_t^R)` whose defects
`ρ^(-1/2) F_R(w_R)` have norm at most `C_F e^{-κ R}` in `Lᵖ(U, ρ ds dt)`, `2 < p < ∞`, under the
uniform bounds of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`.

Then for every bound `C₁` there are `C'` and `r > 0` such that, for every large `R` and every right
inverse `Q` of the linearized operator `D_{w_R}` with `‖Q‖ ≤ C₁`, there is `ξ` in the range of `Q`
with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r`, and `ξ` is the unique `η` in the range of `Q` with
`‖η‖ ≤ r` for which `w_R + η` solves the Floer equation in jet form almost everywhere on `U`. -/
theorem exists_eventually_forall_exists_mem_range_ae_floerConformal_add
    (ω : SymplecticForm V) (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) {w : ℝ → ℝ × ℝ → V}
    {B' CF κ : ℝ} (hκ : 0 < κ) (hw : ∀ᶠ R in atTop, ContinuousOn (w R) U)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure U ρ) ∧
        (eLpNorm (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure U ρ)).toReal ≤ CF * exp (-(κ * R)))
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (U ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R))) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (U ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) (C₁ : ℝ≥0) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∀ Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
      (ω.floerConformalW1pOperator U ρ p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ → ‖Q‖ ≤ C₁ →
      ∃ ξ ∈ range Q, ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ η ∈ range Q, ‖η‖ ≤ r →
          ((∀ᵐ z ∂areaMeasure U ρ,
            (√(ρ z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
              (J z (w R z + continuousValue p hρ η z)).toLinearMap
                ((√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
              ω.floerConformalZerothOrder ρ
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                (w R z + continuousValue p hρ η z) = 0) ↔ η = ξ) := by
  -- The contraction constant `‖Q‖ Λ r` is at most `1 / 4`, for the given bound on `‖Q‖`.
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ‖continuousValue (V := V) p hρ‖ * (2 * K + M * max B' 0 + N) :=
    ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛ ▸ by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (4 * (C₁ * Λ + 1)) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ by positivity
  have hrΛ : C₁ * Λ * r ≤ 1 / 4 := by
    have h : (C₁ * Λ + 1) * r = 1 / 4 := by rw [hr]; field_simp
    linarith
  have hexp := tendsto_const_mul_exp_neg_mul_atTop (2 * C₁ * CF) hκ
  refine ⟨2 * C₁ * CF, r, hr0, ?_⟩
  filter_upwards [hF, hw, hwB, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨hFm, hFn⟩ hwR hBR hRr Q hQ hQn
  have hwm : AEStronglyMeasurable (w R) (areaMeasure U ρ) :=
    (hwR.aestronglyMeasurable hρ.isWeight.isOpen.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous
  have hQΛ : ‖Q‖ * Λ ≤ C₁ * Λ := mul_le_mul_of_nonneg_right hQn hΛ0
  have hQF := mul_le_mul hQn hFn ENNReal.toReal_nonneg C₁.coe_nonneg
  have h' : ‖Q‖ * Λ * r ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hQΛ hr0.le).trans hrΛ
  have hQr : ‖Q‖ * Λ * (2 * C₁ * CF * exp (-(κ * R))) ≤ ‖Q‖ * Λ * r :=
    mul_le_mul_of_nonneg_left hRr.le (by positivity)
  -- The solution with kernel component `0`, that is, in the range of `Q`.
  obtain ⟨ξ, hξn, hξF, hξ⟩ :=
    exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_finite_compl hρ hU hp hpt hJc
      (hGc R) hJ'c (hG'c R) hwm hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) hQ
      hFm (map_zero _) (κ := 0) (r := 2 * C₁ * CF * exp (-(κ * R))) norm_zero.le
      (by rw [← hΛ]; linarith) (by rw [← hΛ]; linarith)
  rw [sub_zero] at hξn
  refine ⟨ξ, ⟨_, (sub_eq_zero.1 hξ).symm⟩, hξn, hξn.trans hRr.le, ?_⟩
  rintro _ ⟨y, rfl⟩ hη
  refine ⟨fun hηF ↦ ?_, fun h ↦ h ▸ hξF⟩
  -- Two solutions in the ball and in the range of `Q` have kernel component `0`, so they agree.
  have h := one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_finite_compl hρ hU hp
    hpt hJc (hGc R) hJ'c (hG'c R) hwm hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R)
    Q hη (hξn.trans hRr.le) hηF hξF
  have hQy : ω.floerConformalW1pOperator U ρ p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) (Q y) = y :=
    DFunLike.congr_fun hQ y
  rw [hξ, hQy, sub_self, sub_zero, norm_zero, ← hΛ] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (Q y - ξ)]))

/-- From a two-sided inverse of a pair `(D, ℓ)`, a right inverse of `D` of no larger norm whose
range is the kernel of `ℓ`. -/
private theorem exists_rightInverse_forall_mem_range_iff {X Y E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : X →L[ℝ] Y} {ℓ : X →L[ℝ] E}
    {S : Y × E →L[ℝ] X} (hS : (D.prod ℓ).comp S = ContinuousLinearMap.id ℝ _)
    (hS' : S.comp (D.prod ℓ) = ContinuousLinearMap.id ℝ _) :
    ∃ Q : Y →L[ℝ] X, D.comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ ‖S‖ ∧
      ∀ x, x ∈ range Q ↔ ℓ x = 0 := by
  have h (y : Y) : (D (S (y, 0)), ℓ (S (y, 0))) = (y, 0) := DFunLike.congr_fun hS (y, 0)
  refine ⟨S.comp (.inl ℝ Y E), ContinuousLinearMap.ext fun y ↦ congrArg Prod.fst (h y),
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inl_le_one ℝ _ _)),
    fun x ↦ ⟨?_, fun hx ↦ ⟨D x, ?_⟩⟩⟩
  · rintro ⟨y, rfl⟩
    exact congrArg Prod.snd (h y)
  · have hx' : S (D x, ℓ x) = x := DFunLike.congr_fun hS' x
    rwa [hx] at hx'

/-- **The unique solution satisfying a constraint, along a family of approximate solutions.** Under
the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_forall_exists_mem_range_ae_floerConformal_add`, let
`ℓ_R : W^{1,p}_0(U) → E` be bounded linear constraints such that for every large `R` the operator
`(D_{w_R}, ℓ_R)` onto `Lᵖ(U, ρ ds dt) × E` has a two-sided inverse of norm at most `A`. Then there
are `C'`, `r > 0` and sections `ξ_R` such that for every large `R` the section `ξ_R` satisfies the
constraint `ℓ_R ξ_R = 0`, `‖ξ_R‖ ≤ C' e^{-κ R}` and `‖ξ_R‖ ≤ r`, and `ξ_R` is the unique `η` with
`ℓ_R η = 0` and `‖η‖ ≤ r` for which `w_R + η` solves the Floer equation in jet form almost
everywhere on `U`. -/
theorem exists_eventually_exists_apply_eq_zero_ae_floerConformal_add
    (ω : SymplecticForm V) (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) {w : ℝ → ℝ × ℝ → V}
    {B' CF κ : ℝ} (hκ : 0 < κ) (hw : ∀ᶠ R in atTop, ContinuousOn (w R) U)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure U ρ) ∧
        (eLpNorm (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure U ρ)).toReal ≤ CF * exp (-(κ * R)))
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (U ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R))) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (U ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : ℝ → W1p V U ρ p →L[ℝ] E} {A : ℝ}
    (hS : ∀ᶠ R in atTop, ∃ S : Lp V p (areaMeasure U ρ) × E →L[ℝ] W1p V U ρ p,
      ((ω.floerConformalW1pOperator U ρ p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).prod
          (ℓ R)).comp S = ContinuousLinearMap.id ℝ _ ∧
      S.comp ((ω.floerConformalW1pOperator U ρ p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).prod
          (ℓ R)) = ContinuousLinearMap.id ℝ _ ∧ ‖S‖ ≤ A) :
    ∃ (C' r : ℝ) (ξ : ℝ → W1p V U ρ p), 0 < r ∧ ∀ᶠ R in atTop,
      ℓ R (ξ R) = 0 ∧ ‖ξ R‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ R‖ ≤ r ∧
        ∀ η : W1p V U ρ p, ℓ R η = 0 → ‖η‖ ≤ r →
          ((∀ᵐ z ∂areaMeasure U ρ,
            (√(ρ z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
              (J z (w R z + continuousValue p hρ η z)).toLinearMap
                ((√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
              ω.floerConformalZerothOrder ρ
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                (w R z + continuousValue p hρ η z) = 0) ↔ η = ξ R) := by
  obtain ⟨C', r, hr, h⟩ := ω.exists_eventually_forall_exists_mem_range_ae_floerConformal_add hρ hU
    hκ hw hwB hp hpt hF hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt A.toNNReal
  -- The right inverse of `D_{w_R}` whose range is the kernel of the constraint.
  have hsol := (h.and hS).mono fun R ⟨hR, S, hS₁, hS₂, hSA⟩ ↦ by
    obtain ⟨Q, hQ, hQS, hrange⟩ := exists_rightInverse_forall_mem_range_iff hS₁ hS₂
    have := hR Q hQ ((hQS.trans hSA).trans (Real.le_coe_toNNReal A))
    simpa only [hrange] using this
  obtain ⟨ξ, hξ⟩ := Filter.skolem.1 hsol
  exact ⟨C', r, ξ, hr, hξ⟩

end TauCeti.SymplecticForm
