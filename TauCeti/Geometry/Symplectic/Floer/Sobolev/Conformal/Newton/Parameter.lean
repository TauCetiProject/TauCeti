/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Family
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Puncture

/-!
# The Newton step for a family of Floer data

Let `(J_q, K_{s,q}, K_{t,q})` be a family of Floer data on an open set `U ⊆ ℝ × ℝ` with finite
complement, for a conformal metric `ρ (ds² + dt²)` of bounded geometry, which varies with the
parameter `q ∈ O` over a compact subset `Z` of `U` only
(`TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily`). Let `w` be an approximate solution of the
Floer equation at a base parameter `a`. This file corrects the map and the parameter together: it
finds a parameter `q` near `a` and `ξ ∈ W^{1,p}_0(U)`, `2 < p < ∞`, such that `w + ξ` solves the
Floer equation of the data at `q`.

The linearization of this problem is the extended operator `(η, μ) ↦ D_{a,w} η + S μ`
(`TauCeti.SymplecticForm.floerConformalExtendedOperator`), where `S` is the derivative of the Floer
operator in the parameter. It can be onto when `D_{a,w}` is not, so that no solution near `w` need
exist for the data at `a` itself. Its kernel is removed by a bounded linear constraint `ℓ` on
`W^{1,p}_0(U)`, as for one parameter in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Range`.

In gluing problems the approximate solution `w = w_R` depends on a gluing parameter `R`, and all
estimates have to be independent of it. Here they depend on `w` only through a bound on
`ρ^(-1/2) ∂t w` and through the values and the first derivatives of `w` over `Z`, which are
compared with those of a fixed map `w₀`. In applications the maps `w_R` agree near `Z` for large
`R`.

## Main results

In the namespace `TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily`:

* `exists_pos_forall_approximatesLinearOn_floerConformalFamilySection`: near `(0, a)` the section
  `Ψ(ξ, q) = ρ^(-1/2) F_q(w + ξ)` of the family is as close as desired to its linearization, the
  extended operator, on a ball whose radius is the same for all `w` as above.
* `exists_pos_forall_exists_ae_floerConformalFamilyField_eq_zero`: if the extended operator and `ℓ`
  together are invertible, with an inverse of norm at most `A`, and the defect of `w` is small
  compared with `A`, there is exactly one solution `(ξ, q)` with `ℓ ξ = 0` in a ball whose radius
  depends on `w` in the same way.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.5 and Chapter 10, on the Newton iteration with a
  uniformly bounded right inverse, and Section 3.1, on parametrized moduli spaces.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing for families of data on punctured surfaces.
-/

public section

open Filter Set Topology Function MeasureTheory TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {Z : Set (ℝ × ℝ)} {O : Set P}
  {a : P} {n : ℕ} {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ}
  {w w₀ : ℝ × ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {B : ℝ} {M N : ℝ≥0}

/-- The base data of a family that are differentiable in the target point, in the form used by the
quadratic estimate: the data and their derivatives are continuous over `U` and bounded. -/
private theorem exists_bounds (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt)
    (hρ : IsWeight U ρ) (hJ : ∀ z, Differentiable ℝ (J a z))
    (hG : ∀ z, Differentiable ℝ (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a) z)) :
    ContinuousOn (uncurry (J a)) (U ×ˢ univ) ∧
      ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a))) (U ×ˢ univ) ∧
      ContinuousOn (uncurry fun z ↦ fderiv ℝ (J a z)) (U ×ˢ univ) ∧
      ContinuousOn (uncurry fun z ↦
        fderiv ℝ (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a) z)) (U ×ˢ univ) ∧
      ∃ (C : ℝ) (K L : ℝ≥0), (∀ z y, ‖J a z y‖ ≤ C) ∧ (∀ z y, ‖fderiv ℝ (J a z) y‖ ≤ K) ∧
        ∀ z y, ‖fderiv ℝ (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a) z) y‖ ≤ L := by
  obtain ⟨hJ1, hKs, hKt⟩ := (h.of_le n.zero_le).contDiffOn_apply h.base_mem
  rw [Nat.cast_zero, zero_add] at hJ1 hKs hKt
  obtain ⟨hGc, hJ'c, hG'c⟩ := ω.continuousOn_fderiv_structure_and_floerConformalZerothOrder
    hρ.isOpen hρ.continuousOn hρ.pos hJ1 hKs hKt (fun z _ y ↦ (hJ z y).hasFDerivAt)
    (fun z _ y ↦ (hG z y).hasFDerivAt)
  obtain ⟨C, hC⟩ := h.exists_norm_le
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith_structure
  obtain ⟨L, hL⟩ := h.exists_lipschitzWith_zerothOrder
  exact ⟨hJ1.continuousOn, hGc, hJ'c, hG'c, C, K, L, hC,
    fun z _ ↦ norm_fderiv_le_of_lipschitz ℝ (hK z), fun z _ ↦ norm_fderiv_le_of_lipschitz ℝ (hL z)⟩

/-- A reference map on `U` can be changed at the finitely many points off `U` so that the bound on
its `t`-derivative holds on the whole plane. The new map has the same germs on `U`, so the same
extended operator and the same section of the family. -/
private theorem exists_eq_of_finite_compl (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite)
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hw : ContDiffOn ℝ 1 w U)
    (hwB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ)) :
    ∃ w' : ℝ × ℝ → V, ContDiffOn ℝ 1 w' U ∧
      (∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w' z (0, 1)‖ ≤ max B 0) ∧
      MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w' z) p (areaMeasure U ρ) ∧
      (∀ z ∈ U, w' z = w z ∧ fderiv ℝ w' z = fderiv ℝ w z) ∧
      ω.floerConformalExtendedOperator U ρ p J Ks Kt w' a =
        ω.floerConformalExtendedOperator U ρ p J Ks Kt w a ∧
      (∀ r : W1p V U ρ p × P, ω.floerConformalFamilyField hρ J Ks Kt w' r =ᵐ[areaMeasure U ρ]
        ω.floerConformalFamilyField hρ J Ks Kt w r) := by
  have hUo := hρ.isWeight.isOpen
  obtain ⟨w', hw', hw'B, -, hae, hD, hF, -⟩ := exists_floerConformal_eq_of_finite_compl
    (ω := ω) (J := J a) (Ks := Ks a) (Kt := Kt a) (p := p) hρ hU
    ((hw.continuousOn.aestronglyMeasurable hUo.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous) hwB
  have hg (z : ℝ × ℝ) (hz : z ∈ U) : w' z = w z ∧ fderiv ℝ w' z = fderiv ℝ w z :=
    ⟨hw' hz, (eventuallyEq_of_mem (hUo.mem_nhds hz) hw').fderiv_eq⟩
  refine ⟨w', hw.congr hw', hw'B, hwF.ae_eq hF.symm, hg, ?_, fun r ↦ hae.mono fun z hz ↦ ?_⟩
  · rw [floerConformalExtendedOperator_def, floerConformalExtendedOperator_def, hD,
      h.floerConformalParameterOperator_congr hUo.measurableSet h.base_mem
        fun z hz ↦ hg z (h.subset hz)]
  · rw [floerConformalFamilyField_def, floerConformalFamilyField_def, hz.1, hz.2]

/-- The part of the section of the family that depends on the parameter is strictly differentiable
at `(0, a)`, with the parameter derivative of the Floer operator as derivative. -/
private theorem hasStrictFDerivAt_floerConformalFamilySection_sub_base
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hw : ContDiffOn ℝ 1 w U)
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ))
    (hJ : ∀ z, Differentiable ℝ (J a z)) (hJL : ∀ z, LipschitzWith M (fderiv ℝ (J a z)))
    (hG : ∀ z, Differentiable ℝ (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a) z))
    (hGL : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a) z))) :
    HasStrictFDerivAt (fun x : W1p V U ρ p × P ↦ ω.floerConformalFamilySection hρ J Ks Kt w x -
        ω.floerConformalFamilySection hρ J Ks Kt w (x.1, a))
      ((ω.floerConformalParameterOperator U ρ p J Ks Kt w a).comp
        (ContinuousLinearMap.snd ℝ (W1p V U ρ p) P)) (0, a) := by
  have hUo := hρ.isWeight.isOpen
  obtain ⟨hJc, hGc, hJ'c, hG'c, C, K, L, hJC, hJ'K, hG'L⟩ := h.exists_bounds hρ.isWeight hJ hG
  have hS := (contDiff_floerConformalSection (fst_ae_eq_continuousValue (V := V) hρ hp hpt)
    (ae_areaMeasure_mem hUo.measurableSet) hJc hGc hJ'c hG'c hρ.isWeight.aemeasurable
    ((hw.continuousOn.aestronglyMeasurable hUo.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous) hwB hJC (fun z y ↦ (hJ z y).hasFDerivAt) hJ'K
    (LipschitzWith.uniformEquicontinuous _ M hJL) (fun z y ↦ (hG z y).hasFDerivAt) hG'L
    (LipschitzWith.uniformEquicontinuous _ N hGL)).contDiffAt (x := 0)
  have hx : ((0 : W1p V U ρ p) : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
      orthonormalJet ρ (w - w) := by
    filter_upwards [Lp.coeFn_zero (V × V × V) p (areaMeasure U ρ)] with z hz
    rw [Submodule.coe_zero, hz, orthonormalJet_apply, sub_self]
    simp [Prod.zero_eq_mk]
  have hΨ := (h.contDiffAt_floerConformalFamilySection hρ hp hpt hw.continuousOn hwB hwF
    (by exact_mod_cast Nat.le_add_left 1 n) (r := (0, a)) hS h.base_mem).hasStrictFDerivAt_fderiv
      one_ne_zero
  rw [h.fderiv_floerConformalFamilySection hρ hp hpt
    (fun z hz ↦ (hw.contDiffAt (hUo.mem_nhds hz)).differentiableAt one_ne_zero) hwB hwF hS
    h.base_mem hw (fun z _ ↦ hwB z) hx, floerConformalExtendedOperator_def] at hΨ
  have hb : HasStrictFDerivAt (fun x : W1p V U ρ p × P ↦ (x.1, a))
      ((ContinuousLinearMap.fst ℝ (W1p V U ρ p) P).prod 0) (0, a) :=
    hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_const a _)
  refine (hΨ.sub (hΨ.comp (0, a) hb)).congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_)
  simp

/-- **The section of a family is close to the extended operator, uniformly in the reference map.**
Let the data be a family that varies over the compact set `Z`, whose structure and zeroth-order term
at the base parameter `a` have Lipschitz derivatives in the target point. Let `w₀` be a reference
map, and let `c > 0`. Then there is a radius `r > 0` such that the closed ball of radius `r` around
`a` lies in the set of parameters, and for every reference map `w` with the same bound on
`ρ^(-1/2) ∂t w` as `w₀`, with a defect in `Lᵖ` at `a`, and with the same values and first
derivatives as `w₀` over `Z`, the section `Ψ(ξ, q) = ρ^(-1/2) F_q(w + ξ)` approximates the extended
operator `(η, μ) ↦ D_{a,w} η + S μ` with constant `c` on the closed ball of radius `r` around
`(0, a)`. -/
theorem exists_pos_forall_approximatesLinearOn_floerConformalFamilySection
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJ : ∀ z, Differentiable ℝ (J a z))
    (hJL : ∀ z, LipschitzWith M (fderiv ℝ (J a z)))
    (hG : ∀ z, Differentiable ℝ (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a) z))
    (hGL : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a) z)))
    (hKt : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Kt a z)))
    (hw₀ : ContDiffOn ℝ 1 w₀ U) (hw₀B : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w₀ z (0, 1)‖ ≤ B)
    (hw₀F : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w₀ z) p
      (areaMeasure U ρ)) {c : ℝ≥0} (hc : 0 < c) :
    ∃ r > 0, Metric.closedBall a r ⊆ O ∧ ∀ w : ℝ × ℝ → V, ContDiffOn ℝ 1 w U →
      (∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) →
      MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p (areaMeasure U ρ) →
      (∀ z ∈ Z, w z = w₀ z ∧ fderiv ℝ w z = fderiv ℝ w₀ z) →
      ApproximatesLinearOn (ω.floerConformalFamilySection (p := p) hρ J Ks Kt w)
        (ω.floerConformalExtendedOperator U ρ p J Ks Kt w a) (Metric.closedBall (0, a) r) c := by
  have hUo := hρ.isWeight.isOpen
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw₀B 0)
  obtain ⟨hJc, hGc, hJ'c, hG'c, C, K, L, hJC, hJ'K, hG'L⟩ := h.exists_bounds hρ.isWeight hJ hG
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛ ▸ by positivity
  -- The part depending on the parameter, which is the same for all reference maps.
  obtain ⟨s, hs, hsT⟩ := (h.hasStrictFDerivAt_floerConformalFamilySection_sub_base hρ hp hpt hw₀
    hw₀B hw₀F hJ hJL hG hGL).approximates_deriv_on_nhds (c := c / 2) (.inr (by positivity))
  obtain ⟨r₁, hr₁, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
  obtain ⟨r₂, hr₂, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds h.base_mem)
  obtain ⟨r, hr, hr₁', hr₂', hrΛ⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ Λ * r ≤ c / 2 := by
    refine ⟨min (min r₁ r₂) (c / (2 * (Λ + 1))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h₁ : (Λ + 1) * (c / (2 * (Λ + 1))) = c / 2 := by field_simp
    have h₂ : (0 : ℝ) < c / (2 * (Λ + 1)) := by positivity
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hΛ0).trans (by linarith)
  have hO := (Metric.closedBall_subset_closedBall hr₂').trans hrO
  refine ⟨r, hr, hO, fun w hw hwB hwF hww₀ x hx y hy ↦ ?_⟩
  have hmem {x : W1p V U ρ p × P} (hx : x ∈ Metric.closedBall (0, a) r) : x.2 ∈ O ∧ ‖x.1‖ ≤ r := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right] at hx
    exact ⟨hO hx.2, hx.1⟩
  have hT := hsT x (hrs (Metric.closedBall_subset_closedBall hr₁' hx)) y
    (hrs (Metric.closedBall_subset_closedBall hr₁' hy))
  have hcongr {x : W1p V U ρ p × P} (hx : x.2 ∈ O) :=
    h.floerConformalFamilySection_sub_base_congr hρ hp hpt hw.continuousOn hw₀.continuousOn hwB hw₀B
      hwF hw₀F hww₀ hx
  beta_reduce at hT
  rw [← hcongr (hmem hx).1, ← hcongr (hmem hy).1,
    ← h.floerConformalParameterOperator_congr hUo.measurableSet h.base_mem hww₀] at hT
  -- The section of the base data.
  have hQ := norm_floerConformalSection_sub_sub_le hρ hp hpt hJc hGc hJ'c hG'c
    ((hw.continuousOn.aestronglyMeasurable hUo.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous) hwB hJC (fun z y ↦ (hJ z y).hasFDerivAt) hJ'K hJL
    (fun z y ↦ (hG z y).hasFDerivAt) hG'L hGL (fun z ↦ hKt z _) x.1 y.1
  have hb (ξ : W1p V U ρ p) :=
    h.floerConformalFamilySection_base hρ hp hpt hw.continuousOn hwB hwF ξ
  have hQ' : Λ / 2 * (‖x.1‖ + ‖y.1‖) * ‖x.1 - y.1‖ ≤ c / 2 * ‖x - y‖ := by
    refine mul_le_mul ?_ (norm_fst_le (x - y)) (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hmem hx).2 (hmem hy).2) hΛ0]
  rw [← hΛ] at hQ
  refine (congrArg norm ?_).trans_le ((norm_add_le _ _).trans
    ((add_le_add hT (hQ.trans hQ')).trans_eq (by push_cast; ring)))
  rw [hb, hb, floerConformalExtendedOperator_def]
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub]
  abel

/-- **Solutions near an approximate solution of a family of Floer data.** Let `ρ` be a weight of
bounded geometry on an open set `U` with finite complement, and let `2 < p < ∞`. Let the data be a
family that varies over the compact set `Z ⊆ U`, whose structure and zeroth-order term at the base
parameter `a` have Lipschitz derivatives in the target point. Let `w₀` be a map with
`ρ^(-1/2) ∂t w₀` bounded by `B` and defect `ρ^(-1/2) F_a(w₀)` in `Lᵖ`, and let `A` be a number.

Then there is `r > 0` with the following property. Let `w` satisfy the same conditions, and have the
same values and first derivatives as `w₀` over `Z`. Let `ℓ : W^{1,p}_0(U) → E` be a bounded linear
constraint such that the operator `(η, μ) ↦ (D_{a,w} η + S μ, ℓ η)` on `W^{1,p}_0(U) × P`, for the
derivative `S` of the Floer operator in the parameter, has a two-sided inverse `I` with `‖I‖ ≤ A`.
Let the norm `δ` of the defect `ρ^(-1/2) F_a(w)` satisfy `2 A δ ≤ r`. Then there are
`ξ ∈ W^{1,p}_0(U)` and a parameter `q` with `ℓ ξ = 0`, `‖ξ‖ ≤ 2 A δ` and `‖q - a‖ ≤ 2 A δ` such
that `w + ξ` solves the Floer equation of the data at `q`, in jet form almost everywhere on `U`, and
`(ξ, q)` is the only such pair with `‖ξ‖ ≤ r` and `‖q - a‖ ≤ r`. -/
theorem exists_pos_forall_exists_ae_floerConformalFamilyField_eq_zero [CompleteSpace P]
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞) (hJ : ∀ z, Differentiable ℝ (J a z))
    (hJL : ∀ z, LipschitzWith M (fderiv ℝ (J a z)))
    (hG : ∀ z, Differentiable ℝ (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a) z))
    (hGL : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a) z)))
    (hKt : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Kt a z)))
    (hw₀ : ContDiffOn ℝ 1 w₀ U) (hw₀B : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ w₀ z (0, 1)‖ ≤ B)
    (hw₀F : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w₀ z) p
      (areaMeasure U ρ)) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℝ) :
    ∃ r > 0, Metric.closedBall a r ⊆ O ∧ ∀ w : ℝ × ℝ → V, ContDiffOn ℝ 1 w U →
      (∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) →
      MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p (areaMeasure U ρ) →
      (∀ z ∈ Z, w z = w₀ z ∧ fderiv ℝ w z = fderiv ℝ w₀ z) →
      ∀ (ℓ : W1p V U ρ p →L[ℝ] E) (I : Lp V p (areaMeasure U ρ) × E →L[ℝ] W1p V U ρ p × P),
      ((ω.floerConformalExtendedOperator U ρ p J Ks Kt w a).prod
        (ℓ.comp (ContinuousLinearMap.fst ℝ _ P))).comp I = ContinuousLinearMap.id ℝ _ →
      I.comp ((ω.floerConformalExtendedOperator U ρ p J Ks Kt w a).prod
        (ℓ.comp (ContinuousLinearMap.fst ℝ _ P))) = ContinuousLinearMap.id ℝ _ →
      ‖I‖ ≤ A → ∀ δ : ℝ, (eLpNorm (fun z ↦ (√(ρ z))⁻¹ •
        ω.floerOperator (J a) (Ks a) (Kt a) w z) p (areaMeasure U ρ)).toReal ≤ δ →
      2 * A * δ ≤ r →
      ∃ (ξ : W1p V U ρ p) (q : P), ℓ ξ = 0 ∧ ‖ξ‖ ≤ 2 * A * δ ∧ ‖q - a‖ ≤ 2 * A * δ ∧
        ∀ (η : W1p V U ρ p) (q' : P), ℓ η = 0 → ‖η‖ ≤ r → ‖q' - a‖ ≤ r →
          ((∀ᵐ z ∂areaMeasure U ρ, ω.floerConformalFamilyField hρ J Ks Kt w (η, q') z = 0) ↔
            η = ξ ∧ q' = q) := by
  obtain ⟨w₁, hw₁, hw₁B, hw₁F, hw₁w₀, -, -⟩ := h.exists_eq_of_finite_compl hρ hU hw₀ hw₀B hw₀F
  obtain ⟨r, hr, hrO, happ⟩ :=
    h.exists_pos_forall_approximatesLinearOn_floerConformalFamilySection hρ hp hpt hJ hJL hG hGL hKt
      hw₁ hw₁B hw₁F (c := (2 * (A.toNNReal + 1))⁻¹) (by positivity)
  refine ⟨r, hr, hrO, fun w hw hwB hwF hww₀ ℓ I hI₁ hI₂ hIA δ hδ hδr ↦ ?_⟩
  obtain ⟨w', hw', hw'B, hw'F, hw'w, hExt, hfield⟩ := h.exists_eq_of_finite_compl hρ hU hw hwB hwF
  have hf := happ w' hw' hw'B hw'F fun z hz ↦ by
    rw [(hw'w z (h.subset hz)).1, (hw'w z (h.subset hz)).2, (hw₁w₀ z (h.subset hz)).1,
      (hw₁w₀ z (h.subset hz)).2]
    exact hww₀ z hz
  rw [← hExt] at hI₁ hI₂
  have hdef : ‖ω.floerConformalFamilySection (p := p) hρ J Ks Kt w' (0, a)‖ ≤ δ := by
    rw [h.floerConformalFamilySection_base hρ hp hpt hw'.continuousOn hw'B hw'F,
      floerConformalSection_zero, add_zero, Lp.norm_toLp]
    refine (congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)).trans_le hδ
    filter_upwards [ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet] with z hz
    simp only [floerOperator_def, hw'w z hz]
  have hA : 0 ≤ A := I.opNorm_nonneg.trans hIA
  have hdef' := mul_le_mul_of_nonneg_left hdef (by positivity : 0 ≤ 2 * A)
  have hball {s : ℝ} (η : W1p V U ρ p) (q : P) :
      (η, q) ∈ Metric.closedBall (0, a) s ↔ ‖η‖ ≤ s ∧ ‖q - a‖ ≤ s := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right, dist_eq_norm]
  obtain ⟨⟨ξ, q⟩, hb, hz, hξ, huniq⟩ := hf.exists_eq_zero_and_apply_eq_of_two_mul_norm_le hI₁ hI₂
    hIA (by push_cast [Real.coe_toNNReal A hA]; field_simp; linarith) (hdef'.trans hδr)
  obtain ⟨hξn, hqn⟩ := (hball ξ q).1 (Metric.closedBall_subset_closedBall hdef' hb)
  refine ⟨ξ, q, by simpa using hξ, hξn, hqn, fun η q' hη hηr hq' ↦ Iff.trans ?_
    ⟨fun h₀ ↦ Prod.mk.inj (huniq (η, q') ((hball η q').2 ⟨hηr, hq'⟩) h₀ (by simpa using hη)),
      fun h₀ ↦ by rwa [h₀.1, h₀.2]⟩⟩
  have hc := h.coeFn_floerConformalFamilySection hρ hp hpt hw'.continuousOn hw'B hw'F
    (r := (η, q')) (hrO (mem_closedBall_iff_norm.2 hq'))
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact eventually_congr ((hc.trans (hfield (η, q'))).mono fun z hz ↦ by rw [hz, Pi.zero_apply])

end TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily
