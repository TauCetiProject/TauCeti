/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate

/-!
# Uniformly close Floer cylinders are close in `W^{1,q}`

Let `u` be a solution of the Floer equation
`∂_s u - X_{K_s}(u) + J_z(u) (∂_t u - X_{K_t}(u)) = 0` on the cylinder `ℝ × S¹` in a symplectic
vector space `(V, ω)`, with values in a compact set and with `∂_t u` bounded, for data that take all
their values on a compact set of the domain, as data do that have period one in `t` and are
cylindrical near the ends. The coefficients of the linearized operator `D_u` along `u` are then
bounded (`TauCeti.SymplecticForm.exists_forall_norm_floerJetCoeff_le_of_isCompact`), hence
essentially bounded (`TauCeti.SymplecticForm.memLp_floerJetCoeff_of_isCompact`), so that `D_u` acts
on Sobolev spaces. If `v` is a second solution, then `D_u (v - u)` is the quadratic remainder of the
Floer operator. This file draws two consequences for solutions `v` whose difference to `u`
represents an element `x` of the Sobolev space `W^{1,p}`.

* If `‖v - u‖ ≤ ε` everywhere, for small `ε`, then `‖D_u x‖ ≤ A ε ‖x‖`, for every `1 ≤ p ≤ ∞`
  (`TauCeti.SymplecticForm.exists_pos_forall_norm_floerSobolevOperator_le_mul`).
* If `2 < q < ∞` and `D_u : W^{1,q} → L^q` has closed range and a finite-dimensional kernel, then
  `‖x‖ ≤ C ε` in `W^{1,q}`
  (`TauCeti.SymplecticForm.exists_pos_forall_norm_le_mul_of_ae_eq_jet_sub`). Indeed the norm of `x`
  is controlled by that of `D_u x` together with the supremum of `x`, and the first is absorbed for
  small `ε`.

The second statement compares the uniform topology on a space of solutions with the topology of the
Banach space on which the implicit function theorem is applied.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.5, on the quadratic estimate.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (jet stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {Q : Set (ℝ × ℝ)} {B : Set V} {D : ℝ} {u : ℝ × ℝ → V}

/-- **The coefficients of the linearized operator are bounded over compact data.** Let the Floer
data `(J, K_s, K_t)`, with `J` of class `C¹` and `K_s`, `K_t` of class `C²`, take all their values
on a compact set `Q` of domain points, and let `u` be a map with values in a compact set and with
`∂_t u` bounded. Then the coefficients of the linearized operator `D_u` are bounded. -/
theorem exists_forall_norm_floerJetCoeff_le_of_isCompact (hJ : ContDiff ℝ 1 (uncurry J))
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) (hQ : IsCompact Q)
    (hJQ : ∀ z, ∃ z' ∈ Q, J z' = J z ∧ Ks z' = Ks z ∧ Kt z' = Kt z) (hB : IsCompact B)
    (huB : ∀ z, u z ∈ B) (huD : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ D) :
    ∃ C, ∀ z, ‖ω.floerJetCoeff J Ks Kt u z‖ ≤ C := by
  have hG := ω.contDiff_uncurry_floerZerothOrder (n := 1) hJ (hKs.of_le (by norm_num))
    (hKt.of_le (by norm_num))
  have hd {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × ℝ → V → W}
      (hf : ContDiff ℝ 1 (uncurry f)) (z : ℝ × ℝ) (y : V) : DifferentiableAt ℝ (f z) y :=
    (hf.comp (contDiff_prodMk_right z)).differentiable one_ne_zero y
  have hX {F : ℝ × ℝ → V → ℝ} (hF : ContDiff ℝ 2 (uncurry F)) (z : ℝ × ℝ) :
      DifferentiableAt ℝ (ω.hamiltonianVectorField (F z)) (u z) :=
    hd (f := fun z ↦ ω.hamiltonianVectorField (F z))
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (hF.of_le (by norm_num))) z _
  -- `J`, its derivative and that of the zeroth-order term are bounded on `Q × B`.
  have hQB := hQ.prod hB
  obtain ⟨C, hC⟩ := hQB.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ :=
    hQB.exists_bound_of_continuousOn (continuous_fderiv_slice_right hJ).continuousOn
  obtain ⟨C₂, hC₂⟩ :=
    hQB.exists_bound_of_continuousOn (continuous_fderiv_slice_right hG).continuousOn
  refine ⟨1 + C + (C₁ * D + C₂), fun z ↦ ?_⟩
  obtain ⟨z', hz', h₁, h₂, h₃⟩ := hJQ z
  have hGz : ω.floerZerothOrder J Ks Kt z' = ω.floerZerothOrder J Ks Kt z :=
    funext fun y ↦ by simp only [floerZerothOrder_def, h₁, h₂, h₃]
  rw [ω.floerJetCoeff_eq_firstOrderJetCoeff (hd hJ z _).hasFDerivAt (hd hG z _).hasFDerivAt
    (hX hKs z) (hX hKt z)]
  have hzB : (z', u z) ∈ Q ×ˢ B := ⟨hz', huB z⟩
  have hb := hC _ hzB
  have hb₁ := hC₁ _ hzB
  have hb₂ := hC₂ _ hzB
  simp only [uncurry_apply_pair, h₁, hGz] at hb hb₁ hb₂
  exact norm_firstOrderJetCoeff_flip_add_le hb hb₁ hb₂ (huD z)

/-- **The coefficients of the linearized operator are essentially bounded over compact data**, along
a `C¹` map `u`, under the hypotheses of
`TauCeti.SymplecticForm.exists_forall_norm_floerJetCoeff_le_of_isCompact`. -/
theorem memLp_floerJetCoeff_of_isCompact (hJ : ContDiff ℝ 1 (uncurry J))
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) (hQ : IsCompact Q)
    (hJQ : ∀ z, ∃ z' ∈ Q, J z' = J z ∧ Ks z' = Ks z ∧ Kt z' = Kt z) (hB : IsCompact B)
    (hu : ContDiff ℝ 1 u) (huB : ∀ z, u z ∈ B) (huD : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ D) :
    MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure := by
  obtain ⟨C, hC⟩ := ω.exists_forall_norm_floerJetCoeff_le_of_isCompact hJ hKs hKt hQ hJQ hB huB huD
  exact memLp_top_of_bound (E := V × V × V →L[ℝ] V) (ω.continuous_floerJetCoeff
    (fun _ ↦ hJ.contDiffAt) (fun _ ↦ hKs.contDiffAt) (fun _ ↦ hKt.contDiffAt)
      hu).aestronglyMeasurable C (.of_forall hC)

variable (hJ : ContDiff ℝ 2 (uncurry J)) (hKs : ContDiff ℝ 3 (uncurry Ks))
  (hKt : ContDiff ℝ 3 (uncurry Kt)) (hQ : IsCompact Q)
  (hJQ : ∀ z, ∃ z' ∈ Q, J z' = J z ∧ Ks z' = Ks z ∧ Kt z' = Kt z) (hB : IsCompact B)
  (hu : ContDiff ℝ 1 u) (huB : ∀ z, u z ∈ B) (huD : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ D)
  (hu0 : ∀ z, ω.floerOperator J Ks Kt u z = 0)
include hJ hKs hKt hQ hJQ hB hu huB huD hu0

/-- **The linearized operator is quadratically small on differences of solutions.** Let the Floer
data `(J, K_s, K_t)`, with `J` of class `C²` and `K_s`, `K_t` of class `C³`, take all their values
on a compact set `Q` of domain points, and let `u` be a `C¹` solution of the Floer equation with
values in a compact set and with `∂_t u` bounded. Let `1 ≤ p ≤ ∞`. If `v` is a `C¹` solution with
`‖v - u‖ ≤ ε`, for small `ε`, and `x ∈ W^{1,p}` is represented by `v - u`, then `‖D_u x‖ ≤ A ε ‖x‖`,
where `A` depends only on `u` and the data. -/
theorem exists_pos_forall_norm_floerSobolevOperator_le_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ δ > 0, ∃ A, 0 ≤ A ∧ ∀ v, ContDiff ℝ 1 v → (∀ z, ω.floerOperator J Ks Kt v z = 0) →
      ∀ ε ≤ δ, (∀ z, ‖v z - u z‖ ≤ ε) → ∀ x : W1p V p,
        ((x : Lp (V × V × V) p stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet (v - u) →
          ‖ω.floerSobolevOperator p J Ks Kt u x‖ ≤ A * ε * ‖x‖ := by
  have hM := memLp_floerJetCoeff_of_isCompact (ω := ω) (hJ.of_le one_le_two)
    (hKs.of_le (by norm_num)) (hKt.of_le (by norm_num)) hQ hJQ hB hu huB huD
  choose φ hφQ hφ using hJQ
  have hJφ : (fun z ↦ J (φ z)) = J := funext fun z ↦ (hφ z).1
  have hKsφ : (fun z ↦ Ks (φ z)) = Ks := funext fun z ↦ (hφ z).2.1
  have hKtφ : (fun z ↦ Kt (φ z)) = Kt := funext fun z ↦ (hφ z).2.2
  obtain ⟨M, hX⟩ := (hQ.prod hB).exists_bound_of_continuousOn (f := fun q : (ℝ × ℝ) × V ↦
    ω.hamiltonianVectorField (Kt q.1) q.2) (ω.contDiff_hamiltonianVectorField_uncurry (n := 0)
      (hKt.of_le (by norm_num))).continuous.continuousOn
  obtain ⟨δ, hδ, A, hA, hq⟩ :=
    ω.exists_pos_forall_norm_floerLinearization_le_of_floerOperator_eq_zero (hQ.prod hB)
      (fun _ _ ↦ hJ.contDiffAt) (fun _ _ ↦ hKs.contDiffAt) (fun _ _ ↦ hKt.contDiffAt) (D + M)
  replace hq := hq φ
  simp only [hJφ, hKsφ, hKtφ] at hq
  refine ⟨δ, hδ, A * 2, by positivity, fun v hv hv0 ε hεδ hvu x hxj ↦ ?_⟩
  set ξ : ℝ × ℝ → V := v - u
  have hξ : ContDiff ℝ 1 ξ := hv.sub hu
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_floerSobolevOperator ω hM x, hxj] with z h₁ h₂
  rw [h₁, h₂, floerJetCoeff_jet]
  have hξε : ‖ξ z‖ ≤ ε := hvu z
  refine (hq u ξ z (hu.differentiable one_ne_zero z) (hξ.differentiable one_ne_zero z)
    ⟨hφQ z, huB z⟩ ((norm_sub_le _ _).trans (add_le_add (stdComplexLineImag_eq ▸ huD z)
      (hX (φ z, u z) ⟨hφQ z, huB z⟩)))
    (hξε.trans hεδ) (hu0 z) ((add_sub_cancel u v).symm ▸ hv0 z)).trans ?_
  have hj0 : ‖ξ z‖ ≤ ‖jet ξ z‖ := StripSobolev.norm_le_norm_jet ξ z
  have hj1 : ‖fderiv ℝ ξ z stdComplexLineImag‖ ≤ ‖jet ξ z‖ := by
    rw [stdComplexLineImag_eq]
    exact StripSobolev.norm_fderiv_zero_one_le_norm_jet ξ z
  have hε : 0 ≤ ε := (norm_nonneg _).trans hξε
  calc _ ≤ A * ε * (‖jet ξ z‖ + ‖jet ξ z‖) := by gcongr
    _ = A * 2 * ε * ‖jet ξ z‖ := by ring
    _ = A * 2 * ε * ‖(x : Lp (V × V × V) p stripMeasure) z‖ := by rw [h₂]

/-- **Uniformly close solutions are close in `W^{1,q}`.** Let the Floer data `(J, K_s, K_t)`, with
`J` of class `C²` and `K_s`, `K_t` of class `C³`, take all their values on a compact set `Q` of
domain points, and let `u` be a `C¹` solution of the Floer equation, of period one in `t`, with
values in a compact set and with `∂_t u` bounded. Let `2 < q < ∞`, and suppose that the linearized
operator `D_u : W^{1,q} → L^q` has closed range and a finite-dimensional kernel. If `v` is a `C¹`
solution of period one in `t` with `‖v - u‖ ≤ ε`, for small `ε`, and `x ∈ W^{1,q}` is represented by
`v - u`, then `‖x‖ ≤ C ε`, where `C` depends only on `u` and the data. -/
theorem exists_pos_forall_norm_le_mul_of_ae_eq_jet_sub {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q)
    (hqt : q ≠ ∞) (huper : ∀ s t, u (s, t + 1) = u (s, t))
    (hcl : IsClosed ((ω.floerSobolevOperator q J Ks Kt u).range : Set (Lp V q stripMeasure)))
    [FiniteDimensional ℝ (ω.floerSobolevOperator q J Ks Kt u).ker] :
    ∃ δ > 0, ∃ C, 0 ≤ C ∧ ∀ v, ContDiff ℝ 1 v → (∀ s t, v (s, t + 1) = v (s, t)) →
      (∀ z, ω.floerOperator J Ks Kt v z = 0) → ∀ ε ≤ δ, (∀ z, ‖v z - u z‖ ≤ ε) → ∀ x : W1p V q,
        ((x : Lp (V × V × V) q stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet (v - u) →
          ‖x‖ ≤ C * ε := by
  -- The operator and the supremum control the `W^{1,q}` norm, as the range of `D_u` is closed.
  obtain ⟨c, hc0, hc⟩ :=
    exists_forall_norm_le_mul_norm_add_norm_continuousValue_of_isClosed_range hq hqt hcl
  obtain ⟨δ, hδ, A, hA, hquad⟩ := exists_pos_forall_norm_floerSobolevOperator_le_mul (p := q)
    hJ hKs hKt hQ hJQ hB hu huB huD hu0
  refine ⟨min δ (1 / (2 * (c * A + 1))), lt_min hδ (by positivity), 2 * c, by positivity,
    fun v hv hvper hv0 ε hε hvu x hxj ↦ ?_⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hvu 0)
  have hD := hquad v hv hv0 ε (hε.trans (min_le_left _ _)) hvu x hxj
  have hcv : ‖continuousValue q x‖ ≤ ε := by
    refine (BoundedContinuousFunction.norm_le hε0).2 fun z ↦ ?_
    rw [coe_continuousValue_eq_of_ae_eq_jet hq hqt (hv.continuous.sub hu.continuous)
      (fun s t ↦ congrArg₂ (· - ·) (hvper s t) (huper s t)) x hxj]
    exact hvu z
  -- For small `ε` the quadratic term is absorbed.
  have hsmall : c * A * ε ≤ 1 / 2 :=
    mul_le_half_of_le_div (by positivity) zero_le_one (hε.trans (min_le_right _ _))
  have h₁ := (hc x).trans (mul_le_mul_of_nonneg_left (add_le_add hD hcv) hc0)
  have h₂ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
  linarith

end TauCeti.SymplecticForm
