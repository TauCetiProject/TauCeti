/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.Manifold
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Narrow
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Rectangle

/-!
# Closed two-forms over Floer cylinders of bounded energy

Let `ω` be a nondegenerate two-form on a closed manifold `M`, `H` a Hamiltonian of period one in
time whose one-periodic orbits are isolated, and `J_t` almost complex structures of period one tamed
by `ω`. The energy of a solution `u` of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0`
on a band `(a, b) × ℝ` controls the integral `∫ u^* ω` up to the Hamiltonian terms. This file shows
that it controls the integral of **every** closed two-form `φ`: for every `E` there is a constant
`C` with `‖∫_{[s₁, s₂] × [0, 1]} u^* φ‖ ≤ C` for all solutions of energy at most `E`, on all bands
and for all heights `s₁ ≤ s₂` (`IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer`,
in the namespace `TauCeti.SmoothTwoForm`). The constant does not depend on the length `s₂ - s₁`.

The pointwise estimate `‖φ(∂_s u, ∂_t u)‖ ≤ A (ρ(u) + 1)`, for the energy density `ρ(u)`, only gives
a bound by `A (E + s₂ - s₁)`, which grows with the length. This is remedied on necks of small
energy: such a neck stays close to a single periodic orbit away from its two ends
(`IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer`), so it is
a narrow cylinder, over which the integral of a closed two-form is bounded through the two end loops
(`TauCeti.exists_pos_forall_exists_forall_norm_rectangleIntegral_le`). A band of energy at most `E`
is cut into a bounded number of necks of small energy.

No bubbling analysis enters, and the solutions need not converge to anything: the derivative of `u`
may be unbounded over the family, but the parts where it is large have bounded length.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity`:
  the pointwise bound `‖φ(∂_s u, ∂_t u)‖ ≤ A (ρ(u) + 1)` for solutions of the Floer equation of an
  arbitrary Hamiltonian perturbation.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer`: the
  integral of a closed two-form over a Floer cylinder is bounded in terms of the energy.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Sections 4.7 (long thin cylinders) and 8.1 (the energy of solutions of the inhomogeneous
  equation).
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Interval Manifold

namespace TauCeti.SmoothTwoForm

/-! ### Cutting an interval into pieces of small energy -/

/-- **Cutting by energy.** Let `f x y` be additive over adjacent subintervals of `[a, b]`, and let
`W` be a continuous function on `[a, b]`, such as the energy of the part of a cylinder below a
height. If `‖f x y‖ ≤ C` whenever `W` grows by at most `δ` from `x` to `y`, then
`‖f x y‖ ≤ (n + 1) C` whenever it grows by at most `(n + 1) δ`. -/
private theorem norm_le_mul_of_forall_sub_le {G : Type*} [NormedAddCommGroup G]
    {f : ℝ → ℝ → G} {W : ℝ → ℝ} {a b δ C : ℝ} (hδ : 0 < δ)
    (hadd : ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, ∀ y ∈ Icc x z, f x y + f y z = f x z)
    (hW : ContinuousOn W (Icc a b))
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → W y - W x ≤ δ → ‖f x y‖ ≤ C) (n : ℕ) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → W y - W x ≤ (n + 1) * δ → ‖f x y‖ ≤ (n + 1) * C := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro x hx y hy hxy hWxy
    push_cast at hWxy ⊢
    have hC : 0 ≤ C := (norm_nonneg _).trans (h x hx x hx le_rfl (by simpa using hδ.le))
    rcases le_or_gt (W y - W x) δ with hle | hlt
    · exact (h x hx y hy hxy hle).trans
        (le_mul_of_one_le_left hC (by linarith [n.cast_nonneg (α := ℝ)]))
    -- Cut at a height where `W` has grown by exactly `δ`.
    obtain ⟨c, hc, hWc⟩ := intermediate_value_Icc hxy (hW.mono (Icc_subset_Icc hx.1 hy.2))
      (show W x + δ ∈ Icc (W x) (W y) from ⟨by linarith, by linarith⟩)
    have hcab : c ∈ Icc a b := ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
    rw [← hadd x hx y hy c hc]
    calc ‖f x c + f c y‖ ≤ ‖f x c‖ + ‖f c y‖ := norm_add_le _ _
      _ ≤ C + (n + 1) * C :=
          add_le_add (h x hx c hcab hc.1 (by linarith)) (ih c hcab y hy hc.2 (by linarith))
      _ = (n + 1 + 1) * C := by ring

variable {E HM M G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {φ : RoughForm I M G 2} {e : M → F}
  {R : F → M} {V : Set F}

/-! ### The pointwise bound -/

/-- **The energy density bounds every two-form along a Floer solution.** Let `ω` be a nondegenerate
two-form on a compact manifold `M` which is a retract of an open subset `V` of a normed space `F`,
through `e : M → V` and `R : V → M` of class `C¹` with `R ∘ e = id`, and let `φ` be a continuous
two-form on `M`. For `c > 0` and `B` there is a constant `A ≥ 0` such that
`‖φ(∂_s u, ∂_t u)‖ ≤ A (ρ + 1)` at every point `z` where `u` solves the Floer equation
`(du - X_K)^{0,1} = 0` for a structure `J` with `c ‖d e v‖² ≤ ω(v, J v)` and data `K` whose
Hamiltonian vector fields have pushforwards by `e` at most `B`; here `ρ` is the energy density of
`u` at `z`. -/
theorem IsNondegenerate.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity [CompactSpace M]
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 0 φ) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (hV : IsOpen V) (heV : ∀ x, e x ∈ V) (hR : ContMDiffOn 𝓘(ℝ, F) I 1 R V)
    (hRe : ∀ x, R (e x) = x) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄ ⦃Ks Kt : ℝ × ℝ → M → ℝ⦄
      ⦃J : AlmostComplexStructure (TangentSpace I (u z))⦄, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      (∀ v, c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J v)) →
      ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Ks z) (u z))‖ ≤ B →
      ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Kt z) (u z))‖ ≤ B →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap →
      ‖φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤
        A * (ω.floerEnergyDensity Ks Kt u z + 1) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  obtain ⟨A, hA₀, hA⟩ := hφ.exists_forall_norm_apply_mfderiv_le_sq he hV heV hR hRe
  refine ⟨A * (8 * (c⁻¹ + B ^ 2)), by positivity, fun u z Ks Kt J hu hJ hBs hBt hfl ↦ ?_⟩
  have hρ := hω.floerEnergyDensity_nonneg_of_mul_sq_le hc.le hJ hfl
  have hd := hω.norm_fderiv_comp_le hc (he.mdifferentiableAt one_ne_zero) hu hJ hBs hBt hfl
  set ρ := ω.floerEnergyDensity Ks Kt u z
  refine (hA u z hu).trans ?_
  rw [mul_assoc]
  gcongr
  calc ‖fderiv ℝ (e ∘ u) z‖ ^ 2 ≤ (2 * (√(ρ / c) + B)) ^ 2 := by gcongr
    _ ≤ 8 * (√(ρ / c) ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (√(ρ / c) - B)]
    _ = 8 * (c⁻¹ * ρ + B ^ 2) := by rw [Real.sq_sqrt (by positivity)]; ring
    _ ≤ 8 * (c⁻¹ + B ^ 2) * (ρ + 1) := by
      have h₁ : 0 ≤ c⁻¹ := by positivity
      nlinarith [mul_nonneg (sq_nonneg B) hρ]

/-! ### Bands of small and of bounded energy -/

section Band

variable {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M} {a b : ℝ}

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- **The bound on a band of bounded length.** If `‖φ(∂_s u, ∂_t u)‖ ≤ A (ρ + 1)` for a function
`ρ` which is continuous on the band `(a, b) × ℝ`, then the integral of `φ` over `[x, y] × [0, 1]` is
at most `A` times the sum of the integral of `ρ` and the length. -/
private theorem norm_rectangleIntegral_le_of_forall_le [IsManifold I 1 M] (hφ : IsSmoothForm I 0 φ)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ))
    (hper : ∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) {ρ : ℝ × ℝ → ℝ} {A : ℝ}
    (hρ : ContinuousOn ρ (Ioo a b ×ˢ univ))
    (h : ∀ z ∈ Ioo a b ×ˢ univ, ‖φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ A * (ρ z + 1))
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x ≤ y) :
    ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ A * ((∫ z in Icc x y ×ˢ Icc 0 1, ρ z) + (y - x)) := by
  have hsub : Icc x y ×ˢ Icc (0 : ℝ) 1 ⊆ Ioo a b ×ˢ univ :=
    prod_mono (Icc_subset_Ioo hx.1 hy.2) (subset_univ _)
  have hρi : IntegrableOn ρ (Icc x y ×ˢ Icc (0 : ℝ) 1) :=
    (hρ.mono hsub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1 : IntegrableOn (fun _ ↦ (1 : ℝ)) (Icc x y ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨u', hu', -, heq⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioo_prod (n := 1)
    hx.1 hy.2 hu hper
  rw [← hφ.setIntegral_eq_rectangleIntegral_of_eqOn hu' (Prod.mk_le_mk.2 ⟨hxy, zero_le_one⟩)
    fun z hz ↦ (heq z ⟨hz.1.1, hz.2.1⟩).symm, ← Icc_prod_Icc]
  refine (norm_integral_le_of_norm_le ((hρi.add h1).const_mul A)
    (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc)
      fun z hz ↦ h z (hsub hz))).trans_eq ?_
  rw [integral_const_mul]
  congr 1
  refine (integral_add hρi h1).trans (congrArg _ ?_)
  rw [setIntegral_const, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Icc_of_le hxy, Real.volume_real_Icc_of_le zero_le_one]
  simp

/-- The energy density of a Floer cylinder of class `C¹` on the band `(a, b) × ℝ` is continuous
there. -/
private theorem IsNondegenerate.continuousOn_floerEnergyDensity_band [FiniteDimensional ℝ E]
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ)) :
    ContinuousOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (Ioo a b ×ˢ univ) := by
  have h₀ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ)) := contMDiff_const
  have h₁ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun (w : ℝ × ℝ) (x : M) ↦ H w.2 x) := by
    rw [zero_add]
    exact hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  exact ω.continuousOn_floerEnergyDensity (isOpen_Ioo.prod isOpen_univ) hu
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) h₀).continuous.continuousOn
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) h₁).continuous.continuousOn

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- The norm of the integral of a continuous two-form over a band is at most the sum of those over
the three parts into which it is cut. -/
private theorem norm_rectangleIntegral_le_add_add [IsManifold I 1 M] (hφ : IsSmoothForm I 0 φ)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ)) {x x₁ y₁ y : ℝ} (hx : x ∈ Ioo a b)
    (hy : y ∈ Ioo a b) (h₀ : x ≤ x₁) (h₁ : x₁ ≤ y₁) (h₂ : y₁ ≤ y) :
    ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ ‖rectangleIntegral φ u (x, 0) (x₁, 1)‖ +
      ‖rectangleIntegral φ u (x₁, 0) (y₁, 1)‖ + ‖rectangleIntegral φ u (y₁, 0) (y, 1)‖ := by
  have hU : IsOpen (Ioo a b ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hsub (x' : ℝ) (hx' : x ≤ x') (hxy : x' ≤ y) :
      [[x', y]] ×ˢ [[(0 : ℝ), 1]] ⊆ Ioo a b ×ˢ univ := by
    rw [uIcc_of_le hxy]
    exact prod_mono (Icc_subset_Ioo (hx.1.trans_le hx') hy.2) (subset_univ _)
  rw [← rectangleIntegral_add_adjacent_fst_of_contMDiffOn hφ hU hu (a := (x, 0)) (b := (y, 1))
      (c := x₁) (hsub x le_rfl (by linarith)) (Icc_subset_uIcc ⟨h₀, by linarith⟩),
    ← rectangleIntegral_add_adjacent_fst_of_contMDiffOn hφ hU hu (a := (x₁, 0)) (b := (y, 1))
      (c := y₁) (hsub x₁ h₀ (by linarith)) (Icc_subset_uIcc ⟨h₁, h₂⟩), ← add_assoc]
  exact norm_add₃_le

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- **The bound on a part of a band.** Under the hypotheses of
`norm_rectangleIntegral_le_of_forall_le` with `ρ ≥ 0`, if the integral of `ρ` over `[x, y] × [0, 1]`
is at most `δ`, then the integral of `φ` over a part of length at most `ℓ` is at most
`A (δ + ℓ)`. -/
private theorem norm_rectangleIntegral_le_of_forall_le_of_mem [IsManifold I 1 M]
    (hφ : IsSmoothForm I 0 φ) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ))
    (hper : ∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) {ρ : ℝ × ℝ → ℝ} {A δ ℓ : ℝ}
    (hA₀ : 0 ≤ A) (hρ : ContinuousOn ρ (Ioo a b ×ˢ univ)) (hρ₀ : ∀ z ∈ Ioo a b ×ˢ univ, 0 ≤ ρ z)
    (h : ∀ z ∈ Ioo a b ×ˢ univ, ‖φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ A * (ρ z + 1))
    {x y x' y' : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hE : ∫ z in Icc x y ×ˢ Icc 0 1, ρ z ≤ δ) (hx' : x ≤ x') (hxy' : x' ≤ y') (hy' : y' ≤ y)
    (hℓ : y' - x' ≤ ℓ) : ‖rectangleIntegral φ u (x', 0) (y', 1)‖ ≤ A * (δ + ℓ) := by
  have hsub : Icc x y ×ˢ Icc (0 : ℝ) 1 ⊆ Ioo a b ×ˢ univ :=
    prod_mono (Icc_subset_Ioo hx.1 hy.2) (subset_univ _)
  refine (norm_rectangleIntegral_le_of_forall_le hφ hu hper hρ h
    ⟨hx.1.trans_le hx', by linarith [hy.2]⟩ ⟨by linarith [hx.1], hy'.trans_lt hy.2⟩ hxy').trans ?_
  gcongr
  exact (setIntegral_mono_set ((hρ.mono hsub).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)) (ae_restrict_of_forall_mem
      (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ hρ₀ z (hsub hz)) (Eventually.of_forall
        (prod_mono (Icc_subset_Icc hx' hy') subset_rfl))).trans hE

/-- The energy of a part of a band as a lower integral over the open band. -/
private theorem setLIntegral_ofReal_le_of_setIntegral_le {ρ : ℝ × ℝ → ℝ} {δ x y : ℝ}
    (hρ : ContinuousOn ρ (Ioo a b ×ˢ univ)) (hρ₀ : ∀ z ∈ Ioo a b ×ˢ univ, 0 ≤ ρ z)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hE : ∫ z in Icc x y ×ˢ Icc 0 1, ρ z ≤ δ) :
    ∫⁻ z in Ioo x y ×ˢ Icc 0 1, ENNReal.ofReal (ρ z) ≤ ENNReal.ofReal δ := by
  have hsub : Icc x y ×ˢ Icc (0 : ℝ) 1 ⊆ Ioo a b ×ˢ univ :=
    prod_mono (Icc_subset_Ioo hx.1 hy.2) (subset_univ _)
  refine (lintegral_mono_set (prod_mono Ioo_subset_Icc_self subset_rfl)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((hρ.mono hsub).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)) (ae_restrict_of_forall_mem
      (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ hρ₀ z (hsub hz))]
  exact ENNReal.ofReal_le_ofReal hE

/-- **The middle part of a small-energy neck is a narrow cylinder.** Let `u` be a Floer cylinder on
the band `(x, y) × ℝ` whose loops at the heights in `[x + η₀, y - η₀]` are `ε / 2`-close to one loop
`o` after `e`, with energy density at most `A₁` on `[x + 1, y - 1]`. Then a bound `C` for the
integral of `φ` over narrow cylinders whose end loops have velocities at most
`2 (√(A₁ / c) + max B 0)` applies between the heights `x + η` and `y - η`, for `η ≥ η₀, 1`. -/
private theorem IsNondegenerate.norm_rectangleIntegral_middle_le
    (hω : ω.IsNondegenerate) (he : ContMDiff I 𝓘(ℝ, F) 1 e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hB : ∀ t x, ‖mvfderiv I e x (ω.hamiltonianVectorField (H t) x)‖ ≤ B) {x y : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo x y ×ˢ univ))
    (hfl : ∀ z ∈ Ioo x y ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    {ε η₀ η A₁ C : ℝ} {o : ℝ → M} (hη₀ : η₀ ≤ η) (hη₁ : 1 ≤ η) (hxy : x + η ≤ y - η)
    (ho : ∀ s ∈ Icc (x + η₀) (y - η₀), ∀ t, dist (e (u (s, t))) (e (o t)) < ε / 2)
    (hA₁ : ∀ z : ℝ × ℝ, z.1 ∈ Icc (x + 1) (y - 1) →
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ A₁)
    (hC : (∀ s ∈ [[x + η, y - η]], ∀ t, dist (e (u (x + η, t))) (e (u (s, t))) ≤ ε) →
      (∀ t, ‖fderiv ℝ (e ∘ u) (x + η, t)‖ ≤ 2 * (√(A₁ / c) + max B 0)) →
      (∀ t, ‖fderiv ℝ (e ∘ u) (y - η, t)‖ ≤ 2 * (√(A₁ / c) + max B 0)) →
      ‖rectangleIntegral φ u (x + η, 0) (y - η, 1)‖ ≤ C) :
    ‖rectangleIntegral φ u (x + η, 0) (y - η, 1)‖ ≤ C := by
  have hderiv (s : ℝ) (hs : s ∈ Icc (x + 1) (y - 1)) (t : ℝ) :
      ‖fderiv ℝ (e ∘ u) (s, t)‖ ≤ 2 * (√(A₁ / c) + max B 0) := by
    have hs' : ((s, t) : ℝ × ℝ) ∈ Ioo x y ×ˢ univ :=
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ _⟩
    exact hω.norm_fderiv_comp_le_of_floerEnergyDensity_le hc (he.mdifferentiableAt one_ne_zero)
      ((hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hs')).mdifferentiableAt one_ne_zero)
      (hJc t (u (s, t))) ((norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e _).trans
        (le_max_right B 0)) ((hB t _).trans (le_max_left B 0)) (hfl _ hs') (hA₁ (s, t) hs)
  refine hC (fun s hs t ↦ ?_) (hderiv _ ⟨by linarith, by linarith⟩)
    (hderiv _ ⟨by linarith, by linarith⟩)
  rw [uIcc_of_le hxy] at hs
  have h₁ := ho (x + η) ⟨by linarith, by linarith⟩ t
  have h₂ := ho s ⟨by linarith [hs.1], by linarith [hs.2]⟩ t
  linarith [dist_triangle_right (e (u (x + η, t))) (e (u (s, t))) (e (o t))]

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- A map `e` with a differentiable left inverse has injective derivative. -/
private theorem injective_mvfderiv_of_leftInverse (he : ContMDiff I 𝓘(ℝ, F) 1 e) (hV : IsOpen V)
    (heV : ∀ x, e x ∈ V) (hR : ContMDiffOn 𝓘(ℝ, F) I 1 R V) (hRe : LeftInverse R e) (p : M) :
    Injective (mvfderiv I e p) :=
  fun _ _ h ↦ mfderiv_injective_of_leftInverse (I := I) (J := 𝓘(ℝ, F)) (x := p)
    ((hR.contMDiffAt (hV.mem_nhds (heV p))).mdifferentiableAt one_ne_zero)
    (he.mdifferentiableAt one_ne_zero) hRe h

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- **From small to bounded energy.** Let `ρ ≥ 0` be continuous on a band, with integral at most
`E₀` over one period of the band. If the integral of `φ` over `[x, y] × [0, 1]` is at most `C`
whenever that of `ρ` is at most `δ`, then it is always at most `(⌈E₀ / δ⌉ + 1) C`. -/
private theorem norm_rectangleIntegral_le_mul_of_setLIntegral_le [IsManifold I 1 M]
    (hφ : IsSmoothForm I 0 φ) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ))
    {ρ : ℝ × ℝ → ℝ} {δ C E₀ : ℝ} (hρ : ContinuousOn ρ (Ioo a b ×ˢ univ))
    (hρ₀ : ∀ z ∈ Ioo a b ×ˢ univ, 0 ≤ ρ z) (hδ : 0 < δ)
    (hC : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → ∫ z in Icc x y ×ˢ Icc 0 1, ρ z ≤ δ →
      ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ C)
    (hE : ∫⁻ z in Ioo a b ×ˢ Icc 0 1, ENNReal.ofReal (ρ z) ≤ ENNReal.ofReal E₀) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x ≤ y) :
    ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ (⌈max E₀ 0 / δ⌉₊ + 1) * C := by
  have hI : Icc x y ⊆ Ioo a b := Icc_subset_Ioo hx.1 hy.2
  have hcont : ContinuousOn ρ (Icc x y ×ˢ Icc 0 1) := hρ.mono (prod_mono hI (subset_univ _))
  have hint : IntegrableOn ρ (Icc x y ×ˢ Icc 0 1) :=
    hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hslice := integrableOn_setIntegral_slice hint
  -- The energy `W s` of the part `[x, s] × [0, 1]`.
  set W : ℝ → ℝ := fun s ↦ ∫ r in x..s, ∫ t in Icc 0 1, ρ (r, t)
  have hW : ContinuousOn W (Icc x y) := by
    rw [← uIcc_of_le hxy] at hslice ⊢
    exact intervalIntegral.continuousOn_primitive_interval hslice
  have hWsub (x' : ℝ) (hx' : x' ∈ Icc x y) (y' : ℝ) (hy' : y' ∈ Icc x y) (h : x' ≤ y') :
      W y' - W x' = ∫ z in Icc x' y' ×ˢ Icc 0 1, ρ z := by
    have hii (s : ℝ) (hs : s ∈ Icc x y) :
        IntervalIntegrable (fun r ↦ ∫ t in Icc 0 1, ρ (r, t)) volume x s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2
        (hslice.mono_set (Icc_subset_Icc_right hs.2))
    rw [intervalIntegral.integral_interval_sub_left (hii _ hy') (hii _ hx'),
      intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc,
      setIntegral_setIntegral_slice_eq_setIntegral_rect
        (hint.mono_set (prod_mono (Icc_subset_Icc hx'.1 hy'.2) subset_rfl))]
  refine norm_le_mul_of_forall_sub_le (f := fun x y ↦ rectangleIntegral φ u (x, 0) (y, 1)) hδ
    (fun x' hx' z hz y' hy' ↦ rectangleIntegral_add_adjacent_fst_of_contMDiffOn hφ
      (isOpen_Ioo.prod isOpen_univ) hu (a := (x', 0)) (b := (z, 1)) (prod_mono ?_ (subset_univ _))
      (Icc_subset_uIcc hy')) hW
    (fun x' hx' y' hy' h hW' ↦ hC x' (hI hx') y' (hI hy') h (hWsub x' hx' y' hy' h ▸ hW')) _ x
    (left_mem_Icc.2 hxy) y (right_mem_Icc.2 hxy) hxy ?_
  · rw [uIcc_of_le (hy'.1.trans hy'.2)]
    exact (Icc_subset_Icc hx'.1 hz.2).trans hI
  · rw [hWsub x (left_mem_Icc.2 hxy) y (right_mem_Icc.2 hxy) hxy]
    refine (integrableOn_and_setIntegral_le_of_nonneg_of_setLIntegral_ofReal_le
      hint.aestronglyMeasurable (fun z hz ↦ hρ₀ z ⟨hI hz.1, mem_univ _⟩)
      (prod_mono hI subset_rfl) (le_max_right E₀ 0)
      (hE.trans (ENNReal.ofReal_le_ofReal (le_max_left E₀ 0)))).2.trans ?_
    have := (div_le_iff₀ hδ).1 (Nat.le_ceil (max E₀ 0 / δ))
    nlinarith

/-- **The bound over a part of bounded length.** For a continuous two-form `φ` there is a constant
`A` such that the integral of `φ` over a part of length at most `ℓ` of a Floer cylinder on a band,
inside a part of energy at most `δ`, is at most `A (δ + ℓ)`. -/
private theorem IsNondegenerate.exists_forall_norm_rectangleIntegral_le_mul_add
    [FiniteDimensional ℝ E] [CompactSpace M] (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 0 φ)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (hV : IsOpen V) (heV : ∀ x, e x ∈ V)
    (hR : ContMDiffOn 𝓘(ℝ, F) I 1 R V) (hRe : LeftInverse R e)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hB : ∀ t x, ‖mvfderiv I e x (ω.hamiltonianVectorField (H t) x)‖ ≤ B) :
    ∃ A, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      ∀ ⦃x y δ : ℝ⦄, x ∈ Ioo a b → y ∈ Ioo a b →
      ∫ z in Icc x y ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ δ →
      ∀ ⦃x' y' ℓ : ℝ⦄, x ≤ x' → x' ≤ y' → y' ≤ y → y' - x' ≤ ℓ →
      ‖rectangleIntegral φ u (x', 0) (y', 1)‖ ≤ A * (δ + ℓ) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  obtain ⟨A, hA₀, hA⟩ := hω.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity hφ he hV heV
    hR hRe hc (max B 0)
  exact ⟨A, fun u a b hu hper hfl x y δ hx hy hE x' y' ℓ ↦
    norm_rectangleIntegral_le_of_forall_le_of_mem hφ hu hper hA₀
      (hω.continuousOn_floerEnergyDensity_band hH hu)
      (fun z hz ↦ hω.floerEnergyDensity_nonneg_of_mul_sq_le hc.le (hJc z.2 (u z)) (hfl z hz))
      (fun z hz ↦ hA ((hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        hz)).mdifferentiableAt one_ne_zero) (hJc z.2 (u z))
        ((norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e _).trans (le_max_right B 0))
        ((hB z.2 _).trans (le_max_left B 0)) (hfl z hz)) hx hy hE⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompactSpace M] [I.Boundaryless]

/-- **The bound over a neck of small energy.** Let `M` be a retract of the open subset `V` of `F`
through `e` and `R`, and let `ω`, `H` and `J` satisfy the hypotheses of the theorem on small-energy
necks. There are `δ > 0` and `C` such that the integral of the closed two-form `φ` over the part
`[x, y] × [0, 1]` of a Floer cylinder on a band is at most `C` as soon as the energy of that part is
at most `δ`. -/
private theorem IsNondegenerate.exists_pos_forall_norm_rectangleIntegral_le_of_setIntegral_le
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (he : ContMDiff I 𝓘(ℝ, F) 2 e) (hV : IsOpen V) (heV : ∀ x, e x ∈ V)
    (hR : ContMDiffOn 𝓘(ℝ, F) I 2 R V) (hRe : LeftInverse R e)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x) :
    ∃ δ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y →
      ∫ z in Icc x y ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ δ →
      ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have he₁ := he.of_le one_le_two
  have hR₁ := hR.of_le one_le_two
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  have hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H) := hH.of_le (by norm_num)
  have hde := injective_mvfderiv_of_leftInverse he₁ hV heV hR₁ hRe
  have hX := hω.contDiffOn_hamiltonianVectorFieldInChartAt_snd (n := 2) (hH.of_le (by norm_num))
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le hH₁ hHper he₁
  -- The constants of parts of bounded length, of narrow cylinders and of small-energy necks.
  obtain ⟨A, hA⟩ := hω.exists_forall_norm_rectangleIntegral_le_mul_add hφ₀ he₁ hV heV hR₁ hRe
    hH₁ hc hJc hB
  obtain ⟨ε, hε, hnarrow⟩ := exists_pos_forall_exists_forall_norm_rectangleIntegral_le hφ hdφ he hV
    heV hR hRe
  obtain ⟨δ₁, hδ₁, A₁, hA₁⟩ := hω.exists_pos_forall_floerEnergyDensity_le_of_setLIntegral_le hHper
    hJ hX (fun _ ↦ he₁.mdifferentiableAt one_ne_zero) hRe.injective hde hc hJc hB
  obtain ⟨δ₀, hδ₀, η₀, -, hneck⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer
      (hH.of_le (by norm_num)) hHper hJ hX he₁ hRe.injective hde hc hJc hiso (half_pos hε)
  obtain ⟨C, hC⟩ := hnarrow (2 * (√(A₁ / c) + max B 0))
  set δ := min δ₁ (δ₀ / 2)
  set η := max η₀ 1
  refine ⟨δ, lt_min hδ₁ (half_pos hδ₀), max (A * (δ + 2 * η)) (A * (δ + η) + C + A * (δ + η)),
    fun u a b hu hper hfl x hx y hy hxy hE ↦ ?_⟩
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ) := hu.of_le (by norm_num)
  have hρc := hω.continuousOn_floerEnergyDensity_band hH₁ hu₁
  have hρ₀ := fun z hz ↦ hω.floerEnergyDensity_nonneg_of_mul_sq_le hc.le (hJc z.2 (u z)) (hfl z hz)
  have hpart := hA hu₁ hper hfl hx hy hE
  rcases le_or_gt (y - x) (2 * η) with hshort | hlong
  · exact (hpart le_rfl hxy le_rfl hshort).trans (le_max_left _ _)
  -- A long neck of small energy is narrow between the heights `x + η` and `y - η`.
  obtain ⟨hη₀, hη₁⟩ : η₀ ≤ η ∧ 1 ≤ η := max_le_iff.1 le_rfl
  have hsub : Ioo x y ×ˢ (univ : Set ℝ) ⊆ Ioo a b ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo hx.1.le hy.2.le) subset_rfl
  have hlin := setLIntegral_ofReal_le_of_setIntegral_le hρc hρ₀ hx hy hE
  have hu' := hu.mono hsub
  have hper' : ∀ s ∈ Ioo x y, Periodic (fun t ↦ u (s, t)) 1 := fun s hs ↦
    hper s (Ioo_subset_Ioo hx.1.le hy.2.le hs)
  obtain ⟨o, -, ho⟩ := hneck (by linarith) hu' hper' (fun z hz ↦ hfl z (hsub hz)) (hlin.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hδ₀).2 ((min_le_right _ _).trans_lt (half_lt_self hδ₀))))
  have hmid := hω.norm_rectangleIntegral_middle_le (φ := φ) he₁ hc hJc hB (hu₁.mono hsub)
    (fun z hz ↦ hfl z (hsub hz)) hη₀ hη₁ (by linarith) ho
    (hA₁ hu' hper' (fun z hz ↦ hfl z (hsub hz))
      (hlin.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
    (hC ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (hu'.of_le (by norm_num)) hper')
  refine (norm_rectangleIntegral_le_add_add hφ₀ hu₁ hx hy (x₁ := x + η) (y₁ := y - η)
    (by linarith) (by linarith) (by linarith)).trans (le_trans ?_ (le_max_right _ _))
  exact add_le_add (add_le_add (hpart le_rfl (by linarith) (by linarith) (by linarith)) hmid)
    (hpart (by linarith) (by linarith) le_rfl (by linarith))

omit [FiniteDimensional ℝ F] in
/-- **Closed two-forms over Floer cylinders of bounded energy.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`, `H` a `C³` Hamiltonian of period one in time whose one-periodic
orbits are isolated, and `J_t` almost complex structures of period one, `C²` in charts and tamed by
`ω`. For every closed `C¹` two-form `φ` on `M` and every `E` there is a constant `C` such that
`‖∫_{[x, y] × [0, 1]} u^* φ‖ ≤ C` for every solution `u` of the Floer equation on a band
`(a, b) × ℝ`, periodic in `t` and of energy at most `E`, and all heights `x ≤ y` in `(a, b)`. The
constant does not depend on the band or on the length `y - x`. -/
theorem IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer [T2Space M]
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target)) (hJper : Periodic J 1)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
          ENNReal.ofReal E₀ →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ C := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun u ↦ (hM.false (u 0)).elim⟩
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  obtain ⟨W, -, hKW, n, e, he, V, hV, heV, R, hR, -, hRe⟩ :=
    isCompact_univ.exists_euclidean_retraction (I := I) (univ_nonempty (α := M))
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := he.of_le (by simp)
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic_of_snd one_pos
    hJper isCompact_univ (fun α _ ↦ (hJ α).continuousOn) (fun t _ x _ ↦ hJt t x) he₁
  obtain ⟨δ, hδ, C, hC⟩ := hω.exists_pos_forall_norm_rectangleIntegral_le_of_setIntegral_le hφ hdφ
    (he.of_le (by simp)) hV (fun x ↦ heV (mem_image_of_mem e (hKW (mem_univ x))))
    (hR.of_le (by simp)) (fun x ↦ hRe x (hKW (mem_univ x))) hH hHper hJ hc
    (fun t x ↦ hJc t x (mem_univ x)) hiso
  refine ⟨(⌈max E₀ 0 / δ⌉₊ + 1) * C, fun u a b hu hper hfl hE x hx y hy hxy ↦ ?_⟩
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ) := hu.of_le (by norm_num)
  exact norm_rectangleIntegral_le_mul_of_setLIntegral_le (hφ.of_le (by norm_num)) hu₁
    (hω.continuousOn_floerEnergyDensity_band (hH.of_le (by norm_num)) hu₁)
    (fun z hz ↦ hω.floerEnergyDensity_nonneg_of_mul_sq_le hc.le (hJc z.2 (u z) (mem_univ _))
      (hfl z hz)) hδ (hC hu hper hfl) hE hx hy hxy

end Band

end TauCeti.SmoothTwoForm
