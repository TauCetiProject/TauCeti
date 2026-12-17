/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.BoundaryMeanValue
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.SmallHamiltonian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Geometry.Symplectic.Floer.Compactness.Basic
import TauCeti.Geometry.Symplectic.Floer.StripAction.Isotropic

/-!
# Floer strips of small energy for small Hamiltonians are time-independent

Let `(V, ω)` be a symplectic vector space whose inner product is the metric `ω(·, J ·)` of a
constant compatible almost complex structure `J`, let `L ⊆ V` be an isotropic subspace, for
instance a Lagrangian one, and let `H : V → ℝ` be an autonomous `C³` Hamiltonian whose gradient
is tangent to `L` along `L`. Let `K ⊆ V` be compact. For `ε ∈ ℝ` consider the Floer strips of
`ε H` with boundary on `L`: maps `u : ℝ × ℝ → V` solving `∂s u + J (∂t u - ε X_H(u)) = 0` on the
strip `ℝ × [0, 1]`, with `u(s, 0), u(s, 1) ∈ L` and image of the strip in `K`. In the cotangent
model `V × V` with the zero section `L = V × {0}` and `H(q, p) = h(q)` these are the strips counted
by the Floer differential of the zero section and the graph of `-ε dh`.

**The a priori bound.** There are `δ > 0` and `M` such that every such strip whose Floer energy
over `ℝ × [0, 1]` is at most `δ` satisfies `‖du‖ ≤ M` on the strip, for every `ε ∈ [-1, 1]`
(`exists_pos_forall_norm_fderiv_le_of_setLIntegral_floerEnergyDensity_le_of_isIsotropic`). On the
strip the Floer energy density is `‖∂s u‖²`. Near the lower edge the boundary mean-value inequality
for Floer half-discs
(`TauCeti.Floer.exists_pos_forall_pi_mul_sq_mul_norm_fderivWithin_one_sq_le_of_small_energy`)
bounds `∂s u` on half-discs of a fixed radius `r₀`, chosen so that their area `π r₀²` is small; the
same half-discs, lifted off the edge, cover the lower half of the strip. The strip turned upside
down, `(s, t) ↦ u(-s, 1 - t)`, is a strip of `-ε H` with the same energy, which treats the upper
half. Finally `∂t u = J ∂s u + ε X_H(u)` is bounded on `K`.

**Time independence.** If moreover `‖dX_H‖ ≤ a` and `‖d²X_H‖ ≤ c` everywhere, there are `ε₀ > 0`
and `δ > 0` such that for `|ε| ≤ ε₀` every such strip of energy at most `δ` is independent of `t`
on the strip, and `γ(s) = u(s, 0)` is a downward gradient line of `ε H` in `L`
(`exists_pos_forall_eqOn_comp_fst_of_setLIntegral_floerEnergyDensity_le_of_isIsotropic`).
The bound `M` does not depend on `ε`, so the smallness condition `|ε| c M < 2 (π - |ε| a)²` of
`TauCeti.SymplecticForm.eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_isIsotropic` holds
for small `ε`.

**Strips between constant chords.** A strip of `ε H` whose paths `u(s, ·)` converge in `C¹` to
constant paths at points `p₀` and `p₁` as `s → -∞` and `s → ∞` has energy `ε (H(p₀) - H(p₁))`
(`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_eq_of_tendstoUniformlyOn_of_isIsotropic`).
Both points lie in `K`, so this is at most `2 |ε| sup_K |H|`, below `δ` for small `ε`. Hence for
small `ε` every such strip is a time-independent negative gradient line, with no energy bound
assumed (`exists_pos_forall_eqOn_comp_fst_of_tendstoUniformlyOn_of_isIsotropic`).

This is the strip counterpart of
`TauCeti.Geometry.Symplectic.Floer.TimeIndependent.SmallEnergy.Basic`, and the step of Floer's
comparison of the Floer complex of `L` and its image under the time-one flow of a `C²`-small
Hamiltonian with the Morse complex that identifies the strips between constant chords with
negative gradient lines.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.3
  (the boundary mean-value inequality).
-/

public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Gradient RealInnerProductSpace ENNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V} {H : V → ℝ} {L : Submodule ℝ V}

/-- The closed strip `0 ≤ im y ≤ 1` of `ℂ`. -/
private abbrev strip : Set ℂ := {y | y.im ∈ Icc (0 : ℝ) 1}

private theorem measurableSet_strip : MeasurableSet strip :=
  measurableSet_Icc.preimage measurable_im

variable (ω H) in
/-- The Hamiltonian one-form `ζ ↦ (im ζ) X_H(x)` of `H dt` in the complex coordinate. -/
private noncomputable abbrev oneForm (x : V) : ℂ →L[ℝ] V :=
  imCLM.smulRight (ω.hamiltonianVectorField H x)

/-- The Floer equation `∂s u + J (∂t u - ε X_H(u)) = 0`, solved for `∂t u`. -/
private theorem fderiv_stdComplexLineImag_eq {u : ℝ × ℝ → V} {ε : ℝ} {z : ℝ × ℝ}
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun _ x ↦ ε * H x) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    fderiv ℝ u z stdComplexLineImag =
      J (fderiv ℝ u z stdComplexLineReal) + ε • ω.hamiltonianVectorField H (u z) := by
  have h := (ω.isComplexLinearMap_perturbedFDeriv_iff_fderiv_stdComplexLineImag_sub
    (J := fun _ _ ↦ J)).1 hfl
  simp only [hamiltonianOneForm_apply, hamiltonianVectorField_const,
    hamiltonianVectorField_const_mul', stdComplexLineImag_fst, stdComplexLineImag_snd,
    stdComplexLineReal_fst, stdComplexLineReal_snd, zero_smul, one_smul, Pi.zero_apply,
    Pi.smul_apply, zero_add, add_zero, sub_zero] at h
  rw [← h, sub_add_cancel]

/-- The Floer equation `∂s u + J (∂t u - ε X_H(u)) = 0` at `equivRealProdCLM y`, in the complex
coordinate: `∂ₜu' - ε X(u') i = J (∂ₛu' - ε X(u') 1)` for `u' = u ∘ equivRealProdCLM` and the
one-form `X(x) ζ = (im ζ) X_H(x)`. -/
private theorem fderiv_comp_I_sub_eq {u : ℝ × ℝ → V} {ε : ℝ} {y : ℂ}
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun _ x ↦ ε * H x) u (equivRealProdCLM y) :
        ℝ × ℝ →ₗ[ℝ] V)) :
    fderiv ℝ (u ∘ equivRealProdCLM) y I - ε • oneForm ω H (u (equivRealProdCLM y)) I =
      J.toLinearMap.toContinuousLinearMap (fderiv ℝ (u ∘ equivRealProdCLM) y 1 -
        ε • oneForm ω H (u (equivRealProdCLM y)) 1) := by
  have h := (ω.isComplexLinearMap_perturbedFDeriv_iff_fderiv_comp_equivRealProdCLM_I_sub
    (J := fun _ _ ↦ J)).1 hfl
  simpa [hamiltonianOneForm_apply, hamiltonianVectorField_const, hamiltonianVectorField_const_mul',
    equivRealProdCLM_apply] using h

/-- On the strip the Floer energy density of a solution of `∂s u + J (∂t u - ε X_H(u)) = 0` is
`‖∂s u‖²`. -/
private theorem floerEnergyDensity_eq_norm_sq (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) {u : ℝ × ℝ → V}
    {ε : ℝ} {z : ℝ × ℝ}
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun _ x ↦ ε * H x) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ x ↦ ε * H x) u z =
      ‖fderiv ℝ u z stdComplexLineReal‖ ^ 2 := by
  rw [floerEnergyDensity_eq_of_isComplexLinearMap ω hfl, hg, real_inner_self_eq_norm_sq,
    perturbedFDeriv_apply_stdComplexLineReal, hamiltonianVectorField_const, Pi.zero_apply,
    sub_zero]

/-- A Floer energy bound over `ℝ × [0, 1]` bounds the energy `∫ ‖∂ₛu'‖²` of
`u' = u ∘ equivRealProdCLM` over the strip `0 ≤ im y ≤ 1`. -/
private theorem lintegral_strip_le (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) {u : ℝ × ℝ → V} {ε δ : ℝ}
    (hfl : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun _ x ↦ ε * H x) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in univ ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ x ↦ ε * H x) u z) ≤
      ENNReal.ofReal δ) :
    ∫⁻ y in strip, ENNReal.ofReal (‖fderiv ℝ (u ∘ equivRealProdCLM) y 1‖ ^ 2) ≤
      ENNReal.ofReal δ := by
  have hpre : (measurableEquivRealProd : ℂ → ℝ × ℝ) ⁻¹' (univ ×ˢ Icc 0 1) = strip := by
    ext y
    simp [measurableEquivRealProd_apply]
  rw [← (volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    measurableEquivRealProd.measurableEmbedding _ _), hpre] at hE
  refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_strip fun y hy ↦ ?_)) hE
  rw [fderiv_comp_equivRealProdCLM_one, measurableEquivRealProd_apply, ← equivRealProdCLM_apply,
    floerEnergyDensity_eq_norm_sq hg (hfl _ hy)]

/-- A half-disc of radius `r₀ ≤ 1` placed at the foot of a point `y` of the lower half of the strip,
or lifted off the edge by `im y - r₀ / 2` when `y` is further up, contains `B_{r₀/2}(y)` and lies in
the strip. -/
private theorem exists_ball_subset_ball_and_inter_ball_subset_strip {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) {y : ℂ} (hy : y.im ∈ Icc (0 : ℝ) (1 / 2)) :
    ∃ x₀ : ℂ, 0 ≤ x₀.im ∧ ball y (r₀ / 2) ⊆ ball x₀ r₀ ∧
      {y' : ℂ | 0 ≤ y'.im} ∩ ball x₀ r₀ ⊆ strip := by
  set x₀ : ℂ := ⟨y.re, max 0 (y.im - r₀ / 2)⟩
  have hx₀im : x₀.im = max 0 (y.im - r₀ / 2) := rfl
  refine ⟨x₀, hx₀im ▸ le_max_left _ _, Metric.ball_subset_ball' ?_, fun y' hy' ↦ ?_⟩
  · rw [dist_of_re_eq (z := y) (w := x₀) rfl, Real.dist_eq, hx₀im]
    rcases le_total 0 (y.im - r₀ / 2) with h | h
    · rw [max_eq_right h, sub_sub_cancel, abs_of_pos (by positivity)]
      linarith
    · rw [max_eq_left h, sub_zero, abs_of_nonneg hy.1]
      linarith
  · have h := (abs_im_le_norm (y' - x₀)).trans_lt (mem_ball_iff_norm.1 hy'.2)
    rw [sub_im, abs_lt] at h
    have hx₀' : x₀.im ≤ 1 / 2 - r₀ / 2 := hx₀im ▸ max_le (by linarith) (by linarith [hy.2])
    exact ⟨hy'.1, by linarith⟩

/-- The constant structure `J` and the one-form `oneForm` satisfy the boundary conditions of the
boundary mean-value inequality along an isotropic `L` to which the gradient of `H` is tangent:
`J` maps `L` into `Lᗮ`, and `X(x) i - J X(x) 1 = X_H(x) ∈ Lᗮ` for `x ∈ L`, since
`J X_H(x) = -∇H(x) ∈ L`. -/
private theorem inner_apply_eq_zero_and_inner_oneForm_eq_zero (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL : ω.IsIsotropic L) (hHL : ∀ x ∈ L, ∇ H x ∈ L) :
    (∀ x ∈ (L : Set V) ∩ univ, ∀ v ∈ L, ∀ w ∈ L,
      ⟪v, (fun _ : V ↦ J.toLinearMap.toContinuousLinearMap) x w⟫ = 0) ∧
    ∀ x ∈ (L : Set V) ∩ univ, ∀ v ∈ L, ⟪v, oneForm ω H x I -
      (fun _ : V ↦ J.toLinearMap.toContinuousLinearMap) x (oneForm ω H x 1)⟫ = 0 := by
  refine ⟨fun _ _ v hv w hw ↦ ?_, fun x hx v hv ↦ ?_⟩
  · rw [LinearMap.coe_toContinuousLinearMap', ← hg]
    simp [AlmostComplexStructure.apply_apply, isIsotropic_iff.1 hL v hv w hw]
  · simp only [ContinuousLinearMap.smulRight_apply, imCLM_apply, I_im, one_im, one_smul,
      zero_smul, map_zero, sub_zero]
    rw [← hg, apply_hamiltonianVectorField_eq_neg_gradient hg]
    exact isIsotropic_iff.1 hL v hv _ (L.neg_mem (hHL x hx.1))

/-- **The a priori bound on the lower half of the strip.** In the complex coordinate, there are
`δ > 0` and `M` such that every solution `w` of `∂ₜw - ε X(w) i = J (∂ₛw - ε X(w) 1)` on the strip
`0 ≤ im y ≤ 1`, for `|ε| ≤ 1`, with `w(y) ∈ L` on the real axis, image of the strip in `K` and
energy `∫ ‖∂ₛw‖²` at most `δ` over the strip, satisfies `‖∂ₛw(y)‖ ≤ M` for `0 ≤ im y ≤ 1/2`. -/
private theorem exists_pos_forall_norm_fderiv_one_le (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL : ω.IsIsotropic L) (hH : ContDiff ℝ 3 H) (hHL : ∀ x ∈ L, ∇ H x ∈ L) {K : Set V}
    (hK : IsCompact K) :
    ∃ δ > 0, ∃ M, ∀ ⦃ε : ℝ⦄ ⦃w : ℂ → V⦄, |ε| ≤ 1 → ContDiff ℝ 3 w →
      (∀ y : ℂ, y.im = 0 → w y ∈ L) →
      (∀ y ∈ strip, fderiv ℝ w y I - ε • oneForm ω H (w y) I =
        J.toLinearMap.toContinuousLinearMap (fderiv ℝ w y 1 - ε • oneForm ω H (w y) 1)) →
      (∀ y ∈ strip, w y ∈ K) →
      ∫⁻ y in strip, ENNReal.ofReal (‖fderiv ℝ w y 1‖ ^ 2) ≤ ENNReal.ofReal δ →
      ∀ y : ℂ, y.im ∈ Icc (0 : ℝ) (1 / 2) → ‖fderiv ℝ w y 1‖ ≤ M := by
  -- The boundary mean-value inequality for the data `J` and `X = oneForm`.
  obtain ⟨δA, hδA, hA⟩ :=
    Floer.exists_pos_forall_pi_mul_sq_mul_norm_fderivWithin_one_sq_le_of_small_energy
    (J := fun _ ↦ J.toLinearMap.toContinuousLinearMap) (X := oneForm ω H) (L := L) (W := univ)
    isOpen_univ contDiffOn_const
    (contDiff_const.smulRight (ω.contDiff_hamiltonianVectorField (n := 2) hH)).contDiffOn hK
    (subset_univ K) (fun _ _ v ↦ by simp [AlmostComplexStructure.apply_apply])
    L.isClosed_of_finiteDimensional
    (inner_apply_eq_zero_and_inner_oneForm_eq_zero hg hL hHL).1
    (inner_apply_eq_zero_and_inner_oneForm_eq_zero hg hL hHL).2
  -- Half-discs of radius `r₀` have area at most `δA / 2`.
  set r₀ := min 1 (δA / (2 * π))
  have hr₀ : 0 < r₀ := lt_min one_pos (by positivity)
  have hr₀1 : r₀ ≤ 1 := min_le_left _ _
  have hπr : π * r₀ ^ 2 ≤ δA / 2 := by
    have h1 : r₀ ≤ δA / (2 * π) := min_le_right _ _
    have h2 : π * r₀ ≤ δA / 2 := by
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    nlinarith [pi_pos]
  refine ⟨δA / 4, by positivity, max 1 (64 * δA / (π * r₀ ^ 2)),
    fun ε w hε hw hwL hCR hwK hE y hy ↦ ?_⟩
  set H₀ : Set ℂ := {y | 0 ≤ y.im}
  obtain ⟨x₀, hx₀, hyx₀, hsub⟩ := exists_ball_subset_ball_and_inter_ball_subset_strip hr₀ hr₀1 hy
  have hdiff : ∀ y', DifferentiableAt ℝ w y' := hw.differentiable (by norm_num)
  have hfw : ∀ y' ∈ H₀, fderivWithin ℝ w H₀ y' = fderiv ℝ w y' := fun y' hy' ↦
    (hdiff y').fderivWithin (uniqueDiffOn_setOfPred_le_im 0 y' hy')
  have hcont : Continuous fun y' ↦ ‖fderiv ℝ w y' 1‖ ^ 2 :=
    (((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm).pow 2
  have hmeas : MeasurableSet (H₀ ∩ ball x₀ r₀) :=
    (measurableSet_le measurable_const measurable_im).inter measurableSet_ball
  have hint : IntegrableOn (fun y' ↦ ‖fderiv ℝ w y' 1‖ ^ 2) (H₀ ∩ ball x₀ r₀) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r₀)).mono_set
      (inter_subset_right.trans ball_subset_closedBall)
  -- The energy over the half-disc is at most `δA / 4`.
  have hEh : ∫ y' in H₀ ∩ ball x₀ r₀, ‖fderiv ℝ w y' 1‖ ^ 2 ≤ δA / 4 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hcont.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((lintegral_mono_set hsub).trans hE)
  have hEw : ∫ y' in H₀ ∩ ball x₀ r₀, ‖fderivWithin ℝ w H₀ y' 1‖ ^ 2 =
      ∫ y' in H₀ ∩ ball x₀ r₀, ‖fderiv ℝ w y' 1‖ ^ 2 :=
    setIntegral_congr_fun hmeas fun y' hy' ↦ by rw [hfw y' hy'.1]
  have h := hA (ε := ε) (u := w) (x₀ := x₀) (z := y) (r := r₀) (ρ := r₀ / 2) hε hx₀ hy.1
    (by positivity) hyx₀ hw.contDiffOn
    (hint.congr_fun (fun y' hy' ↦ by rw [hfw y' hy'.1]) hmeas)
    (fun y' hy' ↦ by rw [hfw y' hy'.1]; exact hCR y' (hsub hy'))
    (fun y' _ hy' ↦ hwL y' hy') (fun y' hy' ↦ hwK y' (hsub hy'))
    (by rw [hEw]; linarith)
  rw [hEw, hfw y hy.1] at h
  -- So `(π r₀² / 4) ‖∂ₛw(y)‖² ≤ 16 δA`.
  have hsq : ‖fderiv ℝ w y 1‖ ^ 2 ≤ 64 * δA / (π * r₀ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rcases le_or_gt ‖fderiv ℝ w y 1‖ 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · exact (le_max_right _ _).trans' (by nlinarith)

/-- **The strip turned upside down.** If `u'` solves `∂ₜu' - ε X(u') i = J (∂ₛu' - ε X(u') 1)` on
the strip `0 ≤ im y ≤ 1`, with `u'(y) ∈ L` on the upper edge, image of the strip in `K` and energy
at most `δ` over the strip, then `w(y) = u'(i - y)` solves the same equation for `-ε`, with
`w(y) ∈ L` on the lower edge, the same image and the same energy. -/
private theorem strip_comp_I_sub {u' : ℂ → V} {ε δ : ℝ} {K : Set V} (hu' : ContDiff ℝ 3 u')
    (hu1 : ∀ y : ℂ, y.im = 1 → u' y ∈ L)
    (hCR : ∀ y ∈ strip, fderiv ℝ u' y I - ε • oneForm ω H (u' y) I =
      J.toLinearMap.toContinuousLinearMap (fderiv ℝ u' y 1 - ε • oneForm ω H (u' y) 1))
    (huK : ∀ y ∈ strip, u' y ∈ K)
    (hE : ∫⁻ y in strip, ENNReal.ofReal (‖fderiv ℝ u' y 1‖ ^ 2) ≤ ENNReal.ofReal δ) :
    (∀ y : ℂ, y.im = 0 → u' (I - y) ∈ L) ∧
      (∀ y ∈ strip, fderiv ℝ (fun y ↦ u' (I - y)) y I - (-ε) • oneForm ω H (u' (I - y)) I =
        J.toLinearMap.toContinuousLinearMap
          (fderiv ℝ (fun y ↦ u' (I - y)) y 1 - (-ε) • oneForm ω H (u' (I - y)) 1)) ∧
      (∀ y ∈ strip, u' (I - y) ∈ K) ∧
      ∫⁻ y in strip, ENNReal.ofReal (‖fderiv ℝ (fun y ↦ u' (I - y)) y 1‖ ^ 2) ≤
        ENNReal.ofReal δ := by
  have hpre : (fun y ↦ I - y) ⁻¹' strip = strip := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, sub_im, I_im, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hstrip (y : ℂ) (hy : y ∈ strip) : I - y ∈ strip := by
    rw [← hpre] at hy
    exact hy
  refine ⟨fun y hy ↦ hu1 _ (by simp [hy]), fun y hy ↦ ?_, fun y hy ↦ huK _ (hstrip y hy), ?_⟩
  · simp only [fderiv_comp_const_sub, neg_apply]
    calc -fderiv ℝ u' (I - y) I - (-ε) • oneForm ω H (u' (I - y)) I
        = -(fderiv ℝ u' (I - y) I - ε • oneForm ω H (u' (I - y)) I) := by module
      _ = -J.toLinearMap.toContinuousLinearMap
            (fderiv ℝ u' (I - y) 1 - ε • oneForm ω H (u' (I - y)) 1) := by
          rw [hCR (I - y) (hstrip y hy)]
      _ = J.toLinearMap.toContinuousLinearMap
            (-fderiv ℝ u' (I - y) 1 - (-ε) • oneForm ω H (u' (I - y)) 1) := by
          rw [← map_neg]
          congr 1
          module
  · -- `y ↦ i - y` preserves the Lebesgue measure and the strip.
    have hmeas : Measurable fun y ↦ ENNReal.ofReal (‖fderiv ℝ u' y 1‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp
        (((hu'.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2).measurable
    simp_rw [fderiv_comp_const_sub, neg_apply, norm_neg]
    rw [← hpre, (volume.measurePreserving_sub_left I).setLIntegral_comp_preimage
      measurableSet_strip hmeas]
    exact hE

/-- **Floer strips of small energy for a family of small Hamiltonians have bounded derivatives.**
Let the inner product of `V` be the metric `ω(·, J ·)` of a constant compatible almost complex
structure `J`, let `L` be an isotropic subspace, let `H` be a `C³` autonomous Hamiltonian whose
gradient is tangent to `L` along `L`, and let `K ⊆ V` be compact. There are `δ > 0` and `M` with
the following property, for every `ε ∈ [-1, 1]`. Let `u` be a `C³` map which on the strip
`ℝ × [0, 1]` solves the Floer equation `∂s u + J (∂t u - ε X_H(u)) = 0` of `ε H dt`, with
boundary values `u(s, 0), u(s, 1) ∈ L`, image of the strip in `K` and Floer energy at most `δ`
over the strip. Then `‖du‖ ≤ M` on the strip. -/
theorem exists_pos_forall_norm_fderiv_le_of_setLIntegral_floerEnergyDensity_le_of_isIsotropic
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL : ω.IsIsotropic L) (hH : ContDiff ℝ 3 H)
    (hHL : ∀ x ∈ L, ∇ H x ∈ L) {K : Set V} (hK : IsCompact K) :
    ∃ δ > 0, ∃ M, ∀ ⦃ε : ℝ⦄ ⦃u : ℝ × ℝ → V⦄, ε ∈ Icc (-1) 1 → ContDiff ℝ 3 u →
      (∀ s, u (s, 0) ∈ L) → (∀ s, u (s, 1) ∈ L) →
      (∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
          (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun _ x ↦ ε * H x) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → u z ∈ K) →
      ∫⁻ z in univ ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ x ↦ ε * H x) u z) ≤
        ENNReal.ofReal δ →
      ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ u z‖ ≤ M := by
  obtain ⟨δ, hδ, M₁, hM₁⟩ := exists_pos_forall_norm_fderiv_one_le hg hL hH hHL hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (ω.contDiff_hamiltonianVectorField (n := 0) (hH.of_le (by norm_num))).continuous.continuousOn
  refine ⟨δ, hδ, M₁ + (‖J.toLinearMap.toContinuousLinearMap‖ * M₁ + B),
    fun ε u hε hu hu0 hu1 hfl huK hE z hz ↦ ?_⟩
  have hε1 : |ε| ≤ 1 := abs_le.2 hε
  set e : ℂ →L[ℝ] ℝ × ℝ := (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)
  have he (y : ℂ) : e y = (y.re, y.im) := equivRealProdCLM_apply y
  -- The strip in the complex coordinate, `u' = u ∘ e`, and the strip turned upside down.
  set u' : ℂ → V := u ∘ equivRealProdCLM
  have hu' : ContDiff ℝ 3 u' := hu.comp equivRealProdCLM.contDiff
  have hCR : ∀ y ∈ strip, fderiv ℝ u' y I - ε • oneForm ω H (u' y) I =
      J.toLinearMap.toContinuousLinearMap (fderiv ℝ u' y 1 - ε • oneForm ω H (u' y) 1) :=
    fun y hy ↦ fderiv_comp_I_sub_eq (hfl (e y) hy)
  have hE' := lintegral_strip_le hg hfl hE
  obtain ⟨hwL, hwCR, hwK, hwE⟩ := strip_comp_I_sub hu'
    (fun y hy ↦ by simpa [u', he, hy] using hu1 y.re) hCR (fun y hy ↦ huK _ hy) hE'
  -- `∂s u` is bounded by `M₁` on the lower half of the strip, and on its upper half through `w`.
  have hs : ‖fderiv ℝ u z stdComplexLineReal‖ ≤ M₁ := by
    set y : ℂ := equivRealProdCLM.symm z
    have hez : equivRealProdCLM y = z := equivRealProdCLM.apply_symm_apply z
    have hyim : y.im = z.2 := by simp [y]
    rcases le_total z.2 (1 / 2) with h | h
    · have := hM₁ hε1 hu' (fun y hy ↦ by simpa [u', he, hy] using hu0 y.re) hCR
        (fun y hy ↦ huK _ hy) hE' y ⟨hyim ▸ hz.1, hyim ▸ h⟩
      rwa [fderiv_comp_equivRealProdCLM_one, hez] at this
    · have := hM₁ (ε := -ε) (w := fun y ↦ u' (I - y)) (by rwa [abs_neg])
        (hu'.comp (contDiff_const.sub contDiff_id)) hwL
        hwCR hwK hwE (I - y)
        ⟨by rw [sub_im, I_im, hyim]; linarith [hz.2], by rw [sub_im, I_im, hyim]; linarith⟩
      rwa [fderiv_comp_const_sub, neg_apply, norm_neg, sub_sub_cancel,
        fderiv_comp_equivRealProdCLM_one, hez] at this
  -- `∂t u = J ∂s u + ε X_H(u)`.
  have ht :
      ‖fderiv ℝ u z stdComplexLineImag‖ ≤ ‖J.toLinearMap.toContinuousLinearMap‖ * M₁ + B := by
    rw [fderiv_stdComplexLineImag_eq (hfl z hz)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (J.toLinearMap.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by rwa [Real.norm_eq_abs])).trans
        (hB _ (huK z hz))
  exact (fderiv ℝ u z).opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one.trans
    (add_le_add hs ht)

/-- **Floer strips of small energy for a small Hamiltonian are time-independent negative gradient
lines.** Let the inner product of `V` be the metric `ω(·, J ·)` of a constant compatible almost
complex structure `J`, let `L` be an isotropic subspace, let `H` be a `C³` autonomous Hamiltonian
whose gradient is tangent to `L` along `L`, with `‖dX_H‖ ≤ a` and `‖d²X_H‖ ≤ c` everywhere, and let
`K ⊆ V` be compact. There are `ε₀ > 0` and `δ > 0` with the following property, for every `ε` with
`|ε| ≤ ε₀`. Let `u` be a `C³` map which on the strip `ℝ × [0, 1]` solves the Floer equation
`∂s u + J (∂t u - ε X_H(u)) = 0` of `ε H dt`, with boundary values `u(s, 0), u(s, 1) ∈ L`, image of
the strip in `K` and Floer energy at most `δ` over the strip. Then `u(s, t) = u(s, 0)` on the
strip, and `γ(s) = u(s, 0)` solves `γ' = -∇(ε H)(γ)`. -/
theorem exists_pos_forall_eqOn_comp_fst_of_setLIntegral_floerEnergyDensity_le_of_isIsotropic
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL : ω.IsIsotropic L) (hH : ContDiff ℝ 3 H)
    (hHL : ∀ x ∈ L, ∇ H x ∈ L) {a c : ℝ}
    (ha : ∀ x, ‖fderiv ℝ (ω.hamiltonianVectorField H) x‖ ≤ a)
    (hc : ∀ x, ‖fderiv ℝ (fderiv ℝ (ω.hamiltonianVectorField H)) x‖ ≤ c)
    {K : Set V} (hK : IsCompact K) :
    ∃ ε₀ > 0, ∃ δ > 0, ∀ ⦃ε : ℝ⦄ ⦃u : ℝ × ℝ → V⦄, |ε| ≤ ε₀ → ContDiff ℝ 3 u →
      (∀ s, u (s, 0) ∈ L) → (∀ s, u (s, 1) ∈ L) →
      (∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
          (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun _ x ↦ ε * H x) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → u z ∈ K) →
      ∫⁻ z in univ ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ x ↦ ε * H x) u z) ≤
        ENNReal.ofReal δ →
      EqOn u (fun z ↦ u (z.1, 0)) {z | z.2 ∈ Icc (0 : ℝ) 1} ∧
        ∀ s, HasDerivAt (fun s ↦ u (s, 0)) (-∇ (fun x ↦ ε * H x) (u (s, 0))) s := by
  obtain ⟨δ, hδ, M, hM⟩ :=
    exists_pos_forall_norm_fderiv_le_of_setLIntegral_floerEnergyDensity_le_of_isIsotropic hg hL hH
      hHL hK
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0)
  have hc0 : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg _).trans (hc 0)
  set M' := max M 0
  have hcM : 0 ≤ c * M' := mul_nonneg hc0 (le_max_right _ _)
  refine ⟨min 1 (min (π / (2 * (a + 1))) (π ^ 2 / (2 * (c * M' + 1)))), by positivity, δ, hδ,
    fun ε u hε hu hu0 hu1 hfl huK hE ↦ ?_⟩
  simp only [le_min_iff] at hε
  obtain ⟨hε1, hεa, hεc⟩ := hε
  -- The smallness conditions `|ε| a < π / 2` and `|ε| c M' < π² / 2`.
  have hεa' : |ε| * a < π / 2 := by
    rw [le_div_iff₀ (by positivity)] at hεa
    nlinarith [abs_nonneg ε, pi_pos]
  have hεc' : |ε| * (c * M') < π ^ 2 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hεc
    nlinarith [abs_nonneg ε, pi_pos]
  have hεa0 : 0 ≤ |ε| * a := mul_nonneg (abs_nonneg ε) ha0
  -- `X_{ε H} = ε X_H`, so its derivatives are bounded by `|ε| a` and `|ε| c`.
  have hX : ω.hamiltonianVectorField (fun x ↦ ε * H x) = ε • ω.hamiltonianVectorField H :=
    ω.hamiltonianVectorField_const_mul' ε H
  have ha' := norm_fderiv_hamiltonianVectorField_const_mul_le ha ε
  have hc' := norm_fderiv_fderiv_hamiltonianVectorField_const_mul_le hc ε
  -- The gradient of `ε H` is `ε ∇H`, tangent to `L` along `L`.
  have hHL' : ∀ x ∈ L, ∇ (fun x ↦ ε * H x) x ∈ L := fun x hx ↦ by
    rw [← neg_neg (∇ (fun x ↦ ε * H x) x), ← apply_hamiltonianVectorField_eq_neg_gradient hg, hX,
      Pi.smul_apply, map_smul, apply_hamiltonianVectorField_eq_neg_gradient hg, smul_neg, neg_neg]
    exact L.smul_mem ε (hHL x hx)
  have hM' : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ u z‖ ≤ M' := fun z hz ↦
    (hM (abs_le.1 hε1) hu hu0 hu1 hfl huK hE z hz).trans (le_max_left _ _)
  have hπ : |ε| * a < π := by linarith [pi_pos]
  have hsmall : |ε| * c * M' < 2 * (π - |ε| * a) ^ 2 := by
    rw [mul_assoc]
    nlinarith [pi_pos]
  have hH' : ContDiff ℝ 3 (fun x ↦ ε * H x) := contDiff_const.mul hH
  exact ⟨eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_isIsotropic hg hL hH' hHL' ha' hc'
      hπ hsmall hu hu0 hu1 hfl hM',
    hasDerivAt_neg_gradient_of_isComplexLinearMap_perturbedFDeriv_of_isIsotropic hg hL hH' hHL' ha'
      hc' hπ hsmall hu hu0 hu1 hfl hM'⟩

/-- **Floer strips between constant chords for a small Hamiltonian are time-independent negative
gradient lines.** Let the inner product of `V` be the metric `ω(·, J ·)` of a constant compatible
almost complex structure `J`, let `L` be an isotropic subspace, let `H` be a `C³` autonomous
Hamiltonian whose gradient is tangent to `L` along `L`, with `‖dX_H‖ ≤ a` and `‖d²X_H‖ ≤ c`
everywhere, and let `K ⊆ V` be compact. There is `ε₀ > 0` with the following property, for every `ε`
with `|ε| ≤ ε₀`. Let `u` be a `C³` map which on the strip `ℝ × [0, 1]` solves the Floer equation
`∂s u + J (∂t u - ε X_H(u)) = 0` of `ε H dt`, with boundary values `u(s, 0), u(s, 1) ∈ L` and image
of the strip in `K`, and whose paths `t ↦ u(s, t)` converge in `C¹` on `[0, 1]` to the constant
paths at points `p₀` and `p₁` as `s → -∞` and `s → ∞`. Then `u(s, t) = u(s, 0)` on the strip, and
`γ(s) = u(s, 0)` solves `γ' = -∇(ε H)(γ)`. -/
theorem exists_pos_forall_eqOn_comp_fst_of_tendstoUniformlyOn_of_isIsotropic
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL : ω.IsIsotropic L) (hH : ContDiff ℝ 3 H)
    (hHL : ∀ x ∈ L, ∇ H x ∈ L) {a c : ℝ}
    (ha : ∀ x, ‖fderiv ℝ (ω.hamiltonianVectorField H) x‖ ≤ a)
    (hc : ∀ x, ‖fderiv ℝ (fderiv ℝ (ω.hamiltonianVectorField H)) x‖ ≤ c)
    {K : Set V} (hK : IsCompact K) :
    ∃ ε₀ > 0, ∀ ⦃ε : ℝ⦄ ⦃u : ℝ × ℝ → V⦄ ⦃p₀ p₁ : V⦄, |ε| ≤ ε₀ → ContDiff ℝ 3 u →
      (∀ s, u (s, 0) ∈ L) → (∀ s, u (s, 1) ∈ L) →
      (∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
          (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun _ x ↦ ε * H x) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → u z ∈ K) →
      TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ p₀) atBot (Icc 0 1) →
      TendstoUniformlyOn (fun s t ↦ deriv (fun t ↦ u (s, t)) t) (fun _ ↦ 0) atBot (Icc 0 1) →
      TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ p₁) atTop (Icc 0 1) →
      TendstoUniformlyOn (fun s t ↦ deriv (fun t ↦ u (s, t)) t) (fun _ ↦ 0) atTop (Icc 0 1) →
      EqOn u (fun z ↦ u (z.1, 0)) {z | z.2 ∈ Icc (0 : ℝ) 1} ∧
        ∀ s, HasDerivAt (fun s ↦ u (s, 0)) (-∇ (fun x ↦ ε * H x) (u (s, 0))) s := by
  obtain ⟨ε₀, hε₀, δ, hδ, h⟩ :=
    exists_pos_forall_eqOn_comp_fst_of_setLIntegral_floerEnergyDensity_le_of_isIsotropic hg hL hH
      hHL ha hc hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hH.continuous.continuousOn
  have hJ : ω.Tames J := fun v hv ↦ by
    rw [hg]
    exact real_inner_self_pos.2 hv
  refine ⟨min ε₀ (δ / (2 * |B| + 1)), by positivity,
    fun ε u p₀ p₁ hε hu hu0 hu1 hfl huK h₀ h₀' h₁ h₁' ↦
      h (hε.trans (min_le_left _ _)) hu hu0 hu1 hfl huK ?_⟩
  -- The ends `p₀` and `p₁` are limits of points `u(s, 0)` of `K`.
  have hmem {l : Filter ℝ} [l.NeBot] {p : V}
      (hp : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ p) l (Icc 0 1)) : |H p| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact hB p <| hK.isClosed.mem_of_tendsto (hp.tendsto_at ⟨le_rfl, zero_le_one⟩)
      (Eventually.of_forall fun s ↦ huK (s, 0) ⟨le_rfl, zero_le_one⟩)
  -- The energy of the strip is `ε (H(p₀) - H(p₁))`.
  rw [lintegral_floerEnergyDensity_eq_of_tendstoUniformlyOn_of_isIsotropic
    (H := fun _ x ↦ ε * H x) (J := fun _ ↦ J) (fun _ _ ↦ hJ) hL hL
    ((contDiff_const.mul (hH.comp contDiff_snd)).of_le (by norm_num)) isOpen_univ
    (hu.of_le (by norm_num)).contDiffOn (subset_univ _) hu0 hu1 (fun z hz ↦ hfl z hz.2)
    h₀ h₀' h₁ h₁']
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hε' : |ε| * (2 * |B| + 1) ≤ δ :=
    (le_div_iff₀ (by positivity)).1 (hε.trans (min_le_right _ _))
  calc ε * H p₀ - ε * H p₁ ≤ |ε * (H p₀ - H p₁)| := by rw [mul_sub]; exact le_abs_self _
    _ = |ε| * |H p₀ - H p₁| := abs_mul _ _
    _ ≤ |ε| * (2 * |B| + 1) := by
      gcongr
      have := abs_sub (H p₀) (H p₁)
      linarith [hmem h₀, hmem h₁, le_abs_self B]
    _ ≤ δ := hε'

end TauCeti.SymplecticForm
