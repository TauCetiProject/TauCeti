/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient

/-!
# Linearized operators along maps close to an orbit

The linearized Floer operator along a map depends on the map only through its values and first
derivatives. So along two maps that are close in `C¹` to the same orbit `x` on an end, the
coefficient fields are close, and both are bounded by a constant depending only on the orbit and the
data of the end. This file proves these statements as `ε`-`δ` estimates at a point, on the cylinder
and, for the coefficient fields on conformal jets, at a point of an end of a pair of pants. The
second statement holds for every conformal weight `ρ` for which the end chart has scale at least
one, such as the cylindrical weights of the pair of pants and of the plumbed four-punctured spheres.
It does not assume that the maps solve the Floer equation.

Linear gluing theorems use the estimate on the neck, where the pre-glued map and the two pieces are
all close to the orbit at which they are glued.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_forall_pos_exists_norm_floerJetCoeff_le`: on the cylinder, the coefficient field along a
  map close to the orbit is close to a field depending only on the time, and the Floer operator of
  the map is small.
* `exists_forall_pos_exists_norm_floerConformalJetCoeff_sub_le`: on an end of the pair of pants, the
  coefficient fields on conformal jets along two maps close to the orbit are bounded and close.
-/

public section

open Set Function Filter Topology TauCeti.ThricePuncturedSphere
open scoped Uniformity

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The two quantities controlling the linearized operator on an end are continuous functions of the
time `t`, the value `y` and the derivative `A` of a map: the coefficient field on jets of the
linearized operator of structures `J_t` and Hamiltonian vector fields `X_t`, and the factor
`(1 + ‖J_t(y)‖)² ‖dJ_t(y)‖` times the norm of the Floer operator. -/
private theorem continuous_firstOrderJetCoeff_prodMk_norm {J : ℝ → V → V →L[ℝ] V} {X : ℝ → V → V}
    (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2) (hXc : Continuous fun p : ℝ × V ↦ X p.1 p.2)
    (hdJ : Continuous fun p : ℝ × V ↦ fderiv ℝ (J p.1) p.2)
    (hdX : Continuous fun p : ℝ × V ↦ fderiv ℝ (X p.1) p.2) :
    Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦
    (firstOrderJetCoeff (J p.1.1 p.1.2) ((fderiv ℝ (J p.1.1) p.1.2).flip
        (p.2 (0, 1) - X p.1.1 p.1.2) - (J p.1.1 p.1.2).comp (fderiv ℝ (X p.1.1) p.1.2)),
      (1 + ‖J p.1.1 p.1.2‖) ^ 2 * ‖fderiv ℝ (J p.1.1) p.1.2‖ *
        ‖p.2 (1, 0) + J p.1.1 p.1.2 (p.2 (0, 1) - X p.1.1 p.1.2)‖) := by
  have hev (v : ℝ × ℝ) : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ p.2 v :=
    continuous_snd.clm_apply continuous_const
  have hJ' : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ J p.1.1 p.1.2 :=
    hJc.comp continuous_fst
  have hdJ' : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ fderiv ℝ (J p.1.1) p.1.2 :=
    hdJ.comp continuous_fst
  have hdX' : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ fderiv ℝ (X p.1.1) p.1.2 :=
    hdX.comp continuous_fst
  have hη : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ p.2 (0, 1) - X p.1.1 p.1.2 :=
    (hev (0, 1)).sub (hXc.comp continuous_fst)
  have hF : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦
      p.2 (1, 0) + J p.1.1 p.1.2 (p.2 (0, 1) - X p.1.1 p.1.2) :=
    (hev (1, 0)).add (hJ'.clm_apply hη)
  have hflip : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦
      (fderiv ℝ (J p.1.1) p.1.2).flip (p.2 (0, 1) - X p.1.1 p.1.2) :=
    ((flipₗᵢ ℝ V V V).continuous.comp hdJ').clm_apply hη
  have hN : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ (1 + ‖J p.1.1 p.1.2‖) ^ 2 *
      ‖fderiv ℝ (J p.1.1) p.1.2‖ * ‖p.2 (1, 0) + J p.1.1 p.1.2 (p.2 (0, 1) - X p.1.1 p.1.2)‖ := by
    have h₁ : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ (1 + ‖J p.1.1 p.1.2‖) ^ 2 :=
      (continuous_const.add hJ'.norm).pow 2
    have h₂ : Continuous fun p : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) ↦ ‖fderiv ℝ (J p.1.1) p.1.2‖ :=
      (continuous_norm (E := V →L[ℝ] V →L[ℝ] V)).comp hdJ'
    exact (h₁.mul h₂).mul hF.norm
  exact .prodMk (continuous_iff_continuousAt.2 fun p ↦ continuousAt_firstOrderJetCoeff
    hJ'.continuousAt (hflip.sub (hJ'.clm_comp hdX')).continuousAt) hN

/-- **The linearized operator near an orbit.** Let `x` be a continuous curve, and let the structures
`J_e(t)` be of class `C¹` and the Hamiltonians `H(t)` of class `C²`. There are a field `M(t)` of
operators on jets, bounded on `[0, 1]`, and for every `ε > 0` some `δ > 0` such that, for a map `w`
within `δ` of `x` at a point `ζ = (s, t)`, `t ∈ [0, 1]`, with derivative within `δ` of `X_H(x) dt`:

* the coefficient field on jets of the linearized operator along `w` at `ζ` is within `ε` of `M(t)`;
* the Floer operator of `w` at `ζ`, weighted by the factor `(1 + ‖J_e‖)² ‖dJ_e‖` at `w ζ` with which
  it enters the comparison of that operator with its reading in a chart, is at most `ε`. -/
theorem exists_forall_pos_exists_norm_floerJetCoeff_le (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {x : ℝ → V} (hx : Continuous x) :
    ∃ M : ℝ → V × V × V →L[ℝ] V, ∃ B, (∀ t ∈ Icc (0 : ℝ) 1, ‖M t‖ ≤ B) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (w : ℝ × ℝ → V) (ζ : ℝ × ℝ), ζ.2 ∈ Icc (0 : ℝ) 1 →
        ‖w ζ - x ζ.2‖ < δ →
        ‖fderiv ℝ w ζ -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H ζ.2) (x ζ.2))‖ < δ →
        ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) w ζ - M ζ.2‖ ≤ ε ∧
        (1 + ‖(Je ζ.2 (w ζ)).toLinearMap.toContinuousLinearMap‖) ^ 2 *
          ‖fderiv ℝ (fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap) (w ζ)‖ *
          ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) w ζ‖ ≤ ε := by
  -- Both quantities are continuous functions of the time, the value and the derivative.
  set J : ℝ → V → V →L[ℝ] V := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap
  set X : ℝ → V → V := fun t ↦ ω.hamiltonianVectorField (H t)
  have hX1 : ContDiff ℝ 1 (uncurry X) := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH
  have hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2 := hJe.continuous
  have hdJ : Continuous fun p : ℝ × V ↦ fderiv ℝ (J p.1) p.2 := continuous_fderiv_slice_right hJe
  have hdX : Continuous fun p : ℝ × V ↦ fderiv ℝ (X p.1) p.2 := continuous_fderiv_slice_right hX1
  have hXc : Continuous fun p : ℝ × V ↦ X p.1 p.2 := hX1.continuous
  set Φ : (ℝ × V) × (ℝ × ℝ →L[ℝ] V) → (V × V × V →L[ℝ] V) × ℝ := fun p ↦
    (firstOrderJetCoeff (J p.1.1 p.1.2) ((fderiv ℝ (J p.1.1) p.1.2).flip
        (p.2 (0, 1) - X p.1.1 p.1.2) - (J p.1.1 p.1.2).comp (fderiv ℝ (X p.1.1) p.1.2)),
      (1 + ‖J p.1.1 p.1.2‖) ^ 2 * ‖fderiv ℝ (J p.1.1) p.1.2‖ *
        ‖p.2 (1, 0) + J p.1.1 p.1.2 (p.2 (0, 1) - X p.1.1 p.1.2)‖)
  have hΦ : Continuous Φ := continuous_firstOrderJetCoeff_prodMk_norm hJc hXc hdJ hdX
  -- They are uniformly continuous along the compact curve of jets of the orbit.
  set γ : ℝ → (ℝ × V) × (ℝ × ℝ →L[ℝ] V) := fun t ↦
    ((t, x t), (snd ℝ ℝ ℝ).smulRight (X t (x t)))
  have hγ : Continuous γ := (continuous_id.prodMk hx).prodMk
    ((smulRightL ℝ ℝ ℝ (ℝ × ℝ) V (snd ℝ ℝ ℝ)).continuous.comp
      (hXc.comp (continuous_id.prodMk hx)))
  have hγ₂ (t : ℝ) : (Φ (γ t)).2 = 0 := by simp [Φ, γ]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_fst.comp (hΦ.comp hγ)).continuousOn
  refine ⟨fun t ↦ (Φ (γ t)).1, B, hB, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1
    ((isCompact_Icc.image hγ).uniformContinuousAt_of_continuousAt Φ
      (fun _ _ ↦ hΦ.continuousAt) (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun w ζ hζ h₀ h₁ ↦ ?_⟩
  have hw := h (a := γ ζ.2) (b := ((ζ.2, w ζ), fderiv ℝ w ζ)) (by
    rw [dist_comm, Prod.dist_eq, Prod.dist_eq, dist_self, dist_eq_norm, dist_eq_norm]
    exact max_lt (max_lt hδ h₀) h₁) (mem_image_of_mem γ hζ)
  rw [mem_ofPred_eq, dist_comm, Prod.dist_eq, max_lt_iff, hγ₂, dist_zero_right, dist_eq_norm] at hw
  refine ⟨?_, ?_⟩
  · convert hw.1.le using 3
    rw [floerJetCoeff_def]
    congr 1
    ext v
    simp [floerLinearizationCoeff_apply, J, X, stdComplexLineImag_eq]
  · refine (le_of_eq ?_).trans ((le_abs_self _).trans hw.2.le)
    simp [Φ, J, X, floerOperator_def, stdComplexLineImag_eq, stdComplexLineReal_eq]

/-- **The linearized operators along two maps near an orbit are close.** Let `x` be a continuous
curve and `q` an end of the pair of pants, with structures `J_e(t)` of class `C¹` and Hamiltonian
`H_q` of class `C²`. There are a constant `B`, and for every `ε > 0` some `δ > 0`, such that the
following holds at every point `φ'_q(ζ)` of the end at height at least `2`, with `ζ.2 ∈ [0, 1]`, and
for every weight `ρ` for which the end chart has conformal scale at least one there. If the data at
the point are those of the end and the maps `w` and `w'`, read in the end chart, are within `δ` of
`x` with their derivatives within `δ` of `X_H(x) dt`, then the coefficient field on conformal jets
along `w` is at most `B`, and it is within `ε` of the one along `w'`. -/
theorem exists_forall_pos_exists_norm_floerConformalJetCoeff_sub_le (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1) {q : Puncture}
    (hHs : ContDiff ℝ 2 (uncurry (H q))) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {x : ℝ → V} (hx : Continuous x) :
    ∃ B, 0 ≤ B ∧ ∀ ε > 0, ∃ δ > 0, ∀ (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → AlmostComplexStructure V)
      (Ks Kt : ℝ × ℝ → V → ℝ) (w w' : ℝ × ℝ → V) (ζ : ℝ × ℝ), 2 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
        1 ≤ positiveEndChartScale q ζ * √(ρ (positiveEndChart q ζ)) →
        J (positiveEndChart q ζ) = Je ζ.2 →
        (Ks (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
          (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) →
        (Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
          (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I) →
        (∀ f ∈ ({w, w'} : Set (ℝ × ℝ → V)), DifferentiableAt ℝ f (positiveEndChart q ζ) ∧
          ‖f (positiveEndChart q ζ) - x ζ.2‖ < δ ∧
          ‖fderiv ℝ (f ∘ positiveEndChart q) ζ - (snd ℝ ℝ ℝ).smulRight
            (ω.hamiltonianVectorField (positiveEndHamiltonian H q ζ.2) (x ζ.2))‖ < δ) →
        ‖ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
          (positiveEndChart q ζ)‖ ≤ B ∧
        ‖ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
            (positiveEndChart q ζ) -
          ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w'
            (positiveEndChart q ζ)‖ ≤ ε := by
  obtain ⟨M, B₀, hM, hδ⟩ := ω.exists_forall_pos_exists_norm_floerJetCoeff_le
    (contDiff_uncurry_positiveEndHamiltonian hHs) hJe hx
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans (hM 0 (by simp))
  set B := B₀ + 1
  refine ⟨2 * ((1 + B) * B + 1), by positivity, fun ε hε ↦ ?_⟩
  set η := min (1 / 2) (ε / (8 * B + 12))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1 / 2 := min_le_left _ _
  have hηε : (8 * B + 12) * η ≤ ε := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  obtain ⟨δ, hδ₀, h⟩ := hδ η hη
  refine ⟨δ, hδ₀, fun ρ J Ks Kt w w' ζ hζ ht hρ hJ hKs hKt hw ↦ ?_⟩
  have hρ₀ : 0 < ρ (positiveEndChart q ζ) := by
    by_contra h₀
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.1 h₀), mul_zero] at hρ
    linarith
  have hHs' : ∀ t, ContDiff ℝ 2 (H q t) := fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)
  -- Along each map the field read in the chart is the rotated field of the end datum, up to `η`.
  have hf (f : ℝ × ℝ → V) (hf : f ∈ ({w, w'} : Set (ℝ × ℝ → V))) :=
    h (f ∘ positiveEndChart q) ζ ht (hw f hf).2.1 (hw f hf).2.2
  have hX (f : ℝ × ℝ → V) (hf' : f ∈ ({w, w'} : Set (ℝ × ℝ → V))) :=
    (norm_floerConformalJetCoeff_comp_sub_le_of_end ω hH hHs' hζ hρ₀ hJ hKs hKt
      (hw f hf').1).trans (hf f hf').2
  simp only [endModelRotation_eq] at hX
  have hF (f : ℝ × ℝ → V) (hf' : f ∈ ({w, w'} : Set (ℝ × ℝ → V))) :
      ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) (f ∘ positiveEndChart q) ζ‖ ≤ B := by
    linarith [norm_le_norm_add_norm_sub' (ω.floerJetCoeff
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) (f ∘ positiveEndChart q) ζ) (M ζ.2),
      hM ζ.2 ht, (hf f hf').1]
  have hτ := fst_endUnitTangent_sq_add_snd_sq q ζ
  have hred := (positiveEndBandChart q).norm_le_two_mul_norm_comp_transferCoeff_one (V := V)
    (W := V) (ρ := ρ) (ζ := ζ) (by simpa using hρ)
  have hmem : w ∈ ({w, w'} : Set (ℝ × ℝ → V)) := by simp
  have hmem' : w' ∈ ({w, w'} : Set (ℝ × ℝ → V)) := by simp
  refine ⟨(hred _).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le), (hred _).trans ?_⟩
  · exact (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add
      (ω.norm_rotation_comp_floerJetCoeff_le hτ (hF w hmem)) ((hX w hmem).trans hη₁)).trans
        (by linarith))
  · have hsub := ω.norm_sub_le_of_rotation_comp_floerJetCoeff
      (w := w ∘ positiveEndChart q) (w' := w' ∘ positiveEndChart q) (ζ := ζ) (ζ' := ζ) rfl hτ
      (hX w hmem) ((norm_sub_rev _ _).trans_le (hX w' hmem')) (η := η + η)
      (((norm_sub_le_norm_sub_add_norm_sub _ (M ζ.2) _).trans (add_le_add (hf w hmem).1
        ((norm_sub_rev _ _).trans_le (hf w' hmem').1)))) (by linarith) (hF w' hmem')
    rw [sub_comp]
    linarith

end TauCeti.SymplecticForm
