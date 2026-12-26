/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient
import TauCeti.Geometry.Symplectic.Floer.Pregluing.NearOrbit

/-!
# Linearized operators on an end of the pair of pants along maps close to an orbit

Along two maps that are close in `C¹` to the same orbit `x` on an end of a pair of pants, the
coefficient fields on conformal jets of the linearized Floer operators are close, and both are
bounded by a constant depending only on the orbit and the data of the end. This file proves this as
an `ε`-`δ` estimate at a point of the end, from the estimate on the cylinder
(`TauCeti.SymplecticForm.exists_forall_pos_exists_norm_floerJetCoeff_sub_le`). It holds for every
conformal weight `ρ` for which the end chart has scale at least one, such as the cylindrical weights
of the pair of pants and of the plumbed four-punctured spheres. It does not assume that the maps
solve the Floer equation.

Linear gluing theorems use the estimate on the neck, where the pre-glued map and the two pieces are
all close to the orbit at which they are glued.

## Main results

* `TauCeti.SymplecticForm.exists_forall_pos_exists_norm_floerConformalJetCoeff_sub_le`: on an end of
  the pair of pants, the coefficient fields on conformal jets along two maps close to the orbit are
  bounded and close.
-/

public section

open Set Function TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The linearized operators along two maps near an orbit are close.** Let `x` be a continuous
curve and `q` an end of the pair of pants, with structures `J_e(t)` of class `C¹` and Hamiltonian
`H_q` of period one and class `C²`. There are a constant `B`, and for every `ε > 0` some `δ > 0`,
such that the following holds at every point `φ'_q(ζ)` of the end at height at least `2`, with
`ζ.2 ∈ [0, 1]`, and for every weight `ρ` for which the end chart has conformal scale at least one
there. If the data at the point are those of the end and the maps `w` and `w'`, read in the end
chart, are within `δ` of `x` with their derivatives within `δ` of `X_H(x) dt`, then the coefficient
field on conformal jets along `w` is at most `B`, and it is within `ε` of the one along `w'`. -/
theorem exists_forall_pos_exists_norm_floerConformalJetCoeff_sub_le (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} {q : Puncture} (hH : Periodic (H q) 1)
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
  obtain ⟨M, B₀, hM, hδ⟩ := ω.exists_forall_pos_exists_norm_floerJetCoeff_sub_le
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
