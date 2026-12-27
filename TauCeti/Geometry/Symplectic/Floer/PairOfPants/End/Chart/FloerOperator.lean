/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart

/-!
# The Floer operator of the pair of pants in the end charts

The end chart `φ_r` (`TauCeti.Floer.endChart`) of the end `r` of the pair of pants
`S = ℂ ∖ {0, 1}` is holomorphic with nowhere vanishing derivative. So, beyond the height `2` of the
end, where the pair-of-pants perturbation of `H` is `H_r(t) dt`, a Floer pair of pants read in
`φ_r` is a Floer cylinder. The same holds in the positive end chart `φ'_q`, beyond a height
past which the structures are `J_e(t)`; there the two Floer operators determine each other
through `dφ'_q`, which is how the pre-gluing error is read on the end. The plain chart is the one
in which the output end `∞` is read at `s → -∞`, as for the inserted pair of pants of a pre-glued
composition.

## Main results

* `TauCeti.Floer.fderiv_endChart_ne_zero`: the end charts have no critical points.
* `TauCeti.SymplecticForm.floerOperator_comp_endChart_eq_zero`: where `±s ≥ 2`, with the sign of
  the end, and the structures are `J_e(t)`, a solution `u` of the Floer equation of the
  pair-of-pants perturbation gives a solution `u ∘ φ_r` of the cylindrical Floer equation of
  `(J_e, H_r(t) dt)`.
* `TauCeti.SymplecticForm.floerOperator_comp_endChart_inf_eq_zero_of_le_neg_max`: so if the
  structures are `J_e(t)` on the output end `∞` up to the height `-T`, a solution `u` on `S` gives
  a solution `u ∘ φ_∞` of the cylindrical Floer equation up to the height `-max T 2`.
* `TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart`: beyond the height `2` of the end
  `q`, for any structures `J(z, x)` and the pair-of-pants perturbation of Hamiltonians `H_q(t)` of
  class `C²`, the Floer operator of the end datum `H'_q(t) dt` along `w ∘ φ'_q` is
  `a F(w) - b J F(w)` for `(a, b) = dφ'_q (1, 0)`.
* `TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_of_le`: the same for Floer data
  `(J, K_s, K_t)` which beyond the height `R₁` are `J_e(t)` and the pair-of-pants perturbation,
  with the structures of the end data `J_e(t)`.
* `TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_zero_of_le`: there a solution `u`
  of the Floer equation on `S` gives a solution `u ∘ φ'_q` of the Floer equation of the end data.
* `TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_zero_of_two_le`: there the end of
  a solution solves the Floer equation of the end datum.
* `TauCeti.SymplecticForm.positiveEndChartScale_mul_norm_floerOperator_le`: the Floer operator
  `F(w)` times the conformal scale of the chart is at most `1 + ‖J‖` times that of the end datum.
-/

public section

open Function TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-- The end charts have no critical points: their derivatives never vanish. -/
theorem fderiv_endChart_ne_zero (q : Puncture) (z : ℝ × ℝ) : fderiv ℝ (endChart q) z ≠ 0 := by
  intro h
  have h1 := fderiv_endChart_apply q z (1, 0)
  rw [h, zero_apply, eq_comm, ContinuousLinearEquiv.map_eq_zero_iff] at h1
  exact q.deriv_cylindricalEndLift_ne_zero _
    (by simpa [Complex.equivRealProdCLM_symm_apply] using h1)

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The end of a Floer pair of pants is a Floer cylinder.** Let `u` solve, at the image of `ζ`
under the end chart `φ_r` of the end `r`, the Floer equation of the pair-of-pants perturbation of
`H` for structures `J`, and let `J` be `J_e(t)` there. If `±ζ.1 ≥ 2`, with the sign of the end, the
map `u ∘ φ_r` solves at `ζ` the cylindrical Floer equation of `(J_e, H_r(t) dt)`. -/
theorem floerOperator_comp_endChart_eq_zero (ω : SymplecticForm V) {r : Puncture}
    {H : Puncture → ℝ → V → ℝ} (hH : Periodic (H r) 1) (hHs : ContDiff ℝ 2 (uncurry (H r)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ r.endSign * ζ.1) (hJ : J (endChart r ζ) = Je ζ.2)
    (hu : DifferentiableAt ℝ u (endChart r ζ))
    (huF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
      (endChart r ζ) = 0) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H r p.2) (u ∘ endChart r) ζ = 0 := by
  have hKH (w : ℂ) (y : V) (hw : 2 ≤ r.endSign * (r.endCoord w).re) :
      pairOfPantsPerturbation H w y = H r (r.endCoord w).im y • r.endAngularForm w :=
    pairOfPantsPerturbation_eq_smul_endAngularForm hw y
  rw [ω.floerOperator_comp_of_chart hHs ((contDiff_endChart r 1).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_endChart r ζ) (fderiv_endChart_ne_zero r ζ) hJ
    (funext (perturbationPullback_endChart_stdComplexLineReal_of_le hKH hζ))
    (funext (perturbationPullback_endChart_stdComplexLineImag_of_le hKH hH hζ)) hu, huF,
    smul_zero, map_zero, smul_zero, sub_zero]

/-- **The output end of a Floer pair of pants is a Floer cylinder up to the height `-max T 2`.**
Let `u` be a solution of class `C¹` on `S` of the Floer equation of the pair-of-pants perturbation
of `H` for structures `J` which are `J_e(t)` on the output end up to the height `-T`. Then
`u ∘ φ_∞` solves the cylindrical Floer equation of `(J_e, H_∞(t) dt)` where `s ≤ -max T 2`. -/
theorem floerOperator_comp_endChart_inf_eq_zero_of_le_neg_max (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : Periodic (H .inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H .inf)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {T : ℝ}
    (hJ : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → J (endChart .inf ζ) = Je ζ.2) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    {ζ : ℝ × ℝ} (hζ : ζ.1 ≤ -max T 2) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H .inf p.2) (u ∘ endChart .inf) ζ = 0 := by
  have h2 : 2 ≤ Puncture.inf.endSign * ζ.1 := by
    rw [Puncture.endSign_inf]; linarith [le_max_right T 2]
  have hS : endChart .inf ζ ∈ thricePuncturedSphereReal :=
    endChart_mem_thricePuncturedSphereReal (by linarith)
  exact floerOperator_comp_endChart_eq_zero ω hH hHs h2 (hJ ζ (by linarith [le_max_left T 2]))
    ((hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).differentiableAt one_ne_zero)
    (huF _ hS)

variable {H : Puncture → ℝ → V → ℝ} {q : Puncture} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **The Floer operator on an end.** Let `u` be differentiable at the point `φ'_q(ζ)` of the
end `q`, with `ζ = (s, t)` and `s ≥ 2`, where the perturbation is the pair-of-pants perturbation of
period-one Hamiltonians `H_q` with each `H_q(t)` of class `C²`. Read in the positive end chart, the
Floer operator of the end datum `H'_q(t) dt` along `u ∘ φ'_q` is `a F - b J F`, where `F` is the
Floer operator in the coordinate of `ℂ` at `φ'_q ζ`, `J = J(φ'_q ζ, u (φ'_q ζ))` and
`(a, b) = dφ'_q (1, 0)`. -/
theorem floerOperator_comp_positiveEndChart (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H q t)) {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ)) :
    ω.floerOperator
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • ω.floerOperator
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart q ζ) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 • J (positiveEndChart q ζ)
          (u (positiveEndChart q ζ)) (ω.floerOperator
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            u (positiveEndChart q ζ)) := by
  -- Beyond the height `2` the perturbation is `H_q(t) dt` on the end `q`, and the pullback along
  -- the positive end chart is the cylindrical datum `H'_q(t) dt` of the end Hamiltonian.
  have hKH (w : ℂ) (x : V) (hw : 2 ≤ q.endSign * (q.endCoord w).re) :
      pairOfPantsPerturbation H w x = H q (q.endCoord w).im x • q.endAngularForm w :=
    pairOfPantsPerturbation_eq_smul_endAngularForm hw x
  have hK (v : ℂ) := differentiableAt_perturbation_positiveEndChart hKH
    (fun t ↦ (hHs t).differentiable (by norm_num)) hζ v (u (positiveEndChart q ζ))
  refine Eq.trans ?_ (ω.floerOperator_perturbationPullback
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_positiveEndChart q ζ) hu (hK 1) (hK Complex.I))
  rw [floerOperator_def, floerOperator_def,
    funext (perturbationPullback_positiveEndChart_stdComplexLineReal_of_le hKH hζ),
    funext (perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH hH hζ)]

/-- **The Floer operator of the end, read in the positive end chart.** Beyond the height
`max R₁ 2` of the end `q`, where the structures are `J_e(t)` and the data are the pair-of-pants
perturbation, the Floer operator of the end data `(J_e, 0, H'_q)` along `w ∘ φ'_q` at `ζ` is
`a F(w) - b J F(w)` for the Floer operator `F(w)` on `S` at `φ'_q ζ` and `(a, b) = dφ'_q (1, 0)`.
This is `TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart` for such data. -/
theorem floerOperator_comp_positiveEndChart_eq_of_le (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1)
    (hw : DifferentiableAt ℝ w (positiveEndChart q ζ)) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) (w ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
            (positiveEndChart q ζ) -
        (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • Je ζ.2 (w (positiveEndChart q ζ))
          (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
            (positiveEndChart q ζ)) := by
  have hR₁ : R₁ ≤ ζ.1 := (le_max_left _ _).trans hζ
  have h2 : 2 ≤ ζ.1 := (le_max_right _ _).trans hζ
  have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) (by linarith : (0 : ℝ) < ζ.1)
  obtain ⟨hKs, hKt⟩ := hK _ hS (by rwa [fst_positiveEndCoord_positiveEndChart])
  -- At `ζ` the operators see `J`, `Ks` and `Kt` only at `φ'_q ζ`, where they are `J_e(t)` and the
  -- components of the pair-of-pants perturbation.
  have h := ω.floerOperator_comp_positiveEndChart (J := J) hH
    (fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)) h2 hw
  simp only [floerOperator_def, stdComplexLineReal_eq, hJeq ζ hR₁] at h ⊢
  rwa [hKs, hKt]

/-- **The end of a Floer pair of pants solves the Floer equation of the end data.** If `u` is
`C¹` on `S` and solves `F(u) = 0` there, then beyond the height `max R₁ 2` of the end `q` the Floer
operator of the end data `(J_e, 0, H'_q)` along `u ∘ φ'_q` vanishes. For hypotheses at one point,
see `TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_zero_of_two_le`. -/
theorem floerOperator_comp_positiveEndChart_eq_zero_of_le (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) (u ∘ positiveEndChart q) ζ = 0 := by
  have h0 : (0 : ℝ) < ζ.1 := by linarith [le_max_right R₁ 2]
  rw [floerOperator_comp_positiveEndChart_eq_of_le ω hH hHs hJeq hK hζ
    ((contDiffAt_positiveEndChart_of_contDiffOn hu h0).differentiableAt one_ne_zero),
    huF _ (positiveEndChart_mem_thricePuncturedSphereReal h0), smul_zero, map_zero, smul_zero,
    sub_zero]

/-- **The end of a Floer pair of pants solves the Floer equation of the end datum.** At the
point `φ'_q(ζ)` of the end `q` with `ζ = (s, t)` and `s ≥ 2`, let the structures be `J_q(t)` and
the perturbation be the pair-of-pants perturbation of a period-one Hamiltonian `H_q` with each
`H_q(t)` of class `C²`. If `u` is differentiable at `φ'_q(ζ)` and solves the Floer equation there,
then `u ∘ φ'_q` solves the Floer equation of the end datum `H'_q(t) dt` at `ζ`. Only the
Hamiltonian `H_q` of this end enters, whereas
`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_zero`, for perturbations equal to
`H_q(t) dt` far out on every end, asks every `H_q` to be periodic and differentiable. -/
theorem floerOperator_comp_positiveEndChart_eq_zero_of_two_le (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {Jq : ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hJ : J (positiveEndChart q ζ) = Jq ζ.2)
    (hKs : Ks (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
      (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1)
    (hKt : Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
      (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) (u ∘ positiveEndChart q) ζ = 0 := by
  rw [ω.perturbedFDeriv_congr u
    (Ks' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    hKs hKt] at hF
  have h := ω.floerOperator_comp_positiveEndChart (J := J) hH hHs hζ hu
  rw [(floerOperator_eq_zero_iff ω J _ _ u _).2 hF, smul_zero, map_zero, smul_zero,
    sub_zero] at h
  rw [← h]
  simp only [floerOperator_def, hJ]

/-- **The Floer operator on an end, scaled by the chart.** Under the hypotheses of
`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart`, the Floer operator `F` in the
coordinate of `ℂ` at `φ'_q ζ`, times the conformal scale `r` of the chart, has norm at most
`(1 + ‖J‖) ‖F_end‖`, where `F_end` is the Floer operator of the end datum along `u ∘ φ'_q` at `ζ`
and `J = J(φ'_q ζ, u (φ'_q ζ))`: `r² F = a F_end + b J F_end` with `|a|, |b| ≤ r`. -/
theorem positiveEndChartScale_mul_norm_floerOperator_le (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H q t)) {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ)) :
    positiveEndChartScale q ζ * ‖ω.floerOperator
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (positiveEndChart q ζ)‖ ≤
      (1 + ‖(J (positiveEndChart q ζ)
          (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) *
        ‖ω.floerOperator
          (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q)
          ζ‖ := by
  have hFe := ω.floerOperator_comp_positiveEndChart (J := J) hH hHs hζ hu
  rw [stdComplexLineReal] at hFe
  rw [hFe]
  exact (J _ _).mul_norm_le_mul_norm_smul_sub_smul
    (sq_positiveEndChartScale_eq_sq_add_sq q ζ).symm (positiveEndChartScale_pos q ζ) _

end TauCeti.SymplecticForm
