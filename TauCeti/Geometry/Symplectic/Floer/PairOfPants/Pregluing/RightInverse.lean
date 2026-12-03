/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
import TauCeti.MeasureTheory.Function.Holder

/-!
# Uniformly bounded right inverses along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and let
`v` be a Floer cylinder breaking off its end `q` at a one-periodic orbit `x`, read in the positive
end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`): `U = u ∘ φ'_q` converges to `x` as `s → ∞`
and `v` converges to `x` as `s → -∞`, both in `C¹` at an exponential rate. Gluing the broken
configuration `(u, v)` starts from the pre-glued pair of pants `w_R = preglueEnd q x u v R`
(`TauCeti.Floer.preglueEnd`), which is `u` up to the height `R - 1` of the end `q` and the
translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration that corrects `w_R` to a solution
needs a right inverse of the linearized operator `D_{w_R} : W^{1,2}_0(S) → L²(S)` of the
cylindrical weight (`TauCeti.SymplecticForm.floerConformalSobolevOperator`) whose norm does not
depend on `R`.

This file proves that if `D_u` and the linearized operator `D_v : W^{1,2}(ℝ × S¹) → L²` of the
end datum along `v` (`TauCeti.SymplecticForm.floerSobolevOperator`) have bounded right inverses,
as they do for regular `u` and `v`, then so does `D_{w_R}` for every large `R`, with a bound
independent of `R`
(`SymplecticForm.exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`).
It is the linear gluing estimate
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing` applied to the
coefficient fields of these operators, whose hypotheses are checked here.

* **The cylinder piece.** Read in the positive end chart, the coefficient field on conformal jets
  of `D_{w_R}` composed with the jet coefficient of the transfer
  (`TauCeti.Floer.endTransferCoeff`) is that of `D_v` at `(s - 2R, t)`, followed by the rotation
  `a' + b' J_t(v)` of the chart (`TauCeti.Floer.endModelRotation`) wherever `w_R` solves the
  Floer equation
  (`TauCeti.SymplecticForm.floerConformalJetCoeff_positiveEndChart_comp_endTransferCoeff`). The
  rotated operator has the right inverse of `D_v` followed by multiplication by the inverse
  rotation `a' - b' J_t(v)` (`TauCeti.Floer.endModelRotation_comp_sub`).
* **The neck.** On the neck `R - 1 ≤ s ≤ R + 1` the map `w_R` interpolates through `x` and does not
  solve the Floer equation. Off solutions the coefficient field read in the chart differs from
  the rotated coefficient field of the end datum by at most `(1 + ‖J‖)² ‖dJ‖` times the Floer
  operator
  (`SymplecticForm.norm_floerConformalJetCoeff_positiveEndChart_comp_endTransferCoeff_sub_le`),
  and the Floer operator of `w_R` is exponentially small there
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_le`). The
  coefficient field of the end datum along `w_R` is uniformly close to those along `U` below the
  height `R` and along the translate of `v` beyond it
  (`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le`), and these are
  close to the stationary model of `x` on the neck.
* **The pair-of-pants piece.** Below the height `R - 1` the map `w_R` is `u`, so the coefficient
  fields agree there.
* **The ends.** Along the end `q` the coefficient field of `D_u` read in the chart, and the
  rotated coefficient field of `D_v` at `-∞`, both converge to the end model of `x`
  (`TauCeti.Floer.endModelCoeff`).

The jet coefficient of the transfer is invertible with an inverse of norm at most `2`
(`TauCeti.Floer.norm_le_two_mul_norm_comp_endTransferCoeff_one`), which turns closeness read in the
chart into closeness on `S`.

## Main results

* `SymplecticForm.exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`:
  for every large `R` the linearized operator along the pre-glued pair of pants has a right
  inverse of norm at most a constant independent of `R`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A family of loops of period one converging on `[0, 1]` at a rate tending to zero converges
uniformly. -/
private theorem tendstoUniformly_of_forall_mem_Icc {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → ℝ → E} {g : ℝ → E} (hf : ∀ s, Periodic (f s) 1) (hg : Periodic g 1)
    {l : Filter ℝ} {c : ℝ → ℝ} (hc : Tendsto c l (𝓝 0))
    (h : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖f s t - g t‖ ≤ c s) :
    TendstoUniformly f g l := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [h, (tendsto_order.1 hc).2 ε hε] with s hs hcs t
  have hfract (φ : ℝ → E) (hφ : Periodic φ 1) : φ t = φ (Int.fract t) := by
    rw [Int.fract, ← mul_one (⌊t⌋ : ℝ), hφ.sub_int_mul_eq]
  rw [dist_comm, dist_eq_norm, hfract _ (hf s), hfract _ hg]
  exact (hs _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans_lt hcs

omit [FiniteDimensional ℝ V] in
/-- The leading coefficients of two first-order coefficient fields differ by at most the
difference of the fields. -/
private theorem norm_sub_le_norm_firstOrderJetCoeff_sub (A A' C C' : V →L[ℝ] V) :
    ‖A - A'‖ ≤ ‖firstOrderJetCoeff A C - firstOrderJetCoeff A' C'‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  have h := (firstOrderJetCoeff A C - firstOrderJetCoeff A' C').le_opNorm (0, 0, y)
  simp only [sub_apply, firstOrderJetCoeff_apply, map_zero, add_zero, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _))
  simp [Prod.norm_def]

omit [FiniteDimensional ℝ V] in
/-- Rotated coefficient fields are close when the coefficient fields are: for first-order
coefficient fields `F = firstOrderJetCoeff A C` and `F' = firstOrderJetCoeff A' C'`, the
rotations `P`, `P'` of norm at most `1 + ‖A‖` with `‖P - P'‖ ≤ ‖A - A'‖`, the composites differ by
at most `(1 + ‖A'‖ + 2 ‖F - F'‖) ‖F - F'‖ + ‖F - F'‖ ‖F'‖`. -/
private theorem norm_comp_sub_comp_le {A A' C C' P P' : V →L[ℝ] V} (hP : ‖P‖ ≤ 1 + ‖A‖)
    (hPP' : ‖P - P'‖ ≤ ‖A - A'‖) :
    ‖P.comp (firstOrderJetCoeff A C) - P'.comp (firstOrderJetCoeff A' C')‖ ≤
      (1 + ‖A'‖ + ‖firstOrderJetCoeff A C - firstOrderJetCoeff A' C'‖) *
          ‖firstOrderJetCoeff A C - firstOrderJetCoeff A' C'‖ +
        ‖firstOrderJetCoeff A C - firstOrderJetCoeff A' C'‖ * ‖firstOrderJetCoeff A' C'‖ := by
  set F := firstOrderJetCoeff A C
  set F' := firstOrderJetCoeff A' C'
  have hA : ‖A - A'‖ ≤ ‖F - F'‖ := norm_sub_le_norm_firstOrderJetCoeff_sub A A' C C'
  have hAn : ‖A‖ ≤ ‖A'‖ + ‖F - F'‖ := by
    linarith [norm_le_norm_add_norm_sub' A A', hA]
  have he : P.comp F - P'.comp F' = P.comp (F - F') + (P - P').comp F' := by
    simp only [comp_sub, sub_comp]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((opNorm_comp_le _ _).trans ?_)
    ((opNorm_comp_le _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_right (hP.trans (by linarith)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (hPP'.trans hA) (norm_nonneg _)

/-- **The coefficient field along a map converging to an orbit.** For a `C¹` loop `J_t` of
almost complex structures and a `C²` Hamiltonian `H_t`, both of period one, if `f(s, ·)` converges
in `C¹` to an orbit `x` of `X_{H_t}` along `l`, uniformly in `t`, then the coefficient field on jets
of the linearized operator along `f` of the datum `H_t dt` converges uniformly to that of the
stationary cylinder operator `∂s + J_t(x) (∂t - dX_{H_t}(x))`. -/
private theorem tendstoUniformly_floerJetCoeff_stationaryJetCoeff (ω : SymplecticForm V)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (uncurry H)) (hHp : Periodic H 1)
    {x : ℝ → V} (hx : Continuous x) (hxp : Periodic x 1) {l : Filter ℝ} {f : ℝ × ℝ → V}
    (hfx : TendstoUniformly (fun s t ↦ f (s, t)) x l)
    (hdfx : TendstoUniformly (fun s t ↦ fderiv ℝ f (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) l) :
    TendstoUniformly
      (fun s t ↦ ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) f (s, t))
      (fun t ↦ stationaryJetCoeff (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t)) l := by
  obtain ⟨h₁, h₂⟩ := ω.tendstoUniformly_floerLinearizationCoeff
    (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap) hJq hH
    (fun t ↦ funext fun y ↦ by simp only [hJqp t]) hHp hx hxp hfx hdfx
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformly_iff.1 h₁ (ε / 2) (half_pos hε),
    Metric.tendstoUniformly_iff.1 h₂ (ε / 2) (half_pos hε)] with s hs₁ hs₂ t
  have e₁ := hs₁ t
  have e₂ := hs₂ t
  rw [dist_comm, dist_eq_norm] at e₁ e₂ ⊢
  rw [floerJetCoeff_def, stationaryJetCoeff_eq_firstOrderJetCoeff]
  exact (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans_lt (by linarith)

/-- **The coefficient field on an end, in terms of the end datum.** At the point `φ'_q(ζ)` of the
end `q` with `ζ.1 ≥ 2`, where the structures are `J_q(t)` and the perturbation is the pair-of-pants
perturbation, the coefficient field on conformal jets along a map `f` differentiable there, composed
with the jet coefficient of the transfer, differs from the rotated coefficient field on jets of the
end datum along `f ∘ φ'_q` by at most `(1 + ‖J‖)² ‖dJ‖` times the Floer operator of the end datum
along `f ∘ φ'_q` at `ζ`. -/
private theorem norm_floerConformalJetCoeff_comp_sub_le_of_end (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1) {q : Puncture}
    (hHs : ∀ t, ContDiff ℝ 2 (H q t)) {Jq : ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hJ : J (positiveEndChart q ζ) = Jq ζ.2)
    (hKs : Ks (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
      (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1)
    (hKt : Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
      (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {f : ℝ × ℝ → V} (hf : DifferentiableAt ℝ f (positiveEndChart q ζ)) :
    ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt f
          (positiveEndChart q ζ)).comp (endTransferCoeff q (fun _ ↦ 1) ζ) -
        (endModelRotation q (fun t ↦ Jq t (f (positiveEndChart q (ζ.1, t)))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) (f ∘ positiveEndChart q)
            ζ)‖ ≤
      (1 + ‖(Jq ζ.2 (f (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (Jq ζ.2 y).toLinearMap.toContinuousLinearMap)
          (f (positiveEndChart q ζ))‖ *
        ‖ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) (f ∘ positiveEndChart q) ζ‖ := by
  have h := ω.norm_floerConformalJetCoeff_positiveEndChart_comp_endTransferCoeff_sub_le
    (J := J) (β := fun _ ↦ 1) hH hHs hζ hf rfl (fderiv_const_apply _)
  rw [hJ] at h
  -- The structures of the end datum are `J_q(t)`, and the perturbation is that of the pair of
  -- pants; both data only matter at `ζ`, respectively `φ'_q(ζ)`.
  have e₁ : ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) (f ∘ positiveEndChart q) ζ =
      ω.floerJetCoeff
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (f ∘ positiveEndChart q) ζ :=
    ω.floerJetCoeff_congr_data _ (by simp only [hJ]) rfl rfl
  have e₂ : ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) (f ∘ positiveEndChart q) ζ =
      ω.floerOperator
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (f ∘ positiveEndChart q) ζ := by
    simp only [floerOperator_def, hJ]
  rw [ω.floerConformalJetCoeff_congr_data _ f rfl
    (Ks' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    hKs hKt, e₁, e₂, endModelRotation_def]
  simpa only [Prod.mk.eta] using h

omit [FiniteDimensional ℝ V] in
/-- **Comparing two rotated coefficient fields.** If `X` is within `e` of `P ∘ F` and `P' ∘ F'` is
within `e'` of `Y`, for first-order coefficient fields `F`, `F'` within `η ≤ 1` of each other with
`‖F'‖ ≤ B`, and rotations with `‖P‖ ≤ 1 + ‖A‖` and `‖P - P'‖ ≤ ‖A - A'‖` for the leading
coefficients `A`, `A'` of `F`, `F'`, then `X` is within `e + e' + (2 B + 2) η` of `Y`. -/
private theorem norm_sub_le_of_firstOrderJetCoeff {X Y F F' : V × V × V →L[ℝ] V}
    {P P' A A' C C' : V →L[ℝ] V} {e e' η B : ℝ} (hF : F = firstOrderJetCoeff A C)
    (hF' : F' = firstOrderJetCoeff A' C') (hP : ‖P‖ ≤ 1 + ‖A‖) (hPP' : ‖P - P'‖ ≤ ‖A - A'‖)
    (hX : ‖X - P.comp F‖ ≤ e) (hY : ‖P'.comp F' - Y‖ ≤ e') (hδ : ‖F - F'‖ ≤ η) (hη : η ≤ 1)
    (hB : ‖F'‖ ≤ B) : ‖X - Y‖ ≤ e + e' + (2 * B + 2) * η := by
  subst hF hF'
  have key := norm_comp_sub_comp_le hP hPP' (C := C) (C' := C')
  have hA' := norm_le_norm_firstOrderJetCoeff_left A' C'
  have h₀ := norm_nonneg (firstOrderJetCoeff A C - firstOrderJetCoeff A' C')
  have hmid : ‖P.comp (firstOrderJetCoeff A C) - P'.comp (firstOrderJetCoeff A' C')‖ ≤
      (2 * B + 2) * η :=
    key.trans (by nlinarith [norm_nonneg (firstOrderJetCoeff A' C')])
  have h₁ := norm_sub_le_norm_sub_add_norm_sub X (P.comp (firstOrderJetCoeff A C)) Y
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (P.comp (firstOrderJetCoeff A C))
    (P'.comp (firstOrderJetCoeff A' C')) Y
  linarith

/-- **The rotated coefficient field along a map converging to an orbit.** If `f(s, ·)` converges
in `C¹` to an orbit `x` of the end Hamiltonian along `l`, uniformly in `t`, then the coefficient
field on jets of the end datum along `f`, followed by the rotation `a' + b' J_t(f)` of the end
chart, converges uniformly on `[0, 1]` to the end model of `x` (`TauCeti.Floer.endModelCoeff`). -/
private theorem tendstoUniformlyOn_endModelRotation_comp_floerJetCoeff (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1) {q : Puncture}
    (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    {l : Filter ℝ} {f : ℝ × ℝ → V} (hfx : TendstoUniformly (fun s t ↦ f (s, t)) x l)
    (hdfx : TendstoUniformly (fun s t ↦ fderiv ℝ f (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))) l) :
    TendstoUniformlyOn
      (fun s t ↦ (endModelRotation q (fun t' ↦ Jq t' (f (s, t'))) (s, t)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) f (s, t)))
      (fun t ↦ endModelCoeff q (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t)) (0, t))
      l (Icc 0 1) := by
  have hst := tendstoUniformly_floerJetCoeff_stationaryJetCoeff ω hJq hJqp
    (contDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian (hH q)) hxc
    hxp hfx hdfx
  have hS : Continuous fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t) :=
    ω.continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian hHs hxc
  obtain ⟨Bst, hBst⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((continuous_stationaryJetCoeff (hJq.continuous.comp (continuous_id.prodMk hxc)) hS).comp
      (continuous_const.prodMk continuous_id) (f := fun t : ℝ ↦ ((0 : ℝ), t))).continuousOn
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  set η := min 1 (ε / (2 * (|Bst| + 2)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : (2 * |Bst| + 2) * η < ε := by
    calc (2 * |Bst| + 2) * η ≤ (2 * |Bst| + 2) * (ε / (2 * (|Bst| + 2))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg Bst]
  filter_upwards [Metric.tendstoUniformly_iff.1 hst η hη] with s hs t ht
  have hδ := hs t
  rw [dist_comm, dist_eq_norm] at hδ
  have hb := hBst t ht
  simp only [Function.comp_apply, id_eq] at hb
  rw [endModelCoeff_def, endModelRotation_eq_of_snd_eq q _ (show (0, t).2 = (s, t).2 from rfl),
    dist_comm, dist_eq_norm]
  have hP := norm_endModelRotation_le q (fun t' ↦ Jq t' (f (s, t'))) (s, t)
  have hPP' := norm_endModelRotation_sub_le q (fun t' ↦ Jq t' (f (s, t')))
    (fun t ↦ Jq t (x t)) (s, t)
  have hF : ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) f (s, t) =
      firstOrderJetCoeff (Jq t (f (s, t))).toLinearMap.toContinuousLinearMap
        (ω.floerLinearizationCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) f (s, t)) := by
    rw [floerJetCoeff_def]
  have hSt : stationaryJetCoeff (fun t ↦ Jq t (x t))
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t)) (0, t) =
      firstOrderJetCoeff (Jq t (x t)).toLinearMap.toContinuousLinearMap
        (-(Jq t (x t)).toLinearMap.toContinuousLinearMap.comp
          (fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t))) :=
    stationaryJetCoeff_eq_firstOrderJetCoeff _ _ _
  have key := norm_comp_sub_comp_le hP hPP'
    (C := ω.floerLinearizationCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) f (s, t))
    (C' := -(Jq t (x t)).toLinearMap.toContinuousLinearMap.comp
      (fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t)))
  dsimp only at key
  rw [← hF, ← hSt] at key
  have hA' := norm_le_norm_firstOrderJetCoeff_left
    (Jq t (x t)).toLinearMap.toContinuousLinearMap
    (-(Jq t (x t)).toLinearMap.toContinuousLinearMap.comp
      (fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t)))
  rw [← hSt] at hA'
  have hg := hb.trans (le_abs_self Bst)
  refine key.trans_lt ?_
  calc _ ≤ (2 + |Bst|) * η + η * |Bst| :=
        add_le_add (mul_le_mul (by linarith) hδ.le (norm_nonneg _) (by positivity))
          (mul_le_mul hδ.le hg (norm_nonneg _) hη.le)
    _ < ε := by linarith

/-- For the datum `K = H_t dt`, the Floer operator along the translate `g(· - a, ·)` at `ζ` is that
along `g` at `ζ - (a, 0)`. -/
private theorem floerOperator_comp_sub_eq (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (g : ℝ × ℝ → V) (a : ℝ) (ζ : ℝ × ℝ) :
    ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (fun y ↦ g (y - (a, 0))) ζ =
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) g (ζ - (a, 0)) := by
  have hg : (fun y ↦ g (y - (a, 0))) = fun y ↦ g (y + (-a, 0)) :=
    funext fun y ↦ by rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  rw [hg, floerOperator_def, floerOperator_def, fderiv_comp_add_right]
  simp [sub_eq_add_neg]

/-- At a point `φ'_q(ζ)` of the end `q` with `ζ.1 ≥ 2`, where the structures are `J_q(t)` and the
perturbation is the pair-of-pants perturbation, a solution `u` of the Floer equation gives a
solution `u ∘ φ'_q` of the Floer equation of the end datum at `ζ`. -/
private theorem floerOperator_comp_positiveEndChart_eq_zero_of_end (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1) {q : Puncture}
    (hHs : ∀ t, ContDiff ℝ 2 (H q t)) {Jq : ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hJ : J (positiveEndChart q ζ) = Jq ζ.2)
    (hKs : Ks (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
      (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1)
    (hKt : Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
      (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {u : ℝ × ℝ → V} (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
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

/-- **The pre-gluing error along the end.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, for every
`ε > 0` and every large `R`, at every point `(s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]`, the Floer
operator of the end datum along `w_R ∘ φ'_q`, times `(1 + ‖J‖)² ‖dJ‖` at `w_R(φ'_q(s, t))`, is
at most `ε`: on the neck `w_R` is close to the orbit and its Floer operator is exponentially small,
and beyond the neck it is the translate of `v`, which solves the Floer equation. -/
private theorem eventually_forall_mul_norm_floerOperator_preglueEnd_le (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} {q : Puncture} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hUd : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → DifferentiableAt ℝ (u ∘ positiveEndChart q) ζ)
    (hUF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) (u ∘ positiveEndChart q) ζ = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    (hUx : TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart q) (s, t)) x atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ s t : ℝ, R - 1 ≤ s → t ∈ Icc (0 : ℝ) 1 →
      (1 + ‖(Jq t (preglueEnd q x u v R
          (positiveEndChart q (s, t)))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
          (preglueEnd q x u v R (positiveEndChart q (s, t)))‖ *
        ‖ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) (preglueEnd q x u v R ∘ positiveEndChart q)
          (s, t)‖ ≤ ε := by
  have hH'2 : ContDiff ℝ 2 (uncurry (positiveEndHamiltonian H q)) :=
    contDiff_uncurry_positiveEndHamiltonian hHs
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hdJc : Continuous fun p : ℝ × V ↦
      fderiv ℝ (fun y ↦ (Jq p.1 y).toLinearMap.toContinuousLinearMap) p.2 :=
    continuous_fderiv_slice_right (f := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap) hJq
  -- The pre-gluing error is exponentially small on the end.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_le q
    (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
    (H := positiveEndHamiltonian H q) (T := T₀) hH'2 hJq.continuous hx hxp hκ
    ((eventually_ge_atTop T₀).mono fun s hs t _ ↦ hUd (s, t) hs) hux' hdux'
    (fun z hz ↦ hUF z (le_of_lt hz.1)) (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero _)
    hvx' hdvx' hvp (fun z _ ↦ hvF z)
  -- Bounds for `J_t` and its target derivative near the orbit.
  obtain ⟨Bx, hBx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hxc.continuousOn
  have hKc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : V) (Bx + 1)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨BJ, hBJ⟩ := hKc.exists_bound_of_continuousOn hJq.continuous.continuousOn
  obtain ⟨BdJ, hBdJ⟩ := hKc.exists_bound_of_continuousOn hdJc.continuousOn
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hUx (1 / 2)
    (by norm_num))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (Metric.tendstoUniformly_iff.1 hvx (1 / 2)
    (by norm_num))
  have hexp : ∀ᶠ R in atTop, (1 + |BJ|) ^ 2 * |BdJ| * (|C'| * Real.exp (-(κ * R))) < ε := by
    have h : Tendsto (fun R ↦ (1 + |BJ|) ^ 2 * |BdJ| * (|C'| * Real.exp (-(κ * R)))) atTop
        (𝓝 0) := by
      have he := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ))).const_mul |C'|
      simpa using he.const_mul ((1 + |BJ|) ^ 2 * |BdJ|)
    exact (tendsto_order.1 h).2 _ hε
  filter_upwards [hC', hexp, eventually_ge_atTop (max (T₀ + 2) (max (s₁ + 1) (2 - s₂))),
    eventually_ge_atTop 1] with R hRC hRexp hRbig hR1 s t hs ht
  have hsT : T₀ < s := by linarith [le_max_left (T₀ + 2) (max (s₁ + 1) (2 - s₂))]
  have hss₁ : s₁ ≤ s := by
    linarith [le_max_right (T₀ + 2) (max (s₁ + 1) (2 - s₂)), le_max_left (s₁ + 1) (2 - s₂)]
  have hR₂ : 2 - s₂ ≤ R := by
    linarith [le_max_right (T₀ + 2) (max (s₁ + 1) (2 - s₂)), le_max_right (s₁ + 1) (2 - s₂)]
  have hW : preglueEnd q x u v R ∘ positiveEndChart q =
      fun y ↦ preglue x (u ∘ positiveEndChart q) v R (y - (R, 0)) :=
    preglueEnd_comp_positiveEndChart hxp hvp hR1
  rcases le_or_gt s (R + 1) with hsN | hsN
  · -- On the neck `w_R` is close to the orbit, where `J` and `dJ` are bounded.
    have hWs : preglueEnd q x u v R (positiveEndChart q (s, t)) =
        preglue x (u ∘ positiveEndChart q) v R (s - R, t) := by
      simpa using congrFun hW (s, t)
    have hclose : ‖preglueEnd q x u v R (positiveEndChart q (s, t)) - x t‖ ≤ 1 := by
      have h := norm_preglue_sub_le (x := x) (u := u ∘ positiveEndChart q) (v := v) (R := R)
        (z := (s - R, t))
      simp only [Prod.mk_add_mk, sub_add_cancel, add_zero, Prod.mk_sub_mk, sub_zero] at h
      have h₁ := hs₁ s hss₁ t
      have h₂ := hs₂ (s - R - R) (by linarith) t
      rw [dist_comm, dist_eq_norm] at h₁ h₂
      rw [hWs]
      linarith
    have hmem : (t, preglueEnd q x u v R (positiveEndChart q (s, t))) ∈
        Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : V) (Bx + 1) := by
      refine ⟨ht, mem_closedBall_zero_iff.2 ?_⟩
      linarith [norm_le_norm_add_norm_sub' (preglueEnd q x u v R (positiveEndChart q (s, t)))
        (x t), hBx t ht]
    have hFop := hRC (s, t) ⟨hsT, ht⟩
    have hJb := (hBJ _ hmem).trans (le_abs_self BJ)
    have hdJb := (hBdJ _ hmem).trans (le_abs_self BdJ)
    refine le_trans ?_ hRexp.le
    gcongr
    exact hFop.trans (by gcongr; exact le_abs_self C')
  · -- Beyond the neck `w_R` is the translate of `v`, which solves the Floer equation.
    have h0 : ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
        (preglueEnd q x u v R ∘ positiveEndChart q) (s, t) = 0 := by
      rw [hW, floerOperator_comp_sub_eq ω (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
        (positiveEndHamiltonian H q), ω.floerOperator_preglue_of_one_lt
        (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap) (positiveEndHamiltonian H q) x
        (u ∘ positiveEndChart q) v R (by simp only [Prod.fst_sub]; linarith)]
      exact hvF _
    rw [h0, norm_zero, mul_zero]
    positivity

/-- **The coefficient field along the pre-glued pair of pants on the end.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, for every
`ε > 0` and every large `R`, at every point `ζ = (s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]`, the
coefficient field on conformal jets along `w_R = preglueEnd q x u v R` at `φ'_q(ζ)`, composed with
the jet coefficient of the transfer, is within `ε` of that along `u` if `s < R`, and of the rotated
coefficient field of `D_v` at `(s - 2R, t)` if `s ≥ R`. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_preglueEnd_comp_sub_le
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    {q : Puncture} (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) ∧
      Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    (hUx : TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart q) (s, t)) x atTop)
    (hdUx : TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))) atBot)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      (ζ.1 < R →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R)
            (positiveEndChart q ζ)).comp (endTransferCoeff q (fun _ ↦ 1) ζ) -
          (ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
            (positiveEndChart q ζ)).comp (endTransferCoeff q (fun _ ↦ 1) ζ)‖ ≤ ε) ∧
      (R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R)
            (positiveEndChart q ζ)).comp (endTransferCoeff q (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v
              (ζ.1 - 2 * R, ζ.2))‖ ≤ ε) := by
  have hHs' : ∀ t, ContDiff ℝ 2 (H q t) := fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)
  have hH'2 : ContDiff ℝ 2 (uncurry (positiveEndHamiltonian H q)) :=
    contDiff_uncurry_positiveEndHamiltonian hHs
  have hH'p : Periodic (positiveEndHamiltonian H q) 1 := periodic_positiveEndHamiltonian (hH q)
  have hJcp : Periodic (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap) 1 :=
    fun t ↦ funext fun y ↦ by simp only [hJqp t]
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hx1 : ContDiff ℝ 1 x := contDiff_one_iff_deriv.2 ⟨fun t ↦ (hx t).differentiableAt, by
    rw [funext fun t ↦ (hx t).deriv]
    exact (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH'2).continuous.comp
      (continuous_id.prodMk hxc)⟩
  -- `u` is differentiable along the end, and `U = u ∘ φ'_q` solves the Floer equation of the end
  -- datum there.
  have hud (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) : DifferentiableAt ℝ u (positiveEndChart q ζ) :=
    (hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (positiveEndChart_mem_thricePuncturedSphereReal (by linarith)))).differentiableAt
      one_ne_zero
  have hUd (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) : DifferentiableAt ℝ (u ∘ positiveEndChart q) ζ :=
    (hud ζ hζ).comp ζ ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
  have hUF (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :=
    floerOperator_comp_positiveEndChart_eq_zero_of_end ω hH hHs' (hT₀.trans hζ) (hJeq ζ hζ)
      (hK ζ hζ).1 (hK ζ hζ).2 (hud ζ hζ) (hF ζ hζ)
  -- The stationary model is bounded, and far out the coefficient field along `U` is close to it.
  obtain ⟨Bst, hBst⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((continuous_stationaryJetCoeff (hJq.continuous.comp (continuous_id.prodMk hxc))
      (ω.continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian hHs hxc)).comp
      (continuous_const.prodMk continuous_id) (f := fun t : ℝ ↦ ((0 : ℝ), t))).continuousOn
  set BF := |Bst| + 1 + |Bv|
  have hBF0 : 0 ≤ BF := by positivity
  set ε₁ := min 1 (ε / (2 * (2 * BF + 2)))
  obtain ⟨hε₁, hε₁1⟩ : 0 < ε₁ ∧ ε₁ ≤ 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hε₁e : (2 * BF + 2) * ε₁ ≤ ε / 2 := by
    calc (2 * BF + 2) * ε₁ ≤ (2 * BF + 2) * (ε / (2 * (2 * BF + 2))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 2 := by field_simp
  have hUst := tendstoUniformly_floerJetCoeff_stationaryJetCoeff ω hJq hJqp hH'2 hH'p hxc hxp
    hUx hdUx
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hUst 1 one_pos)
  -- The coefficient field along the pre-glued cylinder is close to the glued one.
  have hcl := ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le
    (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
    (H := positiveEndHamiltonian H q) hJq hH'2 hJcp hH'p hx hxp
    ((eventually_ge_atTop T₀).mono fun s hs t ↦ hUd (s, t) hs) hUx hdUx
    (.of_forall fun s t ↦ hv.differentiable one_ne_zero _) hvx hdvx hε₁
  beta_reduce at hcl
  filter_upwards [hcl, eventually_forall_mul_norm_floerOperator_preglueEnd_le ω hHs hJq hx hxp
    hUd hUF hv hvp hvF hUx hvx hκ hux' hdux' hvx' hdvx' (half_pos hε),
    eventually_ge_atTop (max (T₀ + 2) (s₀ + 1))] with R hRcl hRE hRbig
  rintro ⟨s, t⟩ hs ht
  dsimp only at hs ht ⊢
  obtain ⟨hR1, hsT, hss₀⟩ : 1 ≤ R ∧ T₀ ≤ s ∧ s₀ ≤ s := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_max_left (T₀ + 2) (s₀ + 1), le_max_right (T₀ + 2) (s₀ + 1)]
  have hW : preglueEnd q x u v R ∘ positiveEndChart q =
      fun y ↦ preglue x (u ∘ positiveEndChart q) v R (y - (R, 0)) :=
    preglueEnd_comp_positiveEndChart hxp hvp hR1
  have hwd : DifferentiableAt ℝ (preglueEnd q x u v R) (positiveEndChart q (s, t)) :=
    (contDiffAt_preglueEnd_positiveEndChart (n := 1) hx1 hxp hvp hR1
      (hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
        (positiveEndChart_mem_thricePuncturedSphereReal (by dsimp only; linarith))))
      hv.contDiffAt).differentiableAt one_ne_zero
  -- The coefficient fields along `w_R` and along `u`, read in the chart, are their rotated end
  -- coefficient fields, up to the Floer operator, which vanishes along `u`.
  have hEw := (norm_floerConformalJetCoeff_comp_sub_le_of_end ω hH hHs' (hT₀.trans hsT)
    (hJeq (s, t) hsT) (hK (s, t) hsT).1 (hK (s, t) hsT).2 hwd).trans (hRE s t hs ht)
  have hEu := norm_floerConformalJetCoeff_comp_sub_le_of_end ω hH hHs' (hT₀.trans hsT)
    (hJeq (s, t) hsT) (hK (s, t) hsT).1 (hK (s, t) hsT).2 (hud (s, t) hsT)
  rw [hUF (s, t) hsT, norm_zero, mul_zero, norm_sub_rev] at hEu
  dsimp only at hEw hEu
  -- The coefficient field of the end datum along `w_R` is that of the pre-glued cylinder at
  -- `(s - R, t)`, which is `ε₁`-close to the glued coefficient field.
  have hFW : ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
      (preglueEnd q x u v R ∘ positiveEndChart q) (s, t) =
      ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
        (preglue x (u ∘ positiveEndChart q) v R) (s - R, t) := by
    rw [hW]
    exact ω.floerJetCoeff_comp_sub_eq (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
      (positiveEndHamiltonian H q) _ R s t
  have hcl' := hRcl (s - R, t)
  rw [← hFW, uncurry_apply_pair] at hcl'
  have hP : ‖endModelRotation q
      (fun t' ↦ Jq t' (preglueEnd q x u v R (positiveEndChart q (s, t')))) (s, t)‖ ≤
      1 + ‖(Jq t (preglueEnd q x u v R
        (positiveEndChart q (s, t)))).toLinearMap.toContinuousLinearMap‖ :=
    norm_endModelRotation_le _ _ _
  have hFw : ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
      (preglueEnd q x u v R ∘ positiveEndChart q) (s, t) =
      firstOrderJetCoeff (Jq t (preglueEnd q x u v R
        (positiveEndChart q (s, t)))).toLinearMap.toContinuousLinearMap
        (ω.floerLinearizationCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
          (preglueEnd q x u v R ∘ positiveEndChart q) (s, t)) :=
    ω.floerJetCoeff_def _ _ _ _ _
  refine ⟨fun hsR ↦ ?_, fun hsR ↦ ?_⟩
  · -- Below the height `R` the glued coefficient field is that along `U`, which is close to the
    -- bounded stationary model.
    rw [gluedCoeff_of_neg _ _ _ (by linarith : s - R < 0), curry_apply, sub_add_cancel] at hcl'
    have hF' : ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) (u ∘ positiveEndChart q)
        (s, t)‖ ≤ BF := by
      have h := hs₀ s hss₀ t
      rw [dist_comm, dist_eq_norm] at h
      have hb := hBst t ht
      simp only [Function.comp_apply, id_eq] at hb
      linarith [hb, norm_le_norm_add_norm_sub' (ω.floerJetCoeff
        (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) (u ∘ positiveEndChart q) (s, t))
        (stationaryJetCoeff (fun t ↦ Jq t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t))
          (0, t)), le_abs_self Bst, abs_nonneg Bv]
    have hFu : ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) (u ∘ positiveEndChart q) (s, t) =
        firstOrderJetCoeff (Jq t (u (positiveEndChart q (s, t)))).toLinearMap.toContinuousLinearMap
          (ω.floerLinearizationCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) (u ∘ positiveEndChart q)
            (s, t)) :=
      ω.floerJetCoeff_def _ _ _ _ _
    have hPP' : ‖endModelRotation q
        (fun t' ↦ Jq t' (preglueEnd q x u v R (positiveEndChart q (s, t')))) (s, t) -
        endModelRotation q (fun t' ↦ Jq t' (u (positiveEndChart q (s, t')))) (s, t)‖ ≤
        ‖(Jq t (preglueEnd q x u v R
          (positiveEndChart q (s, t)))).toLinearMap.toContinuousLinearMap -
          (Jq t (u (positiveEndChart q (s, t)))).toLinearMap.toContinuousLinearMap‖ :=
      norm_endModelRotation_sub_le _ _ _ _
    have h := norm_sub_le_of_firstOrderJetCoeff hFw hFu hP hPP' hEw hEu hcl' hε₁1 hF'
    linarith
  · -- Beyond the height `R` it is the translate of the coefficient field along `v`.
    rw [gluedCoeff_of_nonneg _ _ _ (by linarith : 0 ≤ s - R), curry_apply,
      show s - R - R = s - 2 * R by ring] at hcl'
    rw [endModelRotation_eq_of_snd_eq q _ (show (s - 2 * R, t).2 = (s, t).2 from rfl)]
    have hF' := (hvB (s - 2 * R, t)).trans (by linarith [le_abs_self Bv, abs_nonneg Bst] :
      Bv ≤ BF)
    have hFv : ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v (s - 2 * R, t) =
        firstOrderJetCoeff (Jq t (v (s - 2 * R, t))).toLinearMap.toContinuousLinearMap
          (ω.floerLinearizationCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v (s - 2 * R, t)) :=
      ω.floerJetCoeff_def _ _ _ _ _
    have hPP' : ‖endModelRotation q
        (fun t' ↦ Jq t' (preglueEnd q x u v R (positiveEndChart q (s, t')))) (s, t) -
        endModelRotation q (fun t' ↦ Jq t' (v (s - 2 * R, t'))) (s, t)‖ ≤
        ‖(Jq t (preglueEnd q x u v R
          (positiveEndChart q (s, t)))).toLinearMap.toContinuousLinearMap -
          (Jq t (v (s - 2 * R, t))).toLinearMap.toContinuousLinearMap‖ :=
      norm_endModelRotation_sub_le _ _ _ _
    have h := norm_sub_le_of_firstOrderJetCoeff hFw hFv hP hPP' hEw
      (by rw [sub_self, norm_zero]) hcl' hε₁1 hF'
    linarith

/-- **The rotated cylinder operator.** If the linearized operator `D_v` of the end datum along a
`C¹` map `v` with bounded coefficients has a bounded right inverse, then so does the operator of
the rotated coefficient field `ζ ↦ (a' + b' J_t(v)) ∘ D_v(ζ)` of the end chart, whose coefficient
field is essentially bounded: the right inverse of `D_v` after multiplication by the inverse
rotation `a' - b' J_t(v)`. -/
private theorem exists_rightInverse_jetOperator_endModelRotation_comp (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} {q : Puncture} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    MemLp (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
      (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) ∞ StripSobolev.stripMeasure ∧
    ∃ Q₂ : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.H1 V,
      ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
        (CylinderSobolev.H1 V).subtypeL).comp Q₂ = ContinuousLinearMap.id ℝ _ := by
  have hH'2 := contDiff_uncurry_positiveEndHamiltonian hHs
  have hFc : Continuous (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v) :=
    ω.continuous_floerJetCoeff
      (fun _ ↦ (hJq.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
      (fun _ ↦ contDiffAt_const)
      (fun _ ↦ (hH'2.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt) hv
  have hJv : Continuous fun ζ : ℝ × ℝ ↦
      (Jq ζ.2 (v (ζ.1, ζ.2))).toLinearMap.toContinuousLinearMap :=
    hJq.continuous.comp (continuous_snd.prodMk (hv.continuous.comp
      (continuous_fst.prodMk continuous_snd)))
  have hJb (ζ : ℝ × ℝ) : ‖(Jq ζ.2 (v (ζ.1, ζ.2))).toLinearMap.toContinuousLinearMap‖ ≤ Bv := by
    refine (norm_le_norm_firstOrderJetCoeff_left _ (ω.floerLinearizationCoeff
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).trans ?_
    simpa only [floerJetCoeff_def, Prod.mk.eta] using hvB ζ
  have hRc : Continuous fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ := by
    simp only [endModelRotation_eq]
    exact ((continuous_endUnitTangent q).fst.smul continuous_const).add
      ((continuous_endUnitTangent q).snd.smul hJv)
  have hR : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) ∞
      StripSobolev.stripMeasure :=
    memLp_top_of_bound hRc.aestronglyMeasurable (1 + Bv) (.of_forall fun ζ ↦
      (norm_endModelRotation_le _ _ _).trans (by linarith [hJb ζ]))
  have hRI : MemLp (fun ζ ↦ (endUnitTangent q ζ).1 • ContinuousLinearMap.id ℝ V -
      (endUnitTangent q ζ).2 • (Jq ζ.2 (v (ζ.1, ζ.2))).toLinearMap.toContinuousLinearMap) ∞
      StripSobolev.stripMeasure := by
    refine memLp_top_of_bound ((((continuous_endUnitTangent q).fst.smul continuous_const).sub
      ((continuous_endUnitTangent q).snd.smul hJv)).aestronglyMeasurable) (1 + Bv)
      (.of_forall fun ζ ↦ (norm_sub_le _ _).trans (add_le_add ?_ ?_)) <;>
      rw [norm_smul, Real.norm_eq_abs]
    · exact (mul_le_mul (abs_fst_endUnitTangent_le_one q ζ) ContinuousLinearMap.norm_id_le
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · exact mul_le_of_le_one_left (norm_nonneg _) (abs_snd_endUnitTangent_le_one q ζ) |>.trans
        (hJb ζ)
  have hFv : MemLp (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v) ∞ StripSobolev.stripMeasure :=
    memLp_top_of_bound hFc.aestronglyMeasurable Bv (.of_forall hvB)
  refine ⟨hR.clm_comp ∞ hFv, Qv.comp (Lp.operatorMultiplication 2 (hRI.toLp _)), ?_⟩
  rw [jetOperator_comp_eq_operatorMultiplication_comp hR hFv]
  calc _ = (Lp.operatorMultiplication 2 (hR.toLp _)).comp
        ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv |>.comp
          (Lp.operatorMultiplication 2 (hRI.toLp _))) := by
        simp only [floerSobolevOperator_def, ContinuousLinearMap.comp_assoc]
    _ = ContinuousLinearMap.id ℝ _ := by
        rw [hQv, ContinuousLinearMap.id_comp]
        exact Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id hRI hR
          (.of_forall fun ζ ↦ endModelRotation_comp_sub q _ ζ)

/-- **Exponential bounds on `[0, 1]` give uniform convergence.** If `U = u ∘ φ'_q` and `v`, of
period one in `t`, converge to the orbit `x` in `C¹` at the exponential rate `κ > 0` on
`t ∈ [0, 1]`, as `s → ∞` and `s → -∞` respectively, then they and their derivatives converge
uniformly in `t ∈ ℝ`. -/
private theorem tendstoUniformly_of_exp_bounds (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1) {q : Puncture} {x : ℝ → V}
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s)) :
    TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart q) (s, t)) x atTop ∧
      TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t))
        (fun t ↦ (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))) atTop ∧
      TendstoUniformly (fun s t ↦ v (s, t)) x atBot ∧
      TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
        (fun t ↦ (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))) atBot := by
  have hH'p : Periodic (positiveEndHamiltonian H q) 1 := periodic_positiveEndHamiltonian (hH q)
  have hctop : Tendsto (fun s ↦ C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ))).const_mul C
  have hcbot : Tendsto (fun s ↦ C * Real.exp (κ * s)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul C
  have hgp : Periodic (fun t ↦ (snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))) 1 := fun t ↦ by
    simp only [hH'p t, hxp t]
  have hdper {f : ℝ × ℝ → V} (hf : ∀ s, Periodic (fun t ↦ f (s, t)) 1) (s : ℝ) :
      Periodic (fun t ↦ fderiv ℝ f (s, t)) 1 := fun t ↦ by
    have hfun : (fun y ↦ f (y + (0, 1))) = f := funext fun y ↦ by
      rw [show y + (0, 1) = (y.1, y.2 + 1) by simp [Prod.ext_iff]]
      exact hf y.1 y.2
    beta_reduce
    rw [show ((s, t + 1) : ℝ × ℝ) = (s, t) + (0, 1) by simp, ← fderiv_comp_add_right, hfun]
  have hUp : ∀ s, Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1 := fun s t ↦ by
    simp only [Function.comp_apply, positiveEndChart_add_one]
  have hUx := tendstoUniformly_of_forall_mem_Icc hUp hxp hctop hux'
  have hdUx := tendstoUniformly_of_forall_mem_Icc (hdper hUp) hgp hctop hdux'
  have hvx := tendstoUniformly_of_forall_mem_Icc hvp hxp hcbot hvx'
  have hdvx := tendstoUniformly_of_forall_mem_Icc (hdper hvp) hgp hcbot hdvx'
  exact ⟨hUx, hdUx, hvx, hdvx⟩

/-- **Uniformly bounded right inverses along the pre-glued pair of pants.** Let `u` be a map of the
pair of pants `S = ℂ ∖ {0, 1}`, `C¹` on `S`, which beyond the height `T₀ ≥ 2` of its end `q` solves
the Floer equation for structures `J_q(t)` and the pair-of-pants perturbation of period-one `C²`
Hamiltonians `H_q`, and let `v` be a `C¹` Floer cylinder of the end datum `H'_q(t) dt`, of period
one in `t`, with essentially bounded coefficients. Suppose that `U = u ∘ φ'_q` converges to an orbit
`x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`. If the linearized
operators `D_u : W^{1,2}_0(S) → L²(S)` of the cylindrical weight and
`D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right inverses, then there is a constant `C₁` such that
for every large gluing parameter `R` the linearized operator along the pre-glued pair of pants
`w_R = preglueEnd q x u v R` has a right inverse of norm at most `C₁`. -/
theorem exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) ∧
      Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  have hHs' : ∀ t, ContDiff ℝ 2 (H q t) := fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)
  have hH'2 : ContDiff ℝ 2 (uncurry (positiveEndHamiltonian H q)) :=
    contDiff_uncurry_positiveEndHamiltonian hHs
  have hH'p : Periodic (positiveEndHamiltonian H q) 1 := periodic_positiveEndHamiltonian (hH q)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hx1 : ContDiff ℝ 1 x := contDiff_one_iff_deriv.2 ⟨fun t ↦ (hx t).differentiableAt, by
    rw [funext fun t ↦ (hx t).deriv]
    exact (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH'2).continuous.comp
      (continuous_id.prodMk hxc)⟩
  obtain ⟨hUx, hdUx, hvx, hdvx⟩ :=
    tendstoUniformly_of_exp_bounds ω hH hxp hvp hκ hux' hdux' hvx' hdvx'
  -- Along the end `q` the coefficient field of `D_u` converges to the end model of `x`.
  have hδU : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
      (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1) := by
    refine tendstoUniformlyOn_sliceDefect_of_fderiv
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH'2).continuous hx
      hUx.tendstoUniformlyOn (hdUx.tendstoUniformlyOn.congr_right fun t _ ↦ ?_)
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [(hx t).hasFDerivAt.fderiv]
  have hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
      (positiveEndChart q (s, t))).comp (endTransferCoeff q (fun _ ↦ 1) (s, t)))
      (fun t ↦ endModelCoeff q (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t))
          (0, t)) atTop (Icc 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [ω.eventually_forall_norm_floerConformalJetCoeff_comp_endTransferCoeff_sub_lt
      hH hHs hJq hJeq hK (fun ζ hζ ↦ (hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
        (positiveEndChart_mem_thricePuncturedSphereReal (by linarith)))).differentiableAt
        one_ne_zero) hF (fun _ _ ↦ ⟨rfl, fderiv_const_apply _⟩) hxc hUx.tendstoUniformlyOn
      hδU hε] with s hs t ht
    rw [dist_comm, dist_eq_norm,
      endModelCoeff_eq_of_snd_eq q _ _ (show (0, t).2 = (s, t).2 from rfl)]
    exact hs t ht
  obtain ⟨hN, Q₂, hQ₂⟩ := exists_rightInverse_jetOperator_endModelRotation_comp ω hHs hJq hv hvB hQv
  -- The linear gluing estimate.
  set BM := (eLpNorm (ω.floerConformalJetCoeff cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
      (volume.restrict thricePuncturedSphereReal)).toReal
  have hMae : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ BM := by
    filter_upwards [ae_le_eLpNormEssSup (f := ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (μ := volume.restrict thricePuncturedSphereReal)] with z hz
    rw [← eLpNorm_exponent_top hM.aestronglyMeasurable] at hz
    exact (toReal_eNorm _).symm.trans_le (ENNReal.toReal_mono hM.eLpNorm_ne_top hz)
  have hBv : 0 ≤ Bv := (norm_nonneg _).trans (hvB 0)
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := exists_forall_ge_exists_rightInverse_jetOperator_endGluing q
    hM hN hMG (tendstoUniformlyOn_endModelRotation_comp_floerJetCoeff ω hH hHs hJq hJqp hxc hxp
      hvx hdvx) (Q₁ := Qu) (by rwa [floerConformalSobolevOperator_def] at hQu) hQ₂
    (max (BM + 1) (2 * ((1 + Bv) * Bv + 1)))
  refine ⟨Cg, ?_⟩
  filter_upwards [eventually_forall_norm_floerConformalJetCoeff_preglueEnd_comp_sub_le ω hH hHs
    hJq hJqp hT₀ hJeq hK hx hxp hu hF hv hvp hvF hvB hUx hdUx hvx hdvx hκ hux' hdux' hvx' hdvx'
    (by positivity : 0 < min δ 1 / 2), eventually_ge_atTop (max R₀ (T₀ + 2))]
    with R hRn hRbig
  have hR1 : 1 ≤ R := by linarith [le_max_right R₀ (T₀ + 2)]
  -- Points of `S` beyond the height `0` of the end are images of the chart with `t ∈ [0, 1)`.
  have hchart (z : ℝ × ℝ) (hz : 0 < (positiveEndCoord q z).1) :
      positiveEndChart q ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) = z := by
    have hper : Periodic (fun t ↦ positiveEndChart q ((positiveEndCoord q z).1, t)) 1 :=
      fun t ↦ positiveEndChart_add_one q _ t
    rw [Int.fract, ← mul_one (⌊(positiveEndCoord q z).2⌋ : ℝ)]
    exact (hper.sub_int_mul_eq _).trans
      (positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord hz)
  have hfract (z : ℝ × ℝ) : Int.fract (positiveEndCoord q z).2 ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hNb (ζ : ℝ × ℝ) : ‖(endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
      (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)‖ ≤ (1 + Bv) * Bv := by
    have hJb : ‖(Jq ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
      (norm_le_norm_firstOrderJetCoeff_left _ (ω.floerLinearizationCoeff
        (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).trans
        (by simpa only [floerJetCoeff_def] using hvB ζ)
    refine (opNorm_comp_le _ _).trans (mul_le_mul ((norm_endModelRotation_le _ _ _).trans ?_)
      (hvB ζ) (norm_nonneg _) (by positivity))
    simp only [Prod.mk.eta]
    linarith
  -- Closeness below the height `R` and beyond it.
  have hcore (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : (positiveEndCoord q z).1 < R) :
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ min δ 1 := by
    rcases lt_or_ge (positiveEndCoord q z).1 (R - 1) with h | h
    · rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _
        (preglueEnd_eventuallyEq_of_lt (Puncture.ne_endCenter hz q) h), sub_self, norm_zero]
      positivity
    · rw [← hchart z (by linarith [le_max_right R₀ (T₀ + 2)])]
      refine (norm_le_two_mul_norm_comp_endTransferCoeff_one q
      ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) _).trans ?_
      rw [sub_comp]
      linarith [(hRn ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) h
        (hfract z)).1 hzR]
  have hbeyond (z : ℝ × ℝ) (hzR : R ≤ (positiveEndCoord q z).1) :
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R) z‖ ≤
        2 * ((1 + Bv) * Bv + 1) := by
    rw [← hchart z (by linarith [le_max_right R₀ (T₀ + 2)])]
    refine (norm_le_two_mul_norm_comp_endTransferCoeff_one q
      ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) _).trans ?_
    have h := (hRn ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) (by linarith)
      (hfract z)).2 hzR
    have hN' := hNb ((positiveEndCoord q z).1 - 2 * R, Int.fract (positiveEndCoord q z).2)
    have := norm_le_norm_add_norm_sub' ((ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R)
      (positiveEndChart q ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2))).comp
        (endTransferCoeff q (fun _ ↦ 1)
          ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2)))
      ((endModelRotation q (fun t ↦ Jq t (v ((positiveEndCoord q z).1 - 2 * R, t)))
        ((positiveEndCoord q z).1 - 2 * R, Int.fract (positiveEndCoord q z).2)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v
          ((positiveEndCoord q z).1 - 2 * R, Int.fract (positiveEndCoord q z).2)))
    have hδ1 := min_le_right δ 1
    nlinarith
  -- The coefficient field along `w_R` is continuous on `S`, and bounded.
  have hM'B : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R) z‖ ≤
        max (BM + 1) (2 * ((1 + Bv) * Bv + 1)) := by
    filter_upwards [ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet, hMae]
      with z hz hMz
    rcases lt_or_ge (positiveEndCoord q z).1 R with h | h
    · refine le_max_of_le_left ?_
      linarith [norm_le_norm_add_norm_sub' (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R) z)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z),
        hcore z hz h, min_le_right δ 1]
    · exact le_max_of_le_right (hbeyond z h)
  have hM'c := ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks := Ks) (Kt := Kt)
    (u := preglueEnd q x u v R) (fun z hz ↦ hJ z hz _) (fun z hz ↦ hKs z hz _)
    (fun z hz ↦ hKt z hz _)
    (contDiffOn_preglueEnd (n := 1) hx1 hxp hu hv hvp hR1)
  obtain ⟨Q, hQ, hQn⟩ := hglue R (le_of_max_le_left hRbig) _
    (memLp_top_of_bound (hM'c.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet)
      _ hM'B) hM'B
    ((ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet).mono fun z hz hzR ↦
      (hcore z hz hzR).trans (min_le_left _ _))
    ((ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun ζ hζ hζR ↦
      ((hRn ζ (by linarith) hζ.2).2 hζR).trans (by linarith [min_le_left δ 1]))
  exact ⟨Q, by rwa [floerConformalSobolevOperator_def], hQn⟩

end TauCeti.SymplecticForm
