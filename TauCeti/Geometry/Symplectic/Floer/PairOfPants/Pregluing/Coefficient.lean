/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# The coefficient field of the linearized operator along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and let
`v` be a Floer cylinder breaking off its end `q` at a one-periodic orbit `x`, read in the positive
end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`): `U = u ∘ φ'_q` converges to `x` as `s → ∞`
and `v` converges to `x` as `s → -∞`, both in `C¹` at an exponential rate. The pre-glued pair of
pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`) is `u` up to the height `R - 1` of
the end `q` and `v(s - 2R, t)` beyond `R + 1`. This file checks that the coefficient field on
conformal jets of `D_{w_R}` (`TauCeti.SymplecticForm.floerConformalJetCoeff`, cylindrical weight)
is *glued* from those of `D_u` and of `D_v`, the hypothesis of the linear gluing theorems at the
end `q` (`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`,
`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`): for every
`δ > 0` and every large `R`, it is essentially bounded independently of `R`, within `δ` of that of
`D_u` below the height `R`, and, read in the end chart, within `δ` of the rotated coefficient field
of `D_v` translated by `2R` beyond it.

The data along `w_R` may move with the neck: they may be a family `(J, K'_s(R), K'_t(R))` which
agrees with the data of `u` below the height `2R` and reads, beyond the collar of the end `q`, as a
cylinder datum `H_{(s - 2R, t)} dt` whose Hamiltonian is the end Hamiltonian `H'_q` for `s ≤ 0`
(`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate`, in the
namespace `TauCeti.SymplecticForm`). Then `v` is a Floer cylinder of `H`. For fixed data and
`H = H'_q` this is the gluing of a Floer cylinder of the same Hamiltonian
(`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`, in the namespace
`TauCeti.SymplecticForm`); for the pair-of-pants perturbation with a continuation neck at `2R`,
`H` is the continuation homotopy and `v` a continuation cylinder.

* **Beyond the neck**, read in the positive end chart, the coefficient field of `D_{w_R}` composed
  with the jet coefficient of the transfer (`TauCeti.ConformalBandChart.transferCoeff`) is that of
  `D_v` at `(s - 2R, t)`, followed by the rotation `a' + b' J_t(v)` of the chart
  (`TauCeti.Floer.endModelRotation`), since `w_R` solves the Floer equation there
  (`TauCeti.SymplecticForm.floerConformalJetCoeff_positiveEndChart_comp_transferCoeff`).
* **On the neck** `R - 1 ≤ s ≤ R + 1` the map `w_R` interpolates through `x`. Off solutions the
  coefficient field read in the chart differs from the rotated one of the end datum by at most
  `(1 + ‖J‖)² ‖dJ‖` times the Floer operator
  (`SymplecticForm.norm_floerConformalJetCoeff_positiveEndChart_comp_transferCoeff_sub_le`), which
  is exponentially small there
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_eqOn`), and
  the coefficient field of the end datum along `w_R` is uniformly close to those along `U` and
  along the translate of `v`
  (`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le`). Only the part
  `s ≤ 0` of `v` enters here.
* **Below the height `R - 1`** the map `w_R` is `u`. Along the end `q` the coefficient field of
  `D_u`, and that of `D_v` at `-∞`, converge to the end model of `x`
  (`TauCeti.Floer.endModelCoeff`). The jet coefficient of the transfer has an inverse of norm at
  most `2` (`TauCeti.Floer.norm_le_two_mul_norm_comp_transferCoeff_one`), which turns closeness in
  the chart into closeness on `S`.

## Main results

* `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate`, in the
  namespace `TauCeti.SymplecticForm`: the coefficient field along the pre-glued pair of pants is
  glued, for data moving with the neck and a cylinder datum depending on `s`.
* `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`, in the namespace
  `TauCeti.SymplecticForm`: the case of fixed data and a Floer cylinder of the end datum.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on glued Cauchy–Riemann operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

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
          (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
        (endModelRotation q (fun t ↦ Jq t (f (positiveEndChart q (ζ.1, t)))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) (f ∘ positiveEndChart q)
            ζ)‖ ≤
      (1 + ‖(Jq ζ.2 (f (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (Jq ζ.2 y).toLinearMap.toContinuousLinearMap)
          (f (positiveEndChart q ζ))‖ *
        ‖ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) (f ∘ positiveEndChart q) ζ‖ := by
  have h := ω.norm_floerConformalJetCoeff_positiveEndChart_comp_transferCoeff_sub_le
    (J := J) (β := fun _ ↦ 1) (hH q) hHs hζ hf rfl (fderiv_const_apply _)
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

/-- **Comparing two rotated coefficient fields.** Let `P`, `P'` be the rotations of the end model
of loops `J_t`, `J'_t` at `ζ`, and let `F`, `F'` be first-order coefficient fields with leading
coefficients `J_t`, `J'_t`, within `η ≤ 1` of each other, with `‖F'‖ ≤ B`. If `X` is within `e` of
`P ∘ F` and `P' ∘ F'` is within `e'` of `Y`, then `X` is within `e + e' + (2 B + 2) η` of `Y`. -/
private theorem norm_sub_le_of_firstOrderJetCoeff (q : Puncture)
    (J J' : ℝ → AlmostComplexStructure V) (ζ : ℝ × ℝ) {X Y F F' : V × V × V →L[ℝ] V}
    {C C' : V →L[ℝ] V} {e e' η B : ℝ}
    (hF : F = firstOrderJetCoeff (J ζ.2).toLinearMap.toContinuousLinearMap C)
    (hF' : F' = firstOrderJetCoeff (J' ζ.2).toLinearMap.toContinuousLinearMap C')
    (hX : ‖X - (endModelRotation q J ζ).comp F‖ ≤ e)
    (hY : ‖(endModelRotation q J' ζ).comp F' - Y‖ ≤ e') (hδ : ‖F - F'‖ ≤ η) (hη : η ≤ 1)
    (hB : ‖F'‖ ≤ B) : ‖X - Y‖ ≤ e + e' + (2 * B + 2) * η := by
  have hJJ' : ‖(J ζ.2).toLinearMap.toContinuousLinearMap -
      (J' ζ.2).toLinearMap.toContinuousLinearMap‖ ≤ ‖F - F'‖ := by
    subst hF hF'
    exact norm_sub_le_norm_firstOrderJetCoeff_sub _ _ C C'
  have hJ' : ‖(J' ζ.2).toLinearMap.toContinuousLinearMap‖ ≤ ‖F'‖ := by
    subst hF'
    exact norm_le_norm_firstOrderJetCoeff_left _ C'
  have hJ := norm_le_norm_add_norm_sub' (J ζ.2).toLinearMap.toContinuousLinearMap
    (J' ζ.2).toLinearMap.toContinuousLinearMap
  have h₀ := norm_nonneg (F - F')
  have h₁ : (1 + ‖(J ζ.2).toLinearMap.toContinuousLinearMap‖) * ‖F - F'‖ ≤ (B + 2) * η :=
    mul_le_mul (by linarith) hδ h₀ (by linarith [norm_nonneg F'])
  have h₂ : ‖(J ζ.2).toLinearMap.toContinuousLinearMap -
      (J' ζ.2).toLinearMap.toContinuousLinearMap‖ * ‖F'‖ ≤ η * B :=
    mul_le_mul (hJJ'.trans hδ) hB (norm_nonneg _) (by linarith)
  have hmid := norm_endModelRotation_comp_sub_comp_le q J J' ζ F F'
  have h₃ := norm_sub_le_norm_sub_add_norm_sub X ((endModelRotation q J ζ).comp F) Y
  have h₄ := norm_sub_le_norm_sub_add_norm_sub ((endModelRotation q J ζ).comp F)
    ((endModelRotation q J' ζ).comp F') Y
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
  have hF : ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) f (s, t) =
      firstOrderJetCoeff (Jq t (f (s, t))).toLinearMap.toContinuousLinearMap
        (ω.floerLinearizationCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) f (s, t)) :=
    ω.floerJetCoeff_def _ _ _ _ _
  have hSt : stationaryJetCoeff (fun t ↦ Jq t (x t))
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t)) (0, t) =
      firstOrderJetCoeff (Jq t (x t)).toLinearMap.toContinuousLinearMap
        (-(Jq t (x t)).toLinearMap.toContinuousLinearMap.comp
          (fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t))) :=
    stationaryJetCoeff_eq_firstOrderJetCoeff _ _ _
  have h := norm_sub_le_of_firstOrderJetCoeff q (fun t' ↦ Jq t' (f (s, t')))
    (fun t ↦ Jq t (x t)) (s, t) hF hSt (by rw [sub_self, norm_zero])
    (by rw [sub_self, norm_zero]) hδ.le hη₁ (hb.trans (le_abs_self Bst))
  linarith

/-- **The pre-gluing error on the neck.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, except that `v`
need only solve the Floer equation of the end datum for `s ≤ 0`, for every `ε > 0` and every large
`R`, at every point `(s, t)` of the neck `R - 1 ≤ s ≤ R + 1` with `t ∈ [0, 1]`, the Floer operator
of the end datum along `w_R ∘ φ'_q`, times `(1 + ‖J‖)² ‖dJ‖` at `w_R(φ'_q(s, t))`, is at most
`ε`: there `w_R` is close to the orbit and its Floer operator is exponentially small. -/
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
    (hvF : ∀ z : ℝ × ℝ, z.1 ≤ 0 → ω.floerOperator
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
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
    ∀ᶠ R in atTop, ∀ s t : ℝ, R - 1 ≤ s → s ≤ R + 1 → t ∈ Icc (0 : ℝ) 1 →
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
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_eqOn q
    (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
    (H := positiveEndHamiltonian H q) (T := T₀) hH'2 hJq.continuous hx hxp hκ
    ((eventually_ge_atTop T₀).mono fun s hs t _ ↦ hUd (s, t) hs) hux' hdux'
    (fun z hz ↦ hUF z (le_of_lt hz.1)) (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero _)
    hvx' hdvx' hvp (S := Iic 0) fun z hz ↦ hvF z hz.1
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
      simpa using (Real.tendsto_const_mul_exp_neg_mul_atTop |C'| hκ).const_mul
        ((1 + |BJ|) ^ 2 * |BdJ|)
    exact (tendsto_order.1 h).2 _ hε
  filter_upwards [hC', hexp, eventually_ge_atTop (max (T₀ + 2) (max (s₁ + 1) (2 - s₂))),
    eventually_ge_atTop 1] with R hRC hRexp hRbig hR1 s t hs hsN ht
  have hsT : T₀ < s := by linarith [le_max_left (T₀ + 2) (max (s₁ + 1) (2 - s₂))]
  have hss₁ : s₁ ≤ s := by
    linarith [le_max_right (T₀ + 2) (max (s₁ + 1) (2 - s₂)), le_max_left (s₁ + 1) (2 - s₂)]
  have hR₂ : 2 - s₂ ≤ R := by
    linarith [le_max_right (T₀ + 2) (max (s₁ + 1) (2 - s₂)), le_max_right (s₁ + 1) (2 - s₂)]
  have hW : preglueEnd q x u v R ∘ positiveEndChart q =
      fun y ↦ preglue x (u ∘ positiveEndChart q) v R (y - (R, 0)) :=
    preglueEnd_comp_positiveEndChart hxp hvp hR1
  -- On the neck `w_R` is close to the orbit, where `J` and `dJ` are bounded.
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
  have hFop := hRC (s, t) ⟨hsT, ht⟩ (by rw [mem_Iic]; linarith)
  have hJb := (hBJ _ hmem).trans (le_abs_self BJ)
  have hdJb := (hBdJ _ hmem).trans (le_abs_self BdJ)
  refine le_trans ?_ hRexp.le
  gcongr
  exact hFop.trans (by gcongr; exact le_abs_self C')

/-- **The coefficient field along the pre-glued pair of pants on the neck.** Under the hypotheses
of `exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, except that `v`
need only solve the Floer equation of the end datum, with a bounded coefficient field, for `s ≤ 0`,
for every `ε > 0` and every large `R`, at every point `ζ = (s, t)` of the neck `R - 1 ≤ s ≤ R + 1`
with `t ∈ [0, 1]`, the coefficient field on conformal jets along `w_R = preglueEnd q x u v R` at
`φ'_q(ζ)`, composed with the jet coefficient of the transfer, is within `ε` of that along `u` if
`s < R`, and of the rotated coefficient field of `D_v` at `(s - 2R, t)` if `s ≥ R`. -/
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
    (hvF : ∀ z : ℝ × ℝ, z.1 ≤ 0 → ω.floerOperator
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 →
      ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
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
    ∀ᶠ R in atTop, ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.1 ≤ R + 1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      (ζ.1 < R →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R)
            (positiveEndChart q ζ)).comp
                ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
            (positiveEndChart q ζ)).comp
                ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ)‖ ≤ ε) ∧
      (R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R)
            (positiveEndChart q ζ)).comp
                ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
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
  have hx1 : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH'2.of_le one_le_two) hx
  have hxc : Continuous x := hx1.continuous
  -- `u` is differentiable along the end, and `U = u ∘ φ'_q` solves the Floer equation of the end
  -- datum there.
  have hud (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) : DifferentiableAt ℝ u (positiveEndChart q ζ) :=
    (contDiffAt_positiveEndChart_of_contDiffOn hu (by linarith)).differentiableAt one_ne_zero
  have hUd (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) : DifferentiableAt ℝ (u ∘ positiveEndChart q) ζ :=
    (hud ζ hζ).comp ζ ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
  have hUF (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :=
    ω.floerOperator_comp_positiveEndChart_eq_zero_of_two_le (hH q) hHs' (hT₀.trans hζ)
      (hJeq ζ hζ) (hK ζ hζ).1 (hK ζ hζ).2 (hud ζ hζ) (hF ζ hζ)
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
  rintro ⟨s, t⟩ hs hsN ht
  dsimp only at hs hsN ht ⊢
  obtain ⟨hR1, hsT, hss₀⟩ : 1 ≤ R ∧ T₀ ≤ s ∧ s₀ ≤ s := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_max_left (T₀ + 2) (s₀ + 1), le_max_right (T₀ + 2) (s₀ + 1)]
  have hW : preglueEnd q x u v R ∘ positiveEndChart q =
      fun y ↦ preglue x (u ∘ positiveEndChart q) v R (y - (R, 0)) :=
    preglueEnd_comp_positiveEndChart hxp hvp hR1
  have hwd : DifferentiableAt ℝ (preglueEnd q x u v R) (positiveEndChart q (s, t)) :=
    (contDiffAt_preglueEnd_positiveEndChart (n := 1) hx1 hxp hvp hR1
      (contDiffAt_positiveEndChart_of_contDiffOn hu (by dsimp only; linarith))
      hv.contDiffAt).differentiableAt one_ne_zero
  -- The coefficient fields along `w_R` and along `u`, read in the chart, are their rotated end
  -- coefficient fields, up to the Floer operator, which vanishes along `u`.
  have hEw := (norm_floerConformalJetCoeff_comp_sub_le_of_end ω hH hHs' (hT₀.trans hsT)
    (hJeq (s, t) hsT) (hK (s, t) hsT).1 (hK (s, t) hsT).2 hwd).trans (hRE s t hs hsN ht)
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
    have h := norm_sub_le_of_firstOrderJetCoeff q
      (fun t' ↦ Jq t' (preglueEnd q x u v R (positiveEndChart q (s, t'))))
      (fun t' ↦ Jq t' (u (positiveEndChart q (s, t')))) (s, t) hFw hFu hEw hEu hcl' hε₁1 hF'
    linarith
  · -- Beyond the height `R` it is the translate of the coefficient field along `v`.
    rw [gluedCoeff_of_nonneg _ _ _ (by linarith : 0 ≤ s - R), curry_apply,
      show s - R - R = s - 2 * R by ring] at hcl'
    rw [endModelRotation_eq_of_snd_eq q _ (show (s - 2 * R, t).2 = (s, t).2 from rfl)]
    have hF' := (hvB (s - 2 * R, t) (by dsimp only; linarith)).trans
      (by linarith [le_abs_self Bv, abs_nonneg Bst] : Bv ≤ BF)
    have hFv : ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v (s - 2 * R, t) =
        firstOrderJetCoeff (Jq t (v (s - 2 * R, t))).toLinearMap.toContinuousLinearMap
          (ω.floerLinearizationCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v (s - 2 * R, t)) :=
      ω.floerJetCoeff_def _ _ _ _ _
    have h := norm_sub_le_of_firstOrderJetCoeff q
      (fun t' ↦ Jq t' (preglueEnd q x u v R (positiveEndChart q (s, t'))))
      (fun t' ↦ Jq t' (v (s - 2 * R, t'))) (s, t) hFw hFv hEw (by rw [sub_self, norm_zero]) hcl'
      hε₁1 hF'
    linarith

/-- **The rotated cylinder field is essentially bounded.** Let `v` be a `C¹` map of the cylinder,
along which the coefficient field `D_v` on jets of the Floer data `(J_t, 0, H_{(s, t)})` is bounded,
for a jointly `C²` Hamiltonian `H_{(s, t)}`. Then the rotation `a' + b' J_t(v)` of the end chart of
`q`, its inverse `a' - b' J_t(v)` and the coefficient field of `D_v` are essentially bounded on the
cylinder. -/
theorem memLp_endModelRotation_and_floerJetCoeff_of_contDiff (ω : SymplecticForm V)
    (q : Puncture) {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) :
    MemLp (fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) ∞
        StripSobolev.stripMeasure ∧
      MemLp (fun ζ ↦ endModelRotation q (fun t ↦ -Jq t (v (ζ.1, t))) ζ) ∞
        StripSobolev.stripMeasure ∧
      MemLp (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v) ∞ StripSobolev.stripMeasure := by
  have hFc : Continuous (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v) :=
    ω.continuous_floerJetCoeff
      (fun _ ↦ (hJq.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
      (fun _ ↦ contDiffAt_const) (fun _ ↦ hHv.contDiffAt) hv
  have hJv : Continuous fun ζ : ℝ × ℝ ↦
      (Jq ζ.2 (v (ζ.1, ζ.2))).toLinearMap.toContinuousLinearMap :=
    hJq.continuous.comp (continuous_snd.prodMk (hv.continuous.comp
      (continuous_fst.prodMk continuous_snd)))
  have hJb (ζ : ℝ × ℝ) : ‖(Jq ζ.2 (v (ζ.1, ζ.2))).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
    (norm_le_norm_firstOrderJetCoeff_left _ _).trans (ω.floerJetCoeff_def _ _ _ v ζ ▸ hvB ζ)
  have hRc : Continuous fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ := by
    simp only [endModelRotation_eq]
    exact ((continuous_endUnitTangent q).fst.smul continuous_const).add
      ((continuous_endUnitTangent q).snd.smul hJv)
  refine ⟨memLp_top_of_bound hRc.aestronglyMeasurable (1 + Bv) (.of_forall fun ζ ↦
      (norm_endModelRotation_le _ _ _).trans (by linarith [hJb ζ])), ?_,
    memLp_top_of_bound hFc.aestronglyMeasurable Bv (.of_forall hvB)⟩
  refine memLp_top_of_bound ?_ (1 + Bv)
    (.of_forall fun ζ ↦ (norm_endModelRotation_le _ _ _).trans ?_) <;>
    simp only [endModelRotation_eq, AlmostComplexStructure.neg_toLinearMap, map_neg, norm_neg]
  · exact (((continuous_endUnitTangent q).fst.smul continuous_const).add
      ((continuous_endUnitTangent q).snd.smul hJv.neg)).aestronglyMeasurable
  · linarith [hJb ζ]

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
  have hctop := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have hcbot := Real.tendsto_const_mul_exp_mul_atBot C hκ
  have hgp : Periodic (fun t ↦ (snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))) 1 := fun t ↦ by
    simp only [hH'p t, hxp t]
  have hdper {f : ℝ × ℝ → V} (hf : ∀ s, Periodic (fun t ↦ f (s, t)) 1) (s : ℝ) :
      Periodic (fun t ↦ fderiv ℝ f (s, t)) 1 :=
    fun t ↦ fderiv_add_snd_of_periodic_snd (fun s t ↦ hf s t) s t
  have hUp : ∀ s, Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1 := fun s t ↦ by
    simp only [Function.comp_apply, positiveEndChart_add_one]
  have hUx := Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hUp hxp hctop hux'
  have hdUx :=
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos (hdper hUp) hgp hctop hdux'
  have hvx := Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hvp hxp hcbot hvx'
  have hdvx :=
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos (hdper hvp) hgp hcbot hdvx'
  exact ⟨hUx, hdUx, hvx, hdvx⟩

/-- **Closeness on `S` from closeness in the end chart.** Let `ε ≥ 0`, let `(K'_s, K'_t)` be data
agreeing with `(K_s, K_t)` on `S` below the height `R` of the end `q`, and suppose that at every
point `ζ = (s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]` the coefficient field on conformal jets of the
data `(J, K'_s, K'_t)` along `w_R = preglueEnd q x u v R` at `φ'_q(ζ)`, composed with the jet
coefficient of the transfer, is within `ε` of that of `(J, K_s, K_t)` along `u` if `s < R`, and of
`N(s - 2R, t)` if `s ≥ R`, where `‖N‖ ≤ B`. Then at a point `z` of `S` below the height `R` of the
end `q` the two coefficient fields along `w_R` and along `u` are within `2 ε` of each other, and
beyond that height the one along `w_R` has norm at most `2 (B + ε)`, since the jet coefficient of
the transfer has an inverse of norm at most `2`. -/
private theorem norm_floerConformalJetCoeff_preglueEnd_le_of_chart (ω : SymplecticForm V)
    {q : Puncture} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {N : ℝ × ℝ → V × V × V →L[ℝ] V} {R ε B : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
      Ks' z = Ks z ∧ Kt' z = Kt z)
    (hRn : ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      (ζ.1 < R →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R)
            (positiveEndChart q ζ)).comp
                ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
            (positiveEndChart q ζ)).comp
                ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ)‖ ≤ ε) ∧
      (R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R)
            (positiveEndChart q ζ)).comp
                ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ ε))
    (hNb : ∀ ζ : ℝ × ℝ, ‖N ζ‖ ≤ B) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ((positiveEndCoord q z).1 < R →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ 2 * ε) ∧
    (R ≤ (positiveEndCoord q z).1 →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt'
            (preglueEnd q x u v R) z‖ ≤ 2 * (B + ε)) := by
  have hfract : Int.fract (positiveEndCoord q z).2 ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨fun hzR ↦ ?_, fun hzR ↦ ?_⟩
  · rcases lt_or_ge (positiveEndCoord q z).1 (R - 1) with h | h
    · -- Below the height `R - 1` the map `w_R` is `u` near `z`, and the data agree at `z`.
      rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _
        (preglueEnd_eventuallyEq_of_lt (Puncture.ne_endCenter hz q) h),
        ω.floerConformalJetCoeff_congr_data _ u rfl (hK z hz hzR).1 (hK z hz hzR).2, sub_self,
        norm_zero]
      linarith
    · rw [← positiveEndChart_endBandCoord q (Puncture.ne_endCenter hz q), endBandCoord_apply]
      refine (norm_le_two_mul_norm_comp_transferCoeff_one q
        ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) _).trans ?_
      rw [sub_comp]
      linarith [(hRn ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) h
        hfract).1 hzR]
  · rw [← positiveEndChart_endBandCoord q (Puncture.ne_endCenter hz q), endBandCoord_apply]
    refine (norm_le_two_mul_norm_comp_transferCoeff_one q
      ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) _).trans ?_
    have h := (hRn ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) (by linarith)
      hfract).2 hzR
    have hN' := hNb ((positiveEndCoord q z).1 - 2 * R, Int.fract (positiveEndCoord q z).2)
    have := norm_le_norm_add_norm_sub' ((ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R)
      (positiveEndChart q ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2))).comp
        ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1)
          ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2)))
      (N ((positiveEndCoord q z).1 - 2 * R, Int.fract (positiveEndCoord q z).2))
    linarith

/-- **The coefficient field of `D_u` along the end.** If, beyond the height `T₀ ≥ 2` of its end
`q`, a map `u` of the pair of pants, `C¹` on `S`, solves the Floer equation for structures `J_q(t)`
and the pair-of-pants perturbation, and `U = u ∘ φ'_q` converges in `C¹` to an orbit `x` of the end
Hamiltonian as `s → ∞`, uniformly in `t`, then the coefficient field on conformal jets of `D_u`
read in the end chart converges uniformly on `[0, 1]` to the end model of `x`
(`TauCeti.Floer.endModelCoeff`). -/
private theorem tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    {q : Puncture} (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) ∧
      Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hUx : TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart q) (s, t)) x atTop)
    (hdUx : TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))) atTop) :
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ endModelCoeff q (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t))
          (0, t)) atTop (Icc 0 1) := by
  have hH'2 : ContDiff ℝ 2 (uncurry (positiveEndHamiltonian H q)) :=
    contDiff_uncurry_positiveEndHamiltonian hHs
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hδU : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
      (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1) := by
    refine tendstoUniformlyOn_sliceDefect_of_fderiv
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH'2).continuous hx
      hUx.tendstoUniformlyOn (hdUx.tendstoUniformlyOn.congr_right fun t _ ↦ ?_)
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [(hx t).hasFDerivAt.fderiv]
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [ω.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt
    hH hHs hJq hJeq hK (fun ζ hζ ↦
      (contDiffAt_positiveEndChart_of_contDiffOn hu (by linarith)).differentiableAt one_ne_zero)
    hF (fun _ _ ↦ ⟨rfl, fderiv_const_apply _⟩) hxc hUx.tendstoUniformlyOn hδU hε] with s hs t ht
  rw [dist_comm, dist_eq_norm,
    endModelCoeff_eq_of_snd_eq q _ _ (show (0, t).2 = (s, t).2 from rfl)]
  exact hs t ht

/-- The rotated coefficient field `(a' + b' J_t(v)) ∘ D_v` of the end chart along a map `v`, along
which the coefficient field `D_v` on jets of the cylinder data `(J_t, 0, H_{(s, t)})` is bounded by
`B_v`, is bounded by `(1 + B_v) B_v`. -/
private theorem norm_endModelRotation_comp_floerJetCoeff_le (ω : SymplecticForm V)
    {q : Puncture} {Hv : ℝ × ℝ → V → ℝ} {Jq : ℝ → V → AlmostComplexStructure V}
    {v : ℝ × ℝ → V}
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) (ζ : ℝ × ℝ) :
    ‖(endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
      (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v ζ)‖ ≤ (1 + Bv) * Bv := by
  have hBv : 0 ≤ Bv := (norm_nonneg _).trans (hvB 0)
  have hJb : ‖(Jq ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
    (norm_le_norm_firstOrderJetCoeff_left _ _).trans (ω.floerJetCoeff_def _ _ _ v ζ ▸ hvB ζ)
  refine (opNorm_comp_le _ _).trans (mul_le_mul ((norm_endModelRotation_le _ _ _).trans ?_)
    (hvB ζ) (norm_nonneg _) (by positivity))
  simp only [Prod.mk.eta]
  linarith

/-- **The glued coefficient field on `S`, from closeness in the end chart.** Let `(J, K'_s, K'_t)`
be `C²` data on `S` agreeing with `(K_s, K_t)` below the height `R ≥ 1` of the end `q`, let the
coefficient field of `(J, K_s, K_t)` along `u` be essentially bounded by `B_M`, and let `‖N‖ ≤ B_N`.
If, at every point `ζ = (s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]`, the coefficient field of
`(J, K'_s, K'_t)` along `w_R = preglueEnd q x u v R` read in the chart is within `min δ 1 / 2` of
that of `(J, K_s, K_t)` along `u` if `s < R` and of `N(s - 2R, t)` if `s ≥ R`, then the former is
essentially bounded on `S` by `max (B_M + 1) (2 (B_N + 1))`, within `δ` of the latter below the
height `R`, and within `δ` of `N(s - 2R, t)` in the chart beyond it. -/
private theorem memLp_and_ae_floerConformalJetCoeff_preglueEnd_of_chart (ω : SymplecticForm V)
    {q : Puncture} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks') (z, y))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt') (z, y))
    {R : ℝ} (hK' : ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
      Ks' z = Ks z ∧ Kt' z = Kt z)
    {x : ℝ → V} (hx1 : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR1 : 1 ≤ R)
    {N : ℝ × ℝ → V × V × V →L[ℝ] V} {BN : ℝ} (hNb : ∀ ζ, ‖N ζ‖ ≤ BN)
    {BM : ℝ} (hMae : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ BM)
    {δ : ℝ} (hδ : 0 < δ)
    (hRn : ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      (ζ.1 < R →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R)
            (positiveEndChart q ζ)).comp
                ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
            (positiveEndChart q ζ)).comp
                ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ)‖ ≤
            min δ 1 / 2) ∧
      (R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R)
            (positiveEndChart q ζ)).comp
                ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ min δ 1 / 2)) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R)) ∞
      (volume.restrict thricePuncturedSphereReal) ∧
    (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R) z‖ ≤
          max (BM + 1) (2 * (BN + 1))) ∧
    (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
    (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R)
          (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
        N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) := by
  have hpt (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    norm_floerConformalJetCoeff_preglueEnd_le_of_chart ω (by positivity : 0 ≤ min δ 1 / 2) hK'
      hRn hNb hz
  -- The coefficient field along `w_R` is continuous on `S`, and bounded.
  have hM'B : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R) z‖ ≤
        max (BM + 1) (2 * (BN + 1)) := by
    filter_upwards [ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet, hMae]
      with z hz hMz
    rcases lt_or_ge (positiveEndCoord q z).1 R with h | h
    · refine le_max_of_le_left ?_
      linarith [norm_le_norm_add_norm_sub' (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R) z)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z),
        (hpt z hz).1 h, min_le_right δ 1]
    · exact le_max_of_le_right (((hpt z hz).2 h).trans (by linarith [min_le_right δ 1]))
  have hM'c := ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks := Ks') (Kt := Kt')
    (u := preglueEnd q x u v R) (fun z hz ↦ hJ z hz _) (fun z hz ↦ hKs' z hz _)
    (fun z hz ↦ hKt' z hz _) (contDiffOn_preglueEnd (n := 1) hx1 hxp hu hv hvp hR1)
  refine ⟨memLp_top_of_bound
      (hM'c.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet) _ hM'B, hM'B,
    (ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet).mono fun z hz hzR ↦
      ((hpt z hz).1 hzR).trans (by linarith [min_le_left δ 1]),
    (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun ζ hζ hζR ↦
      ((hRn ζ (by linarith) hζ.2).2 hζR).trans (by linarith [min_le_left δ 1])⟩

/-- **Beyond the neck the pre-glued pair of pants reads as the translated cylinder.** If `x` and
`v` have period one in `t`, `R ≥ 0` and `ζ.1 > R + 1`, then along `w_R = preglueEnd q x u v R`
read in the positive end chart, the coefficient field on jets and the Floer operator at `ζ` of the
cylinder data `(J_t, 0, H_{(s - 2R, t)})` are those of `(J_t, 0, H)` along `v` at `(ζ.1 - 2R, ζ.2)`.
-/
private theorem floerJetCoeff_and_floerOperator_preglueEnd_comp_of_add_one_lt
    (ω : SymplecticForm V) {q : Puncture} (Jq : ℝ → V → AlmostComplexStructure V)
    (Hv : ℝ × ℝ → V → ℝ) {x : ℝ → V} (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {R : ℝ} (hR : 0 ≤ R) {ζ : ℝ × ℝ}
    (hζ : R + 1 < ζ.1) :
    ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ Hv (p.1 - 2 * R, p.2)) (preglueEnd q x u v R ∘ positiveEndChart q) ζ =
      ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v (ζ.1 - 2 * R, ζ.2) ∧
    ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ Hv (p.1 - 2 * R, p.2)) (preglueEnd q x u v R ∘ positiveEndChart q) ζ =
      ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v (ζ.1 - 2 * R, ζ.2) := by
  have hev := preglueEnd_comp_positiveEndChart_eventuallyEq (q := q) (u := u) hxp hvp hR hζ
  -- Both sides are the data and the map translated by `(-2R, 0)`.
  have hsh (w : ℝ × ℝ) : w + (-(2 * R), 0) = (w.1 - 2 * R, w.2) := by
    ext <;> simp [sub_eq_add_neg]
  have hJ := ω.floerJetCoeff_comp_add_right
    (fun (p : ℝ × ℝ) (y : V) ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v
    (-(2 * R), 0) ζ
  have hF := ω.floerOperator_comp_add_right
    (fun (p : ℝ × ℝ) (y : V) ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v
    (-(2 * R), 0) ζ
  rw [hsh] at hJ hF
  have ev : (fun w ↦ v (w + (-(2 * R), 0))) = fun y : ℝ × ℝ ↦ v (y - (2 * R, 0)) :=
    funext fun w ↦ by rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  have eH : (fun w ↦ Hv (w + (-(2 * R), 0))) = fun p : ℝ × ℝ ↦ Hv (p.1 - 2 * R, p.2) :=
    funext fun w ↦ by rw [hsh]
  have eJ : (fun (w : ℝ × ℝ) (y : V) ↦
      (Jq (w + (-(2 * R), 0)).2 y).toLinearMap.toContinuousLinearMap) =
      fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap :=
    funext fun w ↦ by simp
  rw [ev, eH, eJ] at hJ hF
  refine ⟨?_, ?_⟩
  · rw [← hJ, floerJetCoeff_def, floerJetCoeff_def,
      ω.floerLinearizationCoeff_congr_of_eventuallyEq _ _ _ hev, hev.eq_of_nhds]
  · rw [← hF, floerOperator_def, floerOperator_def, hev.fderiv_eq, hev.eq_of_nhds]

/-- **Beyond the neck the glued coefficient field is the translated cylinder field.** Let the data
`(J, K'_s, K'_t)`, read in the end chart beyond the height `T₀` of the end `q`, differ from the
cylinder datum `H_{(s - 2R, t)} dt` with the structures `J_q(t)` by at most `(1 + ‖J‖)² ‖dJ‖` times
its Floer operator, as in
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate`, and let `v`
be a Floer cylinder of `(J_t, 0, H)`. Then at every point `ζ` with `ζ.1 ≥ T₀` and
`ζ.1 > R + 1 ≥ 2`, the coefficient field of `(J, K'_s, K'_t)` along `w_R = preglueEnd q x u v R`,
read in the chart, is the rotated coefficient field of `D_v` at `(ζ.1 - 2R, ζ.2)`. -/
private theorem floerConformalJetCoeff_preglueEnd_comp_eq_of_add_one_lt (ω : SymplecticForm V)
    {q : Puncture} {Jq : ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × ℝ → V → ℝ}
    {Hv : ℝ × ℝ → V → ℝ} {R T₀ : ℝ}
    (hK'v : ∀ (f : ℝ × ℝ → V) (ζ : ℝ × ℝ), T₀ ≤ ζ.1 →
      DifferentiableAt ℝ f (positiveEndChart q ζ) →
      ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' f
            (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (f (positiveEndChart q (ζ.1, t)))) ζ).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ Hv (p.1 - 2 * R, p.2)) (f ∘ positiveEndChart q) ζ)‖ ≤
        (1 + ‖(Jq ζ.2 (f (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
          ‖fderiv ℝ (fun y ↦ (Jq ζ.2 y).toLinearMap.toContinuousLinearMap)
            (f (positiveEndChart q ζ))‖ *
          ‖ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ Hv (p.1 - 2 * R, p.2)) (f ∘ positiveEndChart q) ζ‖)
    {x : ℝ → V} (hx1 : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v z = 0)
    (hR1 : 1 ≤ R) {ζ : ℝ × ℝ} (hζT : T₀ ≤ ζ.1) (hζN : R + 1 < ζ.1) :
    (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd q x u v R)
        (positiveEndChart q ζ)).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2)) := by
  have hwd : DifferentiableAt ℝ (preglueEnd q x u v R) (positiveEndChart q ζ) :=
    (contDiffAt_preglueEnd_positiveEndChart (n := 1) hx1 hxp hvp hR1
      (contDiffAt_positiveEndChart_of_contDiffOn hu (by linarith))
      hv.contDiffAt).differentiableAt one_ne_zero
  have h := hK'v _ ζ hζT hwd
  obtain ⟨hJ', hF'⟩ := floerJetCoeff_and_floerOperator_preglueEnd_comp_of_add_one_lt ω Jq Hv
    (u := u) hxp hvp (by linarith) hζN
  rw [hJ', hF', hvF, norm_zero, mul_zero] at h
  -- The structures along `w_R` there are those along the translate of `v`.
  have hrot : endModelRotation q
      (fun t ↦ Jq t (preglueEnd q x u v R (positiveEndChart q (ζ.1, t)))) ζ =
      endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2) := by
    rw [endModelRotation_eq_of_snd_eq q _ (show ζ.2 = (ζ.1 - 2 * R, ζ.2).2 from rfl)]
    congr 1
    funext t
    rw [preglueEnd_positiveEndChart_of_add_one_le hxp hvp (by linarith) hζN.le]
  rw [hrot] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **The linearized operator along the pre-glued pair of pants is glued, for data moving with the
neck.** Let `(J, K_s, K_t)`, `u`, `x` and the end datum `H'_q(t) dt` be as in
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`. Let
`(J, K'_s(R), K'_t(R))` be a family of `C²` data on `S`, indexed by the gluing parameter `R`, which
agrees with `(J, K_s, K_t)` below the height `2R` of the end `q`, and which beyond the height `T₀`
of the end `q`, read in the positive end chart, is the cylinder datum `H_{(s - 2R, t)} dt` of a
jointly `C²` Hamiltonian `H_{(s, t)}` equal to `H'_q(t)` for `s ≤ 0`: its coefficient field on
conformal jets composed with the jet coefficient of the transfer differs from the rotated
coefficient field on jets of `(J_t, 0, H_{(s - 2R, t)})` by at most `(1 + ‖J‖)² ‖dJ‖` times the
Floer operator of that datum, as for the pair-of-pants perturbation
(`SymplecticForm.norm_floerConformalJetCoeff_positiveEndChart_comp_transferCoeff_sub_le`). Let `v`
be a `C¹` Floer cylinder of `(J_t, 0, H)`, of period one in `t`, with bounded coefficients,
converging to `x` as `s → -∞` at the exponential rate `κ`.

Then the coefficient fields of `D_u` and of the rotated operator `N` of `D_v` are essentially
bounded and converge to the end model of `x` along the end `q` and at `s = -∞`, and there is a
bound `B` such that, for every `δ > 0` and every large `R`, the coefficient field of the
linearized operator of `(J, K'_s(R), K'_t(R))` along `w_R = preglueEnd q x u v R` is essentially
bounded by `B`, within `δ` of that of `D_u` below the height `R` of the end `q`, and, read in the
end chart, within `δ` of the translate `N(s - 2R, t)` beyond it: the hypotheses of the linear
gluing theorems at the end `q`. For `K'(R) = K` and the end datum `H = H'_q` this is
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`; for the pair-of-pants
perturbation with a continuation neck at `2R`, `H` is the continuation homotopy. -/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) ∧
      Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ}
    (hKs' : ∀ R, ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry (Ks' R)) (z, y))
    (hKt' : ∀ R, ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry (Kt' R)) (z, y))
    (hK' : ∀ R, ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 < 2 * R →
      Ks' R z = Ks z ∧ Kt' R z = Kt z)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    (hHvH : ∀ p : ℝ × ℝ, p.1 ≤ 0 → Hv p = positiveEndHamiltonian H q p.2)
    (hK'v : ∀ R (f : ℝ × ℝ → V) (ζ : ℝ × ℝ), T₀ ≤ ζ.1 →
      DifferentiableAt ℝ f (positiveEndChart q ζ) →
      ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) f
            (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (f (positiveEndChart q (ζ.1, t)))) ζ).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ Hv (p.1 - 2 * R, p.2)) (f ∘ positiveEndChart q) ζ)‖ ≤
        (1 + ‖(Jq ζ.2 (f (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
          ‖fderiv ℝ (fun y ↦ (Jq ζ.2 y).toLinearMap.toContinuousLinearMap)
            (f (positiveEndChart q ζ))‖ *
          ‖ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ Hv (p.1 - 2 * R, p.2)) (f ∘ positiveEndChart q) ζ‖)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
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
        (volume.restrict thricePuncturedSphereReal)) :
    MemLp (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ endModelCoeff q (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t))
          (0, t)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ))
      (fun t ↦ endModelCoeff q (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t))
          (0, t)) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
            (preglueEnd q x u v R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
            (preglueEnd q x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
              (preglueEnd q x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
              (preglueEnd q x u v R) (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ) := by
  have hx1 : ContDiff ℝ 1 x := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
    ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le one_le_two) hx
  obtain ⟨hUx, hdUx, hvx, hdvx⟩ :=
    tendstoUniformly_of_exp_bounds ω hH hxp hvp hκ hux' hdux' hvx' hdvx'
  have hMG := tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff ω hH hHs hJq hT₀ hJeq hK
    hx hu hF hUx hdUx
  -- For `s ≤ 0` the cylinder datum is the end datum `H'_q(t) dt`.
  have hvJ (ζ : ℝ × ℝ) (hζ : ζ.1 ≤ 0) :
      ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv
        v ζ =
      ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v ζ :=
    ω.floerJetCoeff_congr_data v rfl rfl (hHvH ζ hζ)
  have hvF' (z : ℝ × ℝ) (hz : z.1 ≤ 0) :
      ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0 := by
    rw [← hvF z, floerOperator_def, floerOperator_def, hHvH z hz]
  obtain ⟨hRot, -, hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  refine ⟨hRot.clm_comp ∞ hFv, hMG, ?_, max (BM + 1) (2 * ((1 + Bv) * Bv + 1)), fun δ hδ ↦ ?_⟩
  · -- At `s = -∞` the rotated field of `D_v` is that of the end datum.
    refine (tendstoUniformlyOn_endModelRotation_comp_floerJetCoeff ω hH hHs hJq hJqp
      hx1.continuous hxp hvx hdvx).congr ?_
    filter_upwards [eventually_le_atBot 0] with s hs t _
    simp only [Function.curry_apply, hvJ (s, t) hs]
  filter_upwards [eventually_forall_norm_floerConformalJetCoeff_preglueEnd_comp_sub_le ω hH hHs
    hJq hJqp hT₀ hJeq hK hx hxp hu hF hv hvp hvF' (fun ζ hζ ↦ hvJ ζ hζ ▸ hvB ζ) hUx hdUx hvx hdvx
    hκ hux' hdux' hvx' hdvx' (by positivity : 0 < min δ 1 / 2), eventually_ge_atTop (T₀ + 2)]
    with R hRn hRbig
  have hR1 : 1 ≤ R := by linarith
  refine memLp_and_ae_floerConformalJetCoeff_preglueEnd_of_chart ω hJ (hKs' R) (hKt' R)
    (fun z hz hzR ↦ hK' R z hz (by linarith)) hx1 hxp hu hv hvp hR1
    (N := fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
      (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v ζ))
    (norm_endModelRotation_comp_floerJetCoeff_le ω hvB) hMae hδ fun ζ hζ ht ↦ ?_
  -- On the neck the glued data are `(K_s, K_t)`, and the cylinder datum is the end datum; beyond
  -- it the glued data read as the translated cylinder datum along the translate of `v`.
  rcases le_or_gt ζ.1 (R + 1) with hζN | hζN
  · have hKζ := hK' R (positiveEndChart q ζ)
      (positiveEndChart_mem_thricePuncturedSphereReal (by linarith))
      (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)
    rw [ω.floerConformalJetCoeff_congr_data _ _ rfl hKζ.1 hKζ.2,
      hvJ _ (by dsimp only; linarith)]
    exact hRn ζ hζ hζN ht
  · refine ⟨fun h ↦ absurd h (by linarith), fun _ ↦ ?_⟩
    rw [floerConformalJetCoeff_preglueEnd_comp_eq_of_add_one_lt ω (hK'v R) hx1 hxp hu hv hvp hvF
      hR1 (by linarith) hζN, sub_self, norm_zero]
    positivity

/-- **The linearized operator along the pre-glued pair of pants is glued.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, without its
right inverses, the coefficient fields of `D_u` and of the rotated operator `N` of `D_v` are
essentially bounded and converge to the end model of `x` along the end `q` and at `s = -∞`, and
there is a bound `B` such that, for every `δ > 0` and every large `R`, the coefficient field of
`D_{w_R}` is essentially bounded by `B`, within `δ` of that of `D_u` below the height `R` of the
end `q`, and, read in the end chart, within `δ` of the translate `N(s - 2R, t)` beyond it: the
hypotheses of the linear gluing theorems at the end `q`. -/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued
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
        (volume.restrict thricePuncturedSphereReal)) :
    MemLp (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ endModelCoeff q (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t))
          (0, t)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v ζ))
      (fun t ↦ endModelCoeff q (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x t))
          (0, t)) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R) z‖ ≤
            B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R)
            (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤
            δ) := by
  have hHs' : ∀ t, ContDiff ℝ 2 (H q t) := fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)
  exact exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate ω hH q
    hHs hJq hJqp hJ hT₀ hJeq hK (Ks' := fun _ ↦ Ks) (Kt' := fun _ ↦ Kt) (fun _ ↦ hKs)
    (fun _ ↦ hKt) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).comp ((contDiff_fst.snd).prodMk contDiff_snd))
    (fun _ _ ↦ rfl)
    (fun _ f ζ hζ hf ↦ norm_floerConformalJetCoeff_comp_sub_le_of_end ω hH hHs' (hT₀.trans hζ)
      (hJeq ζ hζ) (hK ζ hζ).1 (hK ζ hζ).2 hf)
    hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM

end TauCeti.SymplecticForm
