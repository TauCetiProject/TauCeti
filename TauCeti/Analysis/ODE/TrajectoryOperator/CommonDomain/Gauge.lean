/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain
public import TauCeti.MeasureTheory.Function.Lp.Holder
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Sobolev.WeakDeriv.OperatorFactor
import TauCeti.MeasureTheory.Function.LpSeminorm.FDeriv
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Changes of trivialization along `s` of the trajectory operator over a common domain

Let `ι : D →L[ℝ] H` embed a Banach space `D` into a Banach space `H`, and let `A` be an
essentially bounded family of operators `D →L[ℝ] H`. The operator `D_A u = (ι ∘ u)' + A(s) u(s)`
from `Lᵖ(Ω, D) ∩ W^{1,p}(Ω, H)` to `Lᵖ(Ω, H)` is
`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator ι A`.

A change of trivialization along `s` consists of a path `U : ℝ → H →L[ℝ] K`, `C¹` on `Ω` with
`U` and `U'` essentially bounded, and an essentially bounded path `V` of operators `D →L[ℝ] D'`
which intertwine the embeddings, `ι' ∘ V(s) = U(s) ∘ ι`. Multiplication by `V` sends
`Lᵖ(Ω, D) ∩ W^{1,p}(Ω, H)` to `Lᵖ(Ω, D') ∩ W^{1,p}(Ω, K)`: the weak derivative of
`ι' ∘ V u = U (ι ∘ u)` is `U' (ι ∘ u) + U (ι ∘ u)'` by the Leibniz rule with an operator-valued
factor on the line (`TauCeti.HasWeakLineDerivOn.contDiffOn_clm_apply_deriv`), which holds for
infinite-dimensional `H` and `K`. This is `TauCeti.WeakDerivStep.domainGaugeL`. The product rule
gives

`D_B (V u) = U (D_A u)` whenever `B V + U' ι = U A`,

that is `B = (U A - U' ι) V⁻¹` when `V` is invertible
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_domainGaugeL`). When `U` and `V` have
pointwise two-sided inverses `Ψ` and `W`, essentially bounded, the inverse `Ψ` is again `C¹`, with
the essentially bounded derivative `-Ψ U' Ψ` (`TauCeti.contDiffOn_of_comp_eq_id`,
`TauCeti.memLp_top_deriv_of_comp_eq_id`), so multiplication by `V` is an isomorphism of the
graph spaces (`TauCeti.WeakDerivStep.domainGaugeEquiv`), and `D_B = U ∘ D_A ∘ V⁻¹`. Hence `D_A`
and `D_B` have kernels corresponding under multiplication by `V`, one is Fredholm exactly when the
other is, and their indices agree.

This is the transport of the operator `∂ₛ + A(s)` over a common domain along changes of
trivialization that depend on `s` with `C¹` dependence in operator norm, with `U` and `U'`
essentially bounded. It extends `TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Conjugation`,
where the change of trivialization is constant, and `TauCeti.Analysis.ODE.TrajectoryOperator.Gauge`,
where the spaces are finite-dimensional and `ι` is the identity. The identity `B V + U' ι = U A` is
required only almost everywhere, and the graph spaces use an additive Haar measure on the line.

## Main declarations

* `TauCeti.WeakDerivStep.domainGaugeL`: multiplication `u ↦ V u` from the graph space over `ι`
  to that over `ι'`.
* `TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_domainGaugeL`: `D_B (V u) = U (D_A u)`
  when `B V + U' ι = U A`.
* `TauCeti.WeakDerivStep.ae_comp_add_deriv_comp_eq_of_ae_eq_sub_smul`: if `(U, V)` relates `A`
  to `B`, it relates the shifted coefficients `A - c ι` and `B - c ι'`.
* `TauCeti.WeakDerivStep.domainGaugeEquiv`: for pointwise invertible `U` and `V`, multiplication
  by `V` as an isomorphism of the graph spaces.
* `TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_eq_holderL_comp_domainGaugeEquiv_symm`:
  `D_B = U ∘ D_A ∘ V⁻¹`.
* `TauCeti.WeakDerivStep.ker_familyDomainTrajectoryOperator_eq_map_domainGaugeL`,
  `TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_iff_of_domainGauge` and
  `TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_of_domainGauge`: the kernels
  correspond, and the Fredholm property and the index do not depend on the trivialization.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1--33, §4 (changes of trivialization of `∂ₛ + A(s)`).
* D. Salamon, *Lectures on Floer homology*, IAS/Park City Math. Ser. **7** (1999), Lecture 2.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti.WeakDerivStep

variable {D D' H K : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup D']
  [NormedSpace ℝ D'] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  {mu : Measure ℝ} [mu.IsAddHaarMeasure] {Omega : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι : D →L[ℝ] H} {ι' : D' →L[ℝ] K} {U : ℝ → H →L[ℝ] K}
  {VL : Lp (D →L[ℝ] D') ∞ (mu.restrict Omega)} {UL U'L : Lp (H →L[ℝ] K) ∞ (mu.restrict Omega)}

/-- The two components `(V u, U' (ι ∘ u) + U (ι ∘ u)')` of the image of `u` under a change of
trivialization `(U, V)`, with `L∞` classes `VL`, `UL` and `U'L` of `V`, `U` and `U'`. -/
private def domainGaugeJetL (ι : D →L[ℝ] H) (VL : Lp (D →L[ℝ] D') ∞ (mu.restrict Omega))
    (UL U'L : Lp (H →L[ℝ] K) ∞ (mu.restrict Omega)) :
    WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega)) →L[ℝ]
      WeakDerivStepJetLp mu Omega p (Lp D' p (mu.restrict Omega)) K :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((((ContinuousLinearMap.id ℝ (D →L[ℝ] D')).holderL (mu.restrict Omega) ∞ p p VL).comp
        (prevL _)).prod
      (((ContinuousLinearMap.toSpanSingletonLIE ℝ K).toLinearIsometry.toContinuousLinearMap.compLpL
          p (mu.restrict Omega)).comp
        (((ContinuousLinearMap.id ℝ (H →L[ℝ] K)).holderL (mu.restrict Omega) ∞ p p U'L).comp
            ((ι.compLpL p (mu.restrict Omega)).comp (prevL _)) +
          ((ContinuousLinearMap.id ℝ (H →L[ℝ] K)).holderL (mu.restrict Omega) ∞ p p UL).comp
            (((ContinuousLinearMap.apply ℝ H (1 : ℝ)).compLpL p (mu.restrict Omega)).comp
              (weakFDerivL _)))))

omit [CompleteSpace K] in
/-- The value component of `domainGaugeJetL` is the product `V u`. -/
private theorem fst_domainGaugeJetL
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    WithLp.fst (domainGaugeJetL ι VL UL U'L u) =
      (ContinuousLinearMap.id ℝ (D →L[ℝ] D')).holder p VL (prev _ u) := by
  simp [domainGaugeJetL, WithLp.prodContinuousLinearEquiv_symm_apply]

omit [CompleteSpace K] in
/-- The derivative component of `domainGaugeJetL` is `U' (ι ∘ u) + U (ι ∘ u)'`. -/
private theorem snd_domainGaugeJetL
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    WithLp.snd (domainGaugeJetL ι VL UL U'L u) =
      (ContinuousLinearMap.toSpanSingletonLIE ℝ K).toLinearIsometry.toContinuousLinearMap.compLp
        ((ContinuousLinearMap.id ℝ (H →L[ℝ] K)).holder p U'L
            (ι.compLpL p (mu.restrict Omega) (prev _ u)) +
          (ContinuousLinearMap.id ℝ (H →L[ℝ] K)).holder p UL
            ((ContinuousLinearMap.apply ℝ H (1 : ℝ)).compLp (weakFDeriv _ u))) := by
  simp only [domainGaugeJetL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    add_apply, prevL_apply, weakFDerivL_apply,
    ContinuousLinearMap.holderL_apply_apply, WithLp.toLp_snd, ContinuousLinearMap.compLpL_apply]

omit [CompleteSpace K] in
/-- Before it is lifted to `ℝ →L[ℝ] K`, the derivative component of `domainGaugeJetL` is almost
everywhere the pointwise product-rule sum `U (ι ∘ u)' + U' (ι ∘ u)`. -/
private theorem holder_add_holder_ae_eq (hUL : UL =ᵐ[mu.restrict Omega] U)
    (hU'L : U'L =ᵐ[mu.restrict Omega] deriv U)
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    ⇑((ContinuousLinearMap.id ℝ (H →L[ℝ] K)).holder p U'L
          (ι.compLpL p (mu.restrict Omega) (prev _ u)) +
        (ContinuousLinearMap.id ℝ (H →L[ℝ] K)).holder p UL
          ((ContinuousLinearMap.apply ℝ H (1 : ℝ)).compLp (weakFDeriv _ u))) =ᵐ[mu.restrict Omega]
      fun s ↦ U s (weakFDeriv _ u s 1) +
        deriv U s (ι.compLpL p (mu.restrict Omega) (prev _ u) s) := by
  let base := ι.compLpL p (mu.restrict Omega)
  let HK := ContinuousLinearMap.id ℝ (H →L[ℝ] K)
  let ev := ContinuousLinearMap.apply ℝ H (1 : ℝ)
  filter_upwards [Lp.coeFn_add (HK.holder p U'L (base (prev base u)))
      (HK.holder p UL (ev.compLp (weakFDeriv base u))),
    HK.coeFn_holder (r := p) U'L (base (prev base u)),
    HK.coeFn_holder (r := p) UL (ev.compLp (weakFDeriv base u)),
    ev.coeFn_compLp (weakFDeriv base u), hUL, hU'L] with s hsum h₁ h₂ h₃ hUs hU's
  rw [hsum, Pi.add_apply, h₁, h₂, h₃, hUs, hU's]
  simp [HK, ev, base, add_comm]

private theorem domainGaugeJetL_mem (hU : ContDiffOn ℝ 1 U Omega)
    (hUL : UL =ᵐ[mu.restrict Omega] U) (hU'L : U'L =ᵐ[mu.restrict Omega] deriv U)
    (hUV : ∀ᵐ s ∂mu.restrict Omega, ι' ∘L VL s = U s ∘L ι)
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    domainGaugeJetL ι VL UL U'L u ∈
      (weakDerivStepSubmodule mu Omega p (ι'.compLpL p (mu.restrict Omega))).toSubmodule := by
  let base := ι.compLpL p (mu.restrict Omega)
  let HK := ContinuousLinearMap.id ℝ (H →L[ℝ] K)
  let DD := ContinuousLinearMap.id ℝ (D →L[ℝ] D')
  let ev := ContinuousLinearMap.apply ℝ H (1 : ℝ)
  let g : Lp K p (mu.restrict Omega) :=
    HK.holder p U'L (base (prev base u)) + HK.holder p UL (ev.compLp (weakFDeriv base u))
  -- The Leibniz rule for `U (ι ∘ u)`, transported to `ι' ∘ V u` and to the `Lᵖ` path `g`.
  have hD : HasWeakLineDerivOn mu Omega
      (⇑(ι'.compLpL p (mu.restrict Omega) (DD.holder p VL (prev base u)))) (⇑g) 1 := by
    have hu := (hasWeakFDerivOn_base_prev base u).hasWeakLineDerivOn 1
    refine ((hu.contDiffOn_clm_apply_deriv hU).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [ι'.coeFn_compLpL (DD.holder p VL (prev base u)),
        DD.coeFn_holder (r := p) VL (prev base u), ι.coeFn_compLpL (prev base u), hUV]
        with s h₁ h₂ h₃ hs
      rw [h₁, h₂, ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hs,
        ContinuousLinearMap.comp_apply, ← h₃]
    · exact (holder_add_holder_ae_eq hUL hU'L u).symm
  refine (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn _ _).mpr ?_
  rw [fst_domainGaugeJetL, snd_domainGaugeJetL]
  exact hD.hasWeakFDerivOn_toSpanSingletonLIE_compLp

/-- **Multiplication by a change of trivialization** from the graph space
`Lᵖ(Ω, D) ∩ W^{1,p}(Ω, H)` over `ι` to the graph space `Lᵖ(Ω, D') ∩ W^{1,p}(Ω, K)` over `ι'`:
the path `u` goes to `V u`, where `ι' ∘ V = U ∘ ι` almost everywhere, and the weak derivative of
`ι' ∘ V u = U (ι ∘ u)` is `U' (ι ∘ u) + U (ι ∘ u)'`. The factor `U` is `C¹` on `Omega`, and `UL`
and `U'L` are `L∞` classes of `U` and of its derivative; only the `L∞` class `VL` of `V` is used. -/
def domainGaugeL (hU : ContDiffOn ℝ 1 U Omega) (hUL : UL =ᵐ[mu.restrict Omega] U)
    (hU'L : U'L =ᵐ[mu.restrict Omega] deriv U)
    (hUV : ∀ᵐ s ∂mu.restrict Omega, ι' ∘L VL s = U s ∘L ι) :
    WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega)) →L[ℝ]
      WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega)) :=
  (domainGaugeJetL ι VL UL U'L).codRestrict _ (domainGaugeJetL_mem hU hUL hU'L hUV)

/-- The value of `V u` is the product of `V` with the value of `u`. -/
@[simp]
theorem prev_domainGaugeL (hU : ContDiffOn ℝ 1 U Omega) (hUL : UL =ᵐ[mu.restrict Omega] U)
    (hU'L : U'L =ᵐ[mu.restrict Omega] deriv U)
    (hUV : ∀ᵐ s ∂mu.restrict Omega, ι' ∘L VL s = U s ∘L ι)
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    prev _ (domainGaugeL hU hUL hU'L hUV u) =
      (ContinuousLinearMap.id ℝ (D →L[ℝ] D')).holder p VL (prev _ u) := by
  rw [prev_coe]
  exact fst_domainGaugeJetL u

/-- The weak derivative of `ι' ∘ V u` is `U' (ι ∘ u) + U (ι ∘ u)'`. -/
@[simp]
theorem weakFDeriv_domainGaugeL (hU : ContDiffOn ℝ 1 U Omega)
    (hUL : UL =ᵐ[mu.restrict Omega] U) (hU'L : U'L =ᵐ[mu.restrict Omega] deriv U)
    (hUV : ∀ᵐ s ∂mu.restrict Omega, ι' ∘L VL s = U s ∘L ι)
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    weakFDeriv _ (domainGaugeL hU hUL hU'L hUV u) =
      (ContinuousLinearMap.toSpanSingletonLIE ℝ K).toLinearIsometry.toContinuousLinearMap.compLp
        ((ContinuousLinearMap.id ℝ (H →L[ℝ] K)).holder p U'L
            (ι.compLpL p (mu.restrict Omega) (prev _ u)) +
          (ContinuousLinearMap.id ℝ (H →L[ℝ] K)).holder p UL
            ((ContinuousLinearMap.apply ℝ H (1 : ℝ)).compLp (weakFDeriv _ u))) := by
  rw [weakFDeriv_coe]
  exact snd_domainGaugeJetL u

/-- **Change of trivialization of the trajectory operator over a common domain.** If
`B V + U' ι = U A` almost everywhere on `Omega`, then `D_B (V u) = U (D_A u)`. For invertible `V`
this is the coefficient `B = (U A - U' ι) V⁻¹`. -/
theorem familyDomainTrajectoryOperator_domainGaugeL (hU : ContDiffOn ℝ 1 U Omega)
    (hUL : UL =ᵐ[mu.restrict Omega] U) (hU'L : U'L =ᵐ[mu.restrict Omega] deriv U)
    (hUV : ∀ᵐ s ∂mu.restrict Omega, ι' ∘L VL s = U s ∘L ι)
    {A : Lp (D →L[ℝ] H) ∞ (mu.restrict Omega)} {B : Lp (D' →L[ℝ] K) ∞ (mu.restrict Omega)}
    (hAB : ∀ᵐ s ∂mu.restrict Omega, B s ∘L VL s + deriv U s ∘L ι = U s ∘L A s)
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    familyDomainTrajectoryOperator ι' B (domainGaugeL hU hUL hU'L hUV u) =
      (ContinuousLinearMap.id ℝ (H →L[ℝ] K)).holder p UL
        (familyDomainTrajectoryOperator ι A u) := by
  let base := ι.compLpL p (mu.restrict Omega)
  let HK := ContinuousLinearMap.id ℝ (H →L[ℝ] K)
  let DD := ContinuousLinearMap.id ℝ (D →L[ℝ] D')
  let ev := ContinuousLinearMap.apply ℝ H (1 : ℝ)
  let lift := (ContinuousLinearMap.toSpanSingletonLIE ℝ K).toLinearIsometry.toContinuousLinearMap
  have hB := familyDomainTrajectoryOperator_apply_ae ι' B (domainGaugeL hU hUL hU'L hUV u)
  rw [weakFDeriv_domainGaugeL, prev_domainGaugeL] at hB
  apply Lp.ext
  filter_upwards [hB, HK.coeFn_holder (r := p) UL (familyDomainTrajectoryOperator ι A u),
    familyDomainTrajectoryOperator_apply_ae ι A u,
    lift.coeFn_compLp (HK.holder p U'L (base (prev base u)) +
      HK.holder p UL (ev.compLp (weakFDeriv base u))),
    holder_add_holder_ae_eq hUL hU'L u, DD.coeFn_holder (r := p) VL (prev base u),
    ι.coeFn_compLpL (prev base u), hUL, hAB] with s hBs h₁ hAs hl hsum h₅ h₆ hUs hABs
  have hcomp := congrArg (fun T : D →L[ℝ] K ↦ T (prev base u s)) hABs
  simp only [add_apply, ContinuousLinearMap.comp_apply] at hcomp
  rw [hBs, h₁, hAs, hl, hsum, h₅, h₆, hUs]
  simp only [lift, HK, DD, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, ContinuousLinearMap.toSpanSingletonLIE_apply,
    add_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, ContinuousLinearMap.id_apply,
    map_add, base] at hcomp ⊢
  rw [← hcomp]
  abel

omit [mu.IsAddHaarMeasure] [CompleteSpace H] [CompleteSpace K] in
/-- Shifting the coefficients by a scalar multiple of the embeddings is compatible with a change of
trivialization: if `(U, V)` relates `A` to `B`, then it relates `A - c ι` to `B - c ι'`, because
`ι' ∘ V = U ∘ ι` and multiplication by the scalar `c` commutes with `U` and `V`. -/
theorem ae_comp_add_deriv_comp_eq_of_ae_eq_sub_smul {c : ℝ → ℝ} {A : ℝ → D →L[ℝ] H}
    {B : ℝ → D' →L[ℝ] K} {AL : Lp (D →L[ℝ] H) ∞ (mu.restrict Omega)}
    {BL : Lp (D' →L[ℝ] K) ∞ (mu.restrict Omega)}
    (hAL : AL =ᵐ[mu.restrict Omega] fun s ↦ A s - c s • ι)
    (hBL : BL =ᵐ[mu.restrict Omega] fun s ↦ B s - c s • ι')
    (hUV : ∀ᵐ s ∂mu.restrict Omega, ι' ∘L VL s = U s ∘L ι)
    (hAB : ∀ᵐ s ∂mu.restrict Omega, B s ∘L VL s + deriv U s ∘L ι = U s ∘L A s) :
    ∀ᵐ s ∂mu.restrict Omega, BL s ∘L VL s + deriv U s ∘L ι = U s ∘L AL s := by
  filter_upwards [hAL, hBL, hUV, hAB] with s hALs hBLs hUVs hABs
  simp only [hALs, hBLs, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hUVs]
  rw [← hABs]
  abel

section Invertible

variable {Ψ : ℝ → K →L[ℝ] H} {ΨL : Lp (K →L[ℝ] H) ∞ (mu.restrict Omega)}
  {WL : Lp (D' →L[ℝ] D) ∞ (mu.restrict Omega)}

omit [mu.IsAddHaarMeasure] [CompleteSpace H] [CompleteSpace K] in
/-- The pointwise inverses `Ψ` of `U` and `W` of `V` again intertwine the embeddings,
`ι ∘ W = Ψ ∘ ι'`. -/
private theorem ae_comp_inv_eq (hUV : ∀ᵐ s ∂mu.restrict Omega, ι' ∘L VL s = U s ∘L ι)
    (hΨU : ∀ s ∈ (Omega : Set ℝ), Ψ s ∘L U s = ContinuousLinearMap.id ℝ H)
    (hVW : ∀ᵐ s ∂mu.restrict Omega, VL s ∘L WL s = ContinuousLinearMap.id ℝ D') :
    ∀ᵐ s ∂mu.restrict Omega, ι ∘L WL s = Ψ s ∘L ι' := by
  filter_upwards [hUV, hVW, ae_restrict_mem Omega.isOpen.measurableSet] with s hs hVWs hsΩ
  calc ι ∘L WL s = (Ψ s ∘L U s) ∘L ι ∘L WL s := by
        rw [hΨU s hsΩ, ContinuousLinearMap.id_comp]
    _ = Ψ s ∘L (ι' ∘L VL s) ∘L WL s := by
        rw [hs, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
    _ = Ψ s ∘L ι' := by rw [ContinuousLinearMap.comp_assoc, hVWs, ContinuousLinearMap.comp_id]

omit [CompleteSpace K] [mu.IsAddHaarMeasure] in
/-- The derivative of the pointwise inverse `Ψ` of `U` is essentially bounded. -/
private theorem memLp_deriv_of_comp_eq_id (hU : ContDiffOn ℝ 1 U Omega)
    (hU'L : U'L =ᵐ[mu.restrict Omega] deriv U) (hΨL : ΨL =ᵐ[mu.restrict Omega] Ψ)
    (hΨU : ∀ s ∈ (Omega : Set ℝ), Ψ s ∘L U s = ContinuousLinearMap.id ℝ H)
    (hUΨ : ∀ s ∈ (Omega : Set ℝ), U s ∘L Ψ s = ContinuousLinearMap.id ℝ K) :
    MemLp (deriv Ψ) ∞ (mu.restrict Omega) :=
  memLp_top_deriv_of_comp_eq_id Omega.isOpen (hU.differentiableOn one_ne_zero)
    ((Lp.memLp U'L).ae_eq hU'L) ((Lp.memLp ΨL).ae_eq hΨL) hΨU hUΨ

/-- Multiplication by `W` undoes multiplication by `V` on the graph spaces where `W V = 1`. -/
theorem domainGaugeL_domainGaugeL_of_comp_eq_id {U₂ : ℝ → K →L[ℝ] H}
    {U₂L U₂'L : Lp (K →L[ℝ] H) ∞ (mu.restrict Omega)} (hU : ContDiffOn ℝ 1 U Omega)
    (hUL : UL =ᵐ[mu.restrict Omega] U) (hU'L : U'L =ᵐ[mu.restrict Omega] deriv U)
    (hUV : ∀ᵐ s ∂mu.restrict Omega, ι' ∘L VL s = U s ∘L ι) (hU₂ : ContDiffOn ℝ 1 U₂ Omega)
    (hU₂L : U₂L =ᵐ[mu.restrict Omega] U₂) (hU₂'L : U₂'L =ᵐ[mu.restrict Omega] deriv U₂)
    (hWU₂ : ∀ᵐ s ∂mu.restrict Omega, ι ∘L WL s = U₂ s ∘L ι')
    (hWV : ∀ᵐ s ∂mu.restrict Omega, WL s ∘L VL s = ContinuousLinearMap.id ℝ D)
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    domainGaugeL hU₂ hU₂L hU₂'L hWU₂ (domainGaugeL hU hUL hU'L hUV u) = u := by
  apply WeakDerivStep.ext
  rw [prev_domainGaugeL, prev_domainGaugeL]
  exact ContinuousLinearMap.holder_holder_of_comp_eq_id hWV _

variable (hU : ContDiffOn ℝ 1 U Omega) (hUL : UL =ᵐ[mu.restrict Omega] U)
  (hU'L : U'L =ᵐ[mu.restrict Omega] deriv U)
  (hUV : ∀ᵐ s ∂mu.restrict Omega, ι' ∘L VL s = U s ∘L ι) (hΨL : ΨL =ᵐ[mu.restrict Omega] Ψ)
  (hΨU : ∀ s ∈ (Omega : Set ℝ), Ψ s ∘L U s = ContinuousLinearMap.id ℝ H)
  (hUΨ : ∀ s ∈ (Omega : Set ℝ), U s ∘L Ψ s = ContinuousLinearMap.id ℝ K)
  (hWV : ∀ᵐ s ∂mu.restrict Omega, WL s ∘L VL s = ContinuousLinearMap.id ℝ D)
  (hVW : ∀ᵐ s ∂mu.restrict Omega, VL s ∘L WL s = ContinuousLinearMap.id ℝ D')

/-- Multiplication by the pointwise inverse `W` of `V`, with `ι ∘ W = Ψ ∘ ι'` for the pointwise
inverse `Ψ` of `U`, which is `C¹` with an essentially bounded derivative. -/
private def domainGaugeInvL :
    WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega)) →L[ℝ]
      WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega)) :=
  domainGaugeL (contDiffOn_of_comp_eq_id hU hΨU hUΨ) hΨL
    (memLp_deriv_of_comp_eq_id hU hU'L hΨL hΨU hUΨ).coeFn_toLp (ae_comp_inv_eq hUV hΨU hVW)

include hWV in
/-- Multiplication by `W` undoes multiplication by `V`. -/
private theorem domainGaugeInvL_domainGaugeL
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    domainGaugeInvL hU hU'L hUV hΨL hΨU hUΨ hVW (domainGaugeL hU hUL hU'L hUV u) = u := by
  unfold domainGaugeInvL
  exact domainGaugeL_domainGaugeL_of_comp_eq_id hU hUL hU'L hUV _ hΨL _ _ hWV u

/-- Multiplication by `V` undoes multiplication by `W`. -/
private theorem domainGaugeL_domainGaugeInvL
    (w : WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega))) :
    domainGaugeL hU hUL hU'L hUV (domainGaugeInvL hU hU'L hUV hΨL hΨU hUΨ hVW w) = w := by
  unfold domainGaugeInvL
  exact domainGaugeL_domainGaugeL_of_comp_eq_id _ hΨL _ _ hU hUL hU'L hUV hVW w

/-- **Multiplication by an invertible change of trivialization** as an isomorphism from the graph
space over `ι` to the graph space over `ι'`, with inverse the multiplication by the pointwise
inverse `W` of `V`. Here `U` has the pointwise two-sided inverse `Ψ` on `Omega`, with `L∞` class
`ΨL`, and `V` has the almost everywhere two-sided inverse `W`, given by its `L∞` class `WL`. No
`L∞` class of the derivative of `Ψ` needs to be supplied, as `Ψ` is `C¹` with the essentially
bounded derivative `-Ψ U' Ψ`. -/
def domainGaugeEquiv :
    WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega)) ≃L[ℝ]
      WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega)) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (domainGaugeL hU hUL hU'L hUV)
    (domainGaugeInvL hU hU'L hUV hΨL hΨU hUΨ hVW)
    (ContinuousLinearMap.ext (domainGaugeL_domainGaugeInvL hU hUL hU'L hUV hΨL hΨU hUΨ hVW))
    (ContinuousLinearMap.ext (domainGaugeInvL_domainGaugeL hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW))

/-- The isomorphism `domainGaugeEquiv` is multiplication by `V`. -/
@[simp]
theorem domainGaugeEquiv_apply
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    domainGaugeEquiv (p := p) hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW u =
      domainGaugeL hU hUL hU'L hUV u :=
  congrFun (ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _) u

/-- The inverse of `domainGaugeEquiv` is multiplication by `W`: its value is the product of `W`
with the value of `w`. -/
@[simp]
theorem prev_domainGaugeEquiv_symm_apply
    (w : WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega))) :
    prev _ ((domainGaugeEquiv (p := p) hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW).symm w) =
      (ContinuousLinearMap.id ℝ (D' →L[ℝ] D)).holder p WL (prev _ w) := by
  rw [domainGaugeEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  exact prev_domainGaugeL _ hΨL _ _ w

variable {A : Lp (D →L[ℝ] H) ∞ (mu.restrict Omega)} {B : Lp (D' →L[ℝ] K) ∞ (mu.restrict Omega)}
  (hAB : ∀ᵐ s ∂mu.restrict Omega, B s ∘L VL s + deriv U s ∘L ι = U s ∘L A s)
include hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW hAB

/-- **`D_B = U ∘ D_A ∘ V⁻¹`** as maps from the graph space over `ι'` to `Lᵖ(Ω, K)`: the
trajectory operator `D_B` is conjugate to `D_A` by multiplication by `V` on the graph spaces and
by `U` on `Lᵖ`. -/
theorem familyDomainTrajectoryOperator_eq_holderL_comp_domainGaugeEquiv_symm :
    familyDomainTrajectoryOperator (p := p) ι' B =
      (ContinuousLinearMap.id ℝ (H →L[ℝ] K)).holderL (mu.restrict Omega) ∞ p p UL ∘L
        familyDomainTrajectoryOperator ι A ∘L
          ((domainGaugeEquiv (p := p) hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW).symm :
            WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega)) →L[ℝ]
              WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) := by
  ext1 w
  conv_lhs =>
    rw [← (domainGaugeEquiv (p := p) hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW).apply_symm_apply w]
  rw [domainGaugeEquiv_apply, familyDomainTrajectoryOperator_domainGaugeL hU hUL hU'L hUV hAB]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearEquiv.coe_coe]

/-- `D_B = U ∘ D_A ∘ V⁻¹`, with multiplication by `U` on `Lᵖ` written as the isomorphism
`MeasureTheory.Lp.pointwiseApplyEquiv`. -/
private theorem familyDomainTrajectoryOperator_eq_pointwiseApplyEquiv_comp :
    familyDomainTrajectoryOperator (p := p) ι' B =
      (Lp.pointwiseApplyEquiv p
          (Lp.ae_comp_eq_id_of_ae_eq hUL hΨL
            (ae_restrict_of_forall_mem Omega.isOpen.measurableSet hΨU))
          (Lp.ae_comp_eq_id_of_ae_eq hΨL hUL
            (ae_restrict_of_forall_mem Omega.isOpen.measurableSet hUΨ)) :
          Lp H p (mu.restrict Omega) →L[ℝ] Lp K p (mu.restrict Omega)) ∘L
        familyDomainTrajectoryOperator ι A ∘L
          ((domainGaugeEquiv (p := p) hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW).symm :
            WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega)) →L[ℝ]
              WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) := by
  rw [Lp.coe_pointwiseApplyEquiv]
  exact familyDomainTrajectoryOperator_eq_holderL_comp_domainGaugeEquiv_symm hU hUL hU'L hUV hΨL
    hΨU hUΨ hWV hVW hAB

/-- **The kernel under a change of trivialization**: the kernel of `D_B` is the image of the
kernel of `D_A` under multiplication by `V`. -/
theorem ker_familyDomainTrajectoryOperator_eq_map_domainGaugeL :
    LinearMap.ker (familyDomainTrajectoryOperator (p := p) ι' B).toLinearMap =
      (LinearMap.ker (familyDomainTrajectoryOperator (p := p) ι A).toLinearMap).map
        (domainGaugeL (p := p) hU hUL hU'L hUV).toLinearMap := by
  rw [familyDomainTrajectoryOperator_eq_pointwiseApplyEquiv_comp hU hUL hU'L hUV hΨL hΨU hUΨ hWV
      hVW hAB, ContinuousLinearMap.ker_equiv_comp_comp_symm]
  exact congrArg (Submodule.map · _)
    (LinearMap.ext (domainGaugeEquiv_apply hU hUL hU'L hUV hΨL hΨU hUΨ hWV hVW))

/-- **The Fredholm property does not depend on the trivialization**: `D_B` is Fredholm exactly
when `D_A` is. -/
theorem isFredholm_familyDomainTrajectoryOperator_iff_of_domainGauge :
    (familyDomainTrajectoryOperator (p := p) ι' B).IsFredholm ↔
      (familyDomainTrajectoryOperator (p := p) ι A).IsFredholm := by
  rw [familyDomainTrajectoryOperator_eq_pointwiseApplyEquiv_comp hU hUL hU'L hUV hΨL hΨU hUΨ hWV
      hVW hAB,
    ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv]

/-- **The index does not depend on the trivialization**: `D_B` and `D_A` have the same index. -/
theorem index_familyDomainTrajectoryOperator_eq_of_domainGauge :
    (familyDomainTrajectoryOperator (p := p) ι' B).index =
      (familyDomainTrajectoryOperator (p := p) ι A).index := by
  rw [familyDomainTrajectoryOperator_eq_pointwiseApplyEquiv_comp hU hUL hU'L hUV hΨL hΨU hUΨ hWV
      hVW hAB,
    ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]

end Invertible

end TauCeti.WeakDerivStep
