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

/-!
# Changes of trivialization along `s` of the trajectory operator over a common domain

Let `ι : D →L[ℝ] H` embed a Banach space `D` into a Banach space `H`, and let `A` be an
essentially bounded family of operators `D →L[ℝ] H`. The operator `D_A u = (ι ∘ u)' + A(s) u(s)`
from `Lᵖ(Ω, D) ∩ W^{1,p}(Ω, H)` to `Lᵖ(Ω, H)` is
`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator ι A`.

A change of trivialization along `s` consists of a `C¹` path `U : ℝ → H →L[ℝ] K` and an
essentially bounded path `V` of operators `D →L[ℝ] D'` which intertwine the embeddings,
`ι' ∘ V(s) = U(s) ∘ ι`. Multiplication by `V` sends `Lᵖ(Ω, D) ∩ W^{1,p}(Ω, H)` to
`Lᵖ(Ω, D') ∩ W^{1,p}(Ω, K)`: the weak derivative of `ι' ∘ V u = U (ι ∘ u)` is
`U' (ι ∘ u) + U (ι ∘ u)'` by the Leibniz rule with an operator-valued factor on the line
(`TauCeti.HasWeakLineDerivOn.contDiffOn_clm_apply_deriv`), which holds for infinite-dimensional
`H` and `K`. This is `TauCeti.WeakDerivStep.domainGaugeL`. The product rule gives

`D_B (V u) = U (D_A u)` whenever `B V + U' ι = U A`,

that is `B = (U A - U' ι) V⁻¹` when `V` is invertible
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_domainGaugeL`). When `U` and `V` have
pointwise two-sided inverses `Ψ` and `W`, essentially bounded, the inverse `Ψ` is again `C¹`, with
the essentially bounded derivative `-Ψ U' Ψ`, so multiplication by `V` is an isomorphism of the
graph spaces (`TauCeti.WeakDerivStep.domainGaugeEquiv`), and `D_B = U ∘ D_A ∘ V⁻¹`. Hence `D_A`
and `D_B` have kernels corresponding under multiplication by `V`, one is Fredholm exactly when the
other is, and their indices agree.

This is the transport of the operator `∂ₛ + A(s)` over a common domain along changes of
trivialization that depend on `s` with `C¹` dependence in operator norm. It extends
`TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Conjugation`, where the change of
trivialization is constant, and `TauCeti.Analysis.ODE.TrajectoryOperator.Gauge`, where the
spaces are finite-dimensional and `ι` is the identity. The identity `B V + U' ι = U A` is required
only almost everywhere, and the graph spaces use an additive Haar measure on the line.

## Main declarations

* `TauCeti.WeakDerivStep.domainGaugeL`: multiplication `u ↦ V u` from the graph space over `ι`
  to that over `ι'`.
* `TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_domainGaugeL`: `D_B (V u) = U (D_A u)`
  when `B V + U' ι = U A`.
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
    ContinuousLinearMap.holderL_apply_apply, WithLp.toLp_snd]
  -- `L.compLpL p μ f` is `L.compLp f` by definition of `ContinuousLinearMap.compLpL`.
  rfl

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
    · filter_upwards [Lp.coeFn_add (HK.holder p U'L (base (prev base u)))
          (HK.holder p UL (ev.compLp (weakFDeriv base u))),
        HK.coeFn_holder (r := p) U'L (base (prev base u)),
        HK.coeFn_holder (r := p) UL (ev.compLp (weakFDeriv base u)),
        ev.coeFn_compLp (weakFDeriv base u), hUL, hU'L] with s hsum h₁ h₂ h₃ hUs hU's
      rw [hsum, Pi.add_apply, h₁, h₂, h₃, hUs, hU's]
      simp [HK, ev, add_comm]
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
    Lp.coeFn_add (HK.holder p U'L (base (prev base u)))
      (HK.holder p UL (ev.compLp (weakFDeriv base u))),
    HK.coeFn_holder (r := p) U'L (base (prev base u)),
    HK.coeFn_holder (r := p) UL (ev.compLp (weakFDeriv base u)),
    ev.coeFn_compLp (weakFDeriv base u), DD.coeFn_holder (r := p) VL (prev base u),
    ι.coeFn_compLpL (prev base u), hUL, hU'L, hAB] with s hBs h₁ hAs hl hsum h₂ h₃ h₄ h₅ h₆ hUs
    hU's hABs
  have hcomp := congrArg (fun T : D →L[ℝ] K ↦ T (prev base u s)) hABs
  simp only [add_apply, ContinuousLinearMap.comp_apply] at hcomp
  rw [hBs, h₁, hAs, hl, hsum, Pi.add_apply, h₂, h₃, h₄, h₅, h₆, hUs, hU's]
  simp only [lift, HK, DD, ev, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, ContinuousLinearMap.toSpanSingletonLIE_apply,
    add_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.apply_apply, map_add, base] at hcomp ⊢
  rw [← hcomp]
  abel

omit [mu.IsAddHaarMeasure] in
/-- The pointwise identity `Ψ Φ = 1` on `Omega` for the `L∞` classes of `Φ` and `Ψ`. -/
private theorem ae_comp_eq_id {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Φ : ℝ → X →L[ℝ] Y} {Ψ : ℝ → Y →L[ℝ] X}
    {ΦL : Lp (X →L[ℝ] Y) ∞ (mu.restrict Omega)} {ΨL : Lp (Y →L[ℝ] X) ∞ (mu.restrict Omega)}
    (hΦL : ΦL =ᵐ[mu.restrict Omega] Φ) (hΨL : ΨL =ᵐ[mu.restrict Omega] Ψ)
    (hΨΦ : ∀ s ∈ (Omega : Set ℝ), Ψ s ∘L Φ s = ContinuousLinearMap.id ℝ X) :
    ∀ᵐ s ∂mu.restrict Omega, ΨL s ∘L ΦL s = ContinuousLinearMap.id ℝ X := by
  filter_upwards [hΦL, hΨL, ae_restrict_mem Omega.isOpen.measurableSet] with s hΦs hΨs hs
  rw [hΦs, hΨs]
  exact hΨΦ s hs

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
  calc ι ∘L WL s = (Ψ s ∘L U s) ∘L ι ∘L WL s := by rw [hΨU s hsΩ]; rfl
    _ = Ψ s ∘L (ι' ∘L VL s) ∘L WL s := by rw [hs]; rfl
    _ = Ψ s ∘L ι' := by rw [ContinuousLinearMap.comp_assoc, hVWs]; rfl

omit [mu.IsAddHaarMeasure] [CompleteSpace H] [CompleteSpace K] in
/-- On `Omega`, `U s` is invertible with inverse `Ψ s`. -/
private theorem isInvertible_and_inverse_eq
    (hΨU : ∀ s ∈ (Omega : Set ℝ), Ψ s ∘L U s = ContinuousLinearMap.id ℝ H)
    (hUΨ : ∀ s ∈ (Omega : Set ℝ), U s ∘L Ψ s = ContinuousLinearMap.id ℝ K) {s : ℝ}
    (hs : s ∈ (Omega : Set ℝ)) : (U s).IsInvertible ∧ (U s).inverse = Ψ s :=
  ⟨.of_inverse (hUΨ s hs) (hΨU s hs), ContinuousLinearMap.inverse_eq (hUΨ s hs) (hΨU s hs)⟩

/-- The `L∞` class `-Ψ U' Ψ` of the derivative of the pointwise inverse `Ψ` of `U`. -/
private def invDerivL (U'L : Lp (H →L[ℝ] K) ∞ (mu.restrict Omega))
    (ΨL : Lp (K →L[ℝ] H) ∞ (mu.restrict Omega)) : Lp (K →L[ℝ] H) ∞ (mu.restrict Omega) :=
  -(ContinuousLinearMap.compL ℝ K K H).holder ∞ ΨL
    ((ContinuousLinearMap.compL ℝ K H K).holder ∞ U'L ΨL)

omit [CompleteSpace K] [mu.IsAddHaarMeasure] in
/-- `invDerivL U'L ΨL` is an `L∞` class of the derivative of the pointwise inverse `Ψ` of `U`. -/
private theorem invDerivL_ae_eq (hU : ContDiffOn ℝ 1 U Omega)
    (hU'L : U'L =ᵐ[mu.restrict Omega] deriv U) (hΨL : ΨL =ᵐ[mu.restrict Omega] Ψ)
    (hΨU : ∀ s ∈ (Omega : Set ℝ), Ψ s ∘L U s = ContinuousLinearMap.id ℝ H)
    (hUΨ : ∀ s ∈ (Omega : Set ℝ), U s ∘L Ψ s = ContinuousLinearMap.id ℝ K) :
    invDerivL U'L ΨL =ᵐ[mu.restrict Omega] deriv Ψ := by
  filter_upwards [Lp.coeFn_neg ((ContinuousLinearMap.compL ℝ K K H).holder ∞ ΨL
      ((ContinuousLinearMap.compL ℝ K H K).holder ∞ U'L ΨL)),
    (ContinuousLinearMap.compL ℝ K K H).coeFn_holder (r := ∞) ΨL
      ((ContinuousLinearMap.compL ℝ K H K).holder ∞ U'L ΨL),
    (ContinuousLinearMap.compL ℝ K H K).coeFn_holder (r := ∞) U'L ΨL, hΨL, hU'L,
    ae_restrict_mem Omega.isOpen.measurableSet] with s h₀ h₁ h₂ hΨs hU's hs
  -- Near `s`, `Ψ` is the inverse of `U`, whose derivative is `-Ψ U' Ψ`.
  have hd : HasDerivAt U (deriv U s) s :=
    ((hU.differentiableOn one_ne_zero s hs).differentiableAt
      (Omega.isOpen.mem_nhds hs)).hasDerivAt
  have hΨ : Ψ =ᶠ[nhds s] fun t ↦ (U t).inverse := by
    filter_upwards [Omega.isOpen.mem_nhds hs] with t ht
    exact (isInvertible_and_inverse_eq hΨU hUΨ ht).2.symm
  obtain ⟨hinv, hΨs'⟩ := isInvertible_and_inverse_eq hΨU hUΨ hs
  rw [invDerivL, h₀, Pi.neg_apply, h₁, h₂, hΨs, hU's,
    ((hd.clm_inverse_of_completeSpace hinv).congr_of_eventuallyEq hΨ).deriv, hΨs',
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.compL_apply]

omit [CompleteSpace K] in
/-- The pointwise inverse `Ψ` of a `C¹` path `U` is `C¹` on `Omega`. -/
private theorem contDiffOn_of_comp_eq_id (hU : ContDiffOn ℝ 1 U Omega)
    (hΨU : ∀ s ∈ (Omega : Set ℝ), Ψ s ∘L U s = ContinuousLinearMap.id ℝ H)
    (hUΨ : ∀ s ∈ (Omega : Set ℝ), U s ∘L Ψ s = ContinuousLinearMap.id ℝ K) :
    ContDiffOn ℝ 1 Ψ Omega :=
  (hU.clm_inverse fun _ hs ↦ (isInvertible_and_inverse_eq hΨU hUΨ hs).1).congr
    fun _ hs ↦ (isInvertible_and_inverse_eq hΨU hUΨ hs).2.symm

/-- Multiplication by `W` undoes multiplication by `V` on the graph spaces where `W V = 1`. -/
private theorem domainGaugeL_domainGaugeL_of_comp_eq_id {U₂ : ℝ → K →L[ℝ] H}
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

/-- **Multiplication by an invertible change of trivialization** as an isomorphism from the graph
space over `ι` to the graph space over `ι'`, with inverse the multiplication by the pointwise
inverse `W` of `V`. Here `U` has the pointwise two-sided inverse `Ψ` on `Omega`; only the `L∞`
classes `ΨL` and `WL` of the inverses are needed, as `Ψ` is then `C¹` with the essentially
bounded derivative `-Ψ U' Ψ`. -/
def domainGaugeEquiv :
    WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega)) ≃L[ℝ]
      WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega)) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (domainGaugeL hU hUL hU'L hUV)
    (domainGaugeL (contDiffOn_of_comp_eq_id hU hΨU hUΨ) hΨL
      (invDerivL_ae_eq hU hU'L hΨL hΨU hUΨ) (ae_comp_inv_eq hUV hΨU hVW))
    (ContinuousLinearMap.ext (domainGaugeL_domainGaugeL_of_comp_eq_id
      (contDiffOn_of_comp_eq_id hU hΨU hUΨ) hΨL (invDerivL_ae_eq hU hU'L hΨL hΨU hUΨ)
      (ae_comp_inv_eq hUV hΨU hVW) hU hUL hU'L hUV hVW))
    (ContinuousLinearMap.ext (domainGaugeL_domainGaugeL_of_comp_eq_id hU hUL hU'L hUV
      (contDiffOn_of_comp_eq_id hU hΨU hUΨ) hΨL (invDerivL_ae_eq hU hU'L hΨL hΨU hUΨ)
      (ae_comp_inv_eq hUV hΨU hVW) hWV))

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
  exact prev_domainGaugeL _ _ _ _ w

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
  -- The right side is the composite applied to `w`, by definition.
  rfl

/-- `D_B = U ∘ D_A ∘ V⁻¹`, with multiplication by `U` on `Lᵖ` written as the isomorphism
`MeasureTheory.Lp.pointwiseApplyEquiv`. -/
private theorem familyDomainTrajectoryOperator_eq_pointwiseApplyEquiv_comp :
    familyDomainTrajectoryOperator (p := p) ι' B =
      (Lp.pointwiseApplyEquiv p (ae_comp_eq_id hUL hΨL hΨU) (ae_comp_eq_id hΨL hUL hUΨ) :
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
      hVW hAB,
    ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, LinearEquiv.ker_comp,
    LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm,
    ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm]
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
