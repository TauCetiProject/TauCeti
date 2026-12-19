/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.GammaFactor.Order
public import TauCeti.NumberTheory.LFunctions.Data.Comparison
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.LSeries.Meromorphic
import TauCeti.Analysis.Meromorphic.Continuation.Conjugate

/-!
# Canonical analytic cards from Dirichlet series

`HasDirichletAgreement.analyticAt_LSeries` recovers analyticity at a point of `Re s > 1` from
Dirichlet agreement and local meromorphy of the completion, without assuming coefficient growth.

`AnalyticLFunctionData.ofSeries` constructs a card from coefficients, a conductor, gamma shifts
and a proposed polar divisor. Its completed function is the canonical meromorphic continuation
of the completed Dirichlet series from `Re s > 1`. Its root number is extracted as
`Λ(2) / conj Λ(-1)`, rather than supplied independently.

This construction alone does not assert existence of a continuation, correctness of the polar
divisor, or a functional equation. The comparison theorem `ofSeries_eq_normalized` identifies it
with any card having those properties, up to replacing the completed function by its meromorphic
normal form. That replacement matters at poles: arbitrary meromorphic representatives need not
have the canonical value zero there. `ofSeries_eq` gives exact recovery for a normal-form card.

The card reads its coefficients only through `LSeries`, so coefficients that agree away from
zero give cards that agree away from zero (`ofSeries_eqOffZero`), and the dual of a series card
is the series card of the conjugate data (`ofSeries_dual`).

The root-number extraction uses the functional equation at a regular point where the completed
function is nonzero. No Euler-product or gamma-factor nonvanishing assumption is hidden in the
constructor; applications supply nonvanishing at `2`.

The completion and functional-equation conventions are those of Iwaniec--Kowalski,
*Analytic Number Theory*, §5.1. Canonical continuation uses Mathlib's `toMeromorphicNFOn`
through `TauCeti.meromorphicContinuation`.
-/

public section

open Complex ComplexConjugate Filter Set Topology

namespace TauCeti.LFunctions.AnalyticLFunctionData

/-- The analytic card obtained by canonically continuing a completed Dirichlet series from
`Re s > 1`. The root number is `Λ(2) / conj Λ(-1)`. The supplied polar divisor is data, not a
claim about the resulting function. If no continuation exists, the completed function and root
number are zero, by the convention for `meromorphicContinuation`. -/
noncomputable def ofSeries (coeff : ℕ → ℂ) (conductor : ℕ+) (gammaR gammaC : Multiset ℂ)
    (polarOrder : ℂ →₀ ℕ) : AnalyticLFunctionData :=
  let Λ := meromorphicContinuation 1 fun s ↦ ((conductor : ℕ) : ℂ) ^ (s / 2) *
    ((gammaR.map fun μ ↦ Gammaℝ (s + μ)).prod * (gammaC.map fun ν ↦ Gammaℂ (s + ν)).prod) *
      LSeries coeff s
  { coeff := coeff
    conductor := conductor
    gammaR := gammaR
    gammaC := gammaC
    rootNumber := Λ 2 / conj (Λ (-1))
    completed := Λ
    polarOrder := polarOrder }

variable (a : ℕ → ℂ) (N : ℕ+) (μ ν : Multiset ℂ) (p : ℂ →₀ ℕ)

@[simp]
theorem ofSeries_coeff : (ofSeries a N μ ν p).coeff = a := (rfl)

@[simp]
theorem ofSeries_conductor : (ofSeries a N μ ν p).conductor = N := (rfl)

@[simp]
theorem ofSeries_gammaR : (ofSeries a N μ ν p).gammaR = μ := (rfl)

@[simp]
theorem ofSeries_gammaC : (ofSeries a N μ ν p).gammaC = ν := (rfl)

@[simp]
theorem ofSeries_polarOrder : (ofSeries a N μ ν p).polarOrder = p := (rfl)

/-- The completed function of the series card is its canonical meromorphic continuation. -/
theorem ofSeries_completed : (ofSeries a N μ ν p).completed =
    meromorphicContinuation 1 (fun s ↦ ((N : ℕ) : ℂ) ^ (s / 2) *
      (ofSeries a N μ ν p).gammaFactor s * LSeries a s) := by
  simp only [gammaFactor_def, ofSeries_gammaR, ofSeries_gammaC]
  rfl

/-- The root number of the series card is determined by two values of its completion. -/
@[simp]
theorem ofSeries_rootNumber : (ofSeries a N μ ν p).rootNumber =
    (ofSeries a N μ ν p).completed 2 / conj ((ofSeries a N μ ν p).completed (-1)) := (rfl)

/-- The constructed completion is in meromorphic normal form, even if continuation fails. -/
theorem meromorphicNFOn_ofSeries_completed :
    MeromorphicNFOn (ofSeries a N μ ν p).completed univ := by
  rw [ofSeries_completed]
  exact meromorphicNFOn_meromorphicContinuation _ _

/-- Existence of a normal-form continuation of the completed series gives Dirichlet agreement.
Normalization of the first coefficient and positivity of the degree are separate requirements. -/
theorem hasDirichletAgreement_ofSeries (ha : a 1 = 1) (hdeg : 0 < μ.card + 2 * ν.card)
    (h : ∃ F : ℂ → ℂ, MeromorphicNFOn F univ ∧
      EqOn F (fun s ↦ ((N : ℕ) : ℂ) ^ (s / 2) * (ofSeries a N μ ν p).gammaFactor s *
        LSeries a s) {s | 1 < s.re}) :
    (ofSeries a N μ ν p).HasDirichletAgreement where
  coeff_one := ha
  degree_pos := by simpa only [degree_def, ofSeries_gammaR, ofSeries_gammaC] using hdeg
  completed_eq s hs := by
    rw [ofSeries_completed]
    exact meromorphicContinuation_eqOn h hs

/-- The series card reads its coefficients only through `LSeries`, which ignores the
coefficient at zero: coefficients that agree away from zero give cards that agree away from
zero. -/
theorem ofSeries_eqOffZero {b : ℕ → ℂ} (h : ∀ n, n ≠ 0 → a n = b n) :
    (ofSeries a N μ ν p).EqOffZero (ofSeries b N μ ν p) := by
  have hL : LSeries a = LSeries b := funext (LSeries_congr fun hn ↦ h _ hn)
  have hc : (ofSeries a N μ ν p).completed = (ofSeries b N μ ν p).completed := by
    simp only [ofSeries_completed, gammaFactor_def, ofSeries_gammaR, ofSeries_gammaC, hL]
  exact
    { coeff_eq := h
      conductor_eq := by simp only [ofSeries_conductor]
      gammaR_eq := by simp only [ofSeries_gammaR]
      gammaC_eq := by simp only [ofSeries_gammaC]
      rootNumber_eq := by simp only [ofSeries_rootNumber, hc]
      completed_eq := hc
      polarOrder_eq := by simp only [ofSeries_polarOrder] }

/-- **The dual of a series card is the series card of the conjugate data.** Canonical
continuation from `Re s > 1` commutes with the reflection `F ↦ conj ∘ F ∘ conj`, which carries
the completed series of the coefficients `a` to that of `conj ∘ a` with conjugate gamma shifts.
This holds whether or not a continuation exists. -/
theorem ofSeries_dual :
    (ofSeries a N μ ν p).dual =
      ofSeries (conj ∘ a) N (μ.map conj) (ν.map conj) (p.mapDomain conj) := by
  set d := ofSeries a N μ ν p
  set e := ofSeries (conj ∘ a) N (μ.map conj) (ν.map conj) (p.mapDomain conj)
  have hγ (s : ℂ) : e.gammaFactor s = conj (d.gammaFactor (conj s)) := by
    have h := d.gammaFactor_dual s
    simp only [gammaFactor_def, dual_gammaR, dual_gammaC, d, e, ofSeries_gammaR,
      ofSeries_gammaC] at h ⊢
    exact h
  have hN (s : ℂ) : ((N : ℕ) : ℂ) ^ (s / 2) = conj (((N : ℕ) : ℂ) ^ (conj s / 2)) := by
    simpa only [Complex.conj_conj, d, ofSeries_conductor] using
      d.conductor_cpow_conj_div_two (conj s)
  have hL (s : ℂ) : LSeries (conj ∘ a) s = conj (LSeries a (conj s)) := by
    rw [show (conj ∘ a : ℕ → ℂ) = d.dual.coeff from funext fun n ↦ by simp [d]]
    exact d.LSeries_dual_coeff s
  have hc : e.completed = d.dual.completed := by
    rw [dual_completed, ofSeries_completed, ofSeries_completed,
      ← meromorphicContinuation_conj_conj]
    congr 1
    funext s
    simp only [Function.comp_apply, map_mul]
    rw [hγ, hN s, hL]
  have hroot : d.dual.rootNumber = e.rootNumber := by
    rw [dual_rootNumber, ofSeries_rootNumber, ofSeries_rootNumber, hc, dual_completed_apply,
      dual_completed_apply, map_div₀, map_neg, map_one, map_ofNat]
  have hpolar : d.dual.polarOrder = e.polarOrder := by
    ext s
    rw [dual_polarOrder_apply, ofSeries_polarOrder, ofSeries_polarOrder]
    conv_rhs => rw [← Complex.conj_conj s]
    exact (Finsupp.mapDomain_apply_of_injective (starRingEnd ℂ).injective _ _).symm
  exact AnalyticLFunctionData.ext (funext fun n ↦ by simp [d, e]) (by simp [d, e])
    (by simp [d, e]) (by simp [d, e]) hroot hc.symm hpolar

variable {d : AnalyticLFunctionData}

/-- Dirichlet agreement transports local meromorphy of the completion to the totalized
Dirichlet series at points of `Re s > 1`. -/
theorem HasDirichletAgreement.meromorphicAt_LSeries (hD : d.HasDirichletAgreement)
    {s : ℂ} (hm : MeromorphicAt d.completed s) (hs : 1 < s.re) :
    MeromorphicAt (LSeries d.coeff) s := by
  have hN := d.analyticAt_conductor_cpow (s := s) (g := fun z ↦ z / 2) (by fun_prop)
  apply (hm.div (hN.meromorphicAt.mul (d.meromorphic_gammaFactor s))).congr
  filter_upwards [d.eventually_gammaFactor_ne_zero s,
    nhdsWithin_le_nhds (continuous_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs))]
    with z hzγ hz
  simp only [Pi.div_apply, Pi.mul_apply, hD.completed_eq z hz, mul_div_cancel_left₀ _
    (mul_ne_zero (d.conductor_cpow_ne_zero _) hzγ)]

/-- Dirichlet agreement and local meromorphy of the completion at a point of `Re s > 1`
make the Dirichlet series analytic there, without a coefficient-growth hypothesis. -/
theorem HasDirichletAgreement.analyticAt_LSeries (hD : d.HasDirichletAgreement)
    {s : ℂ} (hm : MeromorphicAt d.completed s) (hs : 1 < s.re) :
    AnalyticAt ℂ (LSeries d.coeff) s :=
  (hD.meromorphicAt_LSeries hm hs).analyticAt_LSeries

/-- Dirichlet agreement identifies the completion with the series defining its series card
on `Re s > 1`. -/
theorem HasDirichletAgreement.eqOn_ofSeries (h : d.HasDirichletAgreement) :
    EqOn d.completed (fun s ↦ ((d.conductor : ℕ) : ℂ) ^ (s / 2) *
      (ofSeries d.coeff d.conductor d.gammaR d.gammaC d.polarOrder).gammaFactor s *
        LSeries d.coeff s) {s | 1 < s.re} := by
  intro s hs
  simpa only [gammaFactor_def, ofSeries_gammaR, ofSeries_gammaC] using h.completed_eq s hs

/-- A card with Dirichlet agreement, continuation and functional equation is recovered by
`ofSeries`, with its completed function replaced by the canonical normal form. The original
completion must be regular on the defining half-plane and nonzero at `2`. -/
theorem ofSeries_eq_normalized (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hreg : ∀ s : ℂ, 1 < s.re → d.polarOrder s = 0) (hne : d.completed 2 ≠ 0) :
    ofSeries d.coeff d.conductor d.gammaR d.gammaC d.polarOrder =
      { d with completed := toMeromorphicNFOn d.completed univ } := by
  have hcomp : (ofSeries d.coeff d.conductor d.gammaR d.gammaC d.polarOrder).completed =
      toMeromorphicNFOn d.completed univ := by
    rw [ofSeries_completed]
    apply meromorphicContinuation_eq_toMeromorphicNFOn hM.meromorphic
      (fun s hs ↦ hM.analyticAt s (hreg s hs))
    exact hD.eqOn_ofSeries
  have h2 : d.polarOrder 2 = 0 := hreg 2 (by norm_num)
  have hm1 : d.polarOrder (-1) = 0 := hF.polarOrder_neg_one.trans h2
  have hroot : (ofSeries d.coeff d.conductor d.gammaR d.gammaC d.polarOrder).rootNumber =
      d.rootNumber := by
    rw [ofSeries_rootNumber, hcomp,
      toMeromorphicNFOn_apply_of_analyticAt hM.meromorphic (hM.analyticAt 2 h2),
      toMeromorphicNFOn_apply_of_analyticAt hM.meromorphic (hM.analyticAt (-1) hm1)]
    exact (hF.rootNumber_eq_div_two h2 hne).symm
  exact AnalyticLFunctionData.ext rfl rfl rfl rfl hroot hcomp rfl

/-- Exact recovery of a card already in meromorphic normal form. Unlike equality of arbitrary
meromorphic representatives, this equality includes the canonical values at poles. -/
theorem ofSeries_eq (hD : d.HasDirichletAgreement) (hF : d.HasFunctionalEquation)
    (hNF : MeromorphicNFOn d.completed univ) (h2 : d.polarOrder 2 = 0)
    (hne : d.completed 2 ≠ 0) :
    ofSeries d.coeff d.conductor d.gammaR d.gammaC d.polarOrder = d := by
  have hcomp : (ofSeries d.coeff d.conductor d.gammaR d.gammaC d.polarOrder).completed =
      d.completed := by
    rw [ofSeries_completed]
    exact meromorphicContinuation_eq hNF hD.eqOn_ofSeries
  have hroot : (ofSeries d.coeff d.conductor d.gammaR d.gammaC d.polarOrder).rootNumber =
      d.rootNumber := by
    rw [ofSeries_rootNumber, hcomp]
    exact (hF.rootNumber_eq_div_two h2 hne).symm
  exact AnalyticLFunctionData.ext rfl rfl rfl rfl hroot hcomp rfl

end TauCeti.LFunctions.AnalyticLFunctionData
