/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.EisensteinKronecker.Completed
public import TauCeti.NumberTheory.EisensteinKronecker.Dual

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Meromorphic.NormalForm
import TauCeti.NumberTheory.EisensteinKronecker.ThetaTransformation
import TauCeti.NumberTheory.LSeries.AbstractFuncEq

/-!
# Meromorphic continuation and functional equation of the Kronecker series

Let `Λ ⊆ ℂ^ι` be a full lattice, `H(z, w) = ∑ᵢ hᵢ zᵢ conj wᵢ` a positive definite diagonal
Hermitian form, `Λ*` the dual of `Λ` for the alternating pairing `⟨z, w⟩ = Im H(z, w)`, `vol_H Λ`
the metric covolume, `d` the cardinality of `ι` and `e(x) = exp(2πi x)`. The generalized
Eisenstein–Kronecker series `K^ν(z, w, s)` and its completion `M^ν = π^(-s) Γ(s) K^ν` converge for
`Re s > d + |ν| / 2`. This file defines their canonical meromorphic continuations to `ℂ`,
`kroneckerContinuation` and `completedKroneckerContinuation` (meromorphic normal forms, so their
value at a pole is `0`), and proves that they are genuine continuations, together with:

* `M^ν(Λ; z, w; d + |ν| - s) = e(⟨w, z⟩) / vol_H Λ · M^ν(Λ*; w, z; s)` for every `s`;
* for `ν ≠ 0`, `M^ν` and `K^ν` are entire, and `K^ν` vanishes at every non-positive integer;
* for `ν = 0`, the only possible poles of `M⁰` are simple ones at `s = 0` (when `z ∈ Λ`, with
  residue `-e(⟨w, z⟩)`) and at `s = d` (when `w ∈ Λ*`, with residue `1 / vol_H Λ`);
* for `ν = 0`, `K⁰` is analytic except for a simple pole at `s = d` when `w ∈ Λ*`, with residue
  `π^d / (Γ(d) vol_H Λ)`, and `K⁰(0) = -δ_{z ∈ Λ} e(⟨w, z⟩)`.

The proof is the Mellin argument of Riemann and Hecke, in the form of David Loeffler's
`WeakFEPair` in Mathlib. For `ν = 0`, the theta function `Θ(z, w, t; Λ)` with its omitted term
`δ_{z ∈ Λ} e(⟨w, z⟩)` restored, and the corresponding function for `(Λ*, w, z)`, form a weak
functional-equation pair of weight `d` and root number `e(⟨w, z⟩) / vol_H Λ` (`kroneckerFEPair`),
by the theta transformation formula `kroneckerTheta_zero_functional_equation`. For `ν ≠ 0` the
omitted terms vanish because `conj(0)^ν = 0`, and the theta functions `Θ^ν(z, w, t; Λ)` and
`Θ^ν(w, z, t; Λ*)` form a strong pair of weight `d + |ν|` (`kroneckerFEPairOfNeZero`), by
`kroneckerTheta_functional_equation_of_ne_zero`; so `M^ν` is the everywhere convergent Mellin
transform of `Θ^ν`. The Mellin transform of `Θ^ν` is `M^ν` on its half-plane of convergence
(`mellin_kroneckerTheta`). Since `1 / Γ` is entire and vanishes on `-ℕ`, the simple pole of `M⁰`
at `0` cancels in `K⁰ = π^s Γ(s)⁻¹ M⁰`, and `K^ν` vanishes on `-ℕ` when `ν ≠ 0`.

## Main definitions

* `TauCeti.EisensteinKronecker.kroneckerContinuation`: the continuation of `K^ν`.
* `TauCeti.EisensteinKronecker.completedKroneckerContinuation`: the continuation of `M^ν`.
* `TauCeti.EisensteinKronecker.kroneckerFEPair`: the weak functional-equation pair of the theta
  function for `ν = 0`.
* `TauCeti.EisensteinKronecker.kroneckerFEPairOfNeZero`: the strong functional-equation pair of
  the theta function for `ν ≠ 0`.

## Main results

* `TauCeti.EisensteinKronecker.kroneckerContinuation_eq_kroneckerSeries`,
  `TauCeti.EisensteinKronecker.completedKroneckerContinuation_eq_completedKroneckerSeries`:
  the continuations agree with the series for `Re s > d + |ν| / 2`.
* `TauCeti.EisensteinKronecker.completedKroneckerContinuation_functional_equation`: the
  functional equation.
* `TauCeti.EisensteinKronecker.completedKroneckerContinuation_eq_mul`: the continuations
  satisfy `M^ν = π^(-s) Γ(s) K^ν` away from the poles of `Γ`.
* `TauCeti.EisensteinKronecker.analyticAt_kroneckerContinuation_iff`,
  `TauCeti.EisensteinKronecker.analyticAt_completedKroneckerContinuation_iff`: the points where
  the continuations are analytic.
* `TauCeti.EisensteinKronecker.completedKroneckerContinuation_eq_mellin_of_ne_zero`,
  `TauCeti.EisensteinKronecker.differentiable_kroneckerContinuation_of_ne_zero`,
  `TauCeti.EisensteinKronecker.kroneckerContinuation_neg_natCast_of_ne_zero`: for `ν ≠ 0`, `M^ν`
  is the Mellin transform of `Θ^ν`, `K^ν` is entire, and `K^ν(-n) = 0` for `n : ℕ`.
* `TauCeti.EisensteinKronecker.meromorphicOrderAt_kroneckerContinuation_zero_card`,
  `TauCeti.EisensteinKronecker.kroneckerContinuation_zero_residue_card`,
  `TauCeti.EisensteinKronecker.kroneckerContinuation_zero_apply_zero`: the simple pole of `K⁰` and
  its residue at `d`, and its value at `0`.
* `TauCeti.EisensteinKronecker.completedKroneckerContinuation_zero_residue_card`,
  `TauCeti.EisensteinKronecker.completedKroneckerContinuation_zero_residue_zero`: the residues of
  `M⁰`.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of
  Hecke L-functions and p-adic interpolation*, Proposition 3.13 and its proof.
* A. Weil, *Elliptic functions according to Eisenstein and Kronecker*.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace TauCeti.EisensteinKronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The meromorphic continuation of the generalized Eisenstein–Kronecker series `K^ν(z, w, s)`
from its half-plane of convergence `Re s > d + |ν| / 2`: the canonical meromorphic normal form on
`ℂ` agreeing with `kroneckerSeries` there (`TauCeti.meromorphicContinuation`), and `0` if there is
none. It is a continuation by `kroneckerContinuation_eq_kroneckerSeries`. -/
def kroneckerContinuation (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ) (z w : ι → ℂ) :
    ℂ → ℂ :=
  meromorphicContinuation ((Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2) (kroneckerSeries h Λ ν z w)

/-- The meromorphic continuation of the completed Eisenstein–Kronecker series
`M^ν(z, w, s) = π^(-s) Γ(s) K^ν(z, w, s)` from `Re s > d + |ν| / 2`, as a meromorphic normal form
on `ℂ`. It is a continuation by `completedKroneckerContinuation_eq_completedKroneckerSeries`. -/
def completedKroneckerContinuation (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ)
    (z w : ι → ℂ) : ℂ → ℂ :=
  meromorphicContinuation ((Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2)
    (completedKroneckerSeries h Λ ν z w)

/-- Defining equation of `TauCeti.EisensteinKronecker.kroneckerContinuation`. -/
theorem kroneckerContinuation_def (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ)
    (z w : ι → ℂ) :
    kroneckerContinuation h Λ ν z w = meromorphicContinuation
      ((Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2) (kroneckerSeries h Λ ν z w) :=
  (rfl)

/-- Defining equation of `TauCeti.EisensteinKronecker.completedKroneckerContinuation`. -/
theorem completedKroneckerContinuation_def (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ)
    (z w : ι → ℂ) :
    completedKroneckerContinuation h Λ ν z w = meromorphicContinuation
      ((Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2) (completedKroneckerSeries h Λ ν z w) :=
  (rfl)

/-- `kroneckerContinuation` is in meromorphic normal form on `ℂ`. -/
theorem meromorphicNFOn_kroneckerContinuation (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ))
    (ν : ι → ℕ) (z w : ι → ℂ) : MeromorphicNFOn (kroneckerContinuation h Λ ν z w) univ :=
  meromorphicNFOn_meromorphicContinuation _ _

/-- `completedKroneckerContinuation` is in meromorphic normal form on `ℂ`. -/
theorem meromorphicNFOn_completedKroneckerContinuation (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ))
    (ν : ι → ℕ) (z w : ι → ℂ) : MeromorphicNFOn (completedKroneckerContinuation h Λ ν z w) univ :=
  meromorphicNFOn_meromorphicContinuation _ _

/-- `kroneckerContinuation` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_kroneckerContinuation (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ)
    (z w : ι → ℂ) : Meromorphic (kroneckerContinuation h Λ ν z w) :=
  meromorphicOn_univ.mp (meromorphicNFOn_kroneckerContinuation h Λ ν z w).meromorphicOn

/-- `completedKroneckerContinuation` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_completedKroneckerContinuation (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ))
    (ν : ι → ℕ) (z w : ι → ℂ) : Meromorphic (completedKroneckerContinuation h Λ ν z w) :=
  meromorphicOn_univ.mp (meromorphicNFOn_completedKroneckerContinuation h Λ ν z w).meromorphicOn

omit [DecidableEq ι] in
/-- For `ν = 0` the half-plane of convergence is `Re s > d`. -/
private theorem card_add_sum_zero_div_two :
    (Fintype.card ι : ℝ) + (∑ i, ((0 : ι → ℕ) i : ℝ)) / 2 = Fintype.card ι := by
  simp

omit [DecidableEq ι] in
/-- A point of the half-plane `Re s > d` is neither `0` nor `d`. -/
private theorem ne_zero_and_ne_card_of_lt_re {s : ℂ} (hs : (Fintype.card ι : ℝ) < s.re) :
    s ≠ 0 ∧ s ≠ Fintype.card ι := by
  refine ⟨fun h0 ↦ ?_, fun hd ↦ ?_⟩
  · rw [h0, zero_re] at hs
    exact (Nat.cast_nonneg _).not_gt hs
  · rw [hd, natCast_re] at hs
    exact lt_irrefl _ hs

/-- Where `Re s > 0`, `π^s Γ(s)⁻¹` undoes the completion `M^ν = π^(-s) Γ(s) K^ν` of the series. -/
private theorem pi_cpow_mul_inv_Gamma_mul_completedKroneckerSeries (h : ι → ℝ)
    (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ) (z w : ι → ℂ) {s : ℂ} (hs : 0 < s.re) :
    (Real.pi : ℂ) ^ s * (Gamma s)⁻¹ * completedKroneckerSeries h Λ ν z w s =
      kroneckerSeries h Λ ν z w s := by
  have hpi : (Real.pi : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 Real.pi_pos.ne'))
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  rw [completedKroneckerSeries_def, cpow_neg]
  field_simp

/-- The alternating dual of a lattice for a positive definite form is again a lattice. -/
private theorem discreteTopology_and_isZLattice_alternatingDual {h : ι → ℝ}
    (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ _ : DiscreteTopology (alternatingDual h Λ), IsZLattice ℝ (alternatingDual h Λ) := by
  have := discreteTopology_alternatingDual Λ fun i ↦ (hh i).ne'
  exact ⟨this, isZLattice_alternatingDual Λ fun i ↦ (hh i).ne'⟩

/-! ### The functional-equation pair of the theta function -/

section FEPair

variable {h : ι → ℝ} (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ)) [DiscreteTopology Λ]
  [IsZLattice ℝ Λ] [Nonempty ι] (z w : ι → ℂ)

include hh

open scoped Classical in
/-- The weak functional-equation pair of the Eisenstein–Kronecker theta function for `ν = 0`:
`f(t) = Θ(z, w, t; Λ) + δ_{z ∈ Λ} e(⟨w, z⟩)` and `g(t) = Θ(w, z, t; Λ*) + δ_{w ∈ Λ*} e(⟨z, w⟩)`,
the theta functions with their omitted terms restored, of weight `d` and root number
`e(⟨w, z⟩) / vol_H Λ`. The constant terms are the two `δ` terms, and the functional equation
is the theta transformation formula `kroneckerTheta_zero_functional_equation`. -/
def kroneckerFEPair : WeakFEPair ℂ where
  f t := kroneckerTheta h Λ 0 z w t +
    if z ∈ Λ then cexp (2 * Real.pi * I * (hermitianPairing h w z).im) else 0
  g t := kroneckerTheta h (alternatingDual h Λ) 0 w z t +
    if w ∈ alternatingDual h Λ then cexp (2 * Real.pi * I * (hermitianPairing h z w).im) else 0
  k := Fintype.card ι
  ε := cexp (2 * Real.pi * I * (hermitianPairing h w z).im) / (metricCovolume h Λ : ℂ)
  f₀ := if z ∈ Λ then cexp (2 * Real.pi * I * (hermitianPairing h w z).im) else 0
  g₀ := if w ∈ alternatingDual h Λ then cexp (2 * Real.pi * I * (hermitianPairing h z w).im)
    else 0
  hf_int := ((continuousOn_kroneckerTheta Λ 0 z w hh).add continuousOn_const).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := by
    obtain ⟨_, _⟩ := discreteTopology_and_isZLattice_alternatingDual hh Λ
    exact ((continuousOn_kroneckerTheta _ 0 w z hh).add continuousOn_const).locallyIntegrableOn
      measurableSet_Ioi
  hk := by exact_mod_cast Fintype.card_pos
  hε := div_ne_zero (Complex.exp_ne_zero _) (ofReal_ne_zero.2 (metricCovolume_pos hh Λ).ne')
  h_feq x hx := by
    have hx : 0 < x := hx
    have hV := (metricCovolume_pos hh Λ).ne'
    rw [kroneckerTheta_zero_functional_equation hh Λ z w (one_div_pos.2 hx), one_div, inv_inv,
      Real.rpow_natCast, smul_eq_mul]
    push_cast
    rw [inv_pow]
    field_simp
  hf_top r := by
    simpa only [add_sub_cancel_right] using kroneckerTheta_isBigO_rpow_atTop Λ 0 z w hh r
  hg_top r := by
    obtain ⟨_, _⟩ := discreteTopology_and_isZLattice_alternatingDual hh Λ
    simpa only [add_sub_cancel_right] using kroneckerTheta_isBigO_rpow_atTop _ 0 w z hh r

open scoped Classical in
@[simp]
theorem kroneckerFEPair_f :
    (kroneckerFEPair hh Λ z w).f = fun t ↦ kroneckerTheta h Λ 0 z w t +
      if z ∈ Λ then cexp (2 * Real.pi * I * (hermitianPairing h w z).im) else 0 :=
  (rfl)

open scoped Classical in
@[simp]
theorem kroneckerFEPair_g :
    (kroneckerFEPair hh Λ z w).g = fun t ↦ kroneckerTheta h (alternatingDual h Λ) 0 w z t +
      if w ∈ alternatingDual h Λ then cexp (2 * Real.pi * I * (hermitianPairing h z w).im)
        else 0 :=
  (rfl)

@[simp]
theorem kroneckerFEPair_k : (kroneckerFEPair hh Λ z w).k = Fintype.card ι := (rfl)

@[simp]
theorem kroneckerFEPair_ε :
    (kroneckerFEPair hh Λ z w).ε =
      cexp (2 * Real.pi * I * (hermitianPairing h w z).im) / (metricCovolume h Λ : ℂ) :=
  (rfl)

open scoped Classical in
@[simp]
theorem kroneckerFEPair_f₀ :
    (kroneckerFEPair hh Λ z w).f₀ =
      if z ∈ Λ then cexp (2 * Real.pi * I * (hermitianPairing h w z).im) else 0 :=
  (rfl)

open scoped Classical in
@[simp]
theorem kroneckerFEPair_g₀ :
    (kroneckerFEPair hh Λ z w).g₀ =
      if w ∈ alternatingDual h Λ then cexp (2 * Real.pi * I * (hermitianPairing h z w).im)
        else 0 :=
  (rfl)

/-- In the half-plane `Re s > d`, the completed function of `kroneckerFEPair` is the completed
Eisenstein–Kronecker series `M⁰(Λ; z, w; s)`. -/
theorem kroneckerFEPair_Λ_eq_completedKroneckerSeries {s : ℂ}
    (hs : (Fintype.card ι : ℝ) < s.re) :
    (kroneckerFEPair hh Λ z w).Λ s = completedKroneckerSeries h Λ 0 z w s := by
  rw [← ((kroneckerFEPair hh Λ z w).hasMellin (by simpa using hs)).2,
    ← mellin_kroneckerTheta Λ 0 z w hh (by simpa using hs)]
  simp

/-- In the half-plane `Re s > d`, the completed function of the symmetric pair of
`kroneckerFEPair` is the completed Eisenstein–Kronecker series `M⁰(Λ*; w, z; s)` of the
alternating dual. -/
theorem kroneckerFEPair_symm_Λ_eq_completedKroneckerSeries {s : ℂ}
    (hs : (Fintype.card ι : ℝ) < s.re) :
    (kroneckerFEPair hh Λ z w).symm.Λ s =
      completedKroneckerSeries h (alternatingDual h Λ) 0 w z s := by
  obtain ⟨_, _⟩ := discreteTopology_and_isZLattice_alternatingDual hh Λ
  rw [← ((kroneckerFEPair hh Λ z w).symm.hasMellin (by simpa using hs)).2,
    ← mellin_kroneckerTheta _ 0 w z hh (by simpa using hs)]
  simp

/-! ### The completed continuation -/

/-- The completed function of `kroneckerFEPair` is analytic on the half-plane `Re s > d`. -/
private theorem analyticOnNhd_kroneckerFEPair_Λ :
    AnalyticOnNhd ℂ (kroneckerFEPair hh Λ z w).Λ {s | (Fintype.card ι : ℝ) < s.re} := by
  intro s (hs : (Fintype.card ι : ℝ) < s.re)
  obtain ⟨hs0, hsd⟩ := ne_zero_and_ne_card_of_lt_re hs
  exact ((kroneckerFEPair hh Λ z w).analyticAt_Λ_iff s).2 ⟨Or.inl hs0, Or.inl (by simpa using hsd)⟩

/-- `M⁰` agrees with the completed function of `kroneckerFEPair` wherever the latter is
analytic. -/
private theorem completedKroneckerContinuation_zero_eq_kroneckerFEPair_Λ {s : ℂ}
    (hs : AnalyticAt ℂ (kroneckerFEPair hh Λ z w).Λ s) :
    completedKroneckerContinuation h Λ 0 z w s = (kroneckerFEPair hh Λ z w).Λ s := by
  rw [completedKroneckerContinuation_def, card_add_sum_zero_div_two]
  exact meromorphicContinuation_apply (kroneckerFEPair hh Λ z w).meromorphic_Λ
    (analyticOnNhd_kroneckerFEPair_Λ hh Λ z w)
    (fun _ hs ↦ kroneckerFEPair_Λ_eq_completedKroneckerSeries hh Λ z w hs) hs

/-- `M⁰` agrees with the completed function of `kroneckerFEPair` on a punctured neighbourhood of
every point. -/
private theorem completedKroneckerContinuation_zero_eventuallyEq_nhdsNE (s : ℂ) :
    completedKroneckerContinuation h Λ 0 z w =ᶠ[𝓝[≠] s] (kroneckerFEPair hh Λ z w).Λ := by
  rw [completedKroneckerContinuation_def, card_add_sum_zero_div_two]
  exact meromorphicContinuation_eventuallyEq (kroneckerFEPair hh Λ z w).meromorphic_Λ
    (analyticOnNhd_kroneckerFEPair_Λ hh Λ z w)
    (fun _ hs ↦ kroneckerFEPair_Λ_eq_completedKroneckerSeries hh Λ z w hs) s

/-- In the half-plane `Re s > d`, the continuation of the completed Eisenstein–Kronecker series
`M⁰` is the series. -/
theorem completedKroneckerContinuation_zero_eq_completedKroneckerSeries {s : ℂ}
    (hs : (Fintype.card ι : ℝ) < s.re) :
    completedKroneckerContinuation h Λ 0 z w s = completedKroneckerSeries h Λ 0 z w s := by
  rw [completedKroneckerContinuation_zero_eq_kroneckerFEPair_Λ hh Λ z w
      (analyticOnNhd_kroneckerFEPair_Λ hh Λ z w s hs),
    kroneckerFEPair_Λ_eq_completedKroneckerSeries hh Λ z w hs]

open scoped Classical in
/-- `M⁰` is analytic at `s` unless `s = 0` and `z ∈ Λ`, or `s = d` and `w ∈ Λ*`. -/
theorem analyticAt_completedKroneckerContinuation_zero_iff {s : ℂ} :
    AnalyticAt ℂ (completedKroneckerContinuation h Λ 0 z w) s ↔
      (s ≠ 0 ∨ z ∉ Λ) ∧ (s ≠ Fintype.card ι ∨ w ∉ alternatingDual h Λ) := by
  set P := kroneckerFEPair hh Λ z w
  have hf₀ : P.f₀ = 0 ↔ z ∉ Λ := by simp [P]
  have hg₀ : P.g₀ = 0 ↔ w ∉ alternatingDual h Λ := by simp [P]
  have hiff : (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.g₀ = 0) ↔
      (s ≠ 0 ∨ z ∉ Λ) ∧ (s ≠ Fintype.card ι ∨ w ∉ alternatingDual h Λ) := by
    rw [hf₀, hg₀, kroneckerFEPair_k, ofReal_natCast]
  rw [← hiff, ← P.analyticAt_Λ_iff s]
  -- `M⁰` is a normal form agreeing with `P.Λ` near `s`, so both have the same order at `s`.
  have hM := meromorphicNFOn_completedKroneckerContinuation h Λ 0 z w (mem_univ s)
  have hord := meromorphicOrderAt_congr
    (completedKroneckerContinuation_zero_eventuallyEq_nhdsNE hh Λ z w s)
  refine ⟨fun han ↦ ?_, fun han ↦
    hM.meromorphicOrderAt_nonneg_iff_analyticAt.1 (hord ▸ han.meromorphicOrderAt_nonneg)⟩
  by_contra hP
  rw [P.analyticAt_Λ_iff, not_and_or] at hP
  refine not_analyticAt_of_meromorphicOrderAt_neg
    ((hord.trans (c := ((-1 : ℤ) : WithTop ℤ)) ?_).trans_lt (by decide)) han
  rcases hP with h0 | hk
  · rw [not_or, not_not] at h0
    exact h0.1 ▸ P.meromorphicOrderAt_Λ_zero h0.2
  · rw [not_or, not_not] at hk
    exact hk.1 ▸ P.meromorphicOrderAt_Λ_k hk.2

/-- **Residue of `M⁰` at `s = d`**: when `w ∈ Λ*`, `(s - d) M⁰(s) → 1 / vol_H Λ`. -/
theorem completedKroneckerContinuation_zero_residue_card
    (hw : w ∈ alternatingDual h Λ) :
    Tendsto (fun s ↦ (s - Fintype.card ι) * completedKroneckerContinuation h Λ 0 z w s)
      (𝓝[≠] (Fintype.card ι : ℂ)) (𝓝 (metricCovolume h Λ : ℂ)⁻¹) := by
  have hres := (kroneckerFEPair hh Λ z w).Λ_residue_k
  simp only [kroneckerFEPair_k, kroneckerFEPair_ε, kroneckerFEPair_g₀, hw, ↓reduceIte,
    ofReal_natCast, smul_eq_mul] at hres
  rw [div_mul_eq_mul_div, exp_mul_exp_im_hermitianPairing, one_div] at hres
  refine hres.congr' ?_
  filter_upwards [completedKroneckerContinuation_zero_eventuallyEq_nhdsNE hh Λ z w _] with s hs
  rw [hs]

/-- **Residue of `M⁰` at `s = 0`**: when `z ∈ Λ`, `s M⁰(s) → -e(⟨w, z⟩)`. -/
theorem completedKroneckerContinuation_zero_residue_zero (hz : z ∈ Λ) :
    Tendsto (fun s ↦ s * completedKroneckerContinuation h Λ 0 z w s) (𝓝[≠] 0)
      (𝓝 (-cexp (2 * Real.pi * I * (hermitianPairing h w z).im))) := by
  have hres := (kroneckerFEPair hh Λ z w).Λ_residue_zero
  simp only [kroneckerFEPair_f₀, hz, ↓reduceIte, smul_eq_mul] at hres
  refine hres.congr' ?_
  filter_upwards [completedKroneckerContinuation_zero_eventuallyEq_nhdsNE hh Λ z w _] with s hs
  rw [hs]

/-- **The functional equation of the completed Eisenstein–Kronecker series** for `ν = 0`: for every
`s : ℂ`,

`M⁰(Λ; z, w; d - s) = e(⟨w, z⟩) / vol_H Λ · M⁰(Λ*; w, z; s)`,

where `Λ*` is the alternating dual. At the poles both sides take the normal-form value `0`. -/
theorem completedKroneckerContinuation_zero_functional_equation (s : ℂ) :
    completedKroneckerContinuation h Λ 0 z w (Fintype.card ι - s) =
      cexp (2 * Real.pi * I * (hermitianPairing h w z).im) / metricCovolume h Λ *
        completedKroneckerContinuation h (alternatingDual h Λ) 0 w z s := by
  set P := kroneckerFEPair hh Λ z w
  set c := cexp (2 * Real.pi * I * (hermitianPairing h w z).im) / metricCovolume h Λ
  -- Both sides are normal forms on `ℂ`, and they agree on `Re s > d` by `P.functional_equation`.
  have hL : MeromorphicNFOn
      (fun s ↦ completedKroneckerContinuation h Λ 0 z w (Fintype.card ι - s)) univ :=
    fun s _ ↦ (meromorphicNFOn_completedKroneckerContinuation h Λ 0 z w (mem_univ _)
      ).comp_analyticAt (g := fun s : ℂ ↦ (Fintype.card ι : ℂ) - s) (by fun_prop)
  have hR : MeromorphicNFOn (c • completedKroneckerContinuation h (alternatingDual h Λ) 0 w z)
      univ :=
    fun s _ ↦ (meromorphicNFOn_completedKroneckerContinuation _ _ 0 w z (mem_univ s)).smul_const
  refine congrFun (eq_of_meromorphicNFOn_of_eqOn_halfPlane (σ := Fintype.card ι) hL hR
    fun s (hs : (Fintype.card ι : ℝ) < s.re) ↦ ?_) s
  have hs0 := (ne_zero_and_ne_card_of_lt_re hs).1
  have hL' : AnalyticAt ℂ P.Λ (Fintype.card ι - s) := by
    refine (P.analyticAt_Λ_iff _).2 ⟨Or.inl ?_, Or.inl ?_⟩
    · exact sub_ne_zero.2 fun h ↦ by rw [← h] at hs; simp at hs
    · simpa [P] using hs0
  obtain ⟨_, _⟩ := discreteTopology_and_isZLattice_alternatingDual hh Λ
  rw [completedKroneckerContinuation_zero_eq_kroneckerFEPair_Λ hh Λ z w hL', Pi.smul_apply,
    smul_eq_mul, completedKroneckerContinuation_zero_eq_completedKroneckerSeries hh _ w z hs,
    ← kroneckerFEPair_symm_Λ_eq_completedKroneckerSeries hh Λ z w hs]
  simpa [P, c] using P.functional_equation s

/-! ### The uncompleted continuation -/

/-- An explicit representative of `K⁰ = π^s Γ(s)⁻¹ M⁰`, in which the simple pole of `M⁰` at `0`
is cancelled by writing `Γ(s)⁻¹ / s = Γ(s + 1)⁻¹`. It is analytic away from `d`. -/
private def kroneckerRep (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ s * ((Gamma s)⁻¹ * (kroneckerFEPair hh Λ z w).Λ₀ s -
    (Gamma (s + 1))⁻¹ * (kroneckerFEPair hh Λ z w).f₀) -
    (Real.pi : ℂ) ^ s * (Gamma s)⁻¹ * ((kroneckerFEPair hh Λ z w).ε *
      (kroneckerFEPair hh Λ z w).g₀) / (Fintype.card ι - s)

/-- The two parts of the representative, `π^s (Γ(s)⁻¹ Λ₀(s) - Γ(s + 1)⁻¹ f₀)` and
`π^s Γ(s)⁻¹ ε g₀`, are entire. -/
private theorem differentiable_kroneckerRep_parts :
    (Differentiable ℂ fun s ↦ (Real.pi : ℂ) ^ s * ((Gamma s)⁻¹ * (kroneckerFEPair hh Λ z w).Λ₀ s -
      (Gamma (s + 1))⁻¹ * (kroneckerFEPair hh Λ z w).f₀)) ∧
    Differentiable ℂ fun s ↦ (Real.pi : ℂ) ^ s * (Gamma s)⁻¹ *
      ((kroneckerFEPair hh Λ z w).ε * (kroneckerFEPair hh Λ z w).g₀) := by
  have hpi : Differentiable ℂ fun s : ℂ ↦ (Real.pi : ℂ) ^ s :=
    fun _ ↦ differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_pos.ne'))
  have hG : Differentiable ℂ fun s : ℂ ↦ (Gamma s)⁻¹ := by
    simpa only [one_div] using differentiable_one_div_Gamma
  refine ⟨hpi.mul ((hG.mul (kroneckerFEPair hh Λ z w).differentiable_Λ₀).sub
    ((hG.comp (differentiable_id.add_const 1)).mul_const _)), (hpi.mul hG).mul_const _⟩

private theorem differentiableAt_kroneckerRep {s : ℂ}
    (hs : s ≠ Fintype.card ι ∨ w ∉ alternatingDual h Λ) :
    DifferentiableAt ℂ (kroneckerRep hh Λ z w) s := by
  obtain ⟨hA, hB⟩ := differentiable_kroneckerRep_parts hh Λ z w
  rcases hs with hs | hw
  · exact (hA s).sub ((hB s).div (by fun_prop) (sub_ne_zero.2 (Ne.symm hs)))
  · have hg₀ : (kroneckerFEPair hh Λ z w).g₀ = 0 := by simp [hw]
    refine (hA s).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp only [kroneckerRep, hg₀, mul_zero, zero_div, sub_zero]

private theorem analyticAt_kroneckerRep {s : ℂ}
    (hs : s ≠ Fintype.card ι ∨ w ∉ alternatingDual h Λ) :
    AnalyticAt ℂ (kroneckerRep hh Λ z w) s := by
  rcases hs with hs | hw
  · refine analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using
      differentiableAt_kroneckerRep hh Λ z w (Or.inl ht)
  · exact Differentiable.analyticAt (fun t ↦ differentiableAt_kroneckerRep hh Λ z w (Or.inr hw)) s

/-- Away from `0`, the representative is `π^s Γ(s)⁻¹ M⁰(s)`. -/
private theorem kroneckerRep_eq {s : ℂ} (hs : s ≠ 0) :
    kroneckerRep hh Λ z w s =
      (Real.pi : ℂ) ^ s * (Gamma s)⁻¹ * (kroneckerFEPair hh Λ z w).Λ s := by
  rw [kroneckerRep, WeakFEPair.Λ, Gamma_add_one s hs, mul_inv, kroneckerFEPair_k, ofReal_natCast]
  simp only [smul_eq_mul]
  ring

private theorem meromorphic_kroneckerRep : Meromorphic (kroneckerRep hh Λ z w) := by
  intro s
  -- The representative is an entire function minus an entire multiple of `1 / (d - s)`.
  obtain ⟨hA, hB⟩ := differentiable_kroneckerRep_parts hh Λ z w
  exact (hA.analyticAt s).meromorphicAt.sub ((hB.analyticAt s).meromorphicAt.div
    (analyticAt_const.sub analyticAt_id).meromorphicAt)

/-- In the half-plane `Re s > d`, the representative is the Eisenstein–Kronecker series. -/
private theorem kroneckerRep_eq_kroneckerSeries {s : ℂ} (hs : (Fintype.card ι : ℝ) < s.re) :
    kroneckerRep hh Λ z w s = kroneckerSeries h Λ 0 z w s := by
  rw [kroneckerRep_eq hh Λ z w (ne_zero_and_ne_card_of_lt_re hs).1,
    kroneckerFEPair_Λ_eq_completedKroneckerSeries hh Λ z w hs,
    pi_cpow_mul_inv_Gamma_mul_completedKroneckerSeries h Λ 0 z w
      ((Nat.cast_nonneg _).trans_lt hs)]

/-- `K⁰` agrees with the explicit representative wherever the latter is analytic. -/
private theorem kroneckerContinuation_zero_eq_kroneckerRep {s : ℂ}
    (hs : AnalyticAt ℂ (kroneckerRep hh Λ z w) s) :
    kroneckerContinuation h Λ 0 z w s = kroneckerRep hh Λ z w s := by
  rw [kroneckerContinuation_def, card_add_sum_zero_div_two]
  exact meromorphicContinuation_apply (meromorphic_kroneckerRep hh Λ z w)
    (fun s (hs : (Fintype.card ι : ℝ) < s.re) ↦ analyticAt_kroneckerRep hh Λ z w
      (Or.inl (ne_zero_and_ne_card_of_lt_re hs).2))
    (fun _ hs ↦ kroneckerRep_eq_kroneckerSeries hh Λ z w hs) hs

/-- In the half-plane `Re s > d`, the continuation of the Eisenstein–Kronecker series `K⁰` is the
series. -/
theorem kroneckerContinuation_zero_eq_kroneckerSeries {s : ℂ}
    (hs : (Fintype.card ι : ℝ) < s.re) :
    kroneckerContinuation h Λ 0 z w s = kroneckerSeries h Λ 0 z w s := by
  rw [kroneckerContinuation_zero_eq_kroneckerRep hh Λ z w
      (analyticAt_kroneckerRep hh Λ z w (Or.inl (ne_zero_and_ne_card_of_lt_re hs).2)),
    kroneckerRep_eq_kroneckerSeries hh Λ z w hs]

/-- **Residue of `K⁰` at `s = d`**: when `w ∈ Λ*`, `(s - d) K⁰(s) → π^d / (Γ(d) vol_H Λ)`. -/
theorem kroneckerContinuation_zero_residue_card (hw : w ∈ alternatingDual h Λ) :
    Tendsto (fun s ↦ (s - Fintype.card ι) * kroneckerContinuation h Λ 0 z w s)
      (𝓝[≠] (Fintype.card ι : ℂ))
      (𝓝 ((Real.pi : ℂ) ^ (Fintype.card ι : ℂ) /
        (Gamma (Fintype.card ι) * metricCovolume h Λ))) := by
  set d : ℂ := (Fintype.card ι : ℂ)
  have hd0 : d ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- Near `d`, `K⁰ = π^s Γ(s)⁻¹ M⁰`, and `π^s Γ(s)⁻¹` is continuous at `d`.
  have hc : ContinuousAt (fun s : ℂ ↦ (Real.pi : ℂ) ^ s * (Gamma s)⁻¹) d :=
    ((differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_pos.ne'))).mul
      (by simpa only [one_div] using differentiable_one_div_Gamma d)).continuousAt
  have hres := completedKroneckerContinuation_zero_residue_card hh Λ z w hw
  have hlim := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul hres
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_ne_nhds hd0).filter_mono nhdsWithin_le_nhds,
    completedKroneckerContinuation_zero_eventuallyEq_nhdsNE hh Λ z w d]
    with s (hsd : s ≠ d) (hs0 : s ≠ 0) hs
  rw [kroneckerContinuation_zero_eq_kroneckerRep hh Λ z w
      (analyticAt_kroneckerRep hh Λ z w (Or.inl hsd)), kroneckerRep_eq hh Λ z w hs0, hs]
  ring

/-- When `w ∈ Λ*`, `K⁰` has a simple pole at `s = d`. -/
theorem meromorphicOrderAt_kroneckerContinuation_zero_card (hw : w ∈ alternatingDual h Λ) :
    meromorphicOrderAt (kroneckerContinuation h Λ 0 z w) (Fintype.card ι) = (-1 : ℤ) := by
  refine (meromorphic_kroneckerContinuation h Λ 0 z w _
    ).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul ?_
    (by simpa only [smul_eq_mul] using kroneckerContinuation_zero_residue_card hh Λ z w hw)
  have hG := Gamma_ne_zero_of_re_pos (s := (Fintype.card ι : ℂ)) (by simpa using Fintype.card_pos)
  exact div_ne_zero (cpow_ne_zero_iff_of_exponent_ne_zero
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) |>.2 (ofReal_ne_zero.2 Real.pi_pos.ne'))
    (mul_ne_zero hG (ofReal_ne_zero.2 (metricCovolume_pos hh Λ).ne'))

/-- `K⁰` is analytic at `s` unless `s = d` and `w ∈ Λ*`, where it has a pole. In particular it
is analytic at `s = 0`. -/
theorem analyticAt_kroneckerContinuation_zero_iff {s : ℂ} :
    AnalyticAt ℂ (kroneckerContinuation h Λ 0 z w) s ↔
      s ≠ Fintype.card ι ∨ w ∉ alternatingDual h Λ := by
  refine ⟨fun han ↦ ?_, fun hs ↦ (analyticAt_kroneckerRep hh Λ z w hs).congr ?_⟩
  · by_contra hs
    rw [not_or, not_not, not_not] at hs
    obtain ⟨rfl, hw⟩ := hs
    exact not_analyticAt_of_meromorphicOrderAt_neg
      ((meromorphicOrderAt_kroneckerContinuation_zero_card hh Λ z w hw).trans_lt (by decide)) han
  · filter_upwards [(analyticAt_kroneckerRep hh Λ z w hs).eventually_analyticAt] with t ht using
      (kroneckerContinuation_zero_eq_kroneckerRep hh Λ z w ht).symm

/-- **The continuations satisfy `M⁰ = π^(-s) Γ(s) K⁰`** away from the poles `s ∈ -ℕ` of `Γ`. At
`s = d` with `w ∈ Λ*` both sides are poles, with normal-form value `0`. -/
theorem completedKroneckerContinuation_zero_eq_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    completedKroneckerContinuation h Λ 0 z w s =
      (Real.pi : ℂ) ^ (-s) * Gamma s * kroneckerContinuation h Λ 0 z w s := by
  set P := kroneckerFEPair hh Λ z w
  have hs0 : s ≠ 0 := by simpa using hs 0
  by_cases hsd : s = Fintype.card ι ∧ w ∈ alternatingDual h Λ
  · -- In normal form, both continuations vanish at their pole `d`.
    obtain ⟨rfl, hw⟩ := hsd
    have hg₀ : P.g₀ ≠ 0 := by simp [P, hw]
    have hPk := P.meromorphicOrderAt_Λ_k hg₀
    rw [kroneckerFEPair_k, ofReal_natCast, ← meromorphicOrderAt_congr
      (completedKroneckerContinuation_zero_eventuallyEq_nhdsNE hh Λ z w _)] at hPk
    rw [MeromorphicNFAt.apply_eq_zero_of_meromorphicOrderAt_neg
        (meromorphicNFOn_completedKroneckerContinuation h Λ 0 z w (mem_univ _))
        (hPk.trans_lt (by decide)),
      MeromorphicNFAt.apply_eq_zero_of_meromorphicOrderAt_neg
        (meromorphicNFOn_kroneckerContinuation h Λ 0 z w (mem_univ _))
        ((meromorphicOrderAt_kroneckerContinuation_zero_card hh Λ z w hw).trans_lt (by decide)),
      mul_zero]
  have hsd' : s ≠ Fintype.card ι ∨ w ∉ alternatingDual h Λ := by tauto
  have hP : AnalyticAt ℂ P.Λ s := (P.analyticAt_Λ_iff s).2
    ⟨Or.inl hs0, by simpa [P] using hsd'⟩
  have hpi : (Real.pi : ℂ) ^ s ≠ 0 :=
    (cpow_ne_zero_iff_of_exponent_ne_zero hs0).2 (ofReal_ne_zero.2 Real.pi_pos.ne')
  have hG : Gamma s ≠ 0 := Gamma_ne_zero hs
  rw [completedKroneckerContinuation_zero_eq_kroneckerFEPair_Λ hh Λ z w hP,
    kroneckerContinuation_zero_eq_kroneckerRep hh Λ z w (analyticAt_kroneckerRep hh Λ z w hsd'),
    kroneckerRep_eq hh Λ z w hs0, cpow_neg]
  field_simp

open scoped Classical in
/-- **The value of `K⁰` at `s = 0`**: `K⁰(0) = -δ_{z ∈ Λ} e(⟨w, z⟩)`. -/
theorem kroneckerContinuation_zero_apply_zero :
    kroneckerContinuation h Λ 0 z w 0 =
      -if z ∈ Λ then cexp (2 * Real.pi * I * (hermitianPairing h w z).im) else 0 := by
  rw [kroneckerContinuation_zero_eq_kroneckerRep hh Λ z w (analyticAt_kroneckerRep hh Λ z w
    (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero).symm))]
  simp [kroneckerRep, Gamma_zero]

end FEPair

/-! ### The continuation for `ν ≠ 0` -/

section NeZero

variable {h : ι → ℝ} (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ)) [DiscreteTopology Λ]
  [IsZLattice ℝ Λ] {ν : ι → ℕ} (hν : ν ≠ 0) (z w : ι → ℂ)

include hh hν

omit [DecidableEq ι] hh in
/-- For `ν ≠ 0` the weight `d + |ν|` is positive. -/
private theorem card_add_sum_pos : 0 < Fintype.card ι + ∑ i, ν i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hν
  exact Nat.add_pos_right _ (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩)

/-- The strong functional-equation pair of the Eisenstein–Kronecker theta function for `ν ≠ 0`:
`f(t) = Θ^ν(z, w, t; Λ)` and `g(t) = Θ^ν(w, z, t; Λ*)`, of weight `d + |ν|` and root number
`e(⟨w, z⟩) / vol_H Λ`. Since `conj(0)^ν = 0`, the summands at the omitted singular points vanish,
so neither theta function has a constant term (`isStrongFEPair_kroneckerFEPairOfNeZero`); the
functional equation is `kroneckerTheta_functional_equation_of_ne_zero`. -/
def kroneckerFEPairOfNeZero : WeakFEPair ℂ where
  f := kroneckerTheta h Λ ν z w
  g := kroneckerTheta h (alternatingDual h Λ) ν w z
  k := (Fintype.card ι + ∑ i, ν i : ℕ)
  ε := cexp (2 * Real.pi * I * (hermitianPairing h w z).im) / (metricCovolume h Λ : ℂ)
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_kroneckerTheta Λ ν z w hh).locallyIntegrableOn measurableSet_Ioi
  hg_int := by
    obtain ⟨_, _⟩ := discreteTopology_and_isZLattice_alternatingDual hh Λ
    exact (continuousOn_kroneckerTheta _ ν w z hh).locallyIntegrableOn measurableSet_Ioi
  hk := by exact_mod_cast card_add_sum_pos hν
  hε := div_ne_zero (Complex.exp_ne_zero _) (ofReal_ne_zero.2 (metricCovolume_pos hh Λ).ne')
  h_feq x hx := by
    have hx : 0 < x := hx
    have hV := (metricCovolume_pos hh Λ).ne'
    rw [kroneckerTheta_functional_equation_of_ne_zero hh Λ hν z w (one_div_pos.2 hx), one_div,
      inv_inv, Real.rpow_natCast, smul_eq_mul]
    push_cast
    rw [inv_pow]
    field_simp
  hf_top r := by simpa only [sub_zero] using kroneckerTheta_isBigO_rpow_atTop Λ ν z w hh r
  hg_top r := by
    obtain ⟨_, _⟩ := discreteTopology_and_isZLattice_alternatingDual hh Λ
    simpa only [sub_zero] using kroneckerTheta_isBigO_rpow_atTop _ ν w z hh r

@[simp]
theorem kroneckerFEPairOfNeZero_f :
    (kroneckerFEPairOfNeZero hh Λ hν z w).f = kroneckerTheta h Λ ν z w :=
  (rfl)

@[simp]
theorem kroneckerFEPairOfNeZero_g :
    (kroneckerFEPairOfNeZero hh Λ hν z w).g = kroneckerTheta h (alternatingDual h Λ) ν w z :=
  (rfl)

@[simp]
theorem kroneckerFEPairOfNeZero_k :
    (kroneckerFEPairOfNeZero hh Λ hν z w).k = (Fintype.card ι + ∑ i, ν i : ℕ) :=
  (rfl)

@[simp]
theorem kroneckerFEPairOfNeZero_ε :
    (kroneckerFEPairOfNeZero hh Λ hν z w).ε =
      cexp (2 * Real.pi * I * (hermitianPairing h w z).im) / (metricCovolume h Λ : ℂ) :=
  (rfl)

/-- For `ν ≠ 0` the theta functions have no constant terms: `kroneckerFEPairOfNeZero` is a strong
functional-equation pair. -/
theorem isStrongFEPair_kroneckerFEPairOfNeZero :
    IsStrongFEPair (kroneckerFEPairOfNeZero hh Λ hν z w) :=
  ⟨rfl, rfl⟩

/-- For `ν ≠ 0`, `M^ν` is the completed function of `kroneckerFEPairOfNeZero`. -/
private theorem completedKroneckerContinuation_eq_kroneckerFEPairOfNeZero_Λ :
    completedKroneckerContinuation h Λ ν z w = (kroneckerFEPairOfNeZero hh Λ hν z w).Λ := by
  have hP := isStrongFEPair_kroneckerFEPairOfNeZero hh Λ hν z w
  rw [completedKroneckerContinuation_def]
  refine meromorphicContinuation_eq
    (AnalyticOnNhd.meromorphicNFOn fun s _ ↦ hP.differentiable_Λ.analyticAt s)
    fun s (hs : _ < s.re) ↦ ?_
  rw [hP.Λ_eq, kroneckerFEPairOfNeZero_f, mellin_kroneckerTheta Λ ν z w hh hs]

/-- For `ν ≠ 0`, the continuation `M^ν` of the completed Eisenstein–Kronecker series is, on all
of `ℂ`, the Mellin transform of the theta function `Θ^ν`, which converges everywhere. -/
theorem completedKroneckerContinuation_eq_mellin_of_ne_zero :
    completedKroneckerContinuation h Λ ν z w = mellin (kroneckerTheta h Λ ν z w) := by
  rw [completedKroneckerContinuation_eq_kroneckerFEPairOfNeZero_Λ hh Λ hν z w,
    (isStrongFEPair_kroneckerFEPairOfNeZero hh Λ hν z w).Λ_eq, kroneckerFEPairOfNeZero_f]

/-- For `ν ≠ 0`, the continuation `M^ν` of the completed Eisenstein–Kronecker series is entire. -/
theorem differentiable_completedKroneckerContinuation_of_ne_zero :
    Differentiable ℂ (completedKroneckerContinuation h Λ ν z w) := by
  rw [completedKroneckerContinuation_eq_kroneckerFEPairOfNeZero_Λ hh Λ hν z w]
  exact (isStrongFEPair_kroneckerFEPairOfNeZero hh Λ hν z w).differentiable_Λ

/-- For `ν ≠ 0`, in the half-plane `Re s > d + |ν| / 2`, the continuation of the completed
Eisenstein–Kronecker series `M^ν` is the series. -/
private theorem completedKroneckerContinuation_eq_completedKroneckerSeries_of_ne_zero {s : ℂ}
    (hs : (Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2 < s.re) :
    completedKroneckerContinuation h Λ ν z w s = completedKroneckerSeries h Λ ν z w s := by
  rw [completedKroneckerContinuation_eq_mellin_of_ne_zero hh Λ hν z w,
    mellin_kroneckerTheta Λ ν z w hh hs]

/-- **The functional equation of the completed Eisenstein–Kronecker series** for `ν ≠ 0`: for
every `s : ℂ`,

`M^ν(Λ; z, w; d + |ν| - s) = e(⟨w, z⟩) / vol_H Λ · M^ν(Λ*; w, z; s)`,

where `Λ*` is the alternating dual. Both sides are entire. -/
private theorem completedKroneckerContinuation_functional_equation_of_ne_zero (s : ℂ) :
    completedKroneckerContinuation h Λ ν z w ((Fintype.card ι + ∑ i, ν i : ℕ) - s) =
      cexp (2 * Real.pi * I * (hermitianPairing h w z).im) / metricCovolume h Λ *
        completedKroneckerContinuation h (alternatingDual h Λ) ν w z s := by
  set P := kroneckerFEPairOfNeZero hh Λ hν z w
  have hP := isStrongFEPair_kroneckerFEPairOfNeZero hh Λ hν z w
  obtain ⟨_, _⟩ := discreteTopology_and_isZLattice_alternatingDual hh Λ
  rw [completedKroneckerContinuation_eq_kroneckerFEPairOfNeZero_Λ hh Λ hν z w,
    completedKroneckerContinuation_eq_mellin_of_ne_zero hh _ hν w z,
    ← kroneckerFEPairOfNeZero_g hh Λ hν z w, ← hP.symm_Λ_eq]
  simpa [P] using P.functional_equation s

/-- For `ν ≠ 0`, the continuation of the Eisenstein–Kronecker series is
`K^ν(s) = π^s Γ(s)⁻¹ M^ν(s)` for every `s : ℂ`. -/
theorem kroneckerContinuation_eq_mul_completedKroneckerContinuation_of_ne_zero (s : ℂ) :
    kroneckerContinuation h Λ ν z w s =
      (Real.pi : ℂ) ^ s * (Gamma s)⁻¹ * completedKroneckerContinuation h Λ ν z w s := by
  have hd : Differentiable ℂ fun s ↦
      (Real.pi : ℂ) ^ s * (Gamma s)⁻¹ * completedKroneckerContinuation h Λ ν z w s :=
    ((differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_pos.ne'))).mul
      differentiable_one_div_Gamma).mul
      (differentiable_completedKroneckerContinuation_of_ne_zero hh Λ hν z w)
  rw [kroneckerContinuation_def, meromorphicContinuation_eq
    (AnalyticOnNhd.meromorphicNFOn fun s _ ↦ hd.analyticAt s) fun s (hs : _ < s.re) ↦ ?_]
  rw [completedKroneckerContinuation_eq_completedKroneckerSeries_of_ne_zero hh Λ hν z w hs,
    pi_cpow_mul_inv_Gamma_mul_completedKroneckerSeries h Λ ν z w
      (lt_of_le_of_lt (by positivity) hs)]

/-- For `ν ≠ 0`, the continuation `K^ν` of the Eisenstein–Kronecker series is entire. In
particular it has no pole at `s = d`. -/
theorem differentiable_kroneckerContinuation_of_ne_zero :
    Differentiable ℂ (kroneckerContinuation h Λ ν z w) := by
  rw [funext (kroneckerContinuation_eq_mul_completedKroneckerContinuation_of_ne_zero hh Λ hν z w)]
  exact ((differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_pos.ne'))).mul
    differentiable_one_div_Gamma).mul
    (differentiable_completedKroneckerContinuation_of_ne_zero hh Λ hν z w)

/-- For `ν ≠ 0`, in the half-plane `Re s > d + |ν| / 2`, the continuation of the
Eisenstein–Kronecker series `K^ν` is the series. -/
private theorem kroneckerContinuation_eq_kroneckerSeries_of_ne_zero {s : ℂ}
    (hs : (Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2 < s.re) :
    kroneckerContinuation h Λ ν z w s = kroneckerSeries h Λ ν z w s := by
  rw [kroneckerContinuation_eq_mul_completedKroneckerContinuation_of_ne_zero hh Λ hν z w,
    completedKroneckerContinuation_eq_completedKroneckerSeries_of_ne_zero hh Λ hν z w hs,
    pi_cpow_mul_inv_Gamma_mul_completedKroneckerSeries h Λ ν z w
      (lt_of_le_of_lt (by positivity) hs)]

/-- For `ν ≠ 0`, the continuations satisfy `M^ν = π^(-s) Γ(s) K^ν` away from the poles
`s ∈ -ℕ` of `Γ`. -/
private theorem completedKroneckerContinuation_eq_mul_of_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    completedKroneckerContinuation h Λ ν z w s =
      (Real.pi : ℂ) ^ (-s) * Gamma s * kroneckerContinuation h Λ ν z w s := by
  have hpi : (Real.pi : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 Real.pi_pos.ne'))
  have hG : Gamma s ≠ 0 := Gamma_ne_zero hs
  rw [kroneckerContinuation_eq_mul_completedKroneckerContinuation_of_ne_zero hh Λ hν z w,
    cpow_neg]
  field_simp

/-- **Trivial zeros of `K^ν`**: for `ν ≠ 0`, the continuation of the Eisenstein–Kronecker series
vanishes at every non-positive integer. In particular `K^ν(0) = 0`. -/
theorem kroneckerContinuation_neg_natCast_of_ne_zero (n : ℕ) :
    kroneckerContinuation h Λ ν z w (-n) = 0 := by
  rw [kroneckerContinuation_eq_mul_completedKroneckerContinuation_of_ne_zero hh Λ hν z w,
    Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_mul]

end NeZero

/-! ### Every multi-index -/

section AllMultiIndices

variable (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ) (z w : ι → ℂ)

/-- On `ℂ⁰` the only lattice vector is the singular point `-z`, so the series vanishes. -/
private theorem kroneckerSeries_of_isEmpty [IsEmpty ι] : kroneckerSeries h Λ ν z w = 0 := by
  funext s
  have hl (l : Λ) : kroneckerTerm h ν z w s l = 0 := by
    rw [Subsingleton.elim (l : ι → ℂ) (-z), kroneckerTerm_neg_self]
  simp [kroneckerSeries_eq_tsum, hl]

private theorem kroneckerContinuation_of_isEmpty [IsEmpty ι] :
    kroneckerContinuation h Λ ν z w = 0 := by
  rw [kroneckerContinuation_def, kroneckerSeries_of_isEmpty, meromorphicContinuation_zero]

private theorem completedKroneckerContinuation_of_isEmpty [IsEmpty ι] :
    completedKroneckerContinuation h Λ ν z w = 0 := by
  have : completedKroneckerSeries h Λ ν z w = 0 := by
    funext s
    simp [completedKroneckerSeries_def, kroneckerSeries_of_isEmpty]
  rw [completedKroneckerContinuation_def, this, meromorphicContinuation_zero]

variable {h} (hh : ∀ i, 0 < h i) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

include hh

/-- **The continuation of the Eisenstein–Kronecker series**: in the half-plane
`Re s > d + |ν| / 2` of absolute convergence, `kroneckerContinuation` is the series `K^ν`. -/
theorem kroneckerContinuation_eq_kroneckerSeries {s : ℂ}
    (hs : (Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2 < s.re) :
    kroneckerContinuation h Λ ν z w s = kroneckerSeries h Λ ν z w s := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [kroneckerContinuation_of_isEmpty, kroneckerSeries_of_isEmpty]
  rcases eq_or_ne ν 0 with rfl | hν
  · exact kroneckerContinuation_zero_eq_kroneckerSeries hh Λ z w (by simpa using hs)
  · exact kroneckerContinuation_eq_kroneckerSeries_of_ne_zero hh Λ hν z w hs

/-- **The continuation of the completed Eisenstein–Kronecker series**: in the half-plane
`Re s > d + |ν| / 2` of absolute convergence, `completedKroneckerContinuation` is the completed
series `M^ν = π^(-s) Γ(s) K^ν`. -/
theorem completedKroneckerContinuation_eq_completedKroneckerSeries {s : ℂ}
    (hs : (Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2 < s.re) :
    completedKroneckerContinuation h Λ ν z w s = completedKroneckerSeries h Λ ν z w s := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [completedKroneckerContinuation_of_isEmpty, completedKroneckerSeries_def,
      kroneckerSeries_of_isEmpty]
  rcases eq_or_ne ν 0 with rfl | hν
  · exact completedKroneckerContinuation_zero_eq_completedKroneckerSeries hh Λ z w
      (by simpa using hs)
  · exact completedKroneckerContinuation_eq_completedKroneckerSeries_of_ne_zero hh Λ hν z w hs

/-- **The functional equation of the completed Eisenstein–Kronecker series**: for every
multi-index `ν` and every `s : ℂ`,

`M^ν(Λ; z, w; d + |ν| - s) = e(⟨w, z⟩) / vol_H Λ · M^ν(Λ*; w, z; s)`,

where `Λ*` is the alternating dual. At the poles (which occur only for `ν = 0`) both sides take
the normal-form value `0`. -/
theorem completedKroneckerContinuation_functional_equation (s : ℂ) :
    completedKroneckerContinuation h Λ ν z w ((Fintype.card ι + ∑ i, ν i : ℕ) - s) =
      cexp (2 * Real.pi * I * (hermitianPairing h w z).im) / metricCovolume h Λ *
        completedKroneckerContinuation h (alternatingDual h Λ) ν w z s := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [completedKroneckerContinuation_of_isEmpty]
  rcases eq_or_ne ν 0 with rfl | hν
  · simpa using completedKroneckerContinuation_zero_functional_equation hh Λ z w s
  · exact completedKroneckerContinuation_functional_equation_of_ne_zero hh Λ hν z w s

/-- **The continuations satisfy `M^ν = π^(-s) Γ(s) K^ν`** away from the poles `s ∈ -ℕ` of `Γ`.
At a pole `s = d` (for `ν = 0` and `w ∈ Λ*`) both sides take the normal-form value `0`. -/
theorem completedKroneckerContinuation_eq_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    completedKroneckerContinuation h Λ ν z w s =
      (Real.pi : ℂ) ^ (-s) * Gamma s * kroneckerContinuation h Λ ν z w s := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [completedKroneckerContinuation_of_isEmpty, kroneckerContinuation_of_isEmpty]
  rcases eq_or_ne ν 0 with rfl | hν
  · exact completedKroneckerContinuation_zero_eq_mul hh Λ z w hs
  · exact completedKroneckerContinuation_eq_mul_of_ne_zero hh Λ hν z w hs

/-- **Regularity of `K^ν`**: the continuation of the Eisenstein–Kronecker series is analytic at
`s` unless `ν = 0`, `s = d` and `w ∈ Λ*`, where it has a simple pole
(`meromorphicOrderAt_kroneckerContinuation_zero_card`). In particular it is analytic at `0`, and
at `d` for `ν ≠ 0`. -/
theorem analyticAt_kroneckerContinuation_iff [Nonempty ι] {s : ℂ} :
    AnalyticAt ℂ (kroneckerContinuation h Λ ν z w) s ↔
      ν ≠ 0 ∨ s ≠ Fintype.card ι ∨ w ∉ alternatingDual h Λ := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [analyticAt_kroneckerContinuation_zero_iff hh Λ z w]
  · simpa [hν] using (differentiable_kroneckerContinuation_of_ne_zero hh Λ hν z w).analyticAt s

/-- **Regularity of `M^ν`**: the continuation of the completed Eisenstein–Kronecker series is
analytic at `s` unless `ν = 0` and either `s = 0` and `z ∈ Λ`, or `s = d` and `w ∈ Λ*`. -/
theorem analyticAt_completedKroneckerContinuation_iff [Nonempty ι] {s : ℂ} :
    AnalyticAt ℂ (completedKroneckerContinuation h Λ ν z w) s ↔
      ν ≠ 0 ∨ (s ≠ 0 ∨ z ∉ Λ) ∧ (s ≠ Fintype.card ι ∨ w ∉ alternatingDual h Λ) := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [analyticAt_completedKroneckerContinuation_zero_iff hh Λ z w]
  · simpa [hν] using
      (differentiable_completedKroneckerContinuation_of_ne_zero hh Λ hν z w).analyticAt s

end AllMultiIndices

end TauCeti.EisensteinKronecker
