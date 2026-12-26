/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Argument.Principle
public import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Meromorphic.Basic

/-!
# The residue of the logarithmic derivative is the meromorphic order

For `f : ℂ → ℂ` meromorphic at `z₀` of order `n = meromorphicOrderAt f z₀`, the residue of the
logarithmic derivative there is exactly that order: `TauCeti.Contour.residue (logDeriv f) z₀ = n`.
This is the residue-form of the argument principle, the identity `Res_{z₀}(f'/f) = ord_{z₀} f`, the
local statement that its contour form (`TauCeti.Contour.argumentPrinciple`) integrates: a zero of
order `k` contributes `+k` and a pole of order `k` contributes `−k`.

The mechanism is the simple-pole splitting of the logarithmic derivative
(`TauCeti.Contour.logDeriv_eventuallyEq_principalPart`): near `z₀` there is `g` analytic and
non-vanishing with `logDeriv f = n · (· − z₀)⁻¹ + logDeriv g` on a punctured neighbourhood. The
analytic tail `logDeriv g` contributes no residue, so only the simple-pole principal part
`n · (· − z₀)⁻¹` survives, whose residue is `n` by
`TauCeti.Contour.residue_const_mul_sub_inv` (the elementary simple-pole residues live in
`TauCeti.Analysis.Contour.Residue.SimplePole`).

## Main results

* `TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt` — `residue (logDeriv f) z₀ = n` when
  `meromorphicOrderAt f z₀ = n`: the residue of `f'/f` is the order of `f` at `z₀`.
* `TauCeti.Contour.residue_logDeriv_mul_eq_meromorphicOrderAt_mul` — weighting `f'/f` by a
  function `G` analytic at `z₀` gives the residue `n · G z₀`.
* `TauCeti.Contour.sum_mul_residue_logDeriv` — summed over a finite `S` with weights vanishing at
  the points of `S` outside `U`, the residues of `f'/f` give the order count: the step from a
  residue theorem for `logDeriv f` to an argument principle.
* `MeromorphicAt.isBigO_logDeriv_sub_order_div` — subtracting `n / (z - z₀)` leaves a bounded
  remainder near `z₀`, for every finite integer order `n`.

## Provenance

The simple-pole splitting `logDeriv_eventuallyEq_principalPart` and the residue API are adapted from
the AINTLIB `LeanModularForms` project (the argument-principle and residue material of
`ForMathlib/GeneralizedResidueTheory/Residue.lean` and
`.../Residue/GeneralizedTheoremBase.lean`, where the residue theorem is applied to `logDeriv f`),
here specialised to Mathlib's `meromorphicOrderAt` API.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
-/

public section

open Asymptotics Filter Topology Complex

namespace TauCeti.Contour

/-- **The residue of the logarithmic derivative is the meromorphic order.** If `f` is meromorphic at
`z₀` of order `n` (`meromorphicOrderAt f z₀ = n`), then `residue (logDeriv f) z₀ = n`: the residue
of `f'/f` counts the order of `f` at `z₀` — positive at a zero, negative at a pole. This is the
local, residue-form of the argument principle `TauCeti.Contour.argumentPrinciple`, the identity
`Res_{z₀}(f'/f) = ord_{z₀} f`. -/
theorem residue_logDeriv_eq_meromorphicOrderAt {f : ℂ → ℂ} {z₀ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f z₀) (hn : meromorphicOrderAt f z₀ = (n : WithTop ℤ)) :
    residue (logDeriv f) z₀ = (n : ℂ) := by
  -- Near `z₀`, `logDeriv f` splits into its simple-pole principal part `n · (· − z₀)⁻¹` plus the
  -- analytic tail `logDeriv g` (with `g` the analytic non-vanishing local factor of `f`).
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := logDeriv_eventuallyEq_principalPart hf hn
  have hlogg_an : AnalyticAt ℂ (logDeriv g) z₀ := hg_an.logDeriv hg_ne
  have hA : MeromorphicAt (fun z => (n : ℂ) * (z - z₀)⁻¹) z₀ :=
    analyticAt_const.meromorphicAt.mul (meromorphicAt_sub_inv z₀)
  have hB : MeromorphicAt (logDeriv g) z₀ := hlogg_an.meromorphicAt
  -- The residue only sees the germ, so pass to the split form and add residues. The `show`
  -- unfolds `Pi.add`, putting the pointwise sum into the function-sum form expected by
  -- `residue_add`.
  rw [residue_congr_nhdsNE hgerm,
    show (fun z => (n : ℂ) * (z - z₀)⁻¹ + logDeriv g z)
        = (fun z => (n : ℂ) * (z - z₀)⁻¹) + logDeriv g from rfl,
    residue_add hA.eventually_differentiableAt hB.eventually_differentiableAt,
    residue_const_mul_sub_inv,
    residue_eq_zero_of_analyticAt hlogg_an, add_zero]

/-- **Weighting the logarithmic derivative by an analytic function.** If `f` is meromorphic at `z₀`
of order `n` and `G` is analytic at `z₀`, then the residue of `(f'/f) G` at `z₀` is `n · G z₀`. -/
theorem residue_logDeriv_mul_eq_meromorphicOrderAt_mul {f G : ℂ → ℂ} {z₀ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f z₀) (hn : meromorphicOrderAt f z₀ = (n : WithTop ℤ))
    (hG : AnalyticAt ℂ G z₀) :
    residue (fun z ↦ logDeriv f z * G z) z₀ = n * G z₀ := by
  rw [residue_mul_of_neg_one_le hf.logDeriv (neg_one_le_meromorphicOrderAt_logDeriv hf) hG,
    residue_logDeriv_eq_meromorphicOrderAt hf hn]

/-- **The residues of the logarithmic derivative count the orders.** Let `f` be meromorphic of
order `ord s` at each point `s` of a finite `S` lying in `U`, and let the weights `w` vanish at the
points of `S` outside `U`. Then

`∑_{s ∈ S} w s · Res_s (f'/f) = ∑_{s ∈ S} w s · ord s`.

With the winding numbers of a curve or a cycle null-homologous in `U` as the weights, this turns
the residue sum of a residue theorem for `logDeriv f` into the order count of the argument
principle. -/
theorem sum_mul_residue_logDeriv {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {ord : ℂ → ℤ}
    {w : ℂ → ℂ} (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hw : ∀ s ∈ S, s ∉ U → w s = 0) :
    ∑ s ∈ S, w s * residue (logDeriv f) s = ∑ s ∈ S, w s * (ord s : ℂ) :=
  Finset.sum_congr rfl fun s hs ↦ by
    by_cases hsU : s ∈ U
    · rw [residue_logDeriv_eq_meromorphicOrderAt (hmero s hs hsU) (hord s hs hsU)]
    · rw [hw s hs hsU, zero_mul, zero_mul]

end TauCeti.Contour

open TauCeti.Contour in
/-- For a meromorphic function of finite integer order, its logarithmic derivative differs from
the corresponding simple principal part by a bounded term on a punctured neighbourhood.
Positive, negative and zero orders of the original function are all allowed. -/
theorem MeromorphicAt.isBigO_logDeriv_sub_order_div {f : ℂ → ℂ} {z₀ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f z₀) (horder : meromorphicOrderAt f z₀ = (n : WithTop ℤ)) :
    (_root_.logDeriv f - fun z ↦ (n : ℂ) / (z - z₀)) =O[𝓝[≠] z₀] (1 : ℂ → ℂ) := by
  simpa only [residue_logDeriv_eq_meromorphicOrderAt hf horder, smul_eq_mul, div_eq_mul_inv,
    mul_comm] using
    hf.logDeriv.isBigO_sub_inv_smul_residue (neg_one_le_meromorphicOrderAt_logDeriv hf)

end
