/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary.VanishingMeanOscillation
public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Existence
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Fredholm.MethodOfContinuity
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.WeakLimit
import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Compactness
import TauCeti.Analysis.PDE.Regularity.Hessian.WeakLimit
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.Reflexive
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Exponent

/-!
# The `W^{2,p}` Dirichlet problem for coefficients of vanishing mean oscillation

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`), and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

have principal coefficients `A` that are bounded and of vanishing mean oscillation on `ℝ^{n+1}` and
uniformly elliptic on a neighbourhood of `closure Ω`, neither symmetric nor continuous in general,
and lower-order coefficients `b`, `c` that are bounded and measurable with `c ≤ 0`. For every
exponent `1 < p < ∞` this file proves:

* **Unique solvability** (in the `TauCeti.PDE` namespace,
  `existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO`):
  for every `f ∈ Lᵖ(Ω)` the problem `L u = f` almost everywhere in `Ω`, `u ∈ W^{1,p}_0(Ω)`, has
  exactly one solution `u ∈ W^{2,p}(Ω)`.
* **The a priori estimate** (in the `TauCeti.PDE` namespace,
  `exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO`): every
  `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` satisfies `‖u‖_{W^{2,p}(Ω)} ≤ C ‖L u‖_{Lᵖ(Ω)}`.
* **The a priori estimate uniformly in the VMO modulus** (in the `TauCeti.PDE` namespace,
  `exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_forall_vmoModulus_le`): for
  `b = 0` and a modulus `η` with `η(r) → 0` as `r → 0⁺`, one constant `C` gives
  `‖u‖_{W^{2,p}(Ω)} ≤ C ‖L u‖_{Lᵖ(Ω)}` for all coefficient fields `A` with ellipticity constant
  `λ`, bound `Λ` and VMO modulus `η_A ≤ η`, and all `c ≤ 0` with `|c| ≤ κ`.
* **For `p ≥ n + 1`, at a single radius** (in the `TauCeti.PDE` namespace,
  `exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_vmoModulus_le`): there is a
  threshold `δ > 0` such that for every radius `r₀ > 0` one constant `C` gives the same estimate
  for all such `A` with `η_A(r₀) ≤ δ`.

This is Chiarenza–Frasca–Longo's Theorem 4.4, for nonsymmetric coefficients with lower-order terms
and in every dimension; for continuous `A` it is Gilbarg–Trudinger's Lemma 9.17 and Theorem 9.15
(`TauCeti.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq`,
`TauCeti.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq`).

## The argument

* **Large exponents.** For `n + 1 < p`, Morrey's embedding makes a solution `u` of `L u = 0`
  continuous on `closure Ω` and `C¹` in `Ω`, vanishing on `∂Ω`, and the Aleksandrov–Bakelman–Pucci
  maximum principle with a drift (in the `TauCeti` namespace,
  `eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_uniformlyElliptic`)
  gives `u = 0`. The global estimate `‖u‖ ≤ C (‖L u‖ + ‖u‖_{Lᵖ})`
  (`TauCeti.PDE.exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph`), Rellich–Kondrachov on the
  Lipschitz domain `Ω` and uniqueness remove `‖u‖_{Lᵖ}` by Peetre's argument
  (`TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator`). Along
  `L_t = (1 - t) Δ + t L`, `t ∈ [0, 1]`, the coefficients `(1 - t) I + t A`, `t b`, `t c` are of
  the same kind, so each `L_t` is bounded below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. The Laplacian is
  onto `Lᵖ(Ω)` from that space (in the `TauCeti` namespace,
  `exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary`),
  and the method of continuity
  (`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`) passes
  this to `L`.
* **Every exponent.** For `p ≤ n + 1` a solution of `L u = 0` need not be continuous, so the
  maximum principle does not apply, and uniqueness comes from solvability at a large exponent
  instead. Each `L_t` still satisfies the global estimate with the compact error `‖u‖_{Lᵖ}`. A
  simple function `g` lies in `L^q(Ω)` for `q = max p (n + 2)`, so `L_t u = g` has a solution in
  `W^{2,q}(Ω) ∩ W^{1,q}_0(Ω)` by the first step, which lies in `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` since
  `Ω` has finite measure (`TauCeti.Wkp.ofExponentLEL`). The simple functions are dense in
  `Lᵖ(Ω)`, and the Laplacian is injective on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` (in the `TauCeti`
  namespace, `eq_zero_of_trace_iteratedGradient_eq_zero_of_hasC11GraphBoundary`), so the method
  of continuity for estimates with a compact error
  (`ContinuousLinearMap.existsUnique_mem_apply_eq_of_compact_estimate_lineMap`) makes `L` bijective:
  each `L_t` is onto, hence Fredholm, and its index `dim ker L_t` is constant along the segment,
  equal to that of the injective Laplacian.
* **Uniformity in the coefficients.** Peetre's argument gives a constant for one field `A` at a
  time. For `p ≥ n + 1` the compact error `‖u‖_{Lᵖ}` is instead removed quantitatively: by Morrey's
  embedding `u` is continuous on `closure Ω` and zero on `∂Ω`, and the Aleksandrov–Bakelman–Pucci
  estimate bounds `sup |u|`, hence `‖u‖_{Lᵖ}`, by `C ‖L u‖_{Lᵖ}` with `C` depending only on `Ω`,
  `p` and `λ` (in the `TauCeti` namespace,
  `exists_norm_value_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_isLipschitzDomain`). With
  the estimate `‖u‖ ≤ C (‖L u‖ + ‖u‖_{Lᵖ})`, uniform in the VMO modulus
  (`TauCeti.PDE.exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`), this gives the
  estimate uniform in the VMO modulus.
* **Uniformity for every exponent.** For `p < n + 1` the compact error is removed by compactness
  in the coefficients. If the estimate failed for a modulus `η`, there would be fields `Aₖ`,
  zero-order coefficients `cₖ` and solutions `vₖ` with `‖vₖ‖_{W^{2,p}(Ω)} = 1` and data
  `fₖ → 0` in `Lᵖ(Ω)`. Along a subsequence, `Aₖ → A₀` almost everywhere for a field `A₀` of the
  same class (`TauCeti.PDE.exists_memVMO_and_subseq_tendsto_ae_of_vmoModulus_le`), `cₖ → c`
  weak-* in `L^∞(Ω)` with `-κ ≤ c ≤ 0`
  (`MeasureTheory.Lp.exists_strictMono_tendsto_integral_mul_of_eLpNorm_le`), and `vₖ → v`
  weakly in `W^{2,p}(Ω)`, which is reflexive, and in `Lᵖ(Ω)` by Rellich–Kondrachov. Moving
  `cₖ vₖ` to the right, the equation passes to the limit
  (`TauCeti.ae_traceCLM_comp_iteratedGradient_eq_of_tendsto_toWeakSpace`), so `v` solves the
  homogeneous problem with coefficients `A₀`, `c` and is `0` by uniqueness. Then `‖vₖ‖_{Lᵖ} → 0`,
  contradicting `1 = ‖vₖ‖ ≤ C (‖fₖ‖ + ‖vₖ‖_{Lᵖ})`.

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853, Theorem 4.4.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity), Theorem 9.1 (the Aleksandrov–Bakelman–Pucci estimate),
  Theorem 9.15 and Lemma 9.17.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Filter Module
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace PDE

open Wkp

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The coefficients `(1 - t) I + t A`, `t b` and `t c` of `(1 - t) Δ + t L`, `t ∈ [0, 1]`, satisfy
the hypotheses on `A`, `b` and `c`, with the bounds `max 1 Λ` and `min 1 λ` on the principal
part. -/
private theorem lineMap_coefficients {Omega : Opens E} {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E} {lam : ℝ}
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MemVMO (fun x => (1 - t) • ContinuousLinearMap.id ℝ E + t • A x) volume ∧
      (∀ y, ‖(1 - t) • ContinuousLinearMap.id ℝ E + t • A y‖ ≤ max 1 Λ) ∧
      (∀ y ∈ W, ∀ ξ,
        min 1 lam * ‖ξ‖ ^ 2 ≤ ⟪((1 - t) • ContinuousLinearMap.id ℝ E + t • A y) ξ, ξ⟫_ℝ) ∧
      AEStronglyMeasurable (fun x => t • b x) (volume.restrict (Omega : Set E)) ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖t • b x‖ ≤ β) ∧
      AEStronglyMeasurable (fun x => t * c₀ x) (volume.restrict (Omega : Set E)) ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set E), |t * c₀ x| ≤ κ) ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E), t * c₀ x ≤ 0 :=
  ⟨(memVMO_const _).add (hA.const_smul t),
    fun y => by simpa using ContinuousLinearMap.norm_one_sub_smul_id_add_smul_le (hAΛ y) ht,
    fun y hy => ContinuousLinearMap.min_one_mul_norm_sq_le_inner_one_sub_smul_id_add_smul_apply
      (hell y hy) ht,
    hb.const_smul t,
    hbβ.mono fun x hx => by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg (b x), ht.2],
    hc.const_mul t,
    hcκ.mono fun x hx => abs_mul_le_of_abs_le_one ((abs_of_nonneg ht.1).trans_le ht.2) hx,
    hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos ht.1 hx⟩

/-- On a bounded open set with `C^{1,1}` graph boundary, which is a Lipschitz domain, the
inclusion `W^{2,p}(Ω) → Lᵖ(Ω)` is compact (Rellich–Kondrachov). -/
private theorem isCompactOperator_valueL_of_hasC11GraphBoundary {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary) :
    IsCompactOperator (Wkp.valueL (mu := volume) (Omega := Omega) (p := p) 2) :=
  isCompactOperator_valueL_of_isCompactOperator_lowerOrderL
    (isCompactOperator_lowerOrderL_of_isCompactOperator_w1pValue
      (W1p.isCompactOperator_value_of_isLipschitzDomain (mu := volume) (p := p)
        (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin) hΩ) 1)

/-- The Laplacian `T₀ u = tr D²u` and the operator `T₁ u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u` as
continuous linear maps `W^{2,p}(Ω) → Lᵖ(Ω)`, the endpoints of the segment along which the method
of continuity runs. -/
private theorem exists_laplacian_and_traceCLM_comp_add_inner_add_mul {Omega : Opens E}
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {b : E → E}
    {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ T₀ T₁ : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E)),
      (∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
        T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x)) ∧
      ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
        T₁ u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x := by
  obtain ⟨T₀, hT₀⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (μ := volume) (Omega := Omega) (A := fun _ => ContinuousLinearMap.id ℝ E) (Λ := 1)
    aestronglyMeasurable_const (ae_of_all _ fun _ => ContinuousLinearMap.norm_id_le) (b := 0)
    (β := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) (c := 0) (γ := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
  obtain ⟨T₁, hT₁⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  exact ⟨T₀, T₁, fun u => (hT₀ u).mono fun x hx => by simpa using hx, hT₁⟩

/-- Peetre's argument for the Dirichlet problem with VMO coefficients: uniqueness of solutions in
`W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` turns the global estimate with an `Lᵖ` error into the a priori estimate
`‖u‖ ≤ C ‖L u‖`. -/
private theorem exists_norm_le_of_memVMO_of_eq_zero (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (huniq : ∀ u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = 0) → u = 0) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨T, hTae⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  -- Theorem 9.14 for VMO coefficients.
  obtain ⟨D, hD⟩ := exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph hp hp_top hΩ hbdry hA
    hAΛ hW hΩW hlam hell hb hbβ hc hcκ
  -- `T` is injective on zero boundary values, hence bounded below there.
  obtain ⟨κ', hκ', hκb⟩ := exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator
    (isCompactOperator_valueL_of_hasC11GraphBoundary hΩ hbdry) T
    (fun u hu0 => hD u (T u) hu0 ((eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u _).1 rfl))
    (fun u hu0 hTu => huniq u hu0 (by
      filter_upwards [(eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u 0).1 hTu,
        Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))] with x h1 h2
      exact h1.trans h2))
  refine ⟨κ'⁻¹, fun u f hu0 heq => ?_⟩
  have h := hκb u hu0
  rw [(eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u f).2 heq] at h
  rw [inv_mul_eq_div, le_div_iff₀ hκ']
  linarith

/-- The a priori estimate for the Dirichlet problem with VMO coefficients for `n + 1 < p`, where
the Aleksandrov–Bakelman–Pucci maximum principle gives uniqueness. -/
private theorem exists_norm_le_of_memVMO_of_lt (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p)
    (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖ := by
  have hL : (Omega : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hell' : ∀ᵐ x ∂volume.restrict (Omega : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ :=
    (ae_restrict_mem Omega.isOpen.measurableSet).mono fun y hy =>
      hell y (hΩW (subset_closure hy))
  exact exists_norm_le_of_memVMO_of_eq_zero ((Nat.one_le_cast.2 (Nat.le_add_left 1 n)).trans_lt hpn)
    hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ hc hcκ fun u hu0 heq =>
      eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_uniformlyElliptic
        (by rwa [finrank_euclideanSpace_fin]) hp_top hΩ hL hlam hell' hbβ hc0 hu0 heq

/-- The Dirichlet problem in `W^{2,p}` for VMO coefficients for `n + 1 < p`, by the method of
continuity from the Laplacian: if `T₀` and `T₁` realize `Δ` and `L` on `W^{2,p}(Ω)`, each
`(1 - t) T₀ + t T₁`, the operator with coefficients `(1 - t) I + t A`, `t b` and `t c`, is bounded
below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. -/
private theorem existsUnique_of_memVMO_of_lt (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp_top : p ≠ ⊤)
    {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    (f : Lp ℝ p (volume.restrict (Omega : Set E))) :
    ∃! u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x := by
  have hp : 1 < p := (Nat.one_le_cast.2 (Nat.le_add_left 1 n)).trans_lt hpn
  -- The operators `T₀ = Δ` and `T₁ = L` on `W^{2,p}(Ω)`.
  obtain ⟨T₀, T₁, hT₀', hT₁⟩ :=
    exists_laplacian_and_traceCLM_comp_add_inner_add_mul (p := p) hA hAΛ hb hbβ hc hcκ
  -- Each `(1 - t) T₀ + t T₁` is bounded below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, and the Laplacian
  -- `T₀` is onto from it, so by the method of continuity `T₁` is bijective from it.
  refine (existsUnique_congr fun u => and_congr_right fun _ =>
    eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ u f).1
    (existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap (T₀ := T₀)
      (fun t ht => ?_) (fun g => ?_) f)
  · obtain ⟨hAt, hAtΛ, hellt, hbt, hbtβ, hct, hctκ, hct0⟩ :=
      lineMap_coefficients hA hAΛ hell hb hbβ hc hcκ hc0 ht
    obtain ⟨C, hC⟩ := exists_norm_le_of_memVMO_of_lt hpn hp_top hΩ hbdry hAt hAtΛ hW hΩW
      (lt_min one_pos hlam) hellt hbt hbtβ hct hctκ hct0
    exact ⟨C, fun u hu0 => hC u _ hu0
      (ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply hT₀' hT₁ t u)⟩
  obtain ⟨u, hu0, hu⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary
      hp hp_top hΩ hbdry g
  refine ⟨u, hu0, Lp.ext ?_⟩
  filter_upwards [hT₀' u, hu] with x h₁ h₂
  rw [h₁, h₂]

/-- Along the segment from the Laplacian `T₀` to `T₁ u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`, each
`(1 - t) T₀ + t T₁` satisfies the global estimate with the compact error `‖u‖_{Lᵖ}` on
`W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, as the operator with coefficients `(1 - t) I + t A`, `t b` and
`t c`. -/
private theorem exists_norm_le_mul_norm_lineMap_apply_add_norm_valueL (hp : 1 < p)
    (hp_top : p ≠ ⊤)
    {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    {T₀ T₁ : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x))
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ D : ℝ, ∀ u ∈ firstOrderW1p0Submodule volume Omega p 1,
      ‖u‖ ≤ D * (‖AffineMap.lineMap T₀ T₁ t u‖ + ‖valueL 2 u‖) := by
  obtain ⟨hAt, hAtΛ, hellt, hbt, hbtβ, hct, hctκ, -⟩ :=
    lineMap_coefficients hA hAΛ hell hb hbβ hc hcκ hc0 ht
  obtain ⟨D, hD⟩ := exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph hp hp_top hΩ hbdry
    hAt hAtΛ hW hΩW (lt_min one_pos hlam) hellt hbt hbtβ hct hctκ
  refine ⟨D, fun u hu0 => ?_⟩
  rw [valueL_apply]
  exact hD u _ (mem_firstOrderW1p0Submodule.1 hu0)
    (ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply hT₀ hT₁ t u)

/-- Along the segment from the Laplacian `T₀` to `T₁ u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`, each
`(1 - t) T₀ + t T₁` maps `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` onto the simple functions: such a datum lies in
`L^q(Ω)` for an exponent `q ≥ p` above `n + 1`, where the problem is solvable, and lowering the
exponent of the solution from `q` to `p` keeps its boundary values and its derivatives. -/
private theorem exists_mem_firstOrderW1p0Submodule_lineMap_apply_eq_of_mem_simpleFunc
    (hp_top : p ≠ ⊤)
    {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    {T₀ T₁ : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x))
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {g : Lp ℝ p (volume.restrict (Omega : Set E))}
    (hg : g ∈ Lp.simpleFunc ℝ p (volume.restrict (Omega : Set E))) :
    ∃ u ∈ firstOrderW1p0Submodule volume Omega p 1, AffineMap.lineMap T₀ T₁ t u = g := by
  obtain ⟨hAt, hAtΛ, hellt, hbt, hbtβ, hct, hctκ, hct0⟩ :=
    lineMap_coefficients hA hAΛ hell hb hbβ hc hcκ hc0 ht
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- The exponent `q = max p (n + 2)`.
  set q : ℝ≥0∞ := max p ((n + 2 : ℕ) : ℝ≥0∞)
  have : Fact (1 ≤ q) := ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans (le_max_left _ _)⟩
  have hpq : p ≤ q := le_max_left _ _
  have hgq : MemLp g q (volume.restrict (Omega : Set E)) :=
    ((SimpleFunc.memLp_top _ _).ae_eq
      (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨g, hg⟩)).mono_exponent le_top
  obtain ⟨u, ⟨hu0, hu⟩, -⟩ := existsUnique_of_memVMO_of_lt
    ((Nat.cast_lt.2 (Nat.lt_succ_self (n + 1))).trans_le (le_max_right _ _))
    (max_ne_top hp_top (ENNReal.natCast_ne_top _)) hΩ hbdry hAt hAtΛ hW hΩW
    (lt_min one_pos hlam) hellt hbt hbtβ hct hctκ hct0 (hgq.toLp g)
  -- Lower the exponent of the solution from `q` to `p`.
  set v := ofExponentLEL hpq 2 u
  have hv0 : firstOrder 1 v ∈ w1p0Submodule volume Omega p :=
    firstOrder_mem_w1p0Submodule_of_value_ae_eq (W1p.ofExponentLE_mem_w1p0Submodule hpq hu0) (by
      rw [W1p.coeFn_value_ofExponentLE, value_firstOrder]
      exact (value_ofExponentLEL_ae hpq 2 u).symm)
  have hgrad : ⇑(iteratedGradient 0 (lowerOrder 1 v)) =ᵐ[volume.restrict (Omega : Set E)]
      iteratedGradient 0 (lowerOrder 1 u) := by
    rw [lowerOrder_ofExponentLEL]
    exact iteratedGradient_ofExponentLEL_ae hpq 0 _
  refine ⟨v, mem_firstOrderW1p0Submodule.2 hv0, Lp.ext ?_⟩
  filter_upwards [ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply hT₀ hT₁ t v,
    iteratedGradient_ofExponentLEL_ae hpq 1 u, hgrad, value_ofExponentLEL_ae hpq 2 u, hu,
    hgq.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [← h₁, h₂, h₃, h₄, h₅, h₆]

/-- **The Dirichlet problem in `W^{2,p}` for VMO coefficients** (Chiarenza–Frasca–Longo,
Theorem 4.4). Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`), and let `1 < p < ∞`. Let `A` be a field of endomorphisms of
`ℝ^{n+1}` of vanishing mean oscillation, neither symmetric nor continuous in general, bounded by
`Λ` and elliptic with constant `λ > 0` on an open set `W` containing `closure Ω`; let `b` and `c`
be measurable and bounded on `Ω`, with `c ≤ 0`. Then for every `f ∈ Lᵖ(Ω)` there is exactly one
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω`.
Its norm is bounded by a multiple of `‖f‖`
(`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO`). -/
theorem existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    (f : Lp ℝ p (volume.restrict (Omega : Set E))) :
    ∃! u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x := by
  -- The operators `T₀ = Δ` and `T₁ = L` on `W^{2,p}(Ω)`.
  obtain ⟨T₀, T₁, hT₀', hT₁⟩ :=
    exists_laplacian_and_traceCLM_comp_add_inner_add_mul (p := p) hA hAΛ hb hbβ hc hcκ
  -- The Laplacian `T₀` is injective on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`.
  have hinj : ∀ u ∈ firstOrderW1p0Submodule volume Omega p 1, T₀ u = 0 → u = 0 := by
    intro u hu0 hu
    refine eq_zero_of_trace_iteratedGradient_eq_zero_of_hasC11GraphBoundary hp hp_top hΩ hbdry
      (mem_firstOrderW1p0Submodule.1 hu0) ?_
    filter_upwards [hT₀' u, Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))] with x h₁ h₂
    rw [← h₁, hu, h₂, Pi.zero_apply]
  -- By the method of continuity for estimates with a compact error, `T₁` is bijective.
  obtain ⟨u, ⟨hu0, hu⟩, huniq⟩ :=
    ContinuousLinearMap.existsUnique_mem_apply_eq_of_compact_estimate_lineMap
      (firstOrderW1p0Submodule volume Omega p 1)
      (isCompactOperator_valueL_of_hasC11GraphBoundary hΩ hbdry)
      (fun t ht => exists_norm_le_mul_norm_lineMap_apply_add_norm_valueL hp hp_top hΩ hbdry hA hAΛ
        hW hΩW hlam hell hb hbβ hc hcκ hc0 hT₀' hT₁ ht)
      (Lp.simpleFunc.dense hp_top)
      (fun t ht g hg => exists_mem_firstOrderW1p0Submodule_lineMap_apply_eq_of_mem_simpleFunc hp_top
        hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ hc hcκ hc0 hT₀' hT₁ ht hg) hinj f
  refine ⟨u, ⟨mem_firstOrderW1p0Submodule.1 hu0,
    (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ u f).1 hu⟩, fun v ⟨hv0, hv⟩ => ?_⟩
  exact huniq v ⟨mem_firstOrderW1p0Submodule.2 hv0,
    (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ v f).2 hv⟩

/-- **The a priori estimate for the Dirichlet problem with VMO coefficients**
(Chiarenza–Frasca–Longo, Theorem 4.4; Gilbarg–Trudinger, Lemma 9.17, for continuous coefficients).
Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary, and let `1 < p < ∞`. Let
`A` be bounded by `Λ` and of vanishing mean oscillation on all of `ℝ^{n+1}`, and elliptic with
constant `λ > 0` on an open set `W ⊇ closure Ω`; let `b` and `c` be measurable and bounded on `Ω`,
with `c ≤ 0`. Then there is `C` such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies
`‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`. -/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨T, hTae⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  refine exists_norm_le_of_memVMO_of_eq_zero hp hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ hc
    hcκ fun u hu0 heq => ?_
  -- `u` and `0` both solve the problem with datum `0`.
  refine (existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO
    hp hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ hc hcκ hc0 0).unique
    ⟨hu0, ?_⟩
    ⟨by rw [← firstOrderL_apply, map_zero]; exact zero_mem _,
      (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae 0 0).1 (map_zero T)⟩
  filter_upwards [heq, Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))] with x h₁ h₂
  rw [h₁, h₂, Pi.zero_apply]

/-- **The a priori estimate for the Dirichlet problem, uniformly in the VMO modulus, for
`p ≥ n + 1`** (Chiarenza–Frasca–Longo, Theorem 4.4). Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with
`C^{1,1}` graph boundary, let `W` be an open set containing the closure of `Ω`, let
`n + 1 ≤ p < ∞` with `1 < p`, and fix `λ > 0` and bounds `Λ`, `κ`. There is a threshold `δ > 0`
such that for every radius `r₀ > 0` there is a constant `C` with the following property. Let `A`
be a measurable field of endomorphisms of `ℝ^{n+1}`, neither symmetric nor continuous in general,
bounded by `Λ` on `ℝ^{n+1}` and elliptic with constant `λ` on `W`, whose VMO modulus satisfies
`η_A(r₀) ≤ δ`, and let `c` be measurable with `|c| ≤ κ` and `c ≤ 0` almost everywhere on `Ω`. Then
every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving `tr (A ∘ D²u) + c u = f ∈ Lᵖ(Ω)` almost everywhere
on `Ω` satisfies

`‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`.

The threshold depends only on `Ω`, `W`, `p`, `λ`, `Λ` and `κ`, and the constant only on these and
`r₀`: one constant serves for all coefficient fields sharing a VMO modulus, which is how the
constant of Chiarenza–Frasca–Longo depends on the coefficients. For a single field of vanishing
mean oscillation and every `1 < p < ∞`, with a drift, see
`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO`. -/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (Λ : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {c₀ : E → ℝ}, AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x) →
        ‖u‖ ≤ C * ‖f‖ := by
  -- The a priori estimate with the compact error `‖u‖_{Lᵖ}`, uniformly in the VMO modulus.
  obtain ⟨δ, hδ, hunif⟩ := exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp
    hp_top hΩ hbdry hW hΩW Λ hlam 0 κ
  -- The Aleksandrov–Bakelman–Pucci bound `‖u‖_{Lᵖ} ≤ D ‖f‖_{Lᵖ}`, uniformly in the coefficients.
  obtain ⟨D, hD⟩ :=
    exists_norm_value_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_isLipschitzDomain hp_top
      (by rwa [finrank_euclideanSpace_fin])
      (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin) hΩ hlam
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨max C 0 * (1 + D), fun {A} hAm hAΛ hell hη {c₀} hc hcκ hc0 u f hu0 heq => ?_⟩
  have hu := hC hAm hAΛ hell hη (b := 0) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp) hc hcκ u f hu0
    (heq.mono fun x hx => by rwa [Pi.zero_apply, inner_zero_left, add_zero])
  have hv := hD ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx =>
    hell x (hΩW (subset_closure hx))) hc0 u f hu0 heq
  calc ‖u‖ ≤ max C 0 * (‖f‖ + ‖value 2 u‖) :=
        hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    _ ≤ max C 0 * (‖f‖ + D * ‖f‖) := by gcongr
    _ = max C 0 * (1 + D) * ‖f‖ := by ring

/-- On a finite measure space, if `cₖ` is bounded by `κ` and converges weak-* to `H` in `L^∞`, and
`gₖ → g` in `Lᵖ`, then `∫_S cₖ gₖ → ∫_S H g` on every measurable set `S`. -/
private theorem tendsto_setIntegral_mul_of_tendsto {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {c : ℕ → α → ℝ} {κ : ℝ}
    (hc : ∀ k, AEStronglyMeasurable (c k) μ) (hcκ : ∀ k, ∀ᵐ x ∂μ, |c k x| ≤ κ) {H : α → ℝ}
    (hlim : ∀ ψ : Lp ℝ 1 μ, Tendsto (fun k => ∫ x, c k x * ψ x ∂μ) atTop
      (𝓝 (∫ x, H x * ψ x ∂μ)))
    {g : ℕ → Lp ℝ p μ} {g₀ : Lp ℝ p μ} (hg : Tendsto g atTop (𝓝 g₀)) {S : Set α}
    (hS : MeasurableSet S) :
    Tendsto (fun k => ∫ x in S, c k x * g k x ∂μ) atTop (𝓝 (∫ x in S, H x * g₀ x ∂μ)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hind (a : α → ℝ) (b : α → ℝ) :
      ∫ x in S, a x * b x ∂μ = ∫ x, a x * S.indicator b x ∂μ := by
    rw [← integral_indicator hS]
    congr 1
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  simp only [hind]
  have hmem (h : Lp ℝ p μ) : MemLp (S.indicator h) 1 μ :=
    ((Lp.memLp h).indicator hS.nullMeasurableSet).mono_exponent hp1
  refine Lp.tendsto_integral_mul_of_tendsto_eLpNorm_sub (p := ∞) (C := κ.toNNReal)
    (fun k => (eLpNorm_le_of_ae_bound (hc k) ((hcκ k).mono fun x hx => by
      rwa [Real.norm_eq_abs])).trans (by simp)) hlim (fun k => hmem (g k)) (hmem g₀) ?_
  -- `‖𝟙_S (gₖ - g₀)‖₁ ≤ ‖gₖ - g₀‖₁ → 0`, as `gₖ → g₀` in `L¹`.
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    (((Lp.ofExponentLEL ℝ ℝ hp1 (ν := μ)).continuous.tendsto g₀).comp hg)
  simp only [Function.comp_apply, Lp.coeFn_ofExponentLEL] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
    fun k => ?_
  rw [← indicator_sub']
  exact eLpNorm_indicator_le _ hS.nullMeasurableSet

/-- The limit equation of the compactness argument. Let `wₖ → u₀` weakly in `W^{2,p}(Ω)` with
`wₖ → u₀` in `Lᵖ(Ω)`, let `Aₖ → A₀` almost everywhere with a common bound, let `cₖ` be bounded by
`κ` and converge weak-* in `L^∞(Ω)` to `H`, and let `tr (Aₖ ∘ D²wₖ) + cₖ wₖ = fₖ` with `fₖ → 0` in
`Lᵖ(Ω)`. Then `tr (A₀ ∘ D²u₀) + H u₀ = 0` almost everywhere on `Ω`. -/
private theorem ae_traceCLM_comp_add_mul_eq_zero_of_tendsto (hp : 1 < p) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) {w : ℕ → Wkp volume Omega p 2}
    {u₀ : Wkp volume Omega p 2}
    (hw : Tendsto (fun k => toWeakSpace ℝ _ (w k)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (hwv : Tendsto (fun k => value 2 (w k)) atTop (𝓝 (value 2 u₀)))
    {A : ℕ → E → E →L[ℝ] E} {A₀ : E → E →L[ℝ] E}
    (hA : ∀ k, AEStronglyMeasurable (A k) (volume.restrict (Omega : Set E))) {Λ : ℝ}
    (hAΛ : ∀ k, ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖A k x‖ ≤ Λ)
    (hAlim : ∀ᵐ x ∂volume.restrict (Omega : Set E), Tendsto (fun k => A k x) atTop (𝓝 (A₀ x)))
    {c : ℕ → E → ℝ} {κ : ℝ} (hc : ∀ k, AEStronglyMeasurable (c k) (volume.restrict (Omega : Set E)))
    (hcκ : ∀ k, ∀ᵐ x ∂volume.restrict (Omega : Set E), |c k x| ≤ κ) {H : E → ℝ}
    (hH : AEStronglyMeasurable H (volume.restrict (Omega : Set E)))
    (hHκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |H x| ≤ κ)
    (hlim : ∀ ψ : Lp ℝ 1 (volume.restrict (Omega : Set E)),
      Tendsto (fun k => ∫ x, c k x * ψ x ∂volume.restrict (Omega : Set E)) atTop
        (𝓝 (∫ x, H x * ψ x ∂volume.restrict (Omega : Set E))))
    {f : ℕ → Lp ℝ p (volume.restrict (Omega : Set E))} (hf : Tendsto f atTop (𝓝 0))
    (heq : ∀ k, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A k x ∘L iteratedGradient 1 (w k) x) + c k x * value 2 (w k) x = f k x) :
    ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A₀ x ∘L iteratedGradient 1 u₀ x) + H x * value 2 u₀ x = 0 := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hint {a : E → ℝ} (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set E)))
      (haκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |a x| ≤ κ)
      (v : Lp ℝ p (volume.restrict (Omega : Set E))) :
      Integrable (fun x => a x * v x) (volume.restrict (Omega : Set E)) :=
    ((Lp.memLp v).integrable hp1).bdd_mul ha (haκ.mono fun x hx => by rwa [Real.norm_eq_abs])
  have heq' (k : ℕ) : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A k x ∘L iteratedGradient 1 (w k) x) = f k x - c k x * value 2 (w k) x :=
    (heq k).mono fun x hx => eq_sub_of_add_eq hx
  -- Move the zero-order term to the right: `tr (Aₖ ∘ D²wₖ) = fₖ - cₖ wₖ`.
  have key := ae_traceCLM_comp_iteratedGradient_eq_of_tendsto_toWeakSpace (μ := volume)
    (Omega := Omega) (p := p) hp hA hAΛ hAlim hw
    (f₀ := fun x => -(H x * value 2 u₀ x))
    (fun S _ _ => (hint hH hHκ _).neg.integrableOn) ?_ heq'
  · filter_upwards [key] with x hx
    rw [hx]
    ring
  -- `∫_S fₖ → 0` and `∫_S cₖ wₖ → ∫_S H u₀`.
  intro S hS _
  have h1 := tendsto_setIntegral_mul_of_tendsto (c := fun _ _ => 1) (κ := 1) (H := fun _ => 1)
    (fun _ => aestronglyMeasurable_const) (fun _ => ae_of_all _ fun _ => by simp)
    (fun _ => tendsto_const_nhds) hf hS
  have h2 := tendsto_setIntegral_mul_of_tendsto hc hcκ hlim hwv hS
  have h0 : ∫ x in S, (0 : Lp ℝ p (volume.restrict (Omega : Set E))) x
      ∂volume.restrict (Omega : Set E) = 0 := by
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero ℝ p _))]
    simp
  simp only [one_mul, h0] at h1
  have e (k : ℕ) := integral_sub (((Lp.memLp (f k)).integrable hp1).integrableOn (s := S))
    (hint (hc k) (hcκ k) (value 2 (w k))).integrableOn
  simp only [integral_neg, e]
  simpa using h1.sub h2


/-- Uniqueness for the homogeneous Dirichlet problem `tr (A ∘ D²u) + c u = 0`,
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, with principal coefficients of vanishing mean oscillation. -/
private theorem eq_zero_of_traceCLM_comp_add_mul_eq_zero_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) {u : Wkp volume Omega p 2}
    (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = 0) :
    u = 0 := by
  obtain ⟨T, hTae⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) (b := 0) (β := 0) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp) hc hcκ
  -- `u` and `0` both solve the problem with datum `0`.
  refine (existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO
    hp hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell (b := 0) (β := 0) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp) hc hcκ hc0 0).unique ⟨hu0, ?_⟩
    ⟨by rw [← firstOrderL_apply, map_zero]; exact zero_mem _,
      (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae 0 0).1 (map_zero T)⟩
  filter_upwards [heq, Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))] with x h₁ h₂
  rw [Pi.zero_apply, inner_zero_left, add_zero, h₁, h₂, Pi.zero_apply]

/-- A weak-* limit in `L^∞` of functions `cₖ` with `|cₖ| ≤ κ` and `cₖ ≤ 0` satisfies the same
bounds. -/
private theorem ae_abs_le_and_ae_nonpos_of_tendsto_integral_mul {α : Type*}
    {mα : MeasurableSpace α} {μ : Measure α} [SigmaFinite μ] {c : ℕ → α → ℝ} {κ : ℝ}
    (hcm : ∀ k, MemLp (c k) ∞ μ) (hcκ : ∀ k, ∀ᵐ x ∂μ, |c k x| ≤ κ)
    (hc0 : ∀ k, ∀ᵐ x ∂μ, c k x ≤ 0) {H : α → ℝ} (hH : MemLp H ∞ μ)
    (hlim : ∀ ψ : Lp ℝ 1 μ, Tendsto (fun k => ∫ x, c k x * ψ x ∂μ) atTop
      (𝓝 (∫ x, H x * ψ x ∂μ))) :
    (∀ᵐ x ∂μ, |H x| ≤ κ) ∧ ∀ᵐ x ∂μ, H x ≤ 0 := by
  have hle := Lp.ae_le_of_tendsto_integral_mul (q := 1) hcm hH hlim (b := κ) fun k =>
    (hcκ k).mono fun x hx => le_of_abs_le hx
  have hge := Lp.ae_ge_of_tendsto_integral_mul (q := 1) hcm hH hlim (a := -κ) fun k =>
    (hcκ k).mono fun x hx => neg_le_of_abs_le hx
  refine ⟨?_, Lp.ae_le_of_tendsto_integral_mul (q := 1) hcm hH hlim hc0⟩
  filter_upwards [hle, hge] with x h₁ h₂
  exact abs_le.2 ⟨h₂, h₁⟩

/-- The equation `tr (A ∘ D²u) + c u = f` is linear in `(u, f)`. -/
private theorem ae_traceCLM_comp_add_mul_smul_eq {Omega : Opens E} {A : E → E →L[ℝ] E}
    {c₀ : E → ℝ} {u : Wkp volume Omega p 2} {f : Lp ℝ p (volume.restrict (Omega : Set E))}
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x) (a : ℝ) :
    ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 (a • u) x) + c₀ x * value 2 (a • u) x =
        (a • f) x := by
  have hD : ⇑(iteratedGradient 1 (a • u)) =ᵐ[volume.restrict (Omega : Set E)]
      a • ⇑(iteratedGradient 1 u) := by
    have h := (iteratedGradientL (mu := volume) (Omega := Omega) (p := p) 1).map_smul a u
    rw [iteratedGradientL_apply, iteratedGradientL_apply] at h
    rw [h]
    exact Lp.coeFn_smul _ _
  filter_upwards [heq, hD, value_smul_ae 2 a u, Lp.coeFn_smul a f] with x h h₁ h₂ h₃
  rw [h₁, h₂, h₃, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← h,
    ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Peetre-type alternative to the compact error: along a sequence of problems whose coefficients
satisfy the hypotheses uniformly, bounded solutions with data tending to zero have values tending to
zero in `Lᵖ(Ω)`, along a subsequence. -/
private theorem exists_strictMono_tendsto_value_of_vmoModulus_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) {Λ : ℝ≥0} {lam : ℝ} (hlam : 0 < lam) {κ : ℝ}
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) {A : ℕ → E → E →L[ℝ] E}
    (hAm : ∀ k, AEStronglyMeasurable (A k) volume) (hAΛ : ∀ k y, ‖A k y‖ ≤ Λ)
    (hell : ∀ k, ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A k y ξ, ξ⟫_ℝ)
    (hAη : ∀ k r, vmoModulus (A k) volume r ≤ η r) {c : ℕ → E → ℝ}
    (hc : ∀ k, AEStronglyMeasurable (c k) (volume.restrict (Omega : Set E)))
    (hcκ : ∀ k, ∀ᵐ x ∂volume.restrict (Omega : Set E), |c k x| ≤ κ)
    (hc0 : ∀ k, ∀ᵐ x ∂volume.restrict (Omega : Set E), c k x ≤ 0)
    {u : ℕ → Wkp volume Omega p 2} (hbdd : Bornology.IsBounded (range u))
    (hu0 : ∀ k, firstOrder 1 (u k) ∈ w1p0Submodule volume Omega p)
    {f : ℕ → Lp ℝ p (volume.restrict (Omega : Set E))} (hf : Tendsto f atTop (𝓝 0))
    (heq : ∀ k, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A k x ∘L iteratedGradient 1 (u k) x) + c k x * value 2 (u k) x = f k x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => value 2 (u (φ k))) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hcm (k : ℕ) : MemLp (c k) ∞ (volume.restrict (Omega : Set E)) :=
    memLp_top_of_bound (hc k) κ ((hcκ k).mono fun x hx => by rwa [Real.norm_eq_abs])
  -- A subsequence of the principal coefficients converges almost everywhere to a field `A₀` of
  -- the same class, of vanishing mean oscillation.
  obtain ⟨A₀, hA₀Λ, hA₀ell, hA₀, -, φ₁, hφ₁, hA₁⟩ :=
    exists_memVMO_and_subseq_tendsto_ae_of_vmoModulus_le hAm (Λ := Λ) hAΛ hell hη hAη
  -- A further subsequence of the zero-order coefficients converges weak-* in `L^∞(Ω)` to `H`.
  obtain ⟨H, -, φ₂, hφ₂, hH⟩ := Lp.exists_strictMono_tendsto_integral_mul_of_eLpNorm_le
    (μ := volume.restrict (Omega : Set E)) (p := ∞) (q := 1) ENNReal.one_ne_top
    (u := fun k => c (φ₁ k))
    κ.toNNReal fun k => (eLpNorm_le_of_ae_bound (hc (φ₁ k)) ((hcκ (φ₁ k)).mono fun x hx => by
      rwa [Real.norm_eq_abs])).trans (by simp)
  -- A further subsequence of the solutions converges weakly in `W^{2,p}(Ω)` to `u₀`.
  obtain ⟨u₀, φ₃, hφ₃, hu₀⟩ := tendsto_subseq_toWeakSpace_of_isBounded
    (Wkp.surjective_inclusionInDoubleDual hp hp_top 2)
    (hbdd.subset (range_comp_subset_range (φ₁ ∘ φ₂) u))
  set ψ := φ₁ ∘ φ₂ ∘ φ₃ with hψ
  have hψm : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
  -- The value map is compact, hence Dunford–Pettis, so the values converge in `Lᵖ(Ω)`.
  have hv : Tendsto (fun k => value 2 (u (ψ k))) atTop (𝓝 (value 2 u₀)) := by
    have e (w : Wkp volume Omega p 2) : valueL 2 w = value 2 w := valueL_apply 2 w
    simpa only [e, hψ, Function.comp_apply] using ContinuousLinearMap.isDunfordPettis_def.1
      (isCompactOperator_valueL_of_hasC11GraphBoundary (p := p) hΩ hbdry).isDunfordPettis hu₀
  -- `W^{1,p}_0(Ω)` is weakly closed.
  have hu₀0 : firstOrder 1 u₀ ∈ w1p0Submodule volume Omega p :=
    firstOrder_mem_w1p0Submodule_of_tendsto_toWeakSpace hu₀
      (Eventually.of_forall fun k => hu0 (ψ k))
  -- The weak-* limit `H` keeps the bounds `|H| ≤ κ` and `H ≤ 0`.
  obtain ⟨hHκ, hH0⟩ := ae_abs_le_and_ae_nonpos_of_tendsto_integral_mul (fun k => hcm (φ₁ (φ₂ k)))
    (fun k => hcκ (φ₁ (φ₂ k))) (fun k => hc0 (φ₁ (φ₂ k))) (Lp.memLp H) hH
  -- The limit solves the homogeneous limit problem.
  have hlimeq := ae_traceCLM_comp_add_mul_eq_zero_of_tendsto hp hΩ hu₀ hv (A := fun k => A (ψ k))
    (fun k => (hAm (ψ k)).restrict) (Λ := Λ) (fun k => ae_of_all _ (hAΛ (ψ k)))
    (ae_restrict_of_ae (hA₁.mono fun x hx => hx.comp (hφ₂.comp hφ₃).tendsto_atTop))
    (fun k => hc (ψ k)) (fun k => hcκ (ψ k)) (Lp.aestronglyMeasurable H) hHκ
    (fun g => (hH g).comp hφ₃.tendsto_atTop) (hf.comp hψm.tendsto_atTop) fun k => heq (ψ k)
  -- By uniqueness for the limit problem, `u₀ = 0`.
  have hu₀z : u₀ = 0 := eq_zero_of_traceCLM_comp_add_mul_eq_zero_of_memVMO hp hp_top hΩ hbdry hA₀
    hA₀Λ hW hΩW hlam hA₀ell (Lp.aestronglyMeasurable H) hHκ hH0 hu₀0 hlimeq
  refine ⟨ψ, hψm, ?_⟩
  rwa [hu₀z, value_zero'] at hv

/-- **The a priori estimate for the Dirichlet problem, uniformly in the VMO modulus**
(Chiarenza–Frasca–Longo, Theorem 4.4). Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph
boundary, let `W` be an open set containing the closure of `Ω`, and let `1 < p < ∞`. Fix `λ > 0`,
bounds `Λ` and `κ`, and a modulus `η` with `η(r) → 0` as `r → 0⁺`. There is a constant `C` with the
following property. Let `A` be a measurable field of endomorphisms of `ℝ^{n+1}`, neither symmetric
nor continuous in general, bounded by `Λ` on `ℝ^{n+1}` and elliptic with constant `λ` on `W`, whose
VMO modulus satisfies `η_A(r) ≤ η(r)` for every `r`, and let `c` be measurable with `|c| ≤ κ` and
`c ≤ 0` almost everywhere on `Ω`. Then every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`.

The constant depends only on `Ω`, `W`, `p`, `λ`, `Λ`, `κ` and `η`, which is how the constant of
Chiarenza–Frasca–Longo depends on the coefficients. The proof is by compactness and gives no value
of `C`. For `p ≥ n + 1` the Aleksandrov–Bakelman–Pucci estimate gives such a constant under the
weaker hypothesis that `η_A(r₀) ≤ δ` at a single radius `r₀`
(`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_vmoModulus_le`). -/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_forall_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) (Λ : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) (κ : ℝ)
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      (∀ r, vmoModulus A volume r ≤ η r) →
      ∀ {c₀ : E → ℝ}, AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x) →
        ‖u‖ ≤ C * ‖f‖ := by
  -- The estimate with the compact error `‖u‖_{Lᵖ}`, at a radius `r₀` where `η` is below its
  -- threshold.
  obtain ⟨δ, hδ, hunif⟩ := exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp
    hp_top hΩ hbdry hW hΩW Λ hlam 0 κ
  obtain ⟨r₀, hr₀η, hr₀⟩ : ∃ r₀, η r₀ < ENNReal.ofReal δ ∧ 0 < r₀ :=
    ((hη.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).and self_mem_nhdsWithin).exists
  obtain ⟨C₁, hC₁⟩ := hunif hr₀
  -- Otherwise, for every `k` there is a solution `uₖ` with `(k + 1) ‖fₖ‖ < ‖uₖ‖`.
  by_contra! hcon
  choose A hAm hAΛ hell hAη c hc hcκ hc0 u f hu0 heq hlt using fun k : ℕ => hcon (k + 1)
  have hpos (k : ℕ) : 0 < ‖u k‖ := lt_of_le_of_lt (by positivity) (hlt k)
  -- Normalize: `vₖ = uₖ / ‖uₖ‖` solves the problem with datum `gₖ = fₖ / ‖uₖ‖`, `‖gₖ‖ → 0`.
  set v : ℕ → Wkp volume Omega p 2 := fun k => ‖u k‖⁻¹ • u k with hv
  set g : ℕ → Lp ℝ p (volume.restrict (Omega : Set E)) := fun k => ‖u k‖⁻¹ • f k with hg
  have hv1 (k : ℕ) : ‖v k‖ = 1 := by
    rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne']
  have hgk (k : ℕ) : ‖g k‖ ≤ 1 / ((k : ℝ) + 1) := by
    rw [hg, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hpos k), mul_one_div,
      le_div_iff₀ (by positivity)]
    have := hlt k
    linarith
  have hgt : Tendsto g atTop (𝓝 0) :=
    squeeze_zero_norm hgk tendsto_one_div_add_atTop_nhds_zero_nat
  have hv0 (k : ℕ) : firstOrder 1 (v k) ∈ w1p0Submodule volume Omega p := by
    rw [← firstOrderL_apply, map_smul, firstOrderL_apply]
    exact Submodule.smul_mem _ _ (hu0 k)
  have hveq (k : ℕ) : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A k x ∘L iteratedGradient 1 (v k) x) + c k x * value 2 (v k) x = g k x :=
    ae_traceCLM_comp_add_mul_smul_eq (heq k) ‖u k‖⁻¹
  -- The estimate with the compact error gives `1 ≤ C₁ (‖gₖ‖ + ‖vₖ‖_{Lᵖ})`.
  have hest (k : ℕ) : 1 ≤ C₁ * (‖g k‖ + ‖value 2 (v k)‖) := by
    rw [← hv1 k]
    exact hC₁ (hAm k) (hAΛ k) (hell k) ((hAη k r₀).trans hr₀η.le) (b := 0)
      aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) (hc k) (hcκ k) (v k) (g k) (hv0 k)
      ((hveq k).mono fun x hx => by rwa [Pi.zero_apply, inner_zero_left, add_zero])
  -- Along a subsequence, `‖vₖ‖_{Lᵖ} → 0`, a contradiction.
  obtain ⟨φ, hφ, hvφ⟩ := exists_strictMono_tendsto_value_of_vmoModulus_le hp hp_top hΩ hbdry hW
    hΩW hlam hη hAm hAΛ hell hAη hc hcκ hc0 (u := v)
    (isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨k, rfl⟩; rw [hv1]⟩) hv0 hgt hveq
  have hlim : Tendsto (fun k => C₁ * (‖g (φ k)‖ + ‖value 2 (v (φ k))‖)) atTop (𝓝 0) := by
    simpa using (((hgt.comp hφ.tendsto_atTop).norm.add hvφ.norm).const_mul C₁)
  exact absurd (ge_of_tendsto' hlim fun k => hest (φ k)) (by norm_num)

end PDE

end TauCeti

end
