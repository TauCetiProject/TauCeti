/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary.VanishingMeanOscillation
public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Existence
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov

/-!
# The `W^{2,p}` Dirichlet problem for coefficients of vanishing mean oscillation

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`), and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

have principal coefficients `A` that are bounded and of vanishing mean oscillation on `ℝ^{n+1}` and
uniformly elliptic on a neighbourhood of `closure Ω`, neither symmetric nor continuous in general,
and lower-order coefficients `b`, `c` that are bounded and measurable with `c ≤ 0`. For every
exponent `1 < p < ∞`, in every dimension, this file proves:

* **The a priori estimate** (in the `TauCeti.PDE` namespace,
  `exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO`): every
  `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` satisfies `‖u‖_{W^{2,p}(Ω)} ≤ C ‖L u‖_{Lᵖ(Ω)}`.
* **Unique solvability** (in the `TauCeti.PDE` namespace,
  `existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO`):
  for every `f ∈ Lᵖ(Ω)` the problem `L u = f` almost everywhere in `Ω`, `u ∈ W^{1,p}_0(Ω)`, has
  exactly one solution `u ∈ W^{2,p}(Ω)`.

This is Chiarenza–Frasca–Longo's Theorem 4.4, for nonsymmetric coefficients with lower-order terms;
for continuous `A` it is Gilbarg–Trudinger's Lemma 9.17 and
Theorem 9.15 (`TauCeti.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq`,
`TauCeti.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq`).

## The argument

Write `X = W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` and `L_t = (1 - t) Δ + t L` for `t ∈ [0, 1]`; the coefficients
`(1 - t) I + t A`, `t b`, `t c` of `L_t` are of the same kind as those of `L`.

* **Large exponents.** For `p > n + 1`, Morrey's embedding makes a solution `u` of `L u = 0`
  continuous on `closure Ω` and `C¹` in `Ω`, vanishing on `∂Ω`, and the Aleksandrov–Bakelman–Pucci
  maximum principle with a drift (in the `TauCeti` namespace,
  `eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_isLipschitzDomain`) gives
  `u = 0`. The global estimate `‖u‖ ≤ C (‖L u‖ + ‖u‖_{Lᵖ})`
  (`TauCeti.PDE.exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph`), Rellich–Kondrachov on the
  Lipschitz domain `Ω` and uniqueness remove `‖u‖_{Lᵖ}` by Peetre's argument
  (`TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator`), so each `L_t`
  is bounded below on `X`. The Laplacian is onto `Lᵖ(Ω)` from `X` by the theory for continuous
  coefficients (in the `TauCeti` namespace,
  `exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary`),
  and the method of continuity
  (`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`)
  passes this to `L`.
* **Every exponent: existence.** For `1 < p < ∞` the global estimate is an estimate on `X` with
  compact error, so `L` has closed range and finite-dimensional kernel on `X`
  (`ContinuousLinearMap.isClosed_range_of_compact_estimate`,
  `ContinuousLinearMap.finiteDimensional_ker_of_compact_estimate`). The range contains the simple
  functions: they lie in `L^q(Ω)` for an exponent `q ≥ p` with `q > n + 1`, where the problem is
  solvable, and lowering the exponent of the solution from `q` to `p` keeps its boundary values and
  its derivatives. Simple functions are dense in `Lᵖ(Ω)`, so `L` maps `X` onto `Lᵖ(Ω)`.
* **Every exponent: uniqueness.** The same holds for every `L_t`, so each `L_t` is Fredholm from
  `X` to `Lᵖ(Ω)`, and the index is constant along the segment. At `t = 0` the Laplacian is injective
  on `X`, by the theory for continuous coefficients (in the `TauCeti` namespace,
  `eq_zero_of_trace_iteratedGradient_ae_eq_zero_of_hasC11GraphBoundary`), so its index is at most
  `0`, while that of `L`, which is onto, is the dimension of its kernel. Both vanish, and `L` is
  injective (`ContinuousLinearMap.bijective_of_surjective_of_segment`). The open
  mapping theorem then bounds its inverse, which is the a priori estimate. No regularity of
  solutions up to the boundary is needed for this uniqueness below `p = n + 1`.

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853, Theorem 4.4.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity), Theorem 9.15 and Lemma 9.17.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, Appendix A.1 (the
  Fredholm index and its stability).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Filter Module
open scoped ENNReal NNReal

namespace TauCeti

namespace PDE

open Wkp

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The segment from the Laplacian.** If `A`, `b`, `c` satisfy the hypotheses of this file, so do
the coefficients `(1 - t) I + t A`, `t b` and `t c` of `(1 - t) Δ + t L` for `t ∈ [0, 1]`, with
the constants `max 1 Λ`, `min 1 λ`, `β` and `κ`: every property `Q` of all such coefficients holds
for them. -/
private theorem segment_of_forall {Omega : Opens E} {W : Set E}
    {Q : (E → E →L[ℝ] E) → (E → E) → (E → ℝ) → Prop}
    (hQ : ∀ (A' : E → E →L[ℝ] E) (b' : E → E) (c' : E → ℝ) (Λ' : ℝ≥0) (lam' β' κ' : ℝ),
      MemVMO A' volume → (∀ y, ‖A' y‖ ≤ Λ') → 0 < lam' →
      (∀ y ∈ W, ∀ ξ, lam' * ‖ξ‖ ^ 2 ≤ ⟪A' y ξ, ξ⟫_ℝ) →
      AEStronglyMeasurable b' (volume.restrict (Omega : Set E)) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b' x‖ ≤ β') →
      AEStronglyMeasurable c' (volume.restrict (Omega : Set E)) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E), |c' x| ≤ κ') →
      (∀ᵐ x ∂volume.restrict (Omega : Set E), c' x ≤ 0) → Q A' b' c')
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ}
    (hlam : 0 < lam) (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Q (fun x => (1 - t) • ContinuousLinearMap.id ℝ E + t • A x) (fun x => t • b x)
      (fun x => t * c₀ x) :=
  hQ _ _ _ (max 1 Λ) (min 1 lam) β κ ((memVMO_const _).add (hA.const_smul t))
    (fun y => by simpa using ContinuousLinearMap.norm_one_sub_smul_id_add_smul_le (hAΛ y) ht)
    (lt_min one_pos hlam)
    (fun y hy => ContinuousLinearMap.min_one_mul_norm_sq_le_inner_one_sub_smul_id_add_smul_apply
      (hell y hy) ht)
    (hb.const_smul t)
    (hbβ.mono fun x hx => by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg (b x), ht.2])
    (hc.const_mul t)
    (hcκ.mono fun x hx => abs_mul_le_of_abs_le_one ((abs_of_nonneg ht.1).trans_le ht.2) hx)
    (hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos ht.1 hx)

/-- On a bounded open set with `C^{1,1}` graph boundary, a Lipschitz domain, the value map
`W^{2,p}(Ω) → Lᵖ(Ω)` is compact by Rellich–Kondrachov. -/
private theorem isCompactOperator_valueL_two_of_hasC11GraphBoundary {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary) :
    IsCompactOperator (Wkp.valueL (mu := volume) (Omega := Omega) (p := p) 2) :=
  isCompactOperator_valueL_of_isCompactOperator_lowerOrderL
    (isCompactOperator_lowerOrderL_of_isCompactOperator_valueL
      (W1p.isCompactOperator_valueL_of_isLipschitzDomain (mu := volume) (p := p)
        (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin) hΩ) 1)

/-- The a priori estimate for the Dirichlet problem with VMO coefficients for `n + 1 < p`, where
uniqueness comes from the Aleksandrov–Bakelman–Pucci maximum principle. -/
private theorem exists_norm_le_of_memVMO_of_lt
    (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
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
  have hp : 1 < p := (Nat.one_le_cast.2 (Nat.le_add_left 1 n)).trans_lt hpn
  obtain ⟨T, hTae⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  -- Theorem 9.14 for VMO coefficients.
  obtain ⟨D, hD⟩ := exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph hp hp_top hΩ hbdry hA
    hAΛ hW hΩW hlam hell hb hbβ hc hcκ
  -- `Ω` is a Lipschitz domain, so `W^{2,p}(Ω) → Lᵖ(Ω)` is compact.
  have hL : (Omega : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hK := isCompactOperator_valueL_two_of_hasC11GraphBoundary (p := p) hΩ hbdry
  -- `T` is injective on zero boundary values by uniqueness, hence bounded below there.
  obtain ⟨κ', hκ', hκb⟩ := exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator hK T
    (fun u hu0 => hD u (T u) hu0 ((eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u _).1 rfl))
    (fun u hu0 hTu => by
      have heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = 0 := by
        filter_upwards [(eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u 0).1 hTu,
          Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))] with x h1 h2
        exact h1.trans h2
      have hell' : ∀ᵐ x ∂volume.restrict (Omega : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ :=
        (ae_restrict_mem Omega.isOpen.measurableSet).mono fun y hy =>
          hell y (hΩW (subset_closure hy))
      exact
        eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_isLipschitzDomain
          (by simp) (by rwa [finrank_euclideanSpace_fin]) hp_top hΩ hL hlam hell' hbβ hc0 hu0
          heq)
  refine ⟨κ'⁻¹, fun u f hu0 heq => ?_⟩
  have h := hκb u hu0
  rw [(eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u f).2 heq] at h
  rw [inv_mul_eq_div, le_div_iff₀ hκ']
  linarith

/-- The a priori estimate along the segment from the Laplacian to
`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u` for `n + 1 < p`: if `T₀` and `T₁` realize the two operators on
`W^{2,p}(Ω)`, then for each `t ∈ [0, 1]` the operator `(1 - t) T₀ + t T₁`, which is the operator of
the same form with coefficients `(1 - t) I + t A`, `t b` and `t c`, is bounded below on
`W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. -/
private theorem exists_norm_le_mul_norm_lineMap_apply
    (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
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
    ∃ C : ℝ, ∀ u, firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖ := by
  obtain ⟨C, hC⟩ := segment_of_forall (Omega := Omega)
    (Q := fun A' b' c' => ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2)
      (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A' x ∘L iteratedGradient 1 u x) +
          ⟪b' x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c' x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖)
    (fun _ _ _ _ _ _ _ hA' hA'Λ hlam' hell' hb' hb'β hc' hc'κ hc'0 =>
      exists_norm_le_of_memVMO_of_lt hpn hp_top hΩ hbdry hA' hA'Λ hW hΩW hlam' hell' hb' hb'β hc'
        hc'κ hc'0)
    hA hAΛ hlam hell hb hbβ hc hcκ hc0 ht
  exact ⟨C, fun u hu0 => hC u _ hu0
    (ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply hT₀ hT₁ t u)⟩

/-- The Laplacian on `W^{2,p}(Ω)`, as a bounded operator into `Lᵖ(Ω)`. -/
private theorem exists_laplacian (Omega : Opens E) :
    ∃ T₀ : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E)),
      ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
        T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x) := by
  obtain ⟨T₀, hT₀⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (μ := volume) (Omega := Omega) (A := fun _ => ContinuousLinearMap.id ℝ E) (Λ := 1)
    aestronglyMeasurable_const (ae_of_all _ fun _ => ContinuousLinearMap.norm_id_le) (b := 0)
    (β := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) (c := 0) (γ := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
  exact ⟨T₀, fun u => (hT₀ u).mono fun x hx => by simpa using hx⟩

/-- The Dirichlet problem in `W^{2,p}` for VMO coefficients for `n + 1 < p`, by the method of
continuity from the Laplacian. -/
private theorem existsUnique_of_memVMO_of_lt
    (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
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
  obtain ⟨T₀, hT₀⟩ := exists_laplacian (p := p) Omega
  obtain ⟨T₁, hT₁⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  -- Each `(1 - t) T₀ + t T₁` is bounded below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, and the Laplacian
  -- `T₀` is onto from it, so by the method of continuity `T₁` is bijective from it.
  refine (existsUnique_congr fun u => and_congr_right fun _ =>
    eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ u f).1
    (existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (fun t ht => exists_norm_le_mul_norm_lineMap_apply hpn hp_top hΩ hbdry hA hAΛ hW hΩW hlam
        hell hb hbβ hc hcκ hc0 hT₀ hT₁ ht) (fun g => ?_) f)
  obtain ⟨u, hu0, hu⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary
      hp hp_top hΩ hbdry g
  refine ⟨u, hu0, Lp.ext ?_⟩
  filter_upwards [hT₀ u, hu] with x h₁ h₂
  rw [h₁, h₂]

/-- Gilbarg–Trudinger's Theorem 9.14 for VMO coefficients, read on
`X = W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` as an estimate with compact error: an operator `T` realizing `L`
satisfies `‖u‖ ≤ C ‖T u‖ + ‖K u‖` on `X` for a compact `K`, a multiple of the value map. -/
private theorem exists_compact_estimate_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    {T : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    (hT : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x) :
    ∃ (C : ℝ) (K : firstOrderW1p0Submodule volume Omega p 1 →L[ℝ]
        Lp ℝ p (volume.restrict (Omega : Set E))), IsCompactOperator K ∧
      ∀ u, ‖u‖ ≤ C * ‖T.comp (firstOrderW1p0Submodule volume Omega p 1).subtypeL u‖ + ‖K u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph hp hp_top hΩ hbdry hA
    hAΛ hW hΩW hlam hell hb hbβ hc hcκ
  set C' := max C 0
  have hK' : IsCompactOperator (C' • Wkp.valueL (mu := volume) (Omega := Omega) (p := p) 2) := by
    simpa only [FunLike.coe_smul] using
      (isCompactOperator_valueL_two_of_hasC11GraphBoundary (p := p) hΩ hbdry).smul C'
  refine ⟨C', (C' • valueL 2).comp (firstOrderW1p0Submodule volume Omega p 1).subtypeL,
    hK'.comp_clm _, fun u => ?_⟩
  have h := hC u (T u) (mem_firstOrderW1p0Submodule.1 u.property)
    ((eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT u _).1 rfl)
  have hC' : 0 ≤ C' := le_max_right C 0
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, FunLike.coe_smul,
    Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC', ← Submodule.norm_coe u]
  rw [valueL_apply]
  linarith [mul_le_mul_of_nonneg_right (le_max_left C 0)
    (add_nonneg (norm_nonneg (T u)) (norm_nonneg (value 2 (u : Wkp volume Omega p 2))))]

/-- The operator `T` realizing `L` maps `X = W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` onto `Lᵖ(Ω)` for every
`1 < p < ∞`. Its range is closed by the estimate with compact error, and it contains the simple
functions: they lie in `L^q(Ω)` for `q = max p (n + 2) > n + 1`, where the problem is solvable, and
lowering the exponent of the solution from `q` to `p` keeps its boundary values and its
derivatives. -/
private theorem surjective_comp_subtypeL_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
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
    {T : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    (hT : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x) :
    Function.Surjective (T.comp (firstOrderW1p0Submodule volume Omega p 1).subtypeL) := by
  set X := firstOrderW1p0Submodule volume Omega p 1
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨C, K, hK, hbound⟩ := exists_compact_estimate_of_memVMO hp hp_top hΩ hbdry hA hAΛ hW hΩW
    hlam hell hb hbβ hc hcκ hT
  have hclosed : IsClosed (range (T.comp X.subtypeL)) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      (T.comp X.subtypeL).isClosed_range_of_compact_estimate hK hbound
  -- An exponent `q ≥ p` with `n + 1 < q`, where the problem is uniquely solvable.
  set q : ℝ≥0∞ := max p ((n + 2 : ℕ) : ℝ≥0∞)
  have hpq : p ≤ q := le_max_left _ _
  have : Fact (1 ≤ q) := ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans hpq⟩
  have hqn : ((n + 1 : ℕ) : ℝ≥0∞) < q :=
    (Nat.cast_lt.2 (Nat.lt_succ_self _)).trans_le (le_max_right _ _)
  have hq_top : q ≠ ⊤ := max_ne_top hp_top (ENNReal.natCast_ne_top _)
  have hsimple : (Lp.simpleFunc ℝ p (volume.restrict (Omega : Set E)) : Set (Lp ℝ p _)) ⊆
      range (T.comp X.subtypeL) := fun g hg => by
    have hgq : MemLp g q (volume.restrict (Omega : Set E)) :=
      ((SimpleFunc.memLp_top _ _).ae_eq
        (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨g, hg⟩)).mono_exponent le_top
    obtain ⟨u, ⟨hu0, hu⟩, -⟩ := existsUnique_of_memVMO_of_lt hqn hq_top hΩ hbdry hA hAΛ hW hΩW
      hlam hell hb hbβ hc hcκ hc0 (hgq.toLp g)
    -- Lower the exponent from `q` to `p`.
    set v := ofExponentLEL hpq 2 u
    have hv0 : firstOrder 1 v ∈ w1p0Submodule volume Omega p :=
      firstOrder_mem_w1p0Submodule_of_value_ae_eq (W1p.ofExponentLE_mem_w1p0Submodule hpq hu0) (by
        rw [W1p.coeFn_value_ofExponentLE, value_firstOrder]
        exact (value_ofExponentLEL_ae hpq 2 u).symm)
    have hDv := iteratedGradient_ofExponentLEL_ae hpq 0 (lowerOrder 1 u)
    rw [← lowerOrder_ofExponentLEL] at hDv
    refine ⟨⟨v, mem_firstOrderW1p0Submodule.2 hv0⟩,
      (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT v g).2 ?_⟩
    filter_upwards [iteratedGradient_ofExponentLEL_ae hpq 1 u, hDv, value_ofExponentLEL_ae hpq 2 u,
      hu, hgq.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₃, h₄, h₅]
  rw [← range_eq_univ, ← hclosed.closure_eq, eq_univ_iff_forall]
  have hdense : Dense (Lp.simpleFunc ℝ p (volume.restrict (Omega : Set E)) :
      Set (Lp ℝ p (volume.restrict (Omega : Set E)))) := Lp.simpleFunc.dense hp_top
  exact fun g => closure_mono hsimple (hdense.closure_eq ▸ mem_univ g)

/-- The operator `T` realizing `L` is Fredholm from `X = W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` to `Lᵖ(Ω)` for
every `1 < p < ∞`: its kernel is finite-dimensional by the estimate with compact error, and it is
onto. -/
private theorem isFredholm_comp_subtypeL_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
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
    {T : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    (hT : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x) :
    (T.comp (firstOrderW1p0Submodule volume Omega p 1).subtypeL).IsFredholm := by
  obtain ⟨C, K, hK, hbound⟩ := exists_compact_estimate_of_memVMO hp hp_top hΩ hbdry hA hAΛ hW hΩW
    hlam hell hb hbβ hc hcκ hT
  have hsurj := surjective_comp_subtypeL_of_memVMO hp hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell hb
    hbβ hc hcκ hc0 hT
  refine .of_finite_ker_coker _ (ContinuousLinearMap.finiteDimensional_ker_of_compact_estimate _ hK
    hbound) ?_
  rw [LinearMap.range_eq_top.2 hsurj]
  infer_instance

/-- **Uniqueness by the Fredholm index.** The operator `T₁` realizing `L` is bijective from
`X = W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` onto `Lᵖ(Ω)` for every `1 < p < ∞`. Every operator on the segment
`(1 - t) Δ + t L` is Fredholm from `X`, the Laplacian is injective on `X`, and `T₁` is onto, so
`T₁` has index `0` and trivial kernel. -/
private theorem bijective_comp_subtypeL_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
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
    {T₁ : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x) :
    Function.Bijective (T₁.comp (firstOrderW1p0Submodule volume Omega p 1).subtypeL) := by
  set X := firstOrderW1p0Submodule volume Omega p 1
  obtain ⟨T₀, hT₀⟩ := exists_laplacian (p := p) Omega
  -- Every operator on the segment from the Laplacian to `L` is Fredholm from `X`.
  have hF (t : unitInterval) :
      ((1 - (t : ℝ)) • T₀.comp X.subtypeL + (t : ℝ) • T₁.comp X.subtypeL).IsFredholm := by
    have h := segment_of_forall (Omega := Omega)
      (Q := fun A' b' c' =>
        ∀ T : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E)),
        (∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
          T u x = traceCLM ℝ E (A' x ∘L iteratedGradient 1 u x) +
            ⟪b' x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c' x * value 2 u x) →
        (T.comp X.subtypeL).IsFredholm)
      (fun _ _ _ _ _ _ _ hA' hA'Λ hlam' hell' hb' hb'β hc' hc'κ hc'0 _ hT =>
        isFredholm_comp_subtypeL_of_memVMO hp hp_top hΩ hbdry hA' hA'Λ hW hΩW hlam' hell' hb' hb'β
          hc' hc'κ hc'0 hT)
      hA hAΛ hlam hell hb hbβ hc hcκ hc0 t.prop (AffineMap.lineMap T₀ T₁ (t : ℝ))
      (fun u => (ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply hT₀ hT₁ t u).mono
        fun _ hx => hx.symm)
    simpa only [AffineMap.lineMap_apply_module, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.smul_comp] using h
  -- The Laplacian is injective on `X`.
  have hinj₀ : Function.Injective (T₀.comp X.subtypeL) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => Subtype.ext ?_
    refine eq_zero_of_trace_iteratedGradient_ae_eq_zero_of_hasC11GraphBoundary hp hp_top hΩ hbdry
      (mem_firstOrderW1p0Submodule.1 u.property) ?_
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hu
    filter_upwards [hT₀ u, Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))] with x h₁ h₂
    rw [← h₁, hu]
    exact h₂
  exact ContinuousLinearMap.bijective_of_surjective_of_segment hF hinj₀
    (surjective_comp_subtypeL_of_memVMO hp hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ hc hcκ
      hc0 hT₁)

/-- **The a priori estimate for the Dirichlet problem with VMO coefficients**
(Chiarenza–Frasca–Longo, Theorem 4.4; Gilbarg–Trudinger, Lemma 9.17, for continuous coefficients).
Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary, and let `1 < p < ∞`. Let
`A` be bounded by `Λ` and of vanishing mean oscillation on all of `ℝ^{n+1}`, neither symmetric nor
continuous in general, and elliptic with constant `λ > 0` on an open set `W ⊇ closure Ω`; let `b`
and `c` be measurable and bounded on `Ω`, with `c ≤ 0`. Then there is `C` such that every
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost
everywhere on `Ω` satisfies `‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`. -/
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
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  have hbij := bijective_comp_subtypeL_of_memVMO hp hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ
    hc hcκ hc0 hT
  -- The open mapping theorem bounds the inverse.
  set e := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  refine ⟨‖e.symm.toContinuousLinearMap‖, fun u f hu0 heq => ?_⟩
  have hu : e ⟨u, mem_firstOrderW1p0Submodule.2 hu0⟩ = f :=
    (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT u f).2 heq
  calc ‖u‖ = ‖e.symm f‖ := by
        rw [← hu, e.symm_apply_apply, ← Submodule.norm_coe]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖f‖ := e.symm.toContinuousLinearMap.le_opNorm f

/-- **The Dirichlet problem in `W^{2,p}` for VMO coefficients** (Chiarenza–Frasca–Longo,
Theorem 4.4). Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary, and let
`1 < p < ∞`. Let `A` be bounded and of vanishing mean oscillation on all of `ℝ^{n+1}`, neither
symmetric nor continuous in general, and elliptic with constant `λ > 0` on an open set
`W ⊇ closure Ω`; let `b` and `c` be measurable and bounded on `Ω`, with `c ≤ 0`. Then for every
`f ∈ Lᵖ(Ω)` there is exactly one `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω`. Its norm is bounded by a multiple of
`‖f‖`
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
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  have hbij := bijective_comp_subtypeL_of_memVMO hp hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ
    hc hcκ hc0 hT
  obtain ⟨⟨u, hu0⟩, hu⟩ := hbij.2 f
  refine ⟨u, ⟨mem_firstOrderW1p0Submodule.1 hu0,
    (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT u f).1 hu⟩, fun v ⟨hv0, hv⟩ => ?_⟩
  exact congrArg Subtype.val (hbij.1 (a₁ := ⟨v, mem_firstOrderW1p0Submodule.2 hv0⟩)
    (((eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT v f).2 hv).trans hu.symm))

end PDE

end TauCeti

end
