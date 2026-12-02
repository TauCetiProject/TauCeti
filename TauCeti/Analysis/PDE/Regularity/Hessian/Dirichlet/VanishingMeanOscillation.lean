/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary.VanishingMeanOscillation
public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Existence
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov

/-!
# The `W^{2,p}` Dirichlet problem for coefficients of vanishing mean oscillation

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`), and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

have principal coefficients `A` that are bounded and of vanishing mean oscillation on `ℝ^{n+1}` and
uniformly elliptic on a neighbourhood of `closure Ω`, neither symmetric nor continuous in general,
and lower-order coefficients `b`, `c` that are bounded and measurable with `c ≤ 0`. For an exponent
`p` with `2 < p < ∞` and `n + 1 < p`, this file proves:

* **The a priori estimate** (in the `TauCeti.PDE` namespace,
  `exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO`): every
  `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` satisfies `‖u‖_{W^{2,p}(Ω)} ≤ C ‖L u‖_{Lᵖ(Ω)}`.
* **Unique solvability** (in the `TauCeti.PDE` namespace,
  `existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO`):
  for every `f ∈ Lᵖ(Ω)` the problem `L u = f` almost everywhere in `Ω`, `u ∈ W^{1,p}_0(Ω)`, has
  exactly one solution `u ∈ W^{2,p}(Ω)`.

Without a drift, `b = 0`, both also hold at the endpoint `p = n + 1`, that is for `p > 2` with
`p ≥ n + 1`, which in the plane (`n = 1`) is the whole range `2 < p < ∞` (in the `TauCeti.PDE`
namespace, `exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_memVMO` and
`existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_mul_eq_of_memVMO`).

These are Chiarenza–Frasca–Longo's Theorem 4.4 in the range `p > max 2 (n + 1)`, for nonsymmetric
coefficients with lower-order terms; for continuous `A` they are Gilbarg–Trudinger's Lemma 9.17 and
Theorem 9.15 (`TauCeti.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq`,
`TauCeti.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq`).

## The argument

* **Uniqueness.** For `p > n + 1`, Morrey's embedding makes a solution `u` of `L u = 0` continuous
  on `closure Ω` and `C¹` in `Ω`, vanishing on `∂Ω`, and the Aleksandrov–Bakelman–Pucci maximum
  principle with a drift
  (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero`) gives `u = 0`.
  It needs only that `Ω` is a Lipschitz domain and that `A` is elliptic almost everywhere
  (in the `TauCeti` namespace,
  `eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_isLipschitzDomain`).
  Neither continuity nor vanishing mean oscillation of `A` is used here.
* **The a priori estimate.** The global estimate `‖u‖ ≤ C (‖L u‖ + ‖u‖_{Lᵖ})`
  (`TauCeti.PDE.exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph`), Rellich–Kondrachov on the
  Lipschitz domain `Ω` and uniqueness remove `‖u‖_{Lᵖ}` by Peetre's argument
  (`TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator`).
* **The Laplacian.** By the `W^{2,p}` theory for continuous coefficients, `Δ` is onto `Lᵖ(Ω)`
  from `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` (in the `TauCeti` namespace,
  `exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary`).
* **The method of continuity.** Along `L_t = (1 - t) Δ + t L`, `t ∈ [0, 1]`, the coefficients
  `(1 - t) I + t A`, `t b`, `t c` are of the same kind, so each `L_t` is bounded below on
  `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, and the surjectivity of `Δ` passes to `L`
  (`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`).

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853, Theorem 4.4.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity), Theorem 9.15 and Lemma 9.17.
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

/-- **The a priori estimate for the Dirichlet problem with VMO coefficients.** Let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary, and let `2 < p < ∞` with
`n + 1 < p`. Let `A` be bounded by `Λ` and of vanishing mean oscillation on all of `ℝ^{n+1}`, and
elliptic with constant `λ > 0` on an open set `W ⊇ closure Ω`; let `b` and `c` be measurable and
bounded on `Ω`, with `c ≤ 0`. Then there is `C` such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`
solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies
`‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`. -/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO (hp : 2 < p)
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
  obtain ⟨T, hTae⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  -- Theorem 9.14 for VMO coefficients.
  obtain ⟨D, hD⟩ := exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph hp hp_top hΩ hbdry hA
    hAΛ hW hΩW hlam hell hb hbβ hc hcκ
  -- `Ω` is a Lipschitz domain, so `W^{2,p}(Ω) → Lᵖ(Ω)` is compact.
  have hL : (Omega : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hK : IsCompactOperator (Wkp.valueL (mu := volume) (Omega := Omega) (p := p) 2) :=
    isCompactOperator_valueL_of_isCompactOperator_lowerOrderL
      (isCompactOperator_lowerOrderL_of_isCompactOperator_valueL
        (W1p.isCompactOperator_valueL_of_isLipschitzDomain (mu := volume) (p := p) hL hΩ) 1)
  -- `T` is injective on zero boundary values by uniqueness, hence bounded below there.
  obtain ⟨κ', hκ', hκb⟩ := exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator hK T
    (fun u hu0 => hD u (T u) hu0 ((eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u _).1 rfl))
    (fun u hu0 hTu =>
      eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_isLipschitzDomain
        (by simp) (by rwa [finrank_euclideanSpace_fin]) hp_top hΩ hL hlam
        ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun y hy =>
          hell y (hΩW (subset_closure hy))) hbβ hc0 hu0 (by
          filter_upwards [(eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u 0).1 hTu,
            Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))] with x h1 h2
          exact h1.trans h2))
  refine ⟨κ'⁻¹, fun u f hu0 heq => ?_⟩
  have h := hκb u hu0
  rw [(eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u f).2 heq] at h
  rw [inv_mul_eq_div, le_div_iff₀ hκ']
  linarith

/-- The a priori estimate along the segment from the Laplacian to
`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`: if `T₀` and `T₁` realize the two operators on `W^{2,p}(Ω)`,
then for each `t ∈ [0, 1]` the operator `(1 - t) T₀ + t T₁`, which is the operator of the same
form with coefficients `(1 - t) I + t A`, `t b` and `t c`, is bounded below on
`W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. -/
private theorem exists_norm_le_mul_norm_lineMap_apply (hp : 2 < p)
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
  have hAt : MemVMO (fun x => (1 - t) • ContinuousLinearMap.id ℝ E + t • A x) volume :=
    (memVMO_const _).add (hA.const_smul t)
  obtain ⟨C, hC⟩ :=
    exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO hp hpn hp_top
    hΩ hbdry hAt (Λ := max 1 Λ) (fun y => by
      calc ‖(1 - t) • ContinuousLinearMap.id ℝ E + t • A y‖
          ≤ (1 - t) * 1 + t * Λ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
              rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1, ht.2])]
            · exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (by linarith [ht.2])
            · exact mul_le_mul_of_nonneg_left (hAΛ y) ht.1
        _ ≤ (1 - t) * max 1 Λ + t * max 1 Λ :=
            add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left _ _)
              (by linarith [ht.2])) (mul_le_mul_of_nonneg_left
                (by exact_mod_cast le_max_right _ _) ht.1)
        _ = max 1 Λ := by push_cast; ring)
    hW hΩW (lam := min 1 lam) (lt_min one_pos hlam)
    (fun y hy => ContinuousLinearMap.min_one_mul_norm_sq_le_inner_one_sub_smul_id_add_smul_apply
      (hell y hy) ht)
    (b := fun x => t • b x) (β := β) (hb.const_smul t)
    (hbβ.mono fun x hx => by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg (b x), ht.2])
    (c₀ := fun x => t * c₀ x) (κ := κ) (hc.const_mul t)
    (hcκ.mono fun x hx => by
      rw [abs_mul, abs_of_nonneg ht.1]
      nlinarith [abs_nonneg (c₀ x), ht.2])
    (hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos ht.1 hx)
  exact ⟨C, fun u hu0 => hC u _ hu0
    (ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply hT₀ hT₁ t u)⟩

/-- **The Dirichlet problem in `W^{2,p}` for VMO coefficients** (Chiarenza–Frasca–Longo,
Theorem 4.4, for `p > max 2 (n + 1)`). Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}`
graph boundary, and let `2 < p < ∞` with `n + 1 < p`. Let `A` be bounded and of vanishing mean
oscillation on all of `ℝ^{n+1}`, and elliptic with constant `λ > 0` on an open set
`W ⊇ closure Ω`; let `b` and `c` be
measurable and bounded on `Ω`, with `c ≤ 0`. Then for every `f ∈ Lᵖ(Ω)` there is exactly one
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω`. -/
theorem existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO
    (hp : 2 < p) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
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
  have hp1 : 1 < p := ENNReal.one_lt_two.trans hp
  -- The operators `T₀ = Δ` and `T₁ = L` on `W^{2,p}(Ω)`.
  obtain ⟨T₀, hT₀⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (μ := volume) (Omega := Omega) (A := fun _ => ContinuousLinearMap.id ℝ E) (Λ := 1)
    aestronglyMeasurable_const (ae_of_all _ fun _ => ContinuousLinearMap.norm_id_le) (b := 0)
    (β := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) (c := 0) (γ := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
  obtain ⟨T₁, hT₁⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  have hT₀' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x) :=
    fun u => (hT₀ u).mono fun x hx => by simpa using hx
  -- Each `(1 - t) T₀ + t T₁` is bounded below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, and the Laplacian
  -- `T₀` is onto from it, so by the method of continuity `T₁` is bijective from it.
  refine (existsUnique_congr fun u => and_congr_right fun _ =>
    eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ u f).1
    (existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (fun t ht => exists_norm_le_mul_norm_lineMap_apply hp hpn hp_top hΩ hbdry hA hAΛ hW hΩW hlam
        hell hb hbβ hc hcκ hc0 hT₀' hT₁ ht) (fun g => ?_) f)
  obtain ⟨u, hu0, hu⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary
      hp1 hp_top hΩ hbdry g
  refine ⟨u, hu0, Lp.ext ?_⟩
  filter_upwards [hT₀' u, hu] with x h₁ h₂
  rw [h₁, h₂]

/-! ### Without a drift: the endpoint `p = n + 1`

Without a drift, uniqueness only needs `n + 1 ≤ p`: Morrey's embedding gives `n + 1 < 2 p`, so a
solution of `tr (A ∘ D²u) + c u = 0` is continuous on `closure Ω` and vanishes on `∂Ω`, and the weak
maximum principle for strong solutions in `W^{2,n+1}` applies
(`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_isLipschitzDomain`). The
estimate and solvability then follow as above, for `p > 2` with `p ≥ n + 1`. -/

/-- The operator `u ↦ tr (A ∘ D²u) + c u` on `W^{2,p}(Ω)` for bounded VMO coefficients `A` and
bounded measurable `c`, given by an operator `T` with `T u = f` exactly when the equation holds
almost everywhere on `Ω`. -/
private theorem exists_continuousLinearMap_eq_iff_ae_traceCLM_comp_add_mul_eq {Omega : Opens E}
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {c₀ : E → ℝ}
    {κ : ℝ} (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ T : Wkp (volume : Measure E) Omega p 2 →L[ℝ] Lp ℝ p ((volume : Measure E).restrict Omega),
      (∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
        T u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x) ∧
      ∀ u f, T u = f ↔ ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x := by
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ hAΛ) (b := 0) (β := 0) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp) hc hcκ
  have hT' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x :=
    fun u => (hT u).mono fun x hx => by simpa using hx
  exact ⟨T, hT', fun u f =>
    ⟨fun h => (hT' u).mono fun x hx => by rw [← h, hx],
      fun h => Lp.ext <| by filter_upwards [hT' u, h] with x h₁ h₂ using h₁.trans h₂⟩⟩

/-- **The a priori estimate for the Dirichlet problem with VMO coefficients and no drift**
(Gilbarg–Trudinger, Lemma 9.17, for coefficients of vanishing mean oscillation). Let `p > 2` with
`p ≥ n + 1`, and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`). Let `A` be a field of endomorphisms of `ℝ^{n+1}` of vanishing mean
oscillation, neither symmetric nor continuous in general, bounded by `Λ` and elliptic with constant
`λ > 0` on an open set `W` containing `closure Ω`, and let `c` be measurable with `|c| ≤ κ` and
`c ≤ 0` almost everywhere on `Ω`. Then there is a constant `C` such that every
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving `tr (A ∘ D²u) + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω`
satisfies `‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`. -/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_memVMO (hp : 2 < p)
    (hp_top : p ≠ ⊤) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖ := by
  -- The operator `T u = tr (A ∘ D²u) + c u` on `W^{2,p}(Ω)`.
  obtain ⟨T, -, hT'⟩ :=
    exists_continuousLinearMap_eq_iff_ae_traceCLM_comp_add_mul_eq (p := p) hA hAΛ hc hcκ
  -- The global estimate `‖u‖ ≤ D₀ (‖T u‖ + ‖u‖_{Lᵖ})`.
  obtain ⟨D₀, hD₀⟩ := exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph hp hp_top hΩ hbdry
    hA hAΛ hW hΩW hlam hell (b := 0) (β := 0) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp) hc hcκ
  -- `Ω` is a Lipschitz domain, so `W^{2,p}(Ω) → Lᵖ(Ω)` is compact.
  have hL : (Omega : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hK : IsCompactOperator (Wkp.valueL (mu := volume) (Omega := Omega) (p := p) 2) :=
    isCompactOperator_valueL_of_isCompactOperator_lowerOrderL
      (isCompactOperator_lowerOrderL_of_isCompactOperator_valueL
        (W1p.isCompactOperator_valueL_of_isLipschitzDomain (mu := volume) (p := p) hL hΩ) 1)
  -- `T` is injective on zero boundary values by uniqueness, hence bounded below there.
  obtain ⟨κ', hκ', hκb⟩ := exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator hK T
    (fun u hu0 => hD₀ u (T u) hu0 (((hT' u _).1 rfl).mono fun x hx => by simpa using hx))
    (fun u hu0 hTu => eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_isLipschitzDomain
      hp_top (by rwa [finrank_euclideanSpace_fin]) hL hΩ
      (ae_restrict_of_forall_mem Omega.isOpen.measurableSet fun x hx ξ hξ =>
        (mul_pos hlam (by positivity)).trans_le (hell x (hΩW (subset_closure hx)) ξ))
      hc0 hu0 (by
        filter_upwards [(hT' u 0).1 hTu, Lp.coeFn_zero ℝ p ((volume : Measure E).restrict Omega)]
          with x h1 h2
        exact h1.trans h2))
  refine ⟨κ'⁻¹, fun u f hu0 heq => ?_⟩
  have h := hκb u hu0
  rw [(hT' u f).2 heq] at h
  rw [inv_mul_eq_div, le_div_iff₀ hκ']
  linarith

/-- The a priori estimate along the segment from the Laplacian to `L u = tr (A ∘ D²u) + c u`: if
`T₀` and `T₁` realize the two operators on `W^{2,p}(Ω)`, then for each `t ∈ [0, 1]` the operator
`(1 - t) T₀ + t T₁`, which is the operator of the same form with coefficients `(1 - t) I + t A` and
`t c`, is bounded below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. -/
private theorem exists_norm_le_mul_norm_lineMap_apply_of_add_mul (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    {T₀ T₁ : Wkp (volume : Measure E) Omega p 2 →L[ℝ] Lp ℝ p ((volume : Measure E).restrict Omega)}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x))
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ u, firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_memVMO hp
    hp_top hpn hΩ hbdry (A := fun y => (1 - t) • ContinuousLinearMap.id ℝ E + t • A y)
    ((memVMO_const _).add (hA.const_smul t)) (Λ := 1 + Λ)
    (fun y => by
      have h₁ : ‖(1 - t) • ContinuousLinearMap.id ℝ E‖ ≤ 1 - t := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
        exact mul_le_of_le_one_right (sub_nonneg.2 ht.2) ContinuousLinearMap.norm_id_le
      have h₂ : ‖t • A y‖ ≤ t * Λ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left (hAΛ y) ht.1
      push_cast
      linarith [norm_add_le ((1 - t) • ContinuousLinearMap.id ℝ E) (t • A y),
        mul_nonneg (sub_nonneg.2 ht.2) Λ.coe_nonneg, ht.1])
    hW hΩW (lt_min one_pos hlam)
    (fun y hy => ContinuousLinearMap.min_one_mul_norm_sq_le_inner_one_sub_smul_id_add_smul_apply
      (hell y hy) ht)
    (c₀ := fun x => t * c₀ x) (hc.const_mul t)
    (hcκ.mono fun x hx => abs_mul_le_of_abs_le_one ((abs_of_nonneg ht.1).trans_le ht.2) hx)
    (hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos ht.1 hx)
  refine ⟨C, fun u hu0 => hC u _ hu0 ?_⟩
  filter_upwards [ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply (b := 0) hT₀
    (fun u => (hT₁ u).mono fun x hx => by simpa using hx) t u] with x hx
  simpa using hx

/-- **The Dirichlet problem in `W^{2,p}` for VMO coefficients and no drift**
(Chiarenza–Frasca–Longo, Theorem 4.4, for `p > 2` with `p ≥ n + 1`). Let `Ω ⊆ ℝ^{n+1}` be a
bounded open set with `C^{1,1}` graph boundary (`Set.HasC11GraphBoundary`). Let `A` be a field of
endomorphisms of `ℝ^{n+1}` of vanishing mean oscillation, neither symmetric nor continuous in
general, bounded by `Λ` and elliptic with constant `λ > 0` on an open set `W` containing
`closure Ω`, and let `c` be measurable with `|c| ≤ κ` and `c ≤ 0` almost everywhere on `Ω`. Then
for every `f ∈ Lᵖ(Ω)` there is exactly one `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with
`tr (A ∘ D²u) + c u = f` almost everywhere on `Ω`. Its norm is bounded by a multiple of `‖f‖`
(`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_memVMO`). In the
plane (`n = 1`) this is the whole range `2 < p < ∞`. -/
theorem existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_mul_eq_of_memVMO
    (hp : 2 < p) (hp_top : p ≠ ⊤) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    (f : Lp ℝ p (volume.restrict (Omega : Set E))) :
    ∃! u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x := by
  -- The operators `T₀ = Δ` and `T₁ = L` on `W^{2,p}(Ω)`.
  obtain ⟨T₀, hT₀⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (μ := volume) (Omega := Omega) (A := fun _ => ContinuousLinearMap.id ℝ E) (Λ := 1)
    aestronglyMeasurable_const (ae_of_all _ fun _ => ContinuousLinearMap.norm_id_le) (b := 0)
    (β := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) (c := 0) (γ := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
  obtain ⟨T₁, hT₁', hT₁f⟩ :=
    exists_continuousLinearMap_eq_iff_ae_traceCLM_comp_add_mul_eq (p := p) hA hAΛ hc hcκ
  have hT₀' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x) :=
    fun u => (hT₀ u).mono fun x hx => by simpa using hx
  -- Each `(1 - t) T₀ + t T₁` is bounded below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, and the Laplacian
  -- `T₀` is onto from it, so by the method of continuity `T₁` is bijective from it.
  refine (existsUnique_congr fun u => and_congr_right fun _ => hT₁f u f).1
    (existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (fun t ht => exists_norm_le_mul_norm_lineMap_apply_of_add_mul hp hp_top hpn hΩ hbdry hA hAΛ
        hW hΩW hlam hell hc hcκ hc0 hT₀' hT₁' ht) (fun g => ?_) f)
  obtain ⟨u, hu0, hu⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary
      (ENNReal.one_lt_two.trans hp) hp_top hΩ hbdry g
  refine ⟨u, hu0, Lp.ext ?_⟩
  filter_upwards [hT₀' u, hu] with x h₁ h₂
  rw [h₁, h₂]

end PDE

end TauCeti

end
