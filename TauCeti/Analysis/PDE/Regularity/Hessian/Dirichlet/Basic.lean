/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Trace
public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary
public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Regularity
public import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
public import TauCeti.Analysis.Sobolev.Wkp.Compactness
public import TauCeti.Analysis.Sobolev.Wkp.Exponent
public import TauCeti.Analysis.Sobolev.Wkp.FirstOrderZero
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary.Regularity
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.LpSeminorm.PosPart
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The `W^{2,p}` Dirichlet problem with continuous coefficients: estimate and uniqueness

Let `Ω ⊆ ℝ × E` be a bounded open set with `C^{1,1}` boundary, whose height functions are
differentiable with locally Lipschitz derivative, and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

be a non-divergence-form operator whose principal coefficients `A` are continuous up to the boundary
and elliptic there, with `b` and `c` bounded and measurable. This file turns the boundary
Calderón–Zygmund estimate `‖D²u‖ ≤ C (‖L u‖ + ‖∇u‖ + ‖u‖)`
(`TauCeti.exists_norm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`)
into the a priori estimates of the Dirichlet problem `L u = f` in `Ω`,
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, `1 < p < ∞`. Norms are those of `W^{2,p}(Ω)` and `Lᵖ(Ω)`.

* **Gilbarg–Trudinger, Theorem 9.14.** `‖u‖_{W^{2,p}} ≤ C (‖L u‖ + ‖u‖_{Lᵖ})`
  (`TauCeti.exists_norm_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`). The
  lower-order terms are absorbed by Ehrling's inequality, which holds since `Ω` is a bounded
  Lipschitz domain (`TauCeti.exists_isLipschitzDomainWith_of_isBounded_of_locallyLipschitz_fderiv`).
* **Uniqueness.** For `b = 0`, `c ≤ 0` and `p ≥ n = dim (ℝ × E)`, a solution of `L u = 0` in
  `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` vanishes
  (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero`). This needs neither the
  continuity of `A`, only its positive definiteness almost everywhere, nor more than a bounded
  Lipschitz domain in any finite-dimensional inner product space.
  Some sign condition on `c` is needed: `sin x` on `(0, π)` solves `u'' + u = 0`.
  More generally, for `n < 2p` it suffices that the solution lie in `W^{2,q}`, `q ≥ n`, near every
  compact subset of `Ω`
  (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_wkpLoc`). For `p < n`,
  where `u` need not lie in `W^{2,n}(Ω)`, interior regularity supplies this when `A` has vanishing
  mean oscillation (in the `TauCeti` namespace,
  `eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_memVMO`), but not for discontinuous
  `A` in general.
  With a drift `b` the same holds for `p ≥ n` whenever `|b|ⁿ / det S` is integrable, `S` the
  symmetric part of `A`
  (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero`). In particular
  it holds for `A` measurable and uniformly elliptic almost everywhere and `b` bounded, on a bounded
  Lipschitz domain in any finite-dimensional inner product space, since then `det S ≥ λⁿ` (in the
  `TauCeti` namespace,
  `eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_uniformlyElliptic`).
  As without drift, for `n < 2p` it suffices that the solution lie in `W^{2,q}` near every compact
  subset of `Ω`, `q ≥ n` (in the `TauCeti` namespace,
  `eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_wkpLoc`); for `A` of
  vanishing mean oscillation interior regularity supplies this (in the `TauCeti` namespace,
  `eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_memVMO`).
  For continuous
  `A` and bounded `b` uniqueness holds for every `1 < p < ∞`
  (in the `TauCeti` namespace,
  `eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_locallyLipschitz_fderiv`,
  which needs only a `C^{1,1}` boundary): by Gilbarg–Trudinger's Lemma 9.16 a solution in
  `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` lies in `W^{2,q}(Ω) ∩ W^{1,q}_0(Ω)` for every finite `q ≥ p`, in
  particular for some `q ≥ n`.
* **The `Lᵖ` bound.** For `b = 0`, `c ≤ 0` and `n ≤ p < ∞`, on a bounded Lipschitz domain, the
  Aleksandrov–Bakelman–Pucci estimate makes uniqueness quantitative: a solution of `L u = f` in
  `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` satisfies `‖u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`, with `C` depending only on `Ω`,
  `p` and the ellipticity constant `λ` of `A`, and not otherwise on `A` or `c` (in the `TauCeti`
  namespace,
  `exists_norm_value_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_isLipschitzDomain`).
  With a drift `‖b‖ ≤ β` the same holds for `n ≤ p < ∞`, with `C` depending only on `Ω`, `p`, `λ`
  and `β`, by the Aleksandrov–Bakelman–Pucci estimate with a drift: this is
  `exists_norm_value_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_isLipschitzDomain`
  in the `TauCeti` namespace.
* **Gilbarg–Trudinger, Lemma 9.17.** For `c ≤ 0` and `1 < p < ∞`, the uniqueness removes the
  `Lᵖ` norm of `u`: `‖u‖_{W^{2,p}} ≤ C ‖L u‖`
  (`TauCeti.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq`).
  For constant coefficients the constant is uniform over the class of matrices `A` with
  `λ ‖ξ‖² ≤ ⟪A ξ, ξ⟫` and `‖A‖ ≤ Λ`
  (`TauCeti.exists_norm_le_of_traceCLM_comp_iteratedGradient_eq_of_norm_le`), and in the form
  `λ ‖u‖_{W^{2,p}} ≤ C ‖L u‖` its constant depends on `λ` and `Λ` only through a bound
  `K ≥ Λ / λ` (`TauCeti.exists_mul_norm_le_of_traceCLM_comp_iteratedGradient_eq_of_norm_le_mul`).

## The arguments

For uniqueness, `n < 2p` makes `u` have a representative `ū` continuous on `closure Ω`, by
Morrey's embedding on Lipschitz domains, which vanishes on `frontier Ω` since `u ∈ W^{1,p}_0(Ω)`
(`TauCeti.Wkp.exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain`). The weak
maximum principle for strong subsolutions in `W^{2,n}_loc`
(`TauCeti.PDE.le_of_traceCLM_comp_iteratedGradient_add_mul_nonneg_le_frontier_of_wkpLoc`), applied
to `u` and `-u`, gives `ū = 0`. For `p ≥ n` the hypothesis in `W^{2,n}_loc` holds with `V = Ω` and
`u` itself. With a drift, the weak maximum principle with a drift
(`TauCeti.PDE.le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_nonneg_le_frontier`) and its
form in `W^{2,n}_loc` apply in the same way.
On a `C^{1,1}` domain, Gilbarg–Trudinger's Lemma 9.16 (in the `TauCeti` namespace,
`exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq`)
puts a solution of `L u = 0` in `W^{2,q}(Ω) ∩ W^{1,q}_0(Ω)` with `q = max p n`, and the case
`p ≥ n` applies to it. There `|b|ⁿ / det S` is bounded, since `det S` is continuous up to the
compact boundary and positive on `closure Ω`.

For Lemma 9.17, `u ↦ L u` is a bounded operator `W^{2,p}(Ω) → Lᵖ(Ω)`
(`TauCeti.exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul`): `A` is bounded on `Ω` by its
continuity on the compact set `closure Ω`. On the closed subspace of `u` with zero boundary values,
Theorem 9.14 is an estimate `‖u‖ ≤ C ‖L u‖ + ‖K u‖` with `K` a multiple of the compact inclusion
`W^{2,p}(Ω) → Lᵖ(Ω)` (Rellich–Kondrachov), and `L` is injective there by uniqueness, so `L` is
bounded below there (`TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule`). For constant
coefficients, `u ↦ tr (A ∘ D²u)` depends linearly, hence continuously, on `A`, and the class of
`A` is compact, so a perturbation argument over a finite cover
(`IsCompact.exists_forall_norm_le_mul_norm_apply`) makes the constant uniform in `A`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 9.14 and 9.15 and Lemmas 9.16 and 9.17.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Filter Module
open scoped ENNReal NNReal Topology

namespace TauCeti

open Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The global estimate for the Dirichlet problem** (Gilbarg–Trudinger, Theorem 9.14). Let
`1 < p < ∞` and let `Ω ⊆ ℝ × E` be a bounded open set with `C^{1,1}` boundary: near each boundary
point, in rigid coordinates, `Ω` lies above the graph of a differentiable function with locally
Lipschitz derivative. Let `A` be continuous
within `Ω` and elliptic at every point of `closure Ω`, and let `b`, `c` be measurable and
bounded. Then there is `C` such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere satisfies
`‖u‖_{W^{2,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. -/
theorem exists_norm_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph (hp : 1 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
      (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
        traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
      ‖u‖ ≤ C * (‖f‖ + ‖value 2 u‖) := by
  have hA : AEStronglyMeasurable A (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
    ContinuousOn.aestronglyMeasurable (fun x hx => hcont x (subset_closure hx))
      Omega.isOpen.measurableSet
  obtain ⟨C₀, hC₀⟩ :=
    exists_norm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph hp
      hp_top hΩ hbdry hA hcont hell hb hbβ hc hcγ
  -- A height function with continuous derivative makes `Ω` a Lipschitz domain.
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_of_isBounded_of_locallyLipschitz_fderiv hΩ hbdry
  -- Ehrling's inequality on the Lipschitz domain `Ω` absorbs the lower-order terms.
  obtain ⟨D, -, hD⟩ := exists_norm_le_of_norm_iteratedGradient_succ_le_add_of_isCompactOperator
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain (mu := volume) (p := p) hL.isLipschitzDomain
      hΩ 1) C₀
  exact ⟨D, fun u f hu0 heq => hD u ‖f‖ (norm_nonneg f) (hC₀ u f hu0 heq)⟩

/-- On a set `Ω` of finite measure, lowering the exponent of `u ∈ W^{2,q}(Ω)` to `p ≤ q` keeps
the equation `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω`, for any function `f`. -/
theorem ae_traceCLM_comp_ofExponentLEL_add_inner_add_mul_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure F} [μ.IsAddHaarMeasure] {Omega : Opens F}
    [IsFiniteMeasure (μ.restrict (Omega : Set F))] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    {A : F → F →L[ℝ] F} {b : F → F} {c : F → ℝ} {u : Wkp μ Omega q 2} {f : F → ℝ}
    (heq : ∀ᵐ x ∂μ.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) :
    ∀ᵐ x ∂μ.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 (ofExponentLEL hpq 2 u) x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 (ofExponentLEL hpq 2 u)) x⟫_ℝ +
          c x * value 2 (ofExponentLEL hpq 2 u) x = f x := by
  filter_upwards [heq, iteratedGradient_ofExponentLEL_ae hpq 1 u,
    iteratedGradient_lowerOrder_ofExponentLEL_ae hpq 0 u, value_ofExponentLEL_ae hpq 2 u]
    with x h₁ h₂ h₃ h₄
  rw [h₂, h₃, h₄, h₁]

section Uniqueness

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A Sobolev function whose value is almost everywhere a function `ū` with `ū ≤ 0` and `-ū ≤ 0`
on `Ω` vanishes. This closes the uniqueness theorems below, where the weak maximum principle,
applied to `u` and to `-u`, gives the two inequalities. -/
private theorem eq_zero_of_value_ae_eq_of_le_zero_of_neg_le_zero {Omega : Opens F}
    {u : Wkp (volume : Measure F) Omega p 2} {ū : F → ℝ}
    (huū : ⇑(value 2 u) =ᵐ[volume.restrict (Omega : Set F)] ū)
    (hle : ∀ x ∈ Omega, ū x ≤ 0) (hge : ∀ x ∈ Omega, -ū x ≤ 0) : u = 0 := by
  refine Wkp.ext 2 (Lp.ext (huū.trans ?_ |>.trans (value_zero_ae 2).symm))
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  exact le_antisymm (hle x hx) (neg_nonpos.1 (hge x hx))

/-- The frame of the uniqueness theorem with a drift below. Let `Ω ⊆ F` be a bounded open set of
dimension `n > 0`, let `n ≤ p` and let `u ∈ W^{2,p}(Ω)` agree almost everywhere with a function
`ū`, as Morrey's embedding gives, for `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` on a Lipschitz domain, with
`ū` continuous on `closure Ω` and vanishing on `frontier Ω`. Then `u` lies in `W^{2,n}(Ω)`, as some
`v` with the same value and Hessian. If `ū ≤ 0` and `-ū ≤ 0` on `Ω` for all such `v`, as the weak
maximum principle applied to `v` and `-v` gives, then `u = 0`. -/
private theorem eq_zero_of_forall_le_zero_and_neg_le_zero (hn : 0 < finrank ℝ F)
    (hpn : (finrank ℝ F : ℝ≥0∞) ≤ p) {Omega : Opens F} (hb : Bornology.IsBounded (Omega : Set F))
    {u : Wkp (volume : Measure F) Omega p 2} {ū : F → ℝ}
    (huū : ⇑(value 2 u) =ᵐ[volume.restrict (Omega : Set F)] ū)
    (h : ∀ [Fact (1 ≤ (finrank ℝ F : ℝ≥0∞))] (v : Wkp (volume : Measure F) Omega (finrank ℝ F) 2),
      ⇑(value 2 v) =ᵐ[volume.restrict (Omega : Set F)] ⇑(value 2 u) →
      ⇑(iteratedGradient 1 v) =ᵐ[volume.restrict (Omega : Set F)] ⇑(iteratedGradient 1 u) →
      (∀ x ∈ Omega, ū x ≤ 0) ∧ ∀ x ∈ Omega, -ū x ≤ 0) :
    u = 0 := by
  -- `v = u ∈ W^{2,n}(Ω)`.
  have : Fact (1 ≤ (finrank ℝ F : ℝ≥0∞)) := ⟨Nat.one_le_cast.2 hn⟩
  have : IsFiniteMeasure (volume.restrict (Omega : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨hle, hge⟩ := h (ofExponentLEL hpn 2 u) (value_ofExponentLEL_ae hpn 2 u)
    (iteratedGradient_ofExponentLEL_ae hpn 1 u)
  exact eq_zero_of_value_ae_eq_of_le_zero_of_neg_le_zero huū hle hge

/-- Near a compact subset `K` of `Ω`, a function `u ∈ W^{2,p}(Ω)` that lies in `W^{2,q}` near `K`,
`q ≥ n`, is some `w ∈ W^{2,n}(V)` with the same value, gradient and Hessian on `V`. This is the form
in which the weak maximum principles in `W^{2,n}_loc` take the interior regularity of a solution. -/
private theorem exists_wkp_finrank_of_wkpLoc [Fact (1 ≤ (finrank ℝ F : ℝ≥0∞))] {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hqn : (finrank ℝ F : ℝ≥0∞) ≤ q) {Omega : Opens F}
    (hb : Bornology.IsBounded (Omega : Set F)) {u : Wkp (volume : Measure F) Omega p 2}
    {K : Set F} (hloc : ∃ V : Opens F, K ⊆ V ∧ V ≤ Omega ∧ ∃ v : Wkp (volume : Measure F) V q 2,
      ⇑(value 2 v) =ᵐ[volume.restrict (V : Set F)] ⇑(value 2 u)) :
    ∃ (V : Opens F) (w : Wkp (volume : Measure F) V (finrank ℝ F) 2), K ⊆ V ∧ V ≤ Omega ∧
      ⇑(value 2 w) =ᵐ[volume.restrict (V : Set F)] ⇑(value 2 u) ∧
      ⇑(iteratedGradient 1 w) =ᵐ[volume.restrict (V : Set F)] ⇑(iteratedGradient 1 u) ∧
      ⇑(iteratedGradient 0 (lowerOrder 1 w)) =ᵐ[volume.restrict (V : Set F)]
        ⇑(iteratedGradient 0 (lowerOrder 1 u)) := by
  obtain ⟨V, hKV, hVΩ, v, hv⟩ := hloc
  have : IsFiniteMeasure (volume.restrict (V : Set F)) :=
    isFiniteMeasure_restrict.2 (hb.subset hVΩ).measure_lt_top.ne
  -- `w = v ∈ W^{2,n}(V)`, compared with the restriction of `u` to `V`.
  have hw : ⇑(value 2 (ofExponentLEL hqn 2 v)) =ᵐ[volume.restrict (V : Set F)]
      ⇑(value 2 (restrictL hVΩ 2 u)) :=
    (value_ofExponentLEL_ae hqn 2 v).trans (hv.trans (value_restrictL_ae hVΩ 2 u).symm)
  have hG := iteratedGradient_ae_eq_of_value_ae_eq 0 (z₁ := lowerOrder 1 (ofExponentLEL hqn 2 v))
    (z₂ := lowerOrder 1 (restrictL hVΩ 2 u)) (by simpa only [value_succ] using hw)
  rw [lowerOrder_restrictL] at hG
  exact ⟨V, ofExponentLEL hqn 2 v, hKV, hVΩ, hw.trans (value_restrictL_ae hVΩ 2 u),
    (iteratedGradient_ae_eq_of_value_ae_eq 1 hw).trans (iteratedGradient_restrictL_ae hVΩ 1 u),
    hG.trans (iteratedGradient_restrictL_ae hVΩ 0 _)⟩

/-- Negation preserves solutions: if `w ∈ W^{2,r}(V)` solves `tr (A ∘ D²w) + ⟪b, ∇w⟫ + c w = 0`
almost everywhere on `V`, then so does `-w`. The uniqueness theorems with a drift apply the weak
maximum principle to `-w` in this form. -/
private theorem ae_traceCLM_comp_iteratedGradient_add_inner_add_mul_neg_eq_zero {V : Opens F}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {w : Wkp (volume : Measure F) V r 2} {A : F → F →L[ℝ] F}
    {b : F → F} {c : F → ℝ}
    (h : ∀ᵐ y ∂volume.restrict (V : Set F), traceCLM ℝ F (A y ∘L iteratedGradient 1 w y) +
      ⟪b y, iteratedGradient 0 (lowerOrder 1 w) y⟫_ℝ + c y * value 2 w y = 0) :
    ∀ᵐ y ∂volume.restrict (V : Set F), traceCLM ℝ F (A y ∘L iteratedGradient 1 (-w) y) +
      ⟪b y, iteratedGradient 0 (lowerOrder 1 (-w)) y⟫_ℝ + c y * value 2 (-w) y = 0 := by
  have hG : ⇑(iteratedGradient 0 (lowerOrder 1 (-w))) =ᵐ[volume.restrict (V : Set F)]
      -⇑(iteratedGradient 0 (lowerOrder 1 w)) := by
    rw [← lowerOrderL_apply, map_neg, lowerOrderL_apply]
    exact iteratedGradient_neg_ae 0 _
  filter_upwards [h, value_neg_ae 2 w, iteratedGradient_neg_ae 1 w, hG] with y hy hnv hnD hnG
  simp only [hnD, hnv, hnG, Pi.neg_apply]
  rw [ContinuousLinearMap.comp_neg, map_neg, inner_neg_right]
  linarith

/-- The weak maximum principle step of the uniqueness theorems without drift: let `Ω ⊆ F` be a
bounded open set of dimension `n > 0` and let `q ≥ n`. If `u ∈ W^{2,p}(Ω)` solves
`tr (A ∘ D²u) + c u = 0` almost everywhere on `Ω`, lies in `W^{2,q}` near every compact subset of
`Ω`, and agrees almost everywhere with a function `ū` continuous on `closure Ω` and vanishing on
`frontier Ω`, then `u = 0`. -/
private theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_continuousOn
    (hn : 0 < finrank ℝ F) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hqn : (finrank ℝ F : ℝ≥0∞) ≤ q)
    {Omega : Opens F} (hb : Bornology.IsBounded (Omega : Set F)) {A : F → F →L[ℝ] F}
    (hA : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫_ℝ)
    {c : F → ℝ} (hc : ∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0)
    {u : Wkp (volume : Measure F) Omega p 2} {ū : F → ℝ}
    (hcont : ContinuousOn ū (closure (Omega : Set F)))
    (huū : ⇑(value 2 u) =ᵐ[volume.restrict (Omega : Set F)] ū)
    (hfr : EqOn ū 0 (frontier (Omega : Set F)))
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) + c x * value 2 u x = 0)
    (hloc : ∀ K ⊆ (Omega : Set F), IsCompact K →
      ∃ V : Opens F, K ⊆ V ∧ V ≤ Omega ∧ ∃ v : Wkp (volume : Measure F) V q 2,
        ⇑(value 2 v) =ᵐ[volume.restrict (V : Set F)] ⇑(value 2 u)) :
    u = 0 := by
  have : Fact (1 ≤ (finrank ℝ F : ℝ≥0∞)) := ⟨Nat.one_le_cast.2 hn⟩
  -- Near each compact subset of `Ω`, `u` is some `w ∈ W^{2,n}(V)` solving the equation on `V`.
  have hloc' : ∀ K ⊆ (Omega : Set F), IsCompact K →
      ∃ (V : Opens F) (w : Wkp (volume : Measure F) V (finrank ℝ F) 2),
        K ⊆ V ∧ ⇑(value 2 w) =ᵐ[volume.restrict (V : Set F)] ū ∧
        ∀ᵐ y ∂volume.restrict (V : Set F),
          traceCLM ℝ F (A y ∘L iteratedGradient 1 w y) + c y * value 2 w y = 0 := by
    intro K hK hKc
    obtain ⟨V, w, hKV, hVΩ, hw, hD, -⟩ := exists_wkp_finrank_of_wkpLoc hqn hb (hloc K hK hKc)
    refine ⟨V, w, hKV, hw.trans (ae_restrict_of_ae_restrict_of_subset hVΩ huū), ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVΩ heq, hD, hw] with y hy hDy hwy
    rw [hDy, hwy, hy]
  -- The weak maximum principle in `W^{2,n}_loc`, applied to `w` and to `-w`, gives `ū = 0`.
  have hle (x : F) (hx : x ∈ Omega) : ū x ≤ 0 :=
    PDE.le_of_traceCLM_comp_iteratedGradient_add_mul_nonneg_le_frontier_of_wkpLoc hb rfl hcont
      (fun K hK hKc => by
        obtain ⟨V, w, hKV, hw, hL⟩ := hloc' K hK hKc
        exact ⟨V, w, hKV, hw, hL.mono fun y hy => hy.ge⟩)
      hA hc le_rfl (fun z hz => (hfr hz).le) hx
  have hge (x : F) (hx : x ∈ Omega) : -ū x ≤ 0 :=
    PDE.le_of_traceCLM_comp_iteratedGradient_add_mul_nonneg_le_frontier_of_wkpLoc (ū := -ū) hb rfl
      hcont.neg
      (fun K hK hKc => by
        obtain ⟨V, w, hKV, hw, hL⟩ := hloc' K hK hKc
        refine ⟨V, -w, hKV, (value_neg_ae 2 w).trans hw.neg, ?_⟩
        filter_upwards [hL, value_neg_ae 2 w, iteratedGradient_neg_ae 1 w] with y hy hnv hnD
        simp only [hnD, hnv, Pi.neg_apply]
        rw [ContinuousLinearMap.comp_neg, map_neg]
        linarith)
      hA hc le_rfl (fun z hz => by simp [hfr hz]) hx
  exact eq_zero_of_value_ae_eq_of_le_zero_of_neg_le_zero huū hle hge

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Uniqueness for the Dirichlet problem with strong solutions in `W^{2,n}_loc`.** Let `Ω` be a
bounded Lipschitz domain in a nontrivial finite-dimensional real inner product space `F` of
dimension `n`, modelled on `E` (`Set.IsLipschitzDomain`), let `n < 2p` and `p < ∞`, and let
`q ≥ n`. Let `A(x)` be positive definite, `⟪A(x) ξ, ξ⟫ > 0` for `ξ ≠ 0`, and let `c(x) ≤ 0`, for
almost every `x ∈ Ω`. If `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `tr (A ∘ D²u) + c u = 0` almost
everywhere on `Ω` and lies in `W^{2,q}` near every compact subset of `Ω`, then `u = 0`. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_wkpLoc [Nontrivial F]
    (hp_top : p ≠ ⊤) (hpn : (finrank ℝ F : ℝ≥0∞) < 2 * p) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hqn : (finrank ℝ F : ℝ≥0∞) ≤ q) {Omega : Opens F} (hΩ : (Omega : Set F).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set F)) {A : F → F →L[ℝ] F}
    (hA : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫_ℝ)
    {c : F → ℝ} (hc : ∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0)
    {u : Wkp (volume : Measure F) Omega p 2}
    (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) + c x * value 2 u x = 0)
    (hloc : ∀ K ⊆ (Omega : Set F), IsCompact K →
      ∃ V : Opens F, K ⊆ V ∧ V ≤ Omega ∧ ∃ v : Wkp (volume : Measure F) V q 2,
        ⇑(value 2 v) =ᵐ[volume.restrict (V : Set F)] ⇑(value 2 u)) :
    u = 0 := by
  -- By Morrey's embedding `u` has a representative `ū`, continuous on `closure Ω`, zero on `∂Ω`.
  obtain ⟨ū, hcont, huū, hfr⟩ :=
    exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain hp_top hpn hΩ hb hu0
  exact eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_continuousOn
    Module.finrank_pos hqn hb hA hc hcont huū hfr heq hloc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Uniqueness for the Dirichlet problem with strong solutions.** Let `Ω` be a bounded Lipschitz
domain in a nontrivial finite-dimensional real inner product space `F` of dimension `n`, modelled
on `E` (`Set.IsLipschitzDomain`), and let `n ≤ p < ∞`. Let `A(x)` be positive definite,
`⟪A(x) ξ, ξ⟫ > 0` for `ξ ≠ 0`, and let `c(x) ≤ 0`, for almost every `x ∈ Ω`. If
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `tr (A ∘ D²u) + c u = 0` almost everywhere on `Ω`, then
`u = 0`. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero
    [Nontrivial F] (hp_top : p ≠ ⊤) (hpn : (finrank ℝ F : ℝ≥0∞) ≤ p) {Omega : Opens F}
    (hΩ : (Omega : Set F).IsLipschitzDomain E) (hb : Bornology.IsBounded (Omega : Set F))
    {A : F → F →L[ℝ] F}
    (hA : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫_ℝ)
    {c : F → ℝ} (hc : ∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0)
    {u : Wkp (volume : Measure F) Omega p 2} (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) + c x * value 2 u x = 0) :
    u = 0 := by
  -- By Morrey's embedding, `n < 2 p`, `u` has a continuous representative vanishing on the
  -- frontier.
  obtain ⟨ū, hcont, huū, hfr⟩ :=
    exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain hp_top
      (ENNReal.lt_two_mul_of_le (zero_lt_one.trans_le Fact.out).ne' hp_top hpn) hΩ hb hu0
  exact eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_continuousOn
    Module.finrank_pos hpn hb hA hc hcont huū hfr heq fun _ hK _ => ⟨Omega, hK, le_rfl, u, .rfl⟩

/-- The Hölder step of the `Lᵖ` bounds for the Dirichlet problem below. Let `Ω ⊆ F` be a bounded
open set of dimension `n`, let `n ≤ p < ∞` and `K ≥ 0`, and let `u ∈ W^{2,p}(Ω)` agree almost
everywhere with a function `ū` such that `|ū| ≤ K ‖f‖_{Lⁿ(Ω)}` on `Ω`, for some `f ∈ Lᵖ(Ω)`. Then
`‖u‖_{Lᵖ(Ω)} ≤ |Ω|^{1/p} K |Ω|^{1/n - 1/p} ‖f‖_{Lᵖ(Ω)}`, by Hölder's inequality
`‖f‖_{Lⁿ(Ω)} ≤ |Ω|^{1/n - 1/p} ‖f‖_{Lᵖ(Ω)}`. -/
private theorem norm_value_le_of_forall_abs_le_mul_eLpNorm [Nontrivial F] (hp_top : p ≠ ⊤)
    (hpn : (finrank ℝ F : ℝ≥0∞) ≤ p) {Omega : Opens F} (hb : Bornology.IsBounded (Omega : Set F))
    {K : ℝ} (hK : 0 ≤ K) {u : Wkp (volume : Measure F) Omega p 2} {ū : F → ℝ}
    (huū : ⇑(value 2 u) =ᵐ[volume.restrict (Omega : Set F)] ū)
    (f : Lp ℝ p ((volume : Measure F).restrict (Omega : Set F)))
    (hū : ∀ x ∈ Omega, eLpNorm f (finrank ℝ F) (volume.restrict (Omega : Set F)) ≠ ∞ →
      |ū x| ≤ K * (eLpNorm f (finrank ℝ F) (volume.restrict (Omega : Set F))).toReal) :
    ‖value 2 u‖ ≤ (volume (Omega : Set F) ^ p.toReal⁻¹).toReal * K *
      (volume (Omega : Set F) ^ (1 / (finrank ℝ F : ℝ≥0∞).toReal - 1 / p.toReal)).toReal *
        ‖f‖ := by
  set n := finrank ℝ F
  have : IsFiniteMeasure (volume.restrict (Omega : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  set V := volume (Omega : Set F)
  have ha_ne : V ^ (1 / (n : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le
      (by simp [n, Module.finrank_pos]) (ENNReal.toReal_mono hp_top hpn))) hb.measure_lt_top.ne
  have hfn : eLpNorm f n (volume.restrict (Omega : Set F)) ≤
      eLpNorm f p (volume.restrict (Omega : Set F)) *
        V ^ (1 / (n : ℝ≥0∞).toReal - 1 / p.toReal) := by
    simpa only [Measure.restrict_apply_univ] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpn (Lp.aestronglyMeasurable f)
  have hfn_ne : eLpNorm f n (volume.restrict (Omega : Set F)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) ha_ne) hfn
  -- `|ū| ≤ K ‖f‖_{Lⁿ}` on `Ω`, so `‖u‖_{Lᵖ} ≤ |Ω|^{1/p} K ‖f‖_{Lⁿ}`.
  have hae : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      ‖value 2 u x‖ ≤ K * (eLpNorm f n (volume.restrict (Omega : Set F))).toReal := by
    filter_upwards [huū, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    rw [hx, Real.norm_eq_abs]
    exact hū x hxΩ hfn_ne
  calc ‖value 2 u‖ ≤
        (V ^ p.toReal⁻¹).toReal * (K * (eLpNorm f n (volume.restrict (Omega : Set F))).toReal) := by
        simpa only [measureUnivNNReal, Measure.restrict_apply_univ, ENNReal.coe_toNNReal_eq_toReal,
          ENNReal.toReal_rpow] using Lp.norm_le_of_ae_bound (by positivity) hae
    _ ≤ (V ^ p.toReal⁻¹).toReal * (K * ((eLpNorm f p (volume.restrict (Omega : Set F))).toReal *
        (V ^ (1 / (n : ℝ≥0∞).toReal - 1 / p.toReal)).toReal)) := by
        gcongr
        simpa only [ENNReal.toReal_mul] using
          ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) ha_ne) hfn
    _ = _ := by rw [Lp.norm_def]; ring

/-- The final step of the Aleksandrov–Bakelman–Pucci bounds below, combining the estimates for `u`
and for `-u`. Let `f ∈ Lⁿ` and `K ≥ 0`. If `a ≤ K ‖f⁻‖_{Lⁿ}` and `-a ≤ K ‖(-f)⁻‖_{Lⁿ}`, each as
soon as the negative part on the right has finite norm, then `|a| ≤ K ‖f‖_{Lⁿ}`. -/
private theorem abs_le_mul_eLpNorm_of_le_mul_eLpNorm_negPart {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ≥0∞} {f : α → ℝ} (hf : eLpNorm f q μ ≠ ∞) {K a : ℝ} (hK : 0 ≤ K)
    (hle : eLpNorm (fun y => (f y)⁻) q μ ≠ ∞ → a ≤ K * (eLpNorm (fun y => (f y)⁻) q μ).toReal)
    (hge : eLpNorm (fun y => ((-f) y)⁻) q μ ≠ ∞ →
      -a ≤ K * (eLpNorm (fun y => ((-f) y)⁻) q μ).toReal) :
    |a| ≤ K * (eLpNorm f q μ).toReal := by
  -- The negative parts of `f` and `-f` are at most `|f|`.
  have hfm := aestronglyMeasurable_of_eLpNorm_ne_top hf
  have hfneg := eLpNorm_negPart_le hfm q
  have hfpos := (eLpNorm_negPart_le hfm.neg q).trans_eq (eLpNorm_neg f _ _)
  have hge' := (hge (ne_top_of_le_ne_top hf hfpos)).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf hfpos) hK)
  rw [abs_le]
  exact ⟨by linarith, (hle (ne_top_of_le_ne_top hf hfneg)).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf hfneg) hK)⟩

/-- The Aleksandrov–Bakelman–Pucci step of the `Lᵖ` bound below. Let `Ω ⊆ F` be a bounded open set
of dimension `n`, let `n ≤ p`, and let `u ∈ W^{2,p}(Ω)` agree almost everywhere with a function `ū`
continuous on `closure Ω` and vanishing on `frontier Ω`. If `u` solves `tr (A ∘ D²u) + c u = f`
almost everywhere on `Ω`, with `λ ‖ξ‖² ≤ ⟪A ξ, ξ⟫`, `c ≤ 0` and `f ∈ Lⁿ(Ω)`, then
`|ū| ≤ diam Ω / (n λ |B(0, 1)|^{1/n}) ‖f‖_{Lⁿ(Ω)}` on `Ω`. -/
private theorem abs_le_mul_eLpNorm_of_traceCLM_comp_iteratedGradient_add_mul_eq [Nontrivial F]
    (hpn : (finrank ℝ F : ℝ≥0∞) ≤ p) {Omega : Opens F} (hb : Bornology.IsBounded (Omega : Set F))
    {lam : ℝ} (hlam : 0 < lam) {A : F → F →L[ℝ] F}
    (hA : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {c : F → ℝ} (hc : ∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0)
    {u : Wkp (volume : Measure F) Omega p 2} {ū : F → ℝ}
    (hcont : ContinuousOn ū (closure (Omega : Set F)))
    (huū : ⇑(value 2 u) =ᵐ[volume.restrict (Omega : Set F)] ū)
    (hfr : EqOn ū 0 (frontier (Omega : Set F))) {f : F → ℝ}
    (hf : eLpNorm f (finrank ℝ F) (volume.restrict (Omega : Set F)) ≠ ∞)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) + c x * value 2 u x = f x)
    {x : F} (hx : x ∈ Omega) :
    |ū x| ≤ diam (Omega : Set F) / (finrank ℝ F * lam *
        (volume (ball (0 : F) 1)).toReal ^ (finrank ℝ F : ℝ)⁻¹) *
      (eLpNorm f (finrank ℝ F) (volume.restrict (Omega : Set F))).toReal := by
  have : Fact (1 ≤ (finrank ℝ F : ℝ≥0∞)) := ⟨Nat.one_le_cast.2 Module.finrank_pos⟩
  have : IsFiniteMeasure (volume.restrict (Omega : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hK : 0 ≤ diam (Omega : Set F) / (finrank ℝ F * lam *
      (volume (ball (0 : F) 1)).toReal ^ (finrank ℝ F : ℝ)⁻¹) := by
    positivity
  -- `u ∈ W^{2,n}(Ω)` with the same value and Hessian.
  set v := ofExponentLEL hpn 2 u
  have hv := value_ofExponentLEL_ae hpn 2 u
  have hD := iteratedGradient_ofExponentLEL_ae hpn 1 u
  -- The Aleksandrov–Bakelman–Pucci estimate for `v` and for `-v`.
  refine abs_le_mul_eLpNorm_of_le_mul_eLpNorm_negPart hf hK (fun hfneg => ?_) (fun hfpos => ?_)
  · exact (PDE.le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_mul hb rfl
      v hcont (hv.trans huū) hlam hA hc hfneg (by
        filter_upwards [heq, hv, hD] with y hy hvy hDy
        rw [hvy, hDy, hy]) le_rfl (fun z hz => (hfr hz).le) hx).trans_eq (zero_add _)
  · exact (PDE.le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_mul hb rfl
      (-v) hcont.neg ((value_neg_ae 2 v).trans (hv.trans huū).neg) hlam hA hc
      (f := -f) hfpos (by
        filter_upwards [heq, hv, hD, value_neg_ae 2 v, iteratedGradient_neg_ae 1 v]
          with y hy hvy hDy hnv hnD
        simp only [hnv, hnD, Pi.neg_apply]
        rw [ContinuousLinearMap.comp_neg, map_neg, hvy, hDy]
        linarith [hy]) le_rfl (fun z hz => by simp [hfr hz]) hx).trans_eq (zero_add _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The `Lᵖ` bound for the Dirichlet problem with strong solutions, uniformly in the
coefficients.** Let `Ω` be a bounded Lipschitz domain in a nontrivial finite-dimensional real inner
product space `F` of dimension `n`, modelled on `E` (`Set.IsLipschitzDomain`), let `n ≤ p < ∞` and
`λ > 0`. There is a constant `C`, depending only on `Ω`, `p` and `λ`, with the following property.
Let `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` and `c(x) ≤ 0` for almost every `x ∈ Ω`. If
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `tr (A ∘ D²u) + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω`,
then `‖u‖_{Lᵖ(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`. Nothing else is assumed of `A` and `c`: this is the
quantitative form of
`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero`, by the
Aleksandrov–Bakelman–Pucci estimate (Gilbarg–Trudinger, Theorem 9.1). -/
theorem exists_norm_value_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_isLipschitzDomain
    [Nontrivial F] (hp_top : p ≠ ⊤) (hpn : (finrank ℝ F : ℝ≥0∞) ≤ p) {Omega : Opens F}
    (hΩ : (Omega : Set F).IsLipschitzDomain E) (hb : Bornology.IsBounded (Omega : Set F))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ {A : F → F →L[ℝ] F} {c : F → ℝ},
      (∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ) →
      (∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0) →
      ∀ (u : Wkp (volume : Measure F) Omega p 2)
        (f : Lp ℝ p ((volume : Measure F).restrict (Omega : Set F))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set F),
          traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) + c x * value 2 u x = f x) →
        ‖value 2 u‖ ≤ C * ‖f‖ := by
  set K := diam (Omega : Set F) /
    (finrank ℝ F * lam * (volume (ball (0 : F) 1)).toReal ^ (finrank ℝ F : ℝ)⁻¹)
  refine ⟨(volume (Omega : Set F) ^ p.toReal⁻¹).toReal * K *
    (volume (Omega : Set F) ^ (1 / (finrank ℝ F : ℝ≥0∞).toReal - 1 / p.toReal)).toReal,
    fun {A c} hA hc u f hu0 heq => ?_⟩
  -- By Morrey's embedding, `u` has a representative `ū` continuous on `closure Ω`, zero on `∂Ω`.
  obtain ⟨ū, hcont, huū, hfr⟩ :=
    exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain hp_top
      (ENNReal.lt_two_mul_of_le (zero_lt_one.trans_le Fact.out).ne' hp_top hpn) hΩ hb hu0
  exact norm_value_le_of_forall_abs_le_mul_eLpNorm hp_top hpn hb (by positivity) huū f
    fun x hx hfn => abs_le_mul_eLpNorm_of_traceCLM_comp_iteratedGradient_add_mul_eq hpn hb hlam hA
      hc hcont huū hfr hfn heq hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Uniqueness for the Dirichlet problem with strong solutions and a drift.** Let `Ω` be a bounded
Lipschitz domain in a nontrivial finite-dimensional real inner product space `F` of dimension `n`,
modelled on `E` (`Set.IsLipschitzDomain`), and let `n ≤ p < ∞`. Let `A(x)` be positive definite,
`⟪A(x) ξ, ξ⟫ > 0` for `ξ ≠ 0`, and `c(x) ≤ 0`, for almost every `x ∈ Ω`, and let the drift `b`
satisfy `∫_Ω |b|ⁿ / det S < ∞` for the symmetric part `S = (A + A†) / 2` of `A`. If
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = 0` almost everywhere on
`Ω`, then `u = 0`. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero [Nontrivial F]
    (hp_top : p ≠ ⊤) (hpn : (finrank ℝ F : ℝ≥0∞) ≤ p) {Omega : Opens F}
    (hΩ : (Omega : Set F).IsLipschitzDomain E) (hb : Bornology.IsBounded (Omega : Set F))
    {A : F → F →L[ℝ] F} (hA : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫_ℝ)
    {b : F → F}
    (hbA : ∫⁻ x in (Omega : Set F), ENNReal.ofReal
      (‖b x‖ ^ finrank ℝ F / ((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det) ≠ ∞)
    {c : F → ℝ} (hc : ∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0)
    {u : Wkp (volume : Measure F) Omega p 2}
    (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = 0) :
    u = 0 := by
  obtain ⟨ū, hcont, huū, hfr⟩ :=
    exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain hp_top
      (ENNReal.lt_two_mul_of_le (zero_lt_one.trans_le Fact.out).ne' hp_top hpn) hΩ hb hu0
  -- Apply the weak maximum principle with drift to `v = u ∈ W^{2,n}(Ω)` and to `-v`.
  refine eq_zero_of_forall_le_zero_and_neg_le_zero Module.finrank_pos hpn hb huū
    fun v hv hD => ?_
  have hG : ⇑(iteratedGradient 0 (lowerOrder 1 v)) =ᵐ[volume.restrict (Omega : Set F)]
      ⇑(iteratedGradient 0 (lowerOrder 1 u)) :=
    iteratedGradient_ae_eq_of_value_ae_eq 0 (by simpa only [value_succ] using hv)
  have hL : ∀ᵐ y ∂volume.restrict (Omega : Set F), traceCLM ℝ F (A y ∘L iteratedGradient 1 v y) +
      ⟪b y, iteratedGradient 0 (lowerOrder 1 v) y⟫_ℝ + c y * value 2 v y = 0 := by
    filter_upwards [heq, hD, hv, hG] with y hy hDy hvy hGy
    rw [hDy, hvy, hGy, hy]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact PDE.le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_nonneg_le_frontier hb rfl v
      hcont (hv.trans huū) hA hbA hc (hL.mono fun y hy => hy.ge) le_rfl
      (fun z hz => (hfr hz).le) hx
  · exact PDE.le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_nonneg_le_frontier (ū := -ū) hb
      rfl (-v) hcont.neg ((value_neg_ae 2 v).trans (hv.trans huū).neg) hA hbA hc
      ((ae_traceCLM_comp_iteratedGradient_add_inner_add_mul_neg_eq_zero hL).mono fun y hy => hy.ge)
      le_rfl (fun z hz => by simp [hfr hz]) hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Uniqueness for the Dirichlet problem with a drift and strong solutions in `W^{2,q}_loc`,
`q ≥ n`.** Let `Ω` be a bounded Lipschitz domain in a nontrivial finite-dimensional real inner
product space `F` of dimension `n`, modelled on `E` (`Set.IsLipschitzDomain`), let `n < 2p` and
`p < ∞`, and let `n ≤ q ≤ ∞`. Let `A(x)` be positive definite, `⟪A(x) ξ, ξ⟫ > 0` for `ξ ≠ 0`,
and `c(x) ≤ 0`, for almost every `x ∈ Ω`, and let the drift `b` satisfy `∫_Ω |b|ⁿ / det S < ∞` for
the symmetric part `S = (A + A†) / 2` of `A`. If `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = 0` almost everywhere on `Ω` and lies in `W^{2,q}` near every compact
subset of `Ω`, then `u = 0`. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_wkpLoc
    [Nontrivial F] (hp_top : p ≠ ⊤) (hpn : (finrank ℝ F : ℝ≥0∞) < 2 * p) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hqn : (finrank ℝ F : ℝ≥0∞) ≤ q) {Omega : Opens F} (hΩ : (Omega : Set F).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set F)) {A : F → F →L[ℝ] F}
    (hA : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫_ℝ)
    {b : F → F}
    (hbA : ∫⁻ x in (Omega : Set F), ENNReal.ofReal
      (‖b x‖ ^ finrank ℝ F / ((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det) ≠ ∞)
    {c : F → ℝ} (hc : ∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0)
    {u : Wkp (volume : Measure F) Omega p 2}
    (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = 0)
    (hloc : ∀ K ⊆ (Omega : Set F), IsCompact K →
      ∃ V : Opens F, K ⊆ V ∧ V ≤ Omega ∧ ∃ v : Wkp (volume : Measure F) V q 2,
        ⇑(value 2 v) =ᵐ[volume.restrict (V : Set F)] ⇑(value 2 u)) :
    u = 0 := by
  -- By Morrey's embedding `u` has a representative `ū`, continuous on `closure Ω`, zero on `∂Ω`.
  obtain ⟨ū, hcont, huū, hfr⟩ :=
    exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain hp_top hpn hΩ hb hu0
  have : Fact (1 ≤ (finrank ℝ F : ℝ≥0∞)) := ⟨Nat.one_le_cast.2 Module.finrank_pos⟩
  -- Near each compact subset of `Ω`, `u` is some `w ∈ W^{2,n}(V)` solving the equation on `V`.
  have hloc' : ∀ K ⊆ (Omega : Set F), IsCompact K →
      ∃ (V : Opens F) (w : Wkp (volume : Measure F) V (finrank ℝ F) 2),
        K ⊆ V ∧ ⇑(value 2 w) =ᵐ[volume.restrict (V : Set F)] ū ∧
        ∀ᵐ y ∂volume.restrict (V : Set F), traceCLM ℝ F (A y ∘L iteratedGradient 1 w y) +
          ⟪b y, iteratedGradient 0 (lowerOrder 1 w) y⟫_ℝ + c y * value 2 w y = 0 := by
    intro K hK hKc
    obtain ⟨V, w, hKV, hVΩ, hw, hD, hG⟩ := exists_wkp_finrank_of_wkpLoc hqn hb (hloc K hK hKc)
    refine ⟨V, w, hKV, hw.trans (ae_restrict_of_ae_restrict_of_subset hVΩ huū), ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVΩ heq, hD, hG, hw]
      with y hy hDy hGy hwy
    rw [hDy, hGy, hwy, hy]
  -- The weak maximum principle with a drift in `W^{2,n}_loc`, applied to `w` and to `-w`.
  refine eq_zero_of_value_ae_eq_of_le_zero_of_neg_le_zero huū (fun x hx => ?_) fun x hx => ?_
  · refine PDE.le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_nonneg_le_frontier_of_wkpLoc
      hb rfl hcont (fun K hK hKc => ?_) hA hbA hc le_rfl (fun z hz => (hfr hz).le) hx
    obtain ⟨V, w, hKV, hw, hL⟩ := hloc' K hK hKc
    exact ⟨V, w, hKV, hw, hL.mono fun y hy => hy.ge⟩
  · refine PDE.le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_nonneg_le_frontier_of_wkpLoc
      (ū := -ū) hb rfl hcont.neg (fun K hK hKc => ?_) hA hbA hc le_rfl
      (fun z hz => by simp [hfr hz]) hx
    obtain ⟨V, w, hKV, hw, hL⟩ := hloc' K hK hKc
    exact ⟨V, -w, hKV, (value_neg_ae 2 w).trans hw.neg,
      (ae_traceCLM_comp_iteratedGradient_add_inner_add_mul_neg_eq_zero hL).mono fun y hy => hy.ge⟩

/-- **Uniqueness for the Dirichlet problem with measurable coefficients.** Let `Ω` be a bounded open
set in a nontrivial finite-dimensional real inner product space `F` of dimension `d` that is a
Lipschitz domain modelled on a space `E'`, for instance one with Lipschitz graph boundary
(`Set.HasLipschitzGraphBoundary.isLipschitzDomain`). Let `d ≤ p < ∞`, let `A` be elliptic with
constant `λ > 0` almost everywhere on `Ω`, with no regularity in `x`, and let `b` be bounded and
`c ≤ 0`. A solution `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` of `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = 0`
vanishes. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_uniformlyElliptic
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] (hpn : (finrank ℝ F : ℝ≥0∞) ≤ p) (hp_top : p ≠ ⊤) {Omega : Opens F}
    (hΩ : Bornology.IsBounded (Omega : Set F)) (hL : (Omega : Set F).IsLipschitzDomain E')
    {A : F → F →L[ℝ] F} {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : F → F} {β : ℝ} (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set F), ‖b x‖ ≤ β) {c₀ : F → ℝ}
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set F), c₀ x ≤ 0) {u : Wkp volume Omega p 2}
    (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = 0) :
    u = 0 := by
  have hpos : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫_ℝ := by
    filter_upwards [hell] with x hx ξ hξ
    exact (mul_pos hlam (by positivity)).trans_le (hx ξ)
  exact eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero hp_top hpn hL hΩ
    hpos (PDE.setLIntegral_ofReal_norm_pow_div_det_ne_top hΩ.measure_lt_top.ne hlam hell hbβ) hc0
    hu0 heq

/-- The Aleksandrov–Bakelman–Pucci step of the `Lᵖ` bound with a drift below. Let `Ω ⊆ F` be a
bounded open set of dimension `n`, let `n ≤ p`, and let `u ∈ W^{2,p}(Ω)` agree almost everywhere
with a function `ū` continuous on `closure Ω` and vanishing on `frontier Ω`. If `u`
solves `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω`, with `λ ‖ξ‖² ≤ ⟪A ξ, ξ⟫`,
`‖b‖ ≤ β`, `c ≤ 0` and `f ∈ Lⁿ(Ω)`, then `|ū| ≤ 2^{K + 1} diam Ω / λ ‖f‖_{Lⁿ(Ω)}` on `Ω`, where
`K = 2 ((1 + β |Ω|^{1/n} / λ) / n)ⁿ / |B(0, 1)|` (`TauCeti.PDE.abpDriftConst`). -/
private theorem abs_le_mul_eLpNorm_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq
    [Nontrivial F] (hpn : (finrank ℝ F : ℝ≥0∞) ≤ p) {Omega : Opens F}
    (hb : Bornology.IsBounded (Omega : Set F)) {lam : ℝ} (hlam : 0 < lam) {A : F → F →L[ℝ] F}
    (hA : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : F → F} {β : ℝ} (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set F), ‖b x‖ ≤ β)
    {c : F → ℝ} (hc : ∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0)
    {u : Wkp (volume : Measure F) Omega p 2} {ū : F → ℝ}
    (hcont : ContinuousOn ū (closure (Omega : Set F)))
    (huū : ⇑(value 2 u) =ᵐ[volume.restrict (Omega : Set F)] ū)
    (hfr : EqOn ū 0 (frontier (Omega : Set F))) {f : F → ℝ}
    (hf : eLpNorm f (finrank ℝ F) (volume.restrict (Omega : Set F)) ≠ ∞)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x)
    {x : F} (hx : x ∈ Omega) :
    |ū x| ≤ PDE.abpDriftConst (Omega : Set F) lam β *
      (eLpNorm f (finrank ℝ F) (volume.restrict (Omega : Set F))).toReal := by
  have : Fact (1 ≤ (finrank ℝ F : ℝ≥0∞)) := ⟨Nat.one_le_cast.2 Module.finrank_pos⟩
  have : IsFiniteMeasure (volume.restrict (Omega : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hK := PDE.abpDriftConst_nonneg (Omega : Set F) hlam.le β
  -- `u ∈ W^{2,n}(Ω)` with the same value, gradient and Hessian.
  set v := ofExponentLEL hpn 2 u
  have hv := value_ofExponentLEL_ae hpn 2 u
  have hD := iteratedGradient_ofExponentLEL_ae hpn 1 u
  have hG : ⇑(iteratedGradient 0 (lowerOrder 1 v)) =ᵐ[volume.restrict (Omega : Set F)]
      ⇑(iteratedGradient 0 (lowerOrder 1 u)) :=
    iteratedGradient_ae_eq_of_value_ae_eq 0 (by simpa only [value_succ] using hv)
  have hGn : ⇑(iteratedGradient 0 (lowerOrder 1 (-v))) =ᵐ[volume.restrict (Omega : Set F)]
      -⇑(iteratedGradient 0 (lowerOrder 1 v)) := by
    rw [← lowerOrderL_apply, map_neg, lowerOrderL_apply]
    exact iteratedGradient_neg_ae 0 _
  -- The Aleksandrov–Bakelman–Pucci estimate with a drift for `v` and for `-v`.
  refine abs_le_mul_eLpNorm_of_le_mul_eLpNorm_negPart hf hK (fun hfneg => ?_) (fun hfpos => ?_)
  · exact (PDE.le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_inner_add_mul
      hb rfl v hcont (hv.trans huū) hlam hA hbβ hc hfneg
      ((ae_traceCLM_comp_ofExponentLEL_add_inner_add_mul_eq hpn heq).mono fun _ hy => hy.ge)
      le_rfl (fun z hz => (hfr hz).le) hx).trans_eq (zero_add _)
  · exact (PDE.le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_inner_add_mul
      hb rfl (-v) hcont.neg ((value_neg_ae 2 v).trans (hv.trans huū).neg) hlam hA hbβ hc
      (f := -f) hfpos (by
        filter_upwards [heq, hv, hD, hG, value_neg_ae 2 v, iteratedGradient_neg_ae 1 v, hGn]
          with y hy hvy hDy hGy hnv hnD hnG
        simp only [hnv, hnD, hnG, Pi.neg_apply]
        rw [ContinuousLinearMap.comp_neg, map_neg, inner_neg_right, hvy, hDy, hGy]
        linarith [hy]) le_rfl (fun z hz => by simp [hfr hz]) hx).trans_eq (zero_add _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The `Lᵖ` bound for the Dirichlet problem with a drift and strong solutions, uniformly in the
coefficients.** Let `Ω` be a bounded Lipschitz domain in a nontrivial finite-dimensional real inner
product space `F` of dimension `n`, modelled on `E` (`Set.IsLipschitzDomain`), let `n ≤ p < ∞`,
`λ > 0` and `β`. There is a constant `C`, depending only on `Ω`, `p`, `λ` and `β`, with the
following property. Let `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫`, `‖b(x)‖ ≤ β` and `c(x) ≤ 0` for almost every
`x ∈ Ω`. If `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)`
almost everywhere on `Ω`, then `‖u‖_{Lᵖ(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`. Nothing else is assumed of `A`, `b`
and `c`: this is the quantitative form of
`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_uniformlyElliptic`,
by the Aleksandrov–Bakelman–Pucci estimate with a drift (Gilbarg–Trudinger, Theorem 9.1). -/
theorem
    exists_norm_value_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_isLipschitzDomain
    [Nontrivial F] (hp_top : p ≠ ⊤) (hpn : (finrank ℝ F : ℝ≥0∞) ≤ p) {Omega : Opens F}
    (hΩ : (Omega : Set F).IsLipschitzDomain E) (hb : Bornology.IsBounded (Omega : Set F))
    {lam : ℝ} (hlam : 0 < lam) (β : ℝ) :
    ∃ C : ℝ, ∀ {A : F → F →L[ℝ] F} {b : F → F} {c : F → ℝ},
      (∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ) →
      (∀ᵐ x ∂volume.restrict (Omega : Set F), ‖b x‖ ≤ β) →
      (∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0) →
      ∀ (u : Wkp (volume : Measure F) Omega p 2)
        (f : Lp ℝ p ((volume : Measure F).restrict (Omega : Set F))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set F),
          traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
        ‖value 2 u‖ ≤ C * ‖f‖ := by
  set K := PDE.abpDriftConst (Omega : Set F) lam β
  refine ⟨(volume (Omega : Set F) ^ p.toReal⁻¹).toReal * K *
    (volume (Omega : Set F) ^ (1 / (finrank ℝ F : ℝ≥0∞).toReal - 1 / p.toReal)).toReal,
    fun {A b c} hA hbβ hc u f hu0 heq => ?_⟩
  -- By Morrey's embedding, `u` has a representative `ū` continuous on `closure Ω`, zero on `∂Ω`.
  obtain ⟨ū, hcont, huū, hfr⟩ :=
    exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain hp_top
      (ENNReal.lt_two_mul_of_le (zero_lt_one.trans_le Fact.out).ne' hp_top hpn) hΩ hb hu0
  exact norm_value_le_of_forall_abs_le_mul_eLpNorm hp_top hpn hb
    (PDE.abpDriftConst_nonneg _ hlam.le β) huū f
    fun x hx hfn => abs_le_mul_eLpNorm_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq
      hpn hb hlam hA hbβ hc hcont huū hfr hfn heq hx

end Uniqueness

/-- On a bounded open set, if `A` is continuous within `Ω` and positive definite at every point of
`closure Ω` and the drift `b` is bounded, then `|b|ⁿ / det S` is integrable over `Ω`, for the
symmetric part `S = (A + A†) / 2` of `A`: `det S` is continuous up to the compact boundary and
positive there, so it is bounded below on `Ω`. -/
private theorem lintegral_ofReal_norm_pow_div_det_ne_top {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β) :
    ∫⁻ x in (Omega : Set (WithLp 2 (ℝ × E))), ENNReal.ofReal
      (‖b x‖ ^ finrank ℝ (WithLp 2 (ℝ × E)) / ((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det) ≠ ∞ := by
  have hpos (x : WithLp 2 (ℝ × E)) (hx : x ∈ closure (Omega : Set (WithLp 2 (ℝ × E)))) :
      0 < ((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det := by
    obtain ⟨lam, hlam, h⟩ := hell x hx
    exact ContinuousLinearMap.det_two_inv_smul_add_adjoint_pos fun ξ hξ =>
      (mul_pos hlam (by positivity)).trans_le (h ξ)
  -- `(det S)⁻¹` is continuous within `Ω` up to the compact boundary, hence bounded on `Ω`.
  have hSc (x : WithLp 2 (ℝ × E)) (hx : x ∈ closure (Omega : Set (WithLp 2 (ℝ × E)))) :
      ContinuousWithinAt (fun y => (2⁻¹ : ℝ) • (A y + (A y).adjoint)) Omega x :=
    ((hcont x hx).add ((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
      (hcont x hx))).const_smul (2⁻¹ : ℝ)
  obtain ⟨U, hKU, -, hbdd⟩ :=
    exists_isOpen_isBounded_image_inter_of_isCompact_of_forall_continuousWithinAt
      (f := fun x => (((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det)⁻¹) hΩ.isCompact_closure
      fun x hx => (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
        (hSc x hx)).inv₀ (hpos x hx).ne'
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.1 hbdd
  have hbound : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      ENNReal.ofReal (‖b x‖ ^ finrank ℝ (WithLp 2 (ℝ × E)) /
        ((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det) ≤
      ENNReal.ofReal (β ^ finrank ℝ (WithLp 2 (ℝ × E)) * K) := by
    filter_upwards [hbβ, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    have hK' := (Real.le_norm_self _).trans (hK _ ⟨x, ⟨hKU (subset_closure hxΩ), hxΩ⟩, rfl⟩)
    rw [div_eq_mul_inv]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) hK'
      (inv_nonneg.2 (hpos x (subset_closure hxΩ)).le) (pow_nonneg ((norm_nonneg _).trans hx) _))
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hbound)
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ.measure_lt_top.ne

/-- **Uniqueness for the Dirichlet problem with strong solutions, at every exponent.** Let
`1 < p < ∞` and let `Ω ⊆ ℝ × E` be a bounded open set with `C^{1,1}` boundary: near each boundary
point, in rigid coordinates, `Ω` lies above the graph of a differentiable function with locally
Lipschitz derivative. A `C²` height function is one. Let `A` be continuous
within `Ω` and elliptic at every point of `closure Ω`, let `b` be measurable and bounded, and let
`c` be measurable, bounded and `c ≤ 0` almost everywhere. If `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`
solves `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = 0` almost everywhere on `Ω`, then `u = 0`. -/
theorem
    eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_locallyLipschitz_fderiv
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), c x ≤ 0)
    {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2}
    (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = 0) :
    u = 0 := by
  -- By Lemma 9.16, `u ∈ W^{2,q}(Ω) ∩ W^{1,q}_0(Ω)` for `q = max p n ≥ n`.
  set q := max p (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)
  have : Fact (1 ≤ q) := ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans (le_max_left _ _)⟩
  have hq_top : q ≠ ⊤ := max_ne_top hp_top (ENNReal.natCast_ne_top _)
  have hqn : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) ≤ q := le_max_right _ _
  obtain ⟨v, hv0, hv, hvD⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq hp
      hp_top hΩ hbdry hcont hell hb hbβ hc hcγ hu0 (f := 0) (by simpa using heq) (le_max_left _ _)
      hq_top MemLp.zero
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_of_isBounded_of_locallyLipschitz_fderiv hΩ hbdry
  have hpos : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫_ℝ := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx ξ hξ
    obtain ⟨lam, hlam, hlx⟩ := hell x (subset_closure hx)
    exact (mul_pos hlam (by positivity)).trans_le (hlx ξ)
  -- The weak gradients of `u` and `v` agree, since their values do.
  have hvG : ⇑(iteratedGradient 0 (lowerOrder 1 v)) =ᵐ[volume.restrict
      (Omega : Set (WithLp 2 (ℝ × E)))] ⇑(iteratedGradient 0 (lowerOrder 1 u)) :=
    iteratedGradient_ae_eq_of_value_ae_eq 0 (by simpa only [value_succ] using hv)
  have hv' : v = 0 := eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero hq_top
    hqn hL.isLipschitzDomain hΩ hpos
    (lintegral_ofReal_norm_pow_div_det_ne_top hΩ hcont hell hbβ) hc0 hv0 (by
      filter_upwards [heq, hv, hvD, hvG] with x hx hvx hDx hGx
      rw [hvx, hDx, hGx, hx])
  rw [hv'] at hv
  exact Wkp.ext 2 (Lp.ext (hv.symm.trans (value_zero_ae 2) |>.trans (value_zero_ae 2).symm))

/-- **The operator of the Dirichlet problem is bounded.** Let `Ω ⊆ ℝ × E` be a bounded open set,
let `A` be continuous within `Ω` at every point of `closure Ω`, and let `b` and `c` be measurable
and bounded. Then `u ↦ tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u` is a continuous linear map
`W^{2,p}(Ω) → Lᵖ(Ω)`: the continuity of `A` up to the compact boundary bounds it on `Ω`. -/
theorem exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul_of_continuousWithinAt
    {Omega : Opens (WithLp 2 (ℝ × E))} (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ) :
    ∃ T : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2 →L[ℝ]
        Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega),
      ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
        T u x = traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x := by
  -- `A` is bounded on `Ω`, by continuity up to the compact boundary.
  obtain ⟨U, hKU, -, hbdd⟩ :=
    exists_isOpen_isBounded_image_inter_of_isCompact_of_forall_continuousWithinAt (f := A)
      hΩ.isCompact_closure hcont
  obtain ⟨Λ, hΛ⟩ := isBounded_iff_forall_norm_le.1 hbdd
  have hAΛ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖A x‖ ≤ Λ := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    exact hΛ _ ⟨x, ⟨hKU (subset_closure hx), hx⟩, rfl⟩
  have hA : AEStronglyMeasurable A (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
    ContinuousOn.aestronglyMeasurable (fun x hx => hcont x (subset_closure hx))
      Omega.isOpen.measurableSet
  exact exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul hA hAΛ hb hbβ hc hcγ

/-- If a bounded operator `T : W^{2,p}(Ω) → Lᵖ(Ω)` agrees almost everywhere with
`u ↦ tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`, then the equation `L u = f` almost everywhere is the equation
`T u = f` in `Lᵖ(Ω)`. -/
theorem eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure F} [μ.IsAddHaarMeasure]
    {Omega : Opens F} {A : F → F →L[ℝ] F} {b : F → F} {c : F → ℝ}
    {T : Wkp μ Omega p 2 →L[ℝ] Lp ℝ p (μ.restrict Omega)}
    (hT : ∀ u, ∀ᵐ x ∂μ.restrict (Omega : Set F),
      T u x = traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x)
    (u : Wkp μ Omega p 2) (f : Lp ℝ p (μ.restrict Omega)) :
    T u = f ↔ ∀ᵐ x ∂μ.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x := by
  refine ⟨fun h => ?_, fun h => Lp.ext ?_⟩
  · filter_upwards [hT u] with x hx
    rw [← hx, h]
  · filter_upwards [hT u, h] with x h₁ h₂
    rw [h₁, h₂]

/-- **The segment from the Laplacian.** If bounded operators `T₀` and `T₁` on `W^{2,p}(Ω)` agree
almost everywhere with `u ↦ Δu` and with `u ↦ tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`, then
`(1 - t) T₀ + t T₁` agrees almost everywhere with the operator of the same form with coefficients
`(1 - t) I + t A`, `t b` and `t c`. -/
theorem ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Omega : Opens F} {A : F → F →L[ℝ] F} {b : F → F} {c : F → ℝ}
    {T₀ T₁ : Wkp (volume : Measure F) Omega p 2 →L[ℝ] Lp ℝ p ((volume : Measure F).restrict Omega)}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set F),
      T₀ u x = LinearMap.trace ℝ F (iteratedGradient 1 u x))
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set F),
      T₁ u x = traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x)
    (t : ℝ) (u : Wkp (volume : Measure F) Omega p 2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (((1 - t) • ContinuousLinearMap.id ℝ F + t • A x) ∘L iteratedGradient 1 u x) +
        ⟪t • b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + t * c x * value 2 u x =
          AffineMap.lineMap T₀ T₁ t u x := by
  rw [AffineMap.lineMap_apply_module]
  filter_upwards [hT₀ u, hT₁ u, Lp.coeFn_add ((1 - t) • T₀ u) (t • T₁ u),
    Lp.coeFn_smul (1 - t) (T₀ u), Lp.coeFn_smul t (T₁ u)] with x h₀ h₁ hadd hs₀ hs₁
  simp only [add_apply, smul_apply, hadd, Pi.add_apply,
    hs₀, hs₁, Pi.smul_apply, h₀, h₁, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.id_comp, map_add, map_smul, traceCLM_apply, smul_eq_mul,
    real_inner_smul_left]
  ring

/-- **The a priori estimate for the Dirichlet problem** (Gilbarg–Trudinger, Lemma 9.17). Let
`Ω ⊆ ℝ × E` be a bounded open set with `C^{1,1}` boundary: near each boundary point, in rigid
coordinates, `Ω` lies above the graph of a differentiable function with locally Lipschitz
derivative. Let `1 < p < ∞`. Let `A` be continuous within `Ω` and elliptic at every point of
`closure Ω`, let `b` be measurable and bounded, and let `c` be measurable, bounded and `c ≤ 0`
almost everywhere. Then there is `C` such that every
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost
everywhere satisfies `‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`. -/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq (hp : 1 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), c x ≤ 0) :
    ∃ C : ℝ, ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
      (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
        traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_of_isBounded_of_locallyLipschitz_fderiv hΩ hbdry
  obtain ⟨T, hTae'⟩ :=
    exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul_of_continuousWithinAt (p := p) hΩ
      hcont hb hbβ hc hcγ
  have hT : ∀ u f, (∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
      T u = f := fun u f => (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae' u f).2
  -- Theorem 9.14, with a nonnegative constant `D`.
  obtain ⟨D₀, hD₀⟩ := exists_norm_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph hp
    hp_top hΩ hbdry hcont hell hb hbβ hc hcγ
  -- `T` is injective on zero boundary values by uniqueness, hence bounded below there.
  obtain ⟨κ, hκ, hκb⟩ := exists_pos_mul_norm_le_of_mem_w1p0Submodule hL.isLipschitzDomain hΩ T
    (fun u hu0 => hD₀ u (T u) hu0 ((eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae' u _).1 rfl))
    (fun u hu0 hTu =>
      eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_locallyLipschitz_fderiv
        hp hp_top hΩ hbdry hcont hell hb hbβ hc hcγ hc0 hu0 (by
          filter_upwards [(eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae' u 0).1 hTu,
            Lp.coeFn_zero ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)] with x h1 h2
          exact h1.trans h2))
  refine ⟨κ⁻¹, fun u f hu0 heq => ?_⟩
  have h := hκb u hu0
  rw [hT u f heq] at h
  rw [inv_mul_eq_div, le_div_iff₀ hκ]
  linarith

/-- The constant-coefficient operator `u ↦ tr (A ∘ D²u)` from `W^{2,p}(Ω)` to `Lᵖ(Ω)`; its
values are given almost everywhere by `TauCeti.coeFn_hessianTraceL`. -/
def hessianTraceL (Omega : Opens (WithLp 2 (ℝ × E)))
    (A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
    Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega) :=
  ((traceCLM ℝ (WithLp 2 (ℝ × E))).comp (ContinuousLinearMap.compL ℝ (WithLp 2 (ℝ × E))
    (WithLp 2 (ℝ × E)) (WithLp 2 (ℝ × E)) A)).compLpL p _ ∘L iteratedGradientL 1

/-- `hessianTraceL Omega A` unfolded to its defining composite. It is proved by `delta` rather than
`rw [hessianTraceL]`, because the equation lemma of this unexposed definition has a type that is
slow to check. -/
private theorem hessianTraceL_eq (Omega : Opens (WithLp 2 (ℝ × E)))
    (A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
    hessianTraceL (p := p) Omega A =
      ((traceCLM ℝ (WithLp 2 (ℝ × E))).comp (ContinuousLinearMap.compL ℝ (WithLp 2 (ℝ × E))
        (WithLp 2 (ℝ × E)) (WithLp 2 (ℝ × E)) A)).compLpL p _ ∘L iteratedGradientL 1 := by
  delta hessianTraceL
  rfl

/-- Almost everywhere on `Ω`, `hessianTraceL Omega A u` is `tr (A ∘ D²u)`. -/
theorem coeFn_hessianTraceL (Omega : Opens (WithLp 2 (ℝ × E)))
    (A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2) :
    ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict Omega,
      hessianTraceL Omega A u x = traceCLM ℝ (WithLp 2 (ℝ × E)) (A ∘L iteratedGradient 1 u x) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p) ((traceCLM ℝ (WithLp 2 (ℝ × E))).comp
    (ContinuousLinearMap.compL ℝ (WithLp 2 (ℝ × E)) (WithLp 2 (ℝ × E)) (WithLp 2 (ℝ × E)) A))
    (iteratedGradient 1 u)] with x hx
  rw [hessianTraceL_eq, ContinuousLinearMap.comp_apply, iteratedGradientL_apply, hx,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]

/-- The operator `u ↦ tr (A ∘ D²u)` depends continuously on `A`, since it is linear in `A` and the
coefficient matrices form a finite-dimensional space. -/
private theorem continuous_hessianTraceL (Omega : Opens (WithLp 2 (ℝ × E))) :
    Continuous fun A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) =>
      (hessianTraceL (p := p) Omega A) := by
  let T : (WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) →ₗ[ℝ]
      (Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2 →L[ℝ]
        Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)) :=
    { toFun := fun A => hessianTraceL Omega A
      map_add' := fun A B => by
        simp only [hessianTraceL_eq, map_add, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.add_compLpL, ContinuousLinearMap.add_comp]
      map_smul' := fun c A => by
        simp only [hessianTraceL_eq, map_smul, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.smul_compLpL, ContinuousLinearMap.smul_comp, RingHom.id_apply] }
  exact T.continuous_of_finiteDimensional

private theorem exists_norm_le_mul_norm_hessianTraceL (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {lam : ℝ} (hlam : 0 < lam) (Λ : ℝ) :
    ∃ C : ℝ, ∀ A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) → ‖A‖ ≤ Λ →
        ∀ u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2,
          firstOrder 1 u ∈ w1p0Submodule volume Omega p →
            ‖u‖ ≤ C * ‖hessianTraceL Omega A u‖ := by
  -- The class of coefficient matrices is compact.
  set K : Set (WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :=
    {A | ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ} ∩ closedBall 0 Λ
  have hK : IsCompact K := by
    -- The norm of the operator space reaches `ProperSpace` through two instance paths.
    have : ProperSpace (WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) := by
      simpa +instances using
        FiniteDimensional.proper ℝ (WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))
    refine (isCompact_closedBall 0 Λ).inter_left ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun ξ => isClosed_le continuous_const
      ((continuous_id.clm_apply continuous_const).inner continuous_const)
  -- The Banach space `M = W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` and the family `A ↦ tr (A ∘ D²·)` on it.
  set M := firstOrderW1p0Submodule (volume : Measure (WithLp 2 (ℝ × E))) Omega p 1
  have hLc : Continuous fun A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) =>
      (hessianTraceL (p := p) Omega A).comp M.subtypeL :=
    (continuous_hessianTraceL Omega).clm_comp continuous_const
  -- Lemma 9.17 for each `A` in the class, made uniform by compactness.
  obtain ⟨C, hC⟩ := hK.exists_forall_norm_le_mul_norm_apply hLc.continuousOn fun A hA => by
    obtain ⟨hA1, -⟩ := hA
    obtain ⟨C, hC⟩ := exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq hp
      hp_top hΩ hbdry (A := fun _ => A) (fun _ _ => continuousWithinAt_const)
      (fun _ _ => ⟨lam, hlam, hA1⟩) (b := 0) (β := 0) aestronglyMeasurable_const
      (ae_of_all _ fun _ => by simp) (c := 0) (γ := 0) aestronglyMeasurable_const
      (ae_of_all _ fun _ => by simp) (ae_of_all _ fun _ => le_rfl)
    refine ⟨C, fun u => ?_⟩
    simpa using hC u _ (mem_firstOrderW1p0Submodule.1 u.property)
      ((coeFn_hessianTraceL Omega A (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)).mono
        fun x hx => by simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, hx])
  exact ⟨C, fun A hA hAΛ u hu => by
    -- `mem_closedBall_zero_iff` does not unify with the operator norm here; `dist` does.
    have hAK : A ∈ K := ⟨hA, mem_closedBall.2 ((dist_zero_right A).le.trans hAΛ)⟩
    simpa using hC A hAK ⟨u, mem_firstOrderW1p0Submodule.2 hu⟩⟩

/-- **The a priori estimate, uniformly in the coefficients** (Gilbarg–Trudinger, Lemma 9.17, for
constant coefficients). Let `Ω ⊆ ℝ × E` be a bounded open set with `C^{1,1}` boundary, as in
`TauCeti.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq`, `1 < p < ∞` and
`0 < λ`. There is one constant `C` such that for every constant matrix `A` with
`λ ‖ξ‖² ≤ ⟪A ξ, ξ⟫` and `‖A‖ ≤ Λ`, every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with `tr (A ∘ D²u) = f`
almost everywhere on `Ω` satisfies `‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`. -/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_eq_of_norm_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {lam : ℝ} (hlam : 0 < lam) (Λ : ℝ) :
    ∃ C : ℝ, ∀ A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) → ‖A‖ ≤ Λ →
        ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
          (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
          firstOrder 1 u ∈ w1p0Submodule volume Omega p →
          (∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict Omega,
            traceCLM ℝ (WithLp 2 (ℝ × E)) (A ∘L iteratedGradient 1 u x) = f x) →
          ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_hessianTraceL hp hp_top hΩ hbdry hlam Λ
  refine ⟨C, fun A hA hAΛ u f hu hf => ?_⟩
  have hT : hessianTraceL Omega A u = f := Lp.ext <| by
    filter_upwards [coeFn_hessianTraceL Omega A u, hf] with x h1 h2
    rw [h1, h2]
  exact hT ▸ hC A hA hAΛ u hu

omit [Fact (1 ≤ p)] in
/-- Scaling a constant operator `A` and the right-hand side `f ∈ Lᵖ` by the same factor `c`
preserves the equation `tr (A ∘ G) = f` almost everywhere. -/
theorem ae_traceCLM_smul_comp_eq_smul {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {A : F →L[ℝ] F}
    {G : X → F →L[ℝ] F} {f : Lp ℝ p μ} (c : ℝ) (h : ∀ᵐ x ∂μ, traceCLM ℝ F (A ∘L G x) = f x) :
    ∀ᵐ x ∂μ, traceCLM ℝ F ((c • A) ∘L G x) = (c • f) x := by
  filter_upwards [h, Lp.coeFn_smul c f] with x hx hfx
  rw [hfx, ContinuousLinearMap.smul_comp, map_smul, hx, Pi.smul_apply]

/-- **The a priori estimate, uniformly in the coefficients, with a constant depending on them only
through the ellipticity ratio** (Gilbarg–Trudinger, Lemma 9.17, for constant coefficients). Let
`Ω ⊆ ℝ × E` be a bounded open set with `C^{1,1}` boundary, as in
`TauCeti.exists_norm_le_of_traceCLM_comp_iteratedGradient_eq_of_norm_le`, let `1 < p < ∞`, and fix
a bound `K` on the ellipticity ratio. There is one constant `C` such that for every `λ > 0` and
every constant matrix `A` with `λ ‖ξ‖² ≤ ⟪A ξ, ξ⟫` and `‖A‖ ≤ K λ`, every
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with `tr (A ∘ D²u) = f` almost everywhere on `Ω` satisfies

`λ ‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`.

Dividing `A` and `f` by `λ` does not change `u`, and turns the ellipticity constant `λ` and the
bound `K λ` into `1` and `K`. The factor `λ` cannot be dropped: the solution of `λ Δu = f` is
`λ⁻¹` times that of `Δu = f`. -/
theorem exists_mul_norm_le_of_traceCLM_comp_iteratedGradient_eq_of_norm_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    (K : ℝ) :
    ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam → ∀ A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) → ‖A‖ ≤ K * lam →
        ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
          (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
          firstOrder 1 u ∈ w1p0Submodule volume Omega p →
          (∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict Omega,
            traceCLM ℝ (WithLp 2 (ℝ × E)) (A ∘L iteratedGradient 1 u x) = f x) →
          lam * ‖u‖ ≤ C * ‖f‖ := by
  -- The estimate for ellipticity constant `1`, applied to `A` and `f` divided by `λ`.
  obtain ⟨C, hC⟩ := exists_norm_le_of_traceCLM_comp_iteratedGradient_eq_of_norm_le hp hp_top hΩ
    hbdry one_pos K
  refine ⟨C, fun {lam} hlam A hA hAK u f hu hf => ?_⟩
  obtain ⟨hAK', hA'⟩ := PDE.inv_smul_principal_const_of_le_mul hlam hAK hA
  exact mul_norm_le_of_norm_le_mul_norm_inv_smul hlam
    (hC (lam⁻¹ • A) hA' hAK' u (lam⁻¹ • f) hu (ae_traceCLM_smul_comp_eq_smul lam⁻¹ hf))

end TauCeti
