/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.VanishingMeanOscillation
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Embedding
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Data.ENNReal.Induction

/-!
# Global `W^{2,q}` regularity for the Dirichlet problem with VMO coefficients

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`), and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

have principal coefficients `A` that are bounded and of vanishing mean oscillation on `ℝ^{n+1}` and
uniformly elliptic on a neighbourhood of `closure Ω`, neither symmetric nor continuous in general,
and bounded measurable lower-order coefficients `b`, `c`. No sign is imposed on `c`. Let
`1 < p ≤ ∞` and `1 < q < ∞`. A strong solution `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` of `L u = f` is only
as integrable as it is assumed to be; this file shows that it is as integrable as the equation
allows. If `f ∈ L^q(Ω)`, then `u ∈ W^{2,q}(Ω) ∩ W^{1,q}_0(Ω)` and

`‖u‖_{W^{2,q}(Ω)} ≤ C (‖f‖_{L^q(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

For continuous `A` the regularity is Gilbarg–Trudinger's Lemma 9.16
(in the `TauCeti` namespace,
`exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq`).
Some smallness of the oscillation of `A` is needed: for `p` below the dimension there are bounded
measurable elliptic `A` and nonzero `u ∈ W^{2,p} ∩ W^{1,p}_0` on a ball with `tr (A ∘ D²u) = 0`
(`TauCeti.PDE.exists_ne_zero_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_eq_zero`), and by the
Aleksandrov–Bakelman–Pucci maximum principle such a `u` is not in `W^{2,q}` for `q` at least the
dimension.

## Main statements

* `exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_mul_norm_le_of_vmoModulus_le`:
  the regularity, with the estimate `λ ‖u‖_{W^{2,q}} ≤ C (‖f‖_{L^q} + λ ‖u‖_{Lᵖ})`, where `λ`
  is the ellipticity constant and `C` depends on the coefficients only through a bound on the
  ellipticity ratio, bounds on `b / λ` and `c / λ`, and a common bound `η` for the VMO moduli of
  the fields `A / λ`.
* `exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_mul_norm_le_of_vmoModulus_le_of_nonpos`:
  for `c ≤ 0` the term `‖u‖_{Lᵖ}` is not needed.
* `exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_norm_le_of_memVMO`:
  the regularity and the estimate for one field `A` of vanishing mean oscillation.
* `TauCeti.PDE.exists_contDiffOn_holderOnWith_iteratedFDeriv_of_memVMO`: for `q > n + 1`, the
  solution is `C^{1,α}` up to the boundary with `α = 1 - (n + 1) / q`, with an estimate.

## The argument

* **`c ≤ 0`.** The Dirichlet problem with datum `f` has a solution `v ∈ W^{2,q}(Ω) ∩ W^{1,q}_0(Ω)`
  that satisfies the a priori estimate. Since `Ω` has finite measure, `u` and `v` both solve the
  problem at the exponent `min p q`, where the solution is unique, so `u = v`. No regularity theory
  beyond unique solvability at every exponent is used.
* **General `c`.** With `|c| ≤ κ λ`, the function `u` also solves the equation with zeroth-order
  coefficient `c - κ λ ≤ 0` and datum `f - κ λ u`. So if `u ∈ Lˢ(Ω)` with `s ≤ q`, then
  `u ∈ W^{2,s}(Ω)`, and the Sobolev embedding on the Lipschitz domain `Ω` places `u` in `Lᵗ(Ω)` for
  `1/s ≤ 1/t + 1/(n + 1)`. Induction on the exponent (`ENNReal.induction_of_inv_le_inv_add`) starts
  at `min p q` and reaches `q`, and the estimates are carried along.

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.16, Lemma 9.17 and Theorem 9.15.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace InnerProductSpace Filter Module
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace PDE

open Wkp

variable {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- On a set of finite measure, lowering the exponent of `u ∈ W^{2,q}(Ω)` and of the datum
`f ∈ L^q(Ω)` keeps the equation `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f`. -/
private theorem ae_traceCLM_comp_ofExponentLEL_add_inner_add_mul_eq {Omega : Opens E}
    [IsFiniteMeasure (volume.restrict (Omega : Set E))] (hpq : p ≤ q) {A : E → E →L[ℝ] E}
    {b : E → E} {c₀ : E → ℝ} {u : Wkp volume Omega q 2} {f : E → ℝ}
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) :
    ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 (ofExponentLEL hpq 2 u) x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 (ofExponentLEL hpq 2 u)) x⟫_ℝ +
          c₀ x * value 2 (ofExponentLEL hpq 2 u) x = f x := by
  filter_upwards [heq, iteratedGradient_ofExponentLEL_ae hpq 1 u,
    iteratedGradient_lowerOrder_ofExponentLEL_ae hpq 0 u, value_ofExponentLEL_ae hpq 2 u]
    with x h₁ h₂ h₃ h₄
  rw [h₂, h₃, h₄, h₁]

/-- **Global `W^{2,q}` regularity for the Dirichlet problem with VMO coefficients and `c ≤ 0`,
uniformly in the VMO modulus.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}`
graph boundary, let `W` be an open set containing the closure of `Ω`, and let `1 < p ≤ ∞` and
`1 < q < ∞`. Fix a bound `K` on the ellipticity ratio, bounds `β`, `κ` on the
normalized lower-order coefficients, and a function `η` with `η(r) → 0` as `r → 0⁺`. There is a
constant `C` with the following property. Let `λ > 0`, let `A` be a measurable field of
endomorphisms of `ℝ^{n+1}`, bounded by `K λ` on `ℝ^{n+1}` and elliptic with constant `λ` on `W`,
whose VMO modulus satisfies `η_A(r) ≤ λ η(r)` for every `r`, and let `b`, `c` be measurable with
`‖b‖ ≤ β λ`, `|c| ≤ κ λ` and `c ≤ 0` almost everywhere on `Ω`. If
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ L^q(Ω)` almost
everywhere on `Ω`, then `u ∈ W^{2,q}(Ω) ∩ W^{1,q}_0(Ω)`: some `v ∈ W^{2,q}(Ω)` with zero boundary
values has the value and the weak Hessian of `u`, and

`λ ‖v‖_{W^{2,q}(Ω)} ≤ C ‖f‖_{L^q(Ω)}`.

For `c` of either sign see
`exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_mul_norm_le_of_vmoModulus_le`. -/
theorem
exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_mul_norm_le_of_vmoModulus_le_of_nonpos
    (hp : 1 < p) (hq : 1 < q) (hq_top : q ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (K : ℝ≥0) (β κ : ℝ)
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ K * lam) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      (∀ r, vmoModulus A volume r ≤ ENNReal.ofReal lam * η r) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ q (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        ∃ v : Wkp volume Omega q 2, firstOrder 1 v ∈ w1p0Submodule volume Omega q ∧
          value 2 v =ᵐ[volume.restrict (Omega : Set E)] value 2 u ∧
          iteratedGradient 1 v =ᵐ[volume.restrict (Omega : Set E)] iteratedGradient 1 u ∧
          lam * ‖v‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ :=
exists_mul_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le
      hq hq_top hΩ hbdry hW hΩW K β κ hη
  refine ⟨C, fun {lam} hlam {A} hAm hAΛ hell hAη {b c₀} hb hbβ hc hcκ hc0 u f hu0 heq => ?_⟩
  have hA : MemVMO A volume := by
    refine memVMO_iff_tendsto.2 ⟨(memLp_top_of_bound hAm _ (ae_of_all _ hAΛ)).memBMO, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hAη
    simpa using ENNReal.Tendsto.const_mul hη (.inr ENNReal.ofReal_ne_top)
  have hAΛ' (y : E) : ‖A y‖ ≤ (K * ⟨lam, hlam.le⟩ : ℝ≥0) := hAΛ y
  -- The solution in `W^{2,q}(Ω)`.
  obtain ⟨v, ⟨hv0, hv⟩, -⟩ :=
    existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO
      hq hq_top hΩ hbdry hA hAΛ' hW hΩW hlam hell hb hbβ hc hcκ hc0 f
  -- It agrees with `u`, by uniqueness at the exponent `s = min p q`.
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have : Fact (1 ≤ min p q) := ⟨le_min Fact.out Fact.out⟩
  have huv : ofExponentLEL (min_le_right p q) 2 v = ofExponentLEL (min_le_left p q) 2 u :=
    (existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO
      (lt_min hp hq) (ne_top_of_le_ne_top hq_top (min_le_right p q)) hΩ hbdry hA hAΛ' hW hΩW hlam
      hell hb hbβ hc hcκ hc0 (Lp.ofExponentLEL ℝ ℝ (min_le_right p q) f)).unique
      ⟨firstOrder_ofExponentLEL_mem_w1p0Submodule _ hv0,
        ae_traceCLM_comp_ofExponentLEL_add_inner_add_mul_eq _ (by simpa using hv)⟩
      ⟨firstOrder_ofExponentLEL_mem_w1p0Submodule _ hu0,
        ae_traceCLM_comp_ofExponentLEL_add_inner_add_mul_eq _ (by simpa using heq)⟩
  have hval : value 2 v =ᵐ[volume.restrict (Omega : Set E)] value 2 u :=
    ((ofExponentLEL_eq_iff _ 2).1 huv).trans (value_ofExponentLEL_ae _ 2 u)
  exact ⟨v, hv0, hval, iteratedGradient_ae_eq_of_value_ae_eq 1 hval,
    hC hlam hAm hAΛ hell hAη hb hbβ hc hcκ hc0 v f hv0 hv⟩

/-- The hypotheses of
`exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_mul_norm_le_of_vmoModulus_le`
on the ellipticity constant `λ`, the coefficients `A`, `b`, `c`, the solution
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` and the datum `f ∈ L^q(Ω)`, collected so that statements uniform in
all of them can be passed along the induction on the exponent. -/
private structure IsNormalizedSolution (Omega : Opens E) (W : Set E) (K : ℝ≥0) (β κ : ℝ)
    (η : ℝ → ℝ≥0∞) (lam : ℝ) (A : E → E →L[ℝ] E) (b : E → E) (c₀ : E → ℝ)
    (u : Wkp volume Omega p 2) (f : Lp ℝ q (volume.restrict (Omega : Set E))) : Prop where
  lam_pos : 0 < lam
  aestronglyMeasurable_principal : AEStronglyMeasurable A volume
  norm_principal_le : ∀ y, ‖A y‖ ≤ K * lam
  elliptic : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ
  vmoModulus_le : ∀ r, vmoModulus A volume r ≤ ENNReal.ofReal lam * η r
  aestronglyMeasurable_drift : AEStronglyMeasurable b (volume.restrict (Omega : Set E))
  norm_drift_le : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam
  aestronglyMeasurable_potential : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E))
  abs_potential_le : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam
  firstOrder_mem : firstOrder 1 u ∈ w1p0Submodule volume Omega p
  equation : ∀ᵐ x ∂volume.restrict (Omega : Set E),
    traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
      ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x

/-- **One step of the bootstrap.** Let `1 < t ≤ q`. If the solutions `u` lie in `Lᵗ(Ω)` with
`λ ‖u‖_{Lᵗ} ≤ C (‖f‖_{L^q} + λ ‖u‖_{Lᵖ})`, uniformly in the coefficients, then they lie in
`W^{2,t}(Ω) ∩ W^{1,t}_0(Ω)` with an estimate of the same form: `u` solves the equation with
zeroth-order coefficient `c - κ λ ≤ 0` and datum `f - κ λ u ∈ Lᵗ(Ω)`. -/
private theorem
exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_mul_norm_le_of_exists_lp
    {Omega : Opens E} {W : Set E} {K : ℝ≥0} {β κ : ℝ} {η : ℝ → ℝ≥0∞} (hp : 1 < p) (hq_top : q ≠ ⊤)
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (hη : Tendsto η (𝓝[>] 0) (𝓝 0))
    {t : ℝ≥0∞} [Fact (1 ≤ t)] (ht : 1 < t) (htq : t ≤ q)
    (h : ∃ C : ℝ, ∀ {lam A b c₀} {u : Wkp volume Omega p 2}
      {f : Lp ℝ q (volume.restrict (Omega : Set E))},
      IsNormalizedSolution Omega W K β κ η lam A b c₀ u f →
      ∃ g : Lp ℝ t (volume.restrict (Omega : Set E)),
        g =ᵐ[volume.restrict (Omega : Set E)] value 2 u ∧
        lam * ‖g‖ ≤ C * (‖f‖ + lam * ‖value 2 u‖)) :
    ∃ C : ℝ, ∀ {lam A b c₀} {u : Wkp volume Omega p 2}
      {f : Lp ℝ q (volume.restrict (Omega : Set E))},
      IsNormalizedSolution Omega W K β κ η lam A b c₀ u f →
      ∃ v : Wkp volume Omega t 2, firstOrder 1 v ∈ w1p0Submodule volume Omega t ∧
        value 2 v =ᵐ[volume.restrict (Omega : Set E)] value 2 u ∧
        iteratedGradient 1 v =ᵐ[volume.restrict (Omega : Set E)] iteratedGradient 1 u ∧
        lam * ‖v‖ ≤ C * (‖f‖ + lam * ‖value 2 u‖) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ :=
exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_mul_norm_le_of_vmoModulus_le_of_nonpos
    (p := p) hp ht (ne_top_of_le_ne_top hq_top htq) hΩ hbdry hW hΩW K β (2 * κ) hη
  set J := Lp.ofExponentLEL (ν := volume.restrict (Omega : Set E)) ℝ ℝ htq
  refine ⟨|D| * (‖J‖ + |κ| * |C|), fun {lam A b c₀ u f} hs => ?_⟩
  have hlam := hs.lam_pos
  obtain ⟨g, hg, hgC⟩ := hC hs
  obtain ⟨v, hv0, hv, hvD, hvn⟩ := hD hlam hs.aestronglyMeasurable_principal
    hs.norm_principal_le hs.elliptic hs.vmoModulus_le hs.aestronglyMeasurable_drift
    hs.norm_drift_le (c₀ := fun x => c₀ x - κ * lam)
    (hs.aestronglyMeasurable_potential.sub aestronglyMeasurable_const)
    (hs.abs_potential_le.mono fun x hx => by
      rw [abs_le] at hx ⊢
      constructor <;> linarith)
    (hs.abs_potential_le.mono fun x hx => sub_nonpos.2 (le_of_abs_le hx)) u
    (J f - (κ * lam) • g) hs.firstOrder_mem (by
      filter_upwards [hs.equation, hg, Lp.coeFn_sub (J f) ((κ * lam) • g),
        Lp.coeFn_smul (κ * lam) g] with x h₁ h₂ h₃ h₄
      rw [h₃, Pi.sub_apply, h₄, Pi.smul_apply, h₂, smul_eq_mul, Lp.coeFn_ofExponentLEL, ← h₁]
      ring)
  refine ⟨v, hv0, hv, hvD, hvn.trans ?_⟩
  have h0 : 0 ≤ lam * ‖value 2 u‖ := by positivity
  calc D * ‖J f - (κ * lam) • g‖ ≤ |D| * (‖J‖ * ‖f‖ + |κ| * (lam * ‖g‖)) := by
        refine mul_le_mul (le_abs_self D) ((norm_sub_le _ _).trans (add_le_add (J.le_opNorm f) ?_))
          (norm_nonneg _) (abs_nonneg D)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hlam, mul_assoc]
    _ ≤ |D| * (‖J‖ * (‖f‖ + lam * ‖value 2 u‖) +
          |κ| * (|C| * (‖f‖ + lam * ‖value 2 u‖))) := by
        have hg' := hgC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
        gcongr ?_ * (?_ * ?_ + ?_ * ?_)
        exact le_add_of_nonneg_right h0
    _ = _ := by ring

/-- **The bootstrap.** The solutions `u` lie in `L^q(Ω)` with
`λ ‖u‖_{L^q} ≤ C (‖f‖_{L^q} + λ ‖u‖_{Lᵖ})`, uniformly in the coefficients, by induction on the
exponent from `min p q` to `q`: if the bound holds in `Lˢ(Ω)`, then it holds in `W^{2,s}(Ω)`, hence
in `Lᵗ(Ω)` for `s ≤ t ≤ q` with `1/s ≤ 1/t + 1/(n + 1)`. -/
private theorem exists_lp_ae_eq_value_and_mul_norm_le {Omega : Opens E} {W : Set E}
    {K : ℝ≥0} {β κ : ℝ} {η : ℝ → ℝ≥0∞} (hp : 1 < p) (hq : 1 < q) (hq_top : q ≠ ⊤)
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, ∀ {lam A b c₀} {u : Wkp volume Omega p 2}
      {f : Lp ℝ q (volume.restrict (Omega : Set E))},
      IsNormalizedSolution Omega W K β κ η lam A b c₀ u f →
      ∃ g : Lp ℝ q (volume.restrict (Omega : Set E)),
        g =ᵐ[volume.restrict (Omega : Set E)] value 2 u ∧
        lam * ‖g‖ ≤ C * (‖f‖ + lam * ‖value 2 u‖) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hlt : 1 < min p q := lt_min hp hq
  refine ENNReal.induction_of_inv_le_inv_add (p := min p q) (ν := (finrank ℝ E : ℝ≥0∞)⁻¹)
    (P := fun t => ∃ C : ℝ, ∀ {lam A b c₀} {u : Wkp volume Omega p 2}
      {f : Lp ℝ q (volume.restrict (Omega : Set E))},
      IsNormalizedSolution Omega W K β κ η lam A b c₀ u f →
      ∃ g : Lp ℝ t (volume.restrict (Omega : Set E)),
        g =ᵐ[volume.restrict (Omega : Set E)] value 2 u ∧
        lam * ‖g‖ ≤ C * (‖f‖ + lam * ‖value 2 u‖))
    (zero_lt_one.trans hlt).ne' (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
    (min_le_right p q) ?_ fun s t hps hst htq hinv h => ?_
  · -- `Lᵖ(Ω) ⊆ L^{min p q}(Ω)`, since `Ω` has finite measure.
    have : Fact (1 ≤ min p q) := ⟨hlt.le⟩
    set J := Lp.ofExponentLEL (ν := volume.restrict (Omega : Set E)) ℝ ℝ (min_le_left p q)
    refine ⟨‖J‖, fun {lam A b c₀ u f} hs =>
      ⟨J (value 2 u), .of_eq (Lp.coeFn_ofExponentLEL _ _), ?_⟩⟩
    have hlam := hs.lam_pos
    calc lam * ‖J (value 2 u)‖ ≤ lam * (‖J‖ * ‖value 2 u‖) := by
          gcongr
          exact J.le_opNorm _
      _ = ‖J‖ * (0 + lam * ‖value 2 u‖) := by ring
      _ ≤ _ := by gcongr; positivity
  · -- `W^{2,s}(Ω) ⊆ Lᵗ(Ω)` by the Sobolev embedding.
    have hs1 : 1 < s := hlt.trans_le hps
    have : Fact (1 ≤ s) := ⟨hs1.le⟩
    have : Fact (1 ≤ t) := ⟨(hs1.trans_le hst).le⟩
    obtain ⟨C, hC⟩ :=
      exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_mul_norm_le_of_exists_lp
      hp hq_top hΩ hbdry hW hΩW hη hs1 (hst.trans htq) h
    obtain ⟨T, hT⟩ := exists_w1pEmbeddingL_of_isLipschitzDomain (mu := volume) (p := s) (q := t) 1
      (ne_top_of_le_ne_top hq_top htq) (by simpa using hinv) (ENNReal.inv_le_inv.2 hst)
      (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin) hΩ
    refine ⟨‖T‖ * C, fun {lam A b c₀ u f} hs => ?_⟩
    obtain ⟨v, -, hv, -, hvn⟩ := hC hs
    refine ⟨W1p.value (T v), (hT v).trans hv, ?_⟩
    have hlam := hs.lam_pos
    calc lam * ‖W1p.value (T v)‖ ≤ lam * (‖T‖ * ‖v‖) := by
          gcongr
          exact (W1p.norm_value_le _).trans (T.le_opNorm v)
      _ = ‖T‖ * (lam * ‖v‖) := by ring
      _ ≤ ‖T‖ * (C * (‖f‖ + lam * ‖value 2 u‖)) := by gcongr
      _ = _ := by ring

/-- **Global `W^{2,q}` regularity for the Dirichlet problem with VMO coefficients, uniformly in the
VMO modulus.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}`
graph boundary, let `W` be an open set containing the closure of `Ω`, and let `1 < p ≤ ∞` and
`1 < q < ∞`. Fix a bound `K` on the ellipticity ratio, bounds `β`, `κ` on the
normalized lower-order coefficients, and a function `η` with `η(r) → 0` as `r → 0⁺`. There is a
constant `C` with the following property. Let `λ > 0`, let `A` be a measurable field of
endomorphisms of `ℝ^{n+1}`, bounded by `K λ` on `ℝ^{n+1}` and elliptic with constant `λ` on `W`,
whose VMO modulus satisfies `η_A(r) ≤ λ η(r)` for every `r`, and let `b`, `c` be measurable with
`‖b‖ ≤ β λ` and `|c| ≤ κ λ` almost everywhere on `Ω`; the sign of `c` is free. If
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ L^q(Ω)` almost
everywhere on `Ω`, then `u ∈ W^{2,q}(Ω) ∩ W^{1,q}_0(Ω)`: some `v ∈ W^{2,q}(Ω)` with zero boundary
values has the value and the weak Hessian of `u`, and

`λ ‖v‖_{W^{2,q}(Ω)} ≤ C (‖f‖_{L^q(Ω)} + λ ‖u‖_{Lᵖ(Ω)})`.

The last term cannot be dropped, since the problem with `f = 0` can have nonzero solutions when
`c > 0`, such as the Dirichlet eigenfunctions of the Laplacian. -/
theorem exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_mul_norm_le_of_vmoModulus_le
    (hp : 1 < p) (hq : 1 < q) (hq_top : q ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (K : ℝ≥0) (β κ : ℝ)
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ K * lam) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      (∀ r, vmoModulus A volume r ≤ ENNReal.ofReal lam * η r) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ q (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        ∃ v : Wkp volume Omega q 2, firstOrder 1 v ∈ w1p0Submodule volume Omega q ∧
          value 2 v =ᵐ[volume.restrict (Omega : Set E)] value 2 u ∧
          iteratedGradient 1 v =ᵐ[volume.restrict (Omega : Set E)] iteratedGradient 1 u ∧
          lam * ‖v‖ ≤ C * (‖f‖ + lam * ‖value 2 u‖) := by
  obtain ⟨C, hC⟩ := exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_mul_norm_le_of_exists_lp
    (K := K) (β := β) (κ := κ) hp hq_top hΩ hbdry hW hΩW hη hq le_rfl
    (exists_lp_ae_eq_value_and_mul_norm_le hp hq hq_top hΩ hbdry hW hΩW hη)
  exact ⟨C, fun hlam _ hAm hAΛ hell hAη _ _ hb hbβ hc hcκ _ _ hu0 heq =>
    hC ⟨hlam, hAm, hAΛ, hell, hAη, hb, hbβ, hc, hcκ, hu0, heq⟩⟩

/-- **Global `W^{2,q}` regularity for the Dirichlet problem with VMO coefficients.** Let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary, and let `1 < p ≤ ∞` and
`1 < q < ∞`. Let `A` be bounded by `Λ` and of vanishing mean oscillation on `ℝ^{n+1}`, and elliptic
with constant `λ > 0` on an open set `W ⊇ closure Ω`. For all bounds `β`, `κ` there is `C` such that
for all measurable `b`, `c` with `‖b‖ ≤ β` and `|c| ≤ κ` on `Ω`, every
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ L^q(Ω)` almost
everywhere on `Ω` lies in `W^{2,q}(Ω) ∩ W^{1,q}_0(Ω)`: some `v ∈ W^{2,q}(Ω)` with zero boundary
values has the value and the weak Hessian of `u`, and
`‖v‖_{W^{2,q}(Ω)} ≤ C (‖f‖_{L^q(Ω)} + ‖u‖_{Lᵖ(Ω)})`. -/
theorem exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_norm_le_of_memVMO
    (hp : 1 < p) (hq : 1 < q) (hq_top : q ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) (β κ : ℝ) :
    ∃ C : ℝ, ∀ {b : E → E} {c₀ : E → ℝ},
      AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
      AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ q (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        ∃ v : Wkp volume Omega q 2, firstOrder 1 v ∈ w1p0Submodule volume Omega q ∧
          value 2 v =ᵐ[volume.restrict (Omega : Set E)] value 2 u ∧
          iteratedGradient 1 v =ᵐ[volume.restrict (Omega : Set E)] iteratedGradient 1 u ∧
          ‖v‖ ≤ C * (‖f‖ + ‖value 2 u‖) := by
  -- The field `λ⁻¹ A` has ellipticity constant `1` and its own VMO modulus.
  obtain ⟨C, hC⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_mul_norm_le_of_vmoModulus_le
    (p := p) hp hq hq_top hΩ hbdry hW hΩW (Λ / ⟨lam, hlam.le⟩) (β / lam) (κ / lam)
    (η := fun r => (ENNReal.ofReal lam)⁻¹ * vmoModulus A volume r) (by
      simpa using ENNReal.Tendsto.const_mul hA.tendsto_vmoModulus
        (.inr (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hlam).ne')))
  have hK (a : ℝ) : a / lam * lam = a := div_mul_cancel₀ a hlam.ne'
  refine ⟨lam⁻¹ * (|C| * max 1 lam), fun {b c₀} hb hbβ hc hcκ u f hu0 heq => ?_⟩
  obtain ⟨v, hv0, hv, hvD, hvn⟩ := hC hlam hA.memBMO.locallyIntegrable.aestronglyMeasurable
    (fun y => (hAΛ y).trans_eq (hK Λ).symm) hell
    (fun r => by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hlam).ne'
        ENNReal.ofReal_ne_top, one_mul]) hb (by simpa only [hK] using hbβ) hc
    (by simpa only [hK] using hcκ) u f hu0 heq
  refine ⟨v, hv0, hv, hvD, ?_⟩
  rw [mul_assoc, le_inv_mul_iff₀ hlam]
  calc lam * ‖v‖ ≤ |C| * (‖f‖ + lam * ‖value 2 u‖) :=
        hvn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    _ ≤ |C| * (max 1 lam * ‖f‖ + max 1 lam * ‖value 2 u‖) := by
        gcongr
        · exact le_mul_of_one_le_left (norm_nonneg f) (le_max_left _ _)
        · exact le_max_right _ _
    _ = _ := by ring

/-- **`C^{1,α}` regularity up to the boundary for the Dirichlet problem with VMO coefficients.** Let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary, and let `1 < p ≤ ∞` and
`n + 1 < q < ∞`. Let `A` be bounded by `Λ` and of vanishing mean oscillation on `ℝ^{n+1}`, and
elliptic with constant `λ > 0` on an open set `W ⊇ closure Ω`. For all bounds `β`, `κ` there is `C`
such that for all measurable `b`, `c` with `‖b‖ ≤ β` and `|c| ≤ κ` on `Ω`, every
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ L^q(Ω)` almost
everywhere on `Ω` agrees almost everywhere on `Ω` with a function `g` that is `C¹` on `Ω`, and `g`
and its derivative are bounded by `C (‖f‖_{L^q(Ω)} + ‖u‖_{Lᵖ(Ω)})` and Hölder of exponent
`1 - (n + 1) / q` with that constant on `Ω`. In particular they extend continuously to
`closure Ω`. -/
theorem exists_contDiffOn_holderOnWith_iteratedFDeriv_of_memVMO {q : ℝ≥0}
    (hp : 1 < p) (hq : ((n + 1 : ℕ) : ℝ≥0) < q) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) (β κ : ℝ) :
    ∃ C : ℝ≥0, ∀ {b : E → E} {c₀ : E → ℝ},
      AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
      AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ q (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        ∃ g : E → ℝ, ContDiffOn ℝ 1 g Omega ∧
          value 2 u =ᵐ[volume.restrict (Omega : Set E)] g ∧ ∀ i ≤ 1,
            (∀ x ∈ Omega, ‖iteratedFDeriv ℝ i g x‖ ≤ C * (‖f‖ + ‖value 2 u‖)) ∧
            HolderOnWith (C * (‖f‖₊ + ‖value 2 u‖₊)) (1 - (n + 1 : ℕ) / q)
              (iteratedFDeriv ℝ i g) Omega := by
  have hq1 : (1 : ℝ≥0) < q := lt_of_le_of_lt (by simp) hq
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq1.le⟩
  obtain ⟨C, hC⟩ := exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_and_norm_le_of_memVMO
    (p := p) hp
    (by exact_mod_cast hq1 : (1 : ℝ≥0∞) < q) ENNReal.coe_ne_top hΩ hbdry hA hAΛ hW hΩW hlam hell β κ
  obtain ⟨K, hK⟩ := exists_contDiffOn_holderOnWith_iteratedFDeriv_of_isLipschitzDomain
    (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin) hΩ
    (by rwa [finrank_euclideanSpace_fin]) 1
  refine ⟨K * C.toNNReal, fun {b c₀} hb hbβ hc hcκ u f hu0 heq => ?_⟩
  obtain ⟨v, -, hv, -, hvn⟩ := hC hb hbβ hc hcκ u f hu0 heq
  obtain ⟨g, hg, hvg, hgi⟩ := hK v
  have hvn' : K * ‖v‖₊ ≤ K * C.toNNReal * (‖f‖₊ + ‖value 2 u‖₊) := by
    rw [mul_assoc]
    gcongr
    rw [← NNReal.coe_le_coe]
    push_cast
    exact hvn.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  refine ⟨g, hg, hv.symm.trans hvg, fun i hi => ⟨fun x hx => ((hgi i hi).1 x hx).trans ?_, ?_⟩⟩
  · exact_mod_cast hvn'
  · have h := (hgi i hi).2.mono_const hvn'
    rwa [finrank_euclideanSpace_fin] at h

end PDE

end TauCeti
