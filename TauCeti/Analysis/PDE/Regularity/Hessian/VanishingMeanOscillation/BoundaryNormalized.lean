/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary.VanishingMeanOscillation
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Boundary `W^{2,p}` estimates for VMO coefficients, normalized by the ellipticity constant

Let `1 < p < ∞` and let `u ∈ W^{2,p}(Ω)` be a strong solution of the non-divergence-form equation

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω`,

with a bounded measurable field `A` of endomorphisms of `ℝ^{n+1}`, elliptic with constant `λ > 0`
and of vanishing mean oscillation, and bounded lower-order coefficients `b` and `c`. The
Calderón–Zygmund estimates near a flat boundary portion
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq`), on balls inside
`Ω` (`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset`), near a
boundary portion straightened by a `C^{1,1}` chart
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv`), near
a `C^{1,1}` boundary graph
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`),
and on a bounded `C^{1,1}` domain
(`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph` and
`TauCeti.PDE.exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`) choose their VMO
threshold `δ` and their constant `C` after `λ` and the bound `Λ` of `A` are fixed.

This file states each of them with `δ` and `C` depending on the ellipticity constants only through
a bound `ratio` for the ellipticity ratio `Λ / λ`, uniformly over all `λ > 0`: `A` is elliptic with
constant `λ` and bounded by `ratio * λ`, its VMO modulus satisfies `η_A(r₀) ≤ λ δ`, the lower-order
coefficients satisfy `‖b‖ ≤ β λ` and `|c| ≤ κ λ`, and the datum enters the estimate as `‖f‖ / λ`.
For instance, near a flat boundary portion,

`‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω)} / λ + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`,

and on a bounded `C^{1,1}` domain, for `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`,

`‖u‖_{W^{2,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} / λ + ‖u‖_{Lᵖ(Ω)})`.

The equation is invariant under dividing `A`, `b`, `c` and `f` by `λ`, which turns the
coefficients into ones with ellipticity constant `1`, bound `ratio`, VMO modulus `η_A / λ` and
lower-order bounds `β` and `κ` without changing `u`; this is why the constants can depend on `λ`
and `Λ` only through `Λ / λ`. The factor `1 / λ` cannot be dropped: for `A = λ I`, `b = 0` and
`c = 0` the solutions of `λ Δu = f` are those of `Δu = f / λ`, so a bound by `‖f‖` uniform in `λ`
would, as `λ → 0`, bound `D²u` by `‖∇u‖ + ‖u‖` alone. Each theorem is obtained from the
corresponding estimate at the constants `(1, ratio)`, applied to the equation divided by `λ`.

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853.
* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace
open scoped ENNReal NNReal Gradient ContDiff

namespace TauCeti

namespace PDE

open Wkp

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Normalizing the principal part.** Dividing `A` by `λ > 0` turns the bound `‖A‖ ≤ K λ` on
`S` and the ellipticity constant `λ` on `W` into the bound `K` and the ellipticity constant `1`. -/
private theorem inv_smul_principal_of_le_mul {lam : ℝ} (hlam : 0 < lam) {K : ℝ≥0}
    {A : E → E →L[ℝ] E} {S W : Set E} (hAΛ : ∀ y ∈ S, ‖A y‖ ≤ K * lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) :
    (∀ y ∈ S, ‖(lam⁻¹ • A) y‖ ≤ K) ∧
      ∀ y ∈ W, ∀ ξ, 1 * ‖ξ‖ ^ 2 ≤ ⟪(lam⁻¹ • A) y ξ, ξ⟫_ℝ := by
  refine ⟨fun y hy => ?_, fun y hy ξ => ?_⟩
  · rw [Pi.smul_apply, norm_inv_smul_le_iff hlam, mul_comm]
    exact hAΛ y hy
  · rw [Pi.smul_apply, smul_apply, real_inner_smul_left, one_mul,
      le_inv_mul_iff₀ hlam]
    exact hell y hy ξ

/-- **Normalizing the VMO modulus, the lower-order terms and the equation.** Dividing `A`, `b`,
`c` and `f` by `λ > 0` keeps `u` a solution of `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f`, and turns the
bounds `η_A(r₀) ≤ λ δ`, `‖b‖ ≤ β λ` and `|c| ≤ κ λ` into `η_A(r₀) ≤ δ`, `‖b‖ ≤ β` and
`|c| ≤ κ`. -/
private theorem inv_smul_coefficients_of_le_mul {Omega : Opens E} {lam : ℝ} (hlam : 0 < lam)
    {A : E → E →L[ℝ] E} {r₀ δ : ℝ} (hη : vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ))
    {b : E → E} {β : ℝ} (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam)
    {c₀ : E → ℝ} {κ : ℝ} (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam)
    {u : Wkp volume Omega p 2} {f : Lp ℝ p (volume.restrict (Omega : Set E))}
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) :
    vmoModulus (lam⁻¹ • A) volume r₀ ≤ ENNReal.ofReal δ ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖(lam⁻¹ • b) x‖ ≤ β) ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set E), |lam⁻¹ * c₀ x| ≤ κ) ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E ((lam⁻¹ • A) x ∘L iteratedGradient 1 u x) +
          ⟪(lam⁻¹ • b) x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ +
            lam⁻¹ * c₀ x * value 2 u x = (lam⁻¹ • f) x := by
  have hlam' : 0 < lam⁻¹ := inv_pos.2 hlam
  refine ⟨?_, hbβ.mono fun x hx => ?_, hcκ.mono fun x hx => ?_,
    (heq.and (Lp.coeFn_smul lam⁻¹ f)).mono fun x ⟨hx, hfx⟩ => ?_⟩
  · rw [vmoModulus_const_smul, Real.eNorm_of_nonneg hlam'.le]
    calc ENNReal.ofReal lam⁻¹ * vmoModulus A volume r₀
        ≤ ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (lam * δ) := by gcongr
      _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_mul hlam'.le, inv_mul_cancel_left₀ hlam.ne']
  · rw [Pi.smul_apply, norm_inv_smul_le_iff hlam, mul_comm]
    exact hx
  · rw [abs_mul, abs_of_pos hlam', inv_mul_le_iff₀ hlam, mul_comm]
    exact hx
  · simp only [hfx, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.smul_comp, map_smul,
      real_inner_smul_left, ← hx]
    ring

/-- **The `W^{2,p}` estimate near a flat boundary portion, uniformly in the VMO modulus, with
constants depending on the coefficients only through the ellipticity ratio.** Let `1 < p < ∞` and
fix a bound `ratio` on the ellipticity ratio. There is a threshold `δ > 0`, depending only on `n`,
`p` and `ratio`, with the following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` be a
half-space of `ℝ^{n+1}`, let `Ω` and `U` be open with `Ω ∩ U = H ∩ U`, let `K ⊆ U` be compact, and
fix a radius `r₀ > 0` and bounds `β`, `γ`. Then there is a constant `C`, depending only on these
data, such that for every `λ > 0`, every locally integrable field `A` of endomorphisms of
`ℝ^{n+1}` which is elliptic with constant `λ` and bounded by `ratio * λ` at every point of `U`, in
the sense of `TauCeti.PDE.ellipticCLMSet`, and whose VMO modulus satisfies `η_A(r₀) ≤ λ δ`, and for
all `b` and `c` measurable with `‖b‖ ≤ β λ` and `|c| ≤ γ λ` almost everywhere on `Ω`, every
`u ∈ W^{2,p}(Ω)` with `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` compactly supported in `U` and
solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω)} / λ + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

This is the normalized form of
`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq`. -/
theorem exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {H Omega U : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → (Omega : Set E) ∩ U = (H : Set E) ∩ U →
      ∀ {K : Set E}, IsCompact K → K ⊆ U → ∀ {r₀ : ℝ}, 0 < r₀ → ∀ β γ : ℝ,
      ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam → ∀ {A : E → E →L[ℝ] E}, LocallyIntegrable A volume →
        (∀ x ∈ (U : Set E), A x ∈ ellipticCLMSet lam (ratio * lam)) →
        vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c x| ≤ γ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * value 2 u x) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
        lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
          C * (‖f‖ / lam + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  -- The estimate for ellipticity constant `1`, applied to the coefficients and data divided by `λ`.
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq (n := n) hp hp_top one_pos ratio
  refine ⟨δ, hδ, fun {H Omega U ν c₀} hν hH hΩU {K} hK hKU {r₀} hr₀ β γ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hν hH hΩU hK hKU hr₀ β γ
  refine ⟨C, fun {lam} hlam {A} hli hell hη {b c} hb hbβ hc hcγ u f hu0 heq => ?_⟩
  obtain ⟨hη', hbβ', hcγ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hη hbβ hcγ heq
  -- Dividing by `λ` maps `ellipticCLMSet λ (ratio * λ)` into `ellipticCLMSet 1 ratio`.
  have hell' : ∀ x ∈ (U : Set E), (lam⁻¹ • A) x ∈ ellipticCLMSet 1 ratio := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_ellipticCLMSet_iff.1 (hell x hx)
    refine mem_ellipticCLMSet_iff.2 ⟨fun ξ => ?_, fun η ξ => ?_⟩
    · rw [Pi.smul_apply, smul_apply, inner_smul_right, one_mul,
        le_inv_mul_iff₀ hlam]
      exact h1 ξ
    · rw [Pi.smul_apply, smul_apply, inner_smul_right, abs_mul,
        abs_of_pos (inv_pos.2 hlam), inv_mul_le_iff₀ hlam]
      linarith [h2 η ξ]
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c := fun x => lam⁻¹ * c x) (hli.smul lam⁻¹)
    hell' hη' (hb.const_smul _) hbβ' (hc.const_mul _) hcγ' u _ hu0 heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

/-- **The interior Calderón–Zygmund estimate with lower-order terms, uniformly in the VMO
modulus, with constants depending on the coefficients only through the ellipticity ratio.** Let
`1 < p < ∞`, let `Ω ⊆ ℝ^{n+1}` be open, let the ball `B(x, ρ)` lie in `Ω`, let `K ⊆ B(x, ρ)` be
compact, and fix a bound `ratio` on the ellipticity ratio and bounds `β`, `κ`. There is a threshold
`δ > 0` such that for every radius `r₀ > 0` there is a constant `C` with the following property.
Let `λ > 0`, let `A` be a locally integrable field of endomorphisms of `ℝ^{n+1}`, bounded by
`ratio * λ` and elliptic with constant `λ` at every point of `B(x, ρ)`, with VMO modulus
`η_A(r₀) ≤ λ δ`, and let `b` and `c` be measurable with `‖b‖ ≤ β λ` and `|c| ≤ κ λ` almost
everywhere on `Ω`. Then every `u ∈ W^{2,p}(Ω)` solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)`
almost everywhere on `Ω` satisfies

`‖D²u‖_{Lᵖ(K)} ≤ C (‖f‖_{Lᵖ(Ω)} / λ + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

This is the normalized form of
`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset`. -/
theorem exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens E} {x : E} {ρ : ℝ} (hρΩ : ball x ρ ⊆ (Omega : Set E))
    {K : Set E} (hK : IsCompact K) (hKρ : K ⊆ ball x ρ) (ratio : ℝ≥0) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, LocallyIntegrable A volume →
      (∀ y ∈ ball x ρ, ‖A y‖ ≤ ratio * lam) →
      (∀ y ∈ ball x ρ, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        lpNorm (iteratedGradient 1 u) p (volume.restrict K) ≤
          C * (‖f‖ / lam + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ := exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset hp
    hp_top hρΩ hK hKρ ratio one_pos β κ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun {lam} hlam {A} hli hAΛ hell hη {b c₀} hb hbβ hc hcκ u f heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul hlam hAΛ hell
  obtain ⟨hη', hbβ', hcκ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hη hbβ hcκ heq
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x) (hli.smul lam⁻¹)
    hAΛ' hell' hη' (hb.const_smul _) hbβ' (hc.const_mul _) hcκ' u _ heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

/-- **The Calderón–Zygmund estimate near a boundary portion straightened by a `C^{1,1}` chart,
uniformly in the VMO modulus, with constants depending on the coefficients only through the
ellipticity ratio.** Let `1 < p < ∞`, let `H = {x | t₀ < ⟪x, ν⟫}` with `ν ≠ 0` be a half-space of
`ℝ^{n+1}`, let `Ω, U, U' ⊆ ℝ^{n+1}` be open, and let `Φ` and `Ψ` be mutually inverse changes of
variables of order one between `U'` and `U`, with Lipschitz derivatives, such that `Φ` maps the
part of `U'` in `H` onto `Ω ∩ U`. Suppose moreover that `Φ` is Lipschitz on `ℝ^{n+1}` with
`Φ_* vol ≤ K₀ vol` and that `x ↦ DΨ(Φ x)` is bounded and uniformly continuous on `ℝ^{n+1}`. Let
`K ⊆ U` be compact, and fix a bound `ratio` on the ellipticity ratio and bounds `β`, `γ`. There is
a threshold `δ > 0` such that for every radius `r₀ > 0` there is a constant `C` with the following
property. Let `λ > 0`, let `A` be a measurable field of endomorphisms of `ℝ^{n+1}`, bounded by
`ratio * λ` on `ℝ^{n+1}` and elliptic with constant `λ` at every point of `U`, with VMO modulus
`η_A(r₀) ≤ λ δ`, and let `b` and `c` be measurable with `‖b‖ ≤ β λ` and `|c| ≤ γ λ` almost
everywhere on `Ω`. Then every `u ∈ W^{2,p}(Ω)` with `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ`
compactly supported in `U` and solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost
everywhere on `Ω` satisfies

`‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω)} / λ + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

This is the normalized form of
`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv`. -/
theorem exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) {H Omega U U' : Opens E} {ν : E} {t₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ t₀ < ⟪x, ν⟫_ℝ) {Φ Ψ : E → E} {L L' c c' : ℝ} {M M' : ℝ≥0}
    (hΦ : IsChangeOfVariables 1 U' U Φ L c) (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U')
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨM : LipschitzOnWith M' (fderiv ℝ Ψ) U)
    (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((H : Set E) ∩ U') = (Omega : Set E) ∩ U) {L₀ K₀ N : ℝ≥0}
    (hΦL : LipschitzWith L₀ Φ) (hmap : (volume : Measure E).map Φ ≤ K₀ • volume)
    (hDΨ : UniformContinuous fun x => fderiv ℝ Ψ (Φ x)) (hDΨN : ∀ x, ‖fderiv ℝ Ψ (Φ x)‖ ≤ N)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (ratio : ℝ≥0) (β γ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ ratio * lam) →
      (∀ y ∈ (U : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ γ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * value 2 u x) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
          C * (‖f‖ / lam + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv hp hp_top hν hH
      hΦ hΦM hΨ hΨM hΨΦ hΦΨ himage hΦL hmap hDΨ hDΨN hK hKU ratio one_pos β γ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun {lam} hlam {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcγ u f hu0 heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul (S := univ) hlam (fun y _ => hAΛ y) hell
  obtain ⟨hη', hbβ', hcγ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hη hbβ hcγ heq
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x)
    (hAm.const_smul _) (fun y => hAΛ' y (mem_univ y)) hell' hη' (hb.const_smul _) hbβ'
    (hc.const_mul _) hcγ' u _ hu0 heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

/-- **The Calderón–Zygmund estimate near a `C^{1,1}` boundary graph, uniformly in the VMO
modulus, with constants depending on the coefficients only through the ellipticity ratio.** Let
`1 < p < ∞`, let `Ω ⊆ ℝ^{n+1}` be open, and suppose that in the ball `B(x, r)` the set `Ω` is the
region `{z | γ z < ⟪z, ν⟫}` above the graph of a function `γ` over the hyperplane `ν^⊥`: `ν` is a
unit vector and `γ` is differentiable, invariant along `ν`, with `‖Dγ‖ ≤ G` and `Dγ` Lipschitz on
`ℝ^{n+1}`. Let `K ⊆ B(x, r)` be compact, and fix a bound `ratio` on the ellipticity ratio and
bounds `β`, `κ`. There is a threshold `δ > 0` such that for every radius `r₀ > 0` there is a
constant `C` with the following property. Let `λ > 0`, let `A` be a measurable field of
endomorphisms of `ℝ^{n+1}`, bounded by `ratio * λ` on `ℝ^{n+1}` and elliptic with constant `λ` at
every point of `B(x, r)`, with VMO modulus `η_A(r₀) ≤ λ δ`, and let `b` and `c` be measurable with
`‖b‖ ≤ β λ` and `|c| ≤ κ λ` almost everywhere on `Ω`. Then every `u ∈ W^{2,p}(Ω)` with
`ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` compactly supported in `B(x, r)` and solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω)} / λ + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

This is the normalized form of
`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`. -/
theorem
exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x ν : E} {γ : E → ℝ} {G M : ℝ≥0} {r : ℝ}
    (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hG : ∀ z, ‖fderiv ℝ γ z‖ ≤ G) (hM : LipschitzWith M (fderiv ℝ γ))
    (hΩ : ball x r ∩ (Omega : Set E) = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) {K : Set E}
    (hK : IsCompact K) (hKr : K ⊆ ball x r) (ratio : ℝ≥0) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ ratio * lam) →
      (∀ y ∈ ball x r, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x r →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * value 2 u x) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
          C * (‖f‖ / lam + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp hp_top hν
      hγ hγν hG hM hΩ hK hKr ratio one_pos β κ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun {lam} hlam {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ u f hu0 heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul (S := univ) hlam (fun y _ => hAΛ y) hell
  obtain ⟨hη', hbβ', hcκ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hη hbβ hcκ heq
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x)
    (hAm.const_smul _) (fun y => hAΛ' y (mem_univ y)) hell' hη' (hb.const_smul _) hbβ'
    (hc.const_mul _) hcκ' u _ hu0 heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

/-- **The global Calderón–Zygmund estimate on a bounded `C^{1,1}` domain, uniformly in the VMO
modulus, with constants depending on the coefficients only through the ellipticity ratio.** Let
`1 < p < ∞`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`), let `W` be an open set containing the closure of `Ω`, and fix a bound
`ratio` on the ellipticity ratio and bounds `β`, `κ`. There is a threshold `δ > 0` such that for
every radius `r₀ > 0` there is a constant `C` with the following property. Let `λ > 0`, let `A` be
a measurable field of endomorphisms of `ℝ^{n+1}`, bounded by `ratio * λ` on `ℝ^{n+1}` and elliptic
with constant `λ` on `W`, whose VMO modulus satisfies `η_A(r₀) ≤ λ δ`, and let `b` and `c` be
measurable with `‖b‖ ≤ β λ` and `|c| ≤ κ λ` almost everywhere on `Ω`. Then every
`u ∈ W^{2,p}(Ω)` with `u ∈ W^{1,p}_0(Ω)` solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)`
almost everywhere on `Ω` satisfies

`‖D²u‖_{Lᵖ(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} / λ + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

This is the normalized form of
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`. -/
theorem exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) (ratio : ℝ≥0) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ ratio * lam) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        ‖iteratedGradient 1 u‖ ≤
          C * (‖f‖ / lam + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp hp_top hΩ
      hbdry hW hΩW ratio one_pos β κ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun {lam} hlam {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ u f hu0 heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul (S := univ) hlam (fun y _ => hAΛ y) hell
  obtain ⟨hη', hbβ', hcκ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hη hbβ hcκ heq
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x)
    (hAm.const_smul _) (fun y => hAΛ' y (mem_univ y)) hell' hη' (hb.const_smul _) hbβ'
    (hc.const_mul _) hcκ' u _ hu0 heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

/-- **The `W^{2,p}` a priori estimate on a bounded `C^{1,1}` domain, uniformly in the VMO
modulus, with constants depending on the coefficients only through the ellipticity ratio.** Under
the hypotheses of
`exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph_of_le_mul`,
there is a threshold `δ > 0` such that for every radius `r₀ > 0` there is a constant `C` such that,
for every `λ > 0` and coefficients as there, every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`‖u‖_{W^{2,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} / λ + ‖u‖_{Lᵖ(Ω)})`.

The threshold depends only on `Ω`, `W`, `p`, `ratio`, `β` and `κ`, and the constant only on these
and `r₀`, not on `λ`. This is the normalized form of
`TauCeti.PDE.exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`. -/
theorem exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) (ratio : ℝ≥0) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ ratio * lam) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        ‖u‖ ≤ C * (‖f‖ / lam + ‖value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ := exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp hp_top
    hΩ hbdry hW hΩW ratio one_pos β κ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun {lam} hlam {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ u f hu0 heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul (S := univ) hlam (fun y _ => hAΛ y) hell
  obtain ⟨hη', hbβ', hcκ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hη hbβ hcκ heq
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x)
    (hAm.const_smul _) (fun y => hAΛ' y (mem_univ y)) hell' hη' (hb.const_smul _) hbβ'
    (hc.const_mul _) hcκ' u _ hu0 heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

end PDE

end TauCeti
