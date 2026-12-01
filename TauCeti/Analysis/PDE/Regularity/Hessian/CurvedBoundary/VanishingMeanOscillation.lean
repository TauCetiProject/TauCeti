/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary
public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.VanishingMeanOscillation
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# The Calderón–Zygmund estimate up to a `C^{1,1}` boundary for VMO coefficients

Let `2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be open. This file proves the `W^{2,p}` estimate up to the
boundary for strong solutions of the non-divergence-form equation

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` in `Ω`, `u = 0` on `∂Ω`,

whose principal coefficients `A` are bounded, uniformly elliptic and of vanishing mean oscillation,
neither symmetric nor continuous in general, and whose lower-order coefficients are bounded
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzOnWith_fderiv`). The
estimate is `‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖ + ‖∇u‖ + ‖u‖)` for a compact `K` inside an open set `U` on
which a change of variables `Φ` of class `C^{1,1}`, of order one with Lipschitz derivative,
straightens `Ω` to a half-space `H`, for solutions vanishing on `∂Ω ∩ U`; norms without a subscript
are those of `Lᵖ(Ω)`. It is the curved counterpart of the estimate near a flat boundary portion
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq`), and the VMO counterpart of
the estimate for continuous coefficients
(`TauCeti.exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_lipschitzOnWith_fderiv`).
Together with the interior estimate it is the local ingredient of the global `W^{2,p}` estimate for
the Dirichlet problem with VMO coefficients on a domain of class `C^{1,1}`, which this file also
proves.

Vanishing mean oscillation is a property of the coefficient field on the whole space, not only near
`K`, and it is carried along the chart only by a chart defined on the whole space. So, besides the
local properties of the chart on `U` and on the flat side `U'`, `Φ` is asked to be Lipschitz on
`ℝ^{n+1}` with `Φ_* vol ≤ K₀ vol`, and its inverse `Ψ` to have a derivative `DΨ ∘ Φ` that is
bounded and uniformly continuous on `ℝ^{n+1}`. The shear `(x', t) ↦ (x', t + γ x')` flattening the
graph of a function `γ` with bounded, uniformly continuous derivative satisfies these global
conditions: it preserves Lebesgue measure.

On a bounded open set `Ω` with `C^{1,1}` boundary, near each boundary point the region
`{z | γ z < ⟪z, ν⟫}` above the graph of a function `γ` over a hyperplane `ν^⊥`, with `Dγ` bounded
and Lipschitz, the local estimates give the global ones:

* `TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph`: the
  estimate near a point of such a boundary graph, in the chart `z ↦ z + γ z ν`;
* `TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph`: the
  global estimate `‖D²u‖_{Lᵖ(Ω)} ≤ C (‖f‖ + ‖∇u‖ + ‖u‖)` for `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`,
  for `A` elliptic on a neighbourhood of `closure Ω`;
* `TauCeti.PDE.exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph`: the a priori estimate
  `‖u‖_{W^{2,p}(Ω)} ≤ C (‖f‖ + ‖u‖)` of Gilbarg–Trudinger's Theorem 9.14, by Ehrling's inequality
  on the Lipschitz domain `Ω`.

## The argument

This is the proof of Gilbarg–Trudinger, Theorem 9.13, by flattening the boundary, with the
`W^{2,p}` estimate near a flat boundary portion for VMO coefficients in place of the one for
continuous coefficients.

* **Flattening.** `v = u ∘ Φ` solves on `H ∩ U'` an equation of the same form, with principal part
  `A' = DΨ ∘ A ∘ DΨ†` composed with `Φ` (`TauCeti.PDE.nondivPullbackPrincipal`) and a bounded
  first-order coefficient involving the almost everywhere defined `D²Φ`.
* **The new coefficients.** `A'` has vanishing mean oscillation
  (`TauCeti.PDE.memVMO_nondivPullbackPrincipal`), and at the points of `U'` it is elliptic with
  constant `λ / max L 1 ²` and bounded by `L'² Λ`
  (`TauCeti.PDE.nondivPullbackPrincipal_mem_ellipticCLMSet`), where `L` and `L'` bound the
  derivatives of `Φ` and `Ψ`.
* **The flat estimate and back.** The flat estimate on the compact set `Ψ(K)` bounds `D²v`, and the
  chain rule along `Ψ` bounds `D²u`
  (`TauCeti.exists_lpNorm_iteratedGradient_le_of_forall_lpNorm_iteratedGradient_le`).
* **Covering.** At interior points `Ω` agrees with a half-space on a small ball, where the flat
  estimate needs no boundary condition. Finitely many of the balls about points of the compact
  set `closure Ω` cover it, and the `Lᵖ` norm on `Ω` is at most the sum of those on the pieces.

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853.
* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.2 (straightening the boundary) and Theorem 9.13 with its proof.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace
open scoped ENNReal NNReal Gradient ContDiff

namespace TauCeti

namespace PDE

open Wkp

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The pulled-back principal coefficient is elliptic and bounded.** Let `Φ` and `Ψ` be mutually
inverse changes of variables of order one between `U'` and `U`, with `‖DΦ‖ ≤ L` on `U'` and
`‖DΨ‖ ≤ L'` on `U`. If `A` is bounded by `Λ` and elliptic with constant `λ > 0` at `Φ x`, for some
`x ∈ U'`, then `A'(x) = DΨ(Φ x) ∘ A(Φ x) ∘ DΨ(Φ x)†` is elliptic with constant `λ / max L 1 ²` and
bounded by `L'² Λ`. -/
theorem nondivPullbackPrincipal_mem_ellipticCLMSet {U U' : Opens E} {Φ Ψ : E → E}
    {L L' c c' : ℝ} (hΦ : IsChangeOfVariables 1 U' U Φ L c)
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    {A : E → E →L[ℝ] E} {x : E} (hx : x ∈ (U' : Set E)) {lam Λ : ℝ} (hlam : 0 < lam)
    (hAΛ : ‖A (Φ x)‖ ≤ Λ) (hell : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A (Φ x) ξ, ξ⟫_ℝ) :
    nondivPullbackPrincipal Φ Ψ A x ∈ ellipticCLMSet (lam / max L 1 ^ 2) (L' ^ 2 * Λ) := by
  have hΨn : ‖fderiv ℝ Ψ (Φ x)‖ ≤ L' := hΨ.norm_fderiv_le _ (hΦ.mapsTo hx)
  have hnorm : ‖nondivPullbackPrincipal Φ Ψ A x‖ ≤ L' ^ 2 * Λ :=
    (norm_nondivPullbackPrincipal_le Φ Ψ A x).trans (by gcongr)
  refine mem_ellipticCLMSet_iff.2 ⟨fun ξ => ?_, fun η ξ => ?_⟩
  · rw [real_inner_comm]
    exact (nondivPullbackPrincipal_elliptic (k := 0) hΦ hΨ hΨΦ hΦΨ hx hlam hell).2 ξ
  · calc |⟪η, nondivPullbackPrincipal Φ Ψ A x ξ⟫_ℝ|
        ≤ ‖η‖ * ‖nondivPullbackPrincipal Φ Ψ A x ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖η‖ * (‖nondivPullbackPrincipal Φ Ψ A x‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖η‖ * (L' ^ 2 * Λ * ‖ξ‖) := by gcongr
      _ = L' ^ 2 * Λ * ‖η‖ * ‖ξ‖ := by ring

/-- **The flat estimate for the pulled-back equation.** In the setting of
`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzOnWith_fderiv`, the
coefficients of the equation for `u ∘ Φ` on `H ∩ U'`, written with the right inverses `DΨ(Φ x)` of
`DΦ(x)`, satisfy the hypotheses of the flat estimate for VMO coefficients on the compact set
`Ψ(K)`. -/
private theorem exists_lpNorm_iteratedGradient_le_of_pullback {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) {H Omega U U' : Opens E} {ν : E} {t₀ : ℝ}
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ t₀ < ⟪x, ν⟫_ℝ) {Φ Ψ : E → E} {L L' c c' : ℝ} {M : ℝ≥0}
    (hΦ : IsChangeOfVariables 1 U' U Φ L c) (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U')
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((H : Set E) ∩ U') = (Omega : Set E) ∩ U) {L₀ K₀ N : ℝ≥0}
    (hΦL : LipschitzWith L₀ Φ) (hmap : (volume : Measure E).map Φ ≤ K₀ • volume)
    (hDΨ : UniformContinuous fun x => fderiv ℝ Ψ (Φ x)) (hDΨN : ∀ x, ‖fderiv ℝ Ψ (Φ x)‖ ≤ N)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ (U : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ γ) :
    ∃ C₀ : ℝ, ∀ (v : Wkp volume (H ⊓ U') p 2) (g : Lp ℝ p (volume.restrict (H ⊓ U' : Opens E))),
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U' →
        ∃ w : W1p0 volume (H ⊓ U') p, W1p.value (w : W1p volume (H ⊓ U') p) =ᵐ[volume.restrict
          (H ⊓ U' : Opens E)] fun x => ψ x * value 2 v x) →
      (∀ᵐ x ∂volume.restrict (H ⊓ U' : Opens E),
        traceCLM ℝ E (nondivPullbackPrincipal Φ Ψ A x ∘L iteratedGradient 1 v x) +
          ⟪fderiv ℝ Ψ (Φ x) (b (Φ x) - ∑ i, fderiv ℝ (fderiv ℝ Φ) x
              (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) (fderiv ℝ Ψ (Φ x) ((A (Φ x)).adjoint
                ((fderiv ℝ Ψ (Φ x)).adjoint (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i))))),
            iteratedGradient 0 (lowerOrder 1 v) x⟫_ℝ + c₀ (Φ x) * value 2 v x = g x) →
      lpNorm (iteratedGradient 1 v) p (volume.restrict ((H ⊓ U' : Opens E) ∩ Ψ '' K)) ≤
        C₀ * (‖g‖ + ‖iteratedGradient 0 (lowerOrder 1 v)‖ + ‖value 2 v‖) := by
  obtain ⟨-, hb', hbβ', hc', hcγ'⟩ := aestronglyMeasurable_comp_and_ae_norm_apply_sub_sum_le
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) hΦ hΦM hΨ hΨΦ himage
    hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict (fun y _ => hAΛ y) hb hbβ hc hcγ
  exact exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq hp hp_top
    (memVMO_nondivPullbackPrincipal hA (ae_of_all _ hAΛ) hΦL hmap hDΨ hDΨN) (by positivity)
    (Omega := H ⊓ U') (U := U') hν hH (by simp)
    (fun x hx => nondivPullbackPrincipal_mem_ellipticCLMSet hΦ hΨ hΨΦ hΦΨ hx hlam (hAΛ _)
      (hell _ (hΦ.mapsTo hx)))
    (hK.image_of_continuousOn (hΨ.differentiableOn.continuousOn.mono hKU))
    ((hΨ.mapsTo.mono_left hKU).image_subset) hb' hbβ' hc' hcγ'

/-- **The Calderón–Zygmund estimate near a boundary portion straightened by a `C^{1,1}` chart, for
VMO coefficients.** Let `2 < p < ∞`, let `H = {x | t₀ < ⟪x, ν⟫}` with `ν ≠ 0` be a half-space of
`ℝ^{n+1}`, let `Ω, U, U' ⊆ ℝ^{n+1}` be open, and let `Φ` and `Ψ` be mutually inverse changes of
variables of order one between `U'` and `U`, with Lipschitz derivatives, such that `Φ` maps the part
of `U'` in `H` onto `Ω ∩ U`. Suppose moreover that `Φ` is Lipschitz on `ℝ^{n+1}` with
`Φ_* vol ≤ K₀ vol` and that `x ↦ DΨ(Φ x)` is bounded and uniformly continuous on `ℝ^{n+1}`. Let
`K ⊆ U` be compact, let `A` be a field of endomorphisms of `ℝ^{n+1}` of vanishing mean oscillation,
bounded by `Λ` on `ℝ^{n+1}` and elliptic with constant `λ > 0` at every point of `U`, and let `b`
and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere on `Ω`. Then there is a
constant `C` such that every `u ∈ W^{2,p}(Ω)` with `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ`
compactly supported in `U` (zero boundary values on `∂Ω ∩ U`) and solving

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω`

satisfies `‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. The set `K` may meet
`∂Ω`, and nothing is assumed about `∂Ω` outside `U`. -/
theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzOnWith_fderiv {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) {H Omega U U' : Opens E} {ν : E} {t₀ : ℝ}
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ t₀ < ⟪x, ν⟫_ℝ) {Φ Ψ : E → E} {L L' c c' : ℝ} {M M' : ℝ≥0}
    (hΦ : IsChangeOfVariables 1 U' U Φ L c) (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U')
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨM : LipschitzOnWith M' (fderiv ℝ Ψ) U)
    (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((H : Set E) ∩ U') = (Omega : Set E) ∩ U) {L₀ K₀ N : ℝ≥0}
    (hΦL : LipschitzWith L₀ Φ) (hmap : (volume : Measure E).map Φ ≤ K₀ • volume)
    (hDΨ : UniformContinuous fun x => fderiv ℝ Ψ (Φ x)) (hDΨN : ∀ x, ‖fderiv ℝ Ψ (Φ x)‖ ≤ N)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ (U : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨C₀, hC₀⟩ := exists_lpNorm_iteratedGradient_le_of_pullback hp hp_top hν hH hΦ hΦM hΨ
    hΨΦ hΦΨ himage hΦL hmap hDΨ hDΨN hK hKU hA hAΛ hlam hell hb hbβ hc hcγ
  -- Transport the flat estimate back to `Ω` along the chart.
  exact exists_lpNorm_iteratedGradient_le_of_forall_lpNorm_iteratedGradient_le
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) hp_top (le_max_right L 0)
    (hΦ.mono_const (le_max_left L 0) hΦ.pos le_rfl) hΦM hΨ hΨM hΨΦ hΦΨ himage hK hKU
    fun v g hv0 heq => by
      simpa only [nondivPullbackPrincipal_apply] using hC₀ v g hv0 (by
        simpa only [nondivPullbackPrincipal_apply, Function.comp_apply] using heq)

/-! ### The global estimate on a bounded `C^{1,1}` domain -/

/-- **The Calderón–Zygmund estimate near a `C^{1,1}` boundary graph, for VMO coefficients.** Let
`2 < p < ∞`, let `Ω ⊆ ℝ^{n+1}` be open, and suppose that in the ball `B(x, r)` the set `Ω` is the
region `{z | γ z < ⟪z, ν⟫}` above the graph of a function `γ` over the hyperplane `ν^⊥`: `ν` is a
unit vector and `γ` is differentiable, invariant along `ν`, with `‖Dγ‖ ≤ G` and `Dγ` Lipschitz on
`ℝ^{n+1}`. Let `A` be a field of endomorphisms of `ℝ^{n+1}` of vanishing mean oscillation, bounded
by `Λ` on `ℝ^{n+1}` and elliptic with constant `λ > 0` at every point of `B(x, r)`, and let `b` and
`c` be measurable with `‖b‖ ≤ β` and `|c| ≤ κ` almost everywhere on `Ω`. Then there is a constant
`C` such that every `u ∈ W^{2,p}(Ω)` with `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` compactly
supported in `B(x, r)` (zero boundary values on `∂Ω ∩ B(x, r)`) and solving

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω`

satisfies `‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`, where `K` is
the closed ball of radius `r / 2` about `x`. The chart is the shear `z ↦ z + γ z ν`, which
preserves Lebesgue measure and carries the half-space `{0 < ⟪z, ν⟫}` onto the region above the
graph. -/
theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x ν : E} {γ : E → ℝ}
    {G M : ℝ≥0} {r : ℝ} (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z) (hG : ∀ z, ‖fderiv ℝ γ z‖ ≤ G)
    (hM : LipschitzWith M (fderiv ℝ γ)) (hr : 0 < r)
    (hΩ : ball x r ∩ (Omega : Set E) = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ})
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ}
    (hlam : 0 < lam) (hell : ∀ y ∈ ball x r, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E}
    {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x r →
        ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict ((Omega : Set E) ∩ closedBall x (r / 2))) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- The chart `Φ` is the shear by `γ` along `ν`, with inverse `Ψ`, the shear by `-γ`.
  have hν1 : ‖ν‖ ≤ 1 := hν.le
  have hγ1 : ContDiff ℝ 1 γ := contDiff_one_iff_fderiv.2 ⟨hγ, hM.continuous⟩
  have hγν' := neg_apply_add_smul_eq hγν
  have hDγ' : fderiv ℝ (-γ) = -fderiv ℝ γ := funext fun z => fderiv_neg
  have hG' : ∀ z, ‖fderiv ℝ (-γ) z‖ ≤ G := fun z => by
    rw [hDγ', Pi.neg_apply, norm_neg]
    exact hG z
  have hΦc : Continuous (shearAlong γ ν) := (differentiable_shearAlong hγ).continuous
  let U : Opens E := ⟨ball x r, isOpen_ball⟩
  let U' : Opens E := ⟨shearAlong γ ν ⁻¹' ball x r, isOpen_ball.preimage hΦc⟩
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const
    (continuous_id.inner continuous_const)⟩
  have hΦ : Wkp.IsChangeOfVariables 1 U' U (shearAlong γ ν) (1 + G) 1 :=
    Wkp.isChangeOfVariables_one_shearAlong hν1 hγ1 hγν (fun z _ => hG z) fun _ hz => hz
  have hΨ : Wkp.IsChangeOfVariables 1 U U' (shearAlong (-γ) ν) (1 + G) 1 :=
    Wkp.isChangeOfVariables_one_shearAlong hν1 hγ1.neg hγν' (fun z _ => hG' z)
      fun z (hz : z ∈ ball x r) => by simpa [U', shearAlong_shearAlong_neg hγν] using hz
  -- `Φ` maps the half-space onto the region above the graph, which agrees with `Ω` in `U`.
  have hsurj : Function.Surjective (shearAlong γ ν) := fun z =>
    ⟨shearAlong (-γ) ν z, shearAlong_shearAlong_neg hγν z⟩
  have himage : shearAlong γ ν '' ((H : Set E) ∩ U') = (Omega : Set E) ∩ U := by
    have hH : (H : Set E) = shearAlong γ ν ⁻¹' {z | γ z < ⟪z, ν⟫_ℝ} :=
      (preimage_shearAlong_setOf_lt_inner hν hγν).symm
    rw [show ((U' : Set E)) = shearAlong γ ν ⁻¹' ball x r from rfl, hH, ← preimage_inter,
      image_preimage_eq _ hsurj, inter_comm, ← hΩ, inter_comm]
    rfl
  -- The global conditions: `Φ` is Lipschitz and preserves volume, and `DΨ ∘ Φ` is bounded and
  -- Lipschitz, hence uniformly continuous.
  have hγG : LipschitzWith G γ := lipschitzWith_of_nnNorm_fderiv_le hγ fun z => hG z
  have hΦL : LipschitzWith (1 + G) (shearAlong γ ν) := lipschitzWith_shearAlong hν1 hγG
  have hΦM : LipschitzWith M (fderiv ℝ (shearAlong γ ν)) :=
    lipschitzWith_fderiv_shearAlong hν1 hγ hM
  have hΨM : LipschitzWith M (fderiv ℝ (shearAlong (-γ) ν)) :=
    lipschitzWith_fderiv_shearAlong hν1 hγ.neg (hDγ' ▸ hM.neg)
  have hmap : (volume : Measure E).map (shearAlong γ ν) ≤ (1 : ℝ≥0) • volume := by
    rw [(measurePreserving_shearAlong volume hγ.continuous.measurable hγν).map_eq, one_smul]
  have hDΨN : ∀ y, ‖fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y)‖ ≤ (1 + G : ℝ≥0) :=
    fun y => by
      push_cast
      exact norm_fderiv_shearAlong_neg_le hν1 (hγ _) (hG _)
  exact exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzOnWith_fderiv hp hp_top
    (H := H) (t₀ := 0) (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)) (fun _ => Iff.rfl)
    hΦ (hΦM.lipschitzOnWith) hΨ (hΨM.lipschitzOnWith)
    (fun y _ => shearAlong_neg_shearAlong hγν y) (fun y _ => shearAlong_shearAlong_neg hγν y)
    himage hΦL hmap (hΨM.comp hΦL).uniformContinuous hDΨN (isCompact_closedBall x (r / 2))
    (closedBall_subset_ball (half_lt_self hr)) hA hAΛ hlam hell hb hbβ hc hcκ

/-- **The estimate near an interior point, for VMO coefficients.** If `B(x, ρ) ⊆ Ω`, the
`W^{2,p}` estimate holds on the closed ball of radius `ρ / 2` about `x`: inside `B(x, ρ)` the set
`Ω` agrees with a half-space, and the estimate near a flat boundary portion applies with no
boundary condition. -/
private theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_ball_subset {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hρΩ : ball x ρ ⊆ (Omega : Set E)) {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0}
    (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ ball x ρ, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x ρ →
        ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict ((Omega : Set E) ∩ closedBall x (ρ / 2))) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- Inside `B(x, ρ)` the domain agrees with the half-space `{⟪x, ν⟫ - ρ < ⟪y, ν⟫}`.
  set ν : E := EuclideanSpace.single 0 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  let B : Opens E := ⟨ball x ρ, isOpen_ball⟩
  let H : Opens E := ⟨{y | ⟪x, ν⟫_ℝ - ρ < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const
    (continuous_id.inner continuous_const)⟩
  have hBH : ∀ y ∈ ball x ρ, ⟪x, ν⟫_ℝ - ρ < ⟪y, ν⟫_ℝ := fun y hy => by
    have h := (abs_real_inner_le_norm (y - x) ν).trans_lt (by rwa [hν, mul_one, ← dist_eq_norm])
    rw [inner_sub_left] at h
    linarith [neg_abs_le (⟪y, ν⟫_ℝ - ⟪x, ν⟫_ℝ)]
  have hBH' : (B : Set E) ⊆ H := hBH
  have hBΩ : (B : Set E) ⊆ Omega := hρΩ
  have hΩB : (Omega : Set E) ∩ B = (H : Set E) ∩ B := by
    rw [inter_eq_right.2 hBΩ, inter_eq_right.2 hBH']
  exact exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq hp hp_top hA hlam
    (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)) (fun _ => Iff.rfl) hΩB
    (fun y hy => mem_ellipticCLMSet_iff.2 ⟨fun ξ => by rw [real_inner_comm]; exact hell y hy ξ,
      fun η ξ => (abs_real_inner_le_norm _ _).trans <| by
        rw [mul_assoc, mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((A y).le_of_opNorm_le (hAΛ y) ξ) (norm_nonneg η)⟩)
    (isCompact_closedBall x (ρ / 2)) (closedBall_subset_ball (half_lt_self hρ)) hb hbβ hc hcκ

/-- **The estimate near a point of the closure, for VMO coefficients.** Under the hypotheses of
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph`, every point
`x` of the closure of `Ω` has an open neighbourhood `V` on whose part in `Ω` the `W^{2,p}` estimate
holds for solutions in `W^{1,p}_0(Ω)`: by the interior estimate at points of `Ω`, by flattening the
boundary at points of `∂Ω`. -/
private theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_mem_closure {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hbdry : ∀ x ∈ frontier (Omega : Set E), ∃ (ν : E) (γ : E → ℝ) (G M : ℝ≥0) (r : ℝ),
      ‖ν‖ = 1 ∧ Differentiable ℝ γ ∧ (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧
        (∀ z, ‖fderiv ℝ γ z‖ ≤ G) ∧ LipschitzWith M (fderiv ℝ γ) ∧ 0 < r ∧
        ball x r ∩ (Omega : Set E) = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ})
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) {lam : ℝ} (hlam : 0 < lam) (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ)
    {b : E → E} {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) {x : E}
    (hx : x ∈ closure (Omega : Set E)) (hxW : x ∈ W) :
    ∃ V : Opens E, x ∈ V ∧ ∃ C : ℝ,
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x =
              f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ V)) ≤
          C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- Zero boundary values give `ψ u ∈ W^{1,p}_0(Ω)` for every smooth compactly supported `ψ`.
  have hu0 : ∀ u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x :=
    fun u hu ψ hψ hψc => by
      simpa only [value_firstOrder] using
        W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu
  -- Each estimate holds on `Ω` inside the closed ball, hence inside the open ball `B(x, ρ / 2)`.
  have hshrink : ∀ {ρ : ℝ} {C : ℝ} (u : Wkp volume Omega p 2) (S : ℝ),
      lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict ((Omega : Set E) ∩ closedBall x (ρ / 2))) ≤ C * S →
      lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict ((Omega : Set E) ∩ ball x (ρ / 2))) ≤ C * S := fun u S h =>
    (lpNorm_mono_measure ((Lp.memLp _).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl))
      (Measure.restrict_mono (inter_subset_inter_right _ ball_subset_closedBall) le_rfl)).trans h
  by_cases hxΩ : x ∈ (Omega : Set E)
  · obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 (Omega.isOpen.inter hW) x ⟨hxΩ, hxW⟩
    obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_memVMO_of_ball_subset hp hp_top hρ
      (fun y hy => (hρΩ hy).1) hA hAΛ hlam (fun y hy => hell y (hρΩ hy).2) hb hbβ hc hcκ
    exact ⟨⟨ball x (ρ / 2), isOpen_ball⟩, mem_ball_self (half_pos hρ), C, fun u f hu heq =>
      hshrink u _ (hC u f (fun ψ hψ hψc _ => hu0 u hu ψ hψ hψc) heq)⟩
  · obtain ⟨ν, γ, G, M, r, hν, hγ, hγν, hG, hM, hr, hΩr⟩ :=
      hbdry x ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
    -- Shrink the chart ball into `W`, where `A` is elliptic.
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW x hxW
    set r' := min r ρ
    have hr' : 0 < r' := lt_min hr hρ
    have hΩr' : ball x r' ∩ (Omega : Set E) = ball x r' ∩ {z | γ z < ⟪z, ν⟫_ℝ} := by
      have hsub : ball x r' ⊆ ball x r := ball_subset_ball (min_le_left _ _)
      rw [← inter_eq_left.2 hsub, inter_assoc, hΩr, ← inter_assoc]
    obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph
      hp hp_top hν hγ hγν hG hM hr' hΩr' hA hAΛ hlam
      (fun y hy => hell y (hρW (ball_subset_ball (min_le_right _ _) hy))) hb hbβ hc hcκ
    exact ⟨⟨ball x (r' / 2), isOpen_ball⟩, mem_ball_self (half_pos hr'), C, fun u f hu heq =>
      hshrink u _ (hC u f (fun ψ hψ hψc _ => hu0 u hu ψ hψ hψc) heq)⟩

/-- **The global Calderón–Zygmund estimate on a bounded `C^{1,1}` domain for VMO coefficients.**
Let `2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` boundary: near every
boundary point `x`, in a ball `B(x, r)`, `Ω` is the region `{z | γ z < ⟪z, ν⟫}` above the graph of
a function `γ` over the hyperplane `ν^⊥`, where `ν` is a unit vector and `γ` is differentiable,
invariant along `ν`, with `Dγ` bounded and Lipschitz on `ℝ^{n+1}`. Let `A` be a field of
endomorphisms of `ℝ^{n+1}` of vanishing mean oscillation, neither symmetric nor continuous in
general, bounded by `Λ` on `ℝ^{n+1}` and elliptic with constant `λ > 0` on an open set `W`
containing the closure of `Ω`, and let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ κ`
almost everywhere on `Ω`. Then there is a constant `C`, independent of `u` and `f`, such that every
`u ∈ W^{2,p}(Ω)` with `u ∈ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`‖D²u‖_{Lᵖ(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

This is the a priori estimate of Chiarenza–Frasca–Longo's Theorem 4.4 (Trans. Amer. Math. Soc.
336 (1993)) for `p > 2`, with the lower-order terms still on the right; the VMO counterpart of
`TauCeti.exists_norm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`
(Gilbarg–Trudinger, Theorem 9.13). -/
theorem exists_norm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : ∀ x ∈ frontier (Omega : Set E), ∃ (ν : E) (γ : E → ℝ) (G M : ℝ≥0) (r : ℝ),
      ‖ν‖ = 1 ∧ Differentiable ℝ γ ∧ (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧
        (∀ z, ‖fderiv ℝ γ z‖ ≤ G) ∧ LipschitzWith M (fderiv ℝ γ) ∧ 0 < r ∧
        ball x r ∩ (Omega : Set E) = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ})
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      ‖Wkp.iteratedGradient 1 u‖ ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- Every point of the closure of `Ω` has a neighbourhood `V` on whose part in `Ω` the estimate
  -- holds.
  have hloc := fun x hx => exists_lpNorm_iteratedGradient_le_of_memVMO_of_mem_closure hp hp_top
    hbdry hA hAΛ hW hlam hell hb hbβ hc hcκ (x := x) hx (hΩW hx)
  -- Finitely many such neighbourhoods cover the compact closure of `Ω`; sum the estimates.
  choose! V hxV C hC using hloc
  obtain ⟨t, htΩ, hcover⟩ := hΩ.isCompact_closure.elim_nhds_subcover (fun x => (V x : Set E))
    fun x hx => (V x).isOpen.mem_nhds (hxV x hx)
  refine ⟨∑ x ∈ t, C x, fun u f hu heq => ?_⟩
  have hcoverΩ : (Omega : Set E) ⊆ ⋃ x ∈ t, (Omega : Set E) ∩ V x := fun y hy => by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover (subset_closure hy))
    exact mem_iUnion₂.2 ⟨x, hxt, hy, hyx⟩
  calc ‖Wkp.iteratedGradient 1 u‖
      = lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (Omega : Set E)) :=
        Lp.norm_eq_lpNorm_of_ae_eq (Filter.EventuallyEq.refl _ _)
    _ ≤ ∑ x ∈ t, lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict ((Omega : Set E) ∩ V x)) :=
        lpNorm_restrict_le_sum_of_subset_biUnion Fact.out hcoverΩ fun x _ =>
          (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    _ ≤ ∑ x ∈ t, C x * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.value 2 u‖) :=
        Finset.sum_le_sum fun x hxt => hC x (htΩ x hxt) u f hu heq
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- **The `W^{2,p}` a priori estimate on a bounded `C^{1,1}` domain for VMO coefficients.** Under
the hypotheses of
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph`, there is a
constant `C` such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`‖u‖_{W^{2,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

The lower-order terms are absorbed by Ehrling's inequality, which holds since `Ω` is a bounded
Lipschitz domain, so that `W^{2,p}(Ω) → W^{1,p}(Ω)` is compact. This is the form of the a priori
estimate in Gilbarg–Trudinger's Theorem 9.14, the VMO counterpart of
`TauCeti.exists_norm_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`. -/
theorem exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : ∀ x ∈ frontier (Omega : Set E), ∃ (ν : E) (γ : E → ℝ) (G M : ℝ≥0) (r : ℝ),
      ‖ν‖ = 1 ∧ Differentiable ℝ γ ∧ (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧
        (∀ z, ‖fderiv ℝ γ z‖ ≤ G) ∧ LipschitzWith M (fderiv ℝ γ) ∧ 0 < r ∧
        ball x r ∩ (Omega : Set E) = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ})
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      ‖u‖ ≤ C * (‖f‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph hp
    hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ hc hcκ
  -- A height function with bounded derivative is Lipschitz, so `Ω` is a Lipschitz domain and
  -- Ehrling's inequality `‖u‖_{W^{1,p}} ≤ ε ‖D²u‖ + C₁ ‖u‖_{Lᵖ}` holds, with `4 C ε ≤ 1`.
  have hL : (Omega : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    Set.HasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin <|
      Set.hasLipschitzGraphBoundary_iff.2 fun x hx => by
        obtain ⟨ν, γ, G, -, r, hν, hγ, hγν, hG, -, hr, hΩr⟩ := hbdry x hx
        exact ⟨ν, γ, G, r, hν, lipschitzWith_of_nnNorm_fderiv_le hγ fun z => hG z, hγν, hr, hΩr⟩
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  obtain ⟨C₁, hC₁, hE⟩ := exists_norm_lowerOrder_le_of_isCompactOperator
    (isCompactOperator_lowerOrderL_of_isCompactOperator_valueL
      (W1p.isCompactOperator_valueL_of_isLipschitzDomain (mu := volume) (p := p) hL hΩ) 1)
    (by positivity : (0 : ℝ) < (4 * (C + 1))⁻¹)
  refine ⟨4 * C + 8 * C * C₁ + C₁, fun u f hu0 heq => ?_⟩
  set ε : ℝ := (4 * (C + 1))⁻¹
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hCε : 4 * C * ε ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have hgrad := norm_iteratedGradient_le 0 (lowerOrder 1 u)
  have hval : ‖value 2 u‖ ≤ ‖lowerOrder 1 u‖ := by
    rw [value_succ]
    exact norm_value_le 1 _
  have hlo := hE u
  have h1 : ‖iteratedGradient 1 u‖ ≤
      C * (‖f‖ + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) :=
    (hC₀ u f hu0 heq).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
  -- Absorbing the lower-order part: `‖D²u‖ ≤ 2 C ‖f‖ + 4 C C₁ ‖u‖_{Lᵖ}`.
  have hD : ‖iteratedGradient 1 u‖ ≤ 2 * C * ‖f‖ + 4 * C * C₁ * ‖value 2 u‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hgrad hC, mul_le_mul_of_nonneg_left hval hC,
      mul_le_mul_of_nonneg_left hlo hC, mul_le_mul_of_nonneg_right hCε (norm_nonneg
        (iteratedGradient 1 u))]
  have := norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
  nlinarith [mul_le_mul_of_nonneg_right hε1 (norm_nonneg (iteratedGradient 1 u)),
    mul_nonneg (mul_nonneg hC hC₁) (norm_nonneg f), mul_nonneg hC (norm_nonneg (value 2 u)),
    mul_nonneg hC₁ (norm_nonneg f), norm_nonneg (value 2 u)]

end PDE

end TauCeti
