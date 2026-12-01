/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary
public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.VanishingMeanOscillation
public import TauCeti.Analysis.InnerProductSpace.GraphPatch
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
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

Vanishing mean oscillation is a property of the coefficient field on the whole space, not only near
`K`, and it is carried along the chart only by a chart defined on the whole space. So, besides the
local properties of the chart on `U` and on the flat side `U'`, `Φ` is asked to be Lipschitz on
`ℝ^{n+1}` with `Φ_* vol ≤ K₀ vol`, and its inverse `Ψ` to have a derivative `DΨ ∘ Φ` that is
bounded and uniformly continuous on `ℝ^{n+1}`. The shear `z ↦ z + γ z ν` flattening the graph of a
function `γ` over the hyperplane `ν^⊥`, invariant along `ν` and with bounded Lipschitz derivative,
satisfies these global conditions: it is Lipschitz, it preserves Lebesgue measure, and the
derivative of its inverse is bounded and Lipschitz along it. So the estimate holds near every
boundary point at which `Ω` is the region above the graph of such a function
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph`).

With the estimate on balls inside `Ω`
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_ball_subset`), this gives the global
estimate on a bounded open set with `C^{1,1}` graph boundary (`Set.HasC11GraphBoundary`), for
`A` elliptic on a neighbourhood of `closure Ω`: every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving the
equation satisfies

`‖D²u‖_{Lᵖ(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`

(`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_hasC11GraphBoundary`). This is the a
priori estimate of Chiarenza, Frasca and Longo for the Dirichlet problem with VMO coefficients,
with the lower-order norms of `u` still on the right, and the VMO counterpart of
`TauCeti.exists_norm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`.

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
* **Covering.** Interior points are handled by the flat estimate on a ball inside `Ω` and inside a
  half-space, and boundary points by the shear charts, on balls small enough for `A` to be elliptic
  there. Finitely many of these neighbourhoods cover the compact closure of `Ω`, and the `Lᵖ` norm
  on `Ω` is at most the sum of those on the pieces
  (`IsCompact.exists_forall_lpNorm_restrict_le_mul`).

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
open scoped ENNReal NNReal Gradient ContDiff Topology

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

/-- **The Calderón–Zygmund estimate near a `C^{1,1}` boundary graph, for VMO coefficients.** Let
`2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be open. Suppose that in the ball `B(x₀, r)` the set `Ω` is the
region `{z | γ z < ⟪z, ν⟫}` above the graph of a function `γ` over the hyperplane `ν^⊥`, where `ν`
is a unit vector and `γ` is differentiable, invariant along `ν`, with `‖Dγ‖ ≤ G` and `Dγ`
`G`-Lipschitz. Let `A` be a field of endomorphisms of `ℝ^{n+1}` of vanishing mean oscillation,
bounded by `Λ` on `ℝ^{n+1}` and elliptic with constant `λ > 0` at every point of `B(x₀, r)`, and
let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ κ` almost everywhere on `Ω`. Then there is
a constant `C` such that every `u ∈ W^{2,p}(Ω)` with `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ`
compactly supported in `B(x₀, r)` (zero boundary values on `∂Ω ∩ B(x₀, r)`) and solving

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω`

satisfies `‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})` for a given compact
set `K ⊆ B(x₀, r)`. The shear `z ↦ z + γ z ν` flattening the graph is a
chart defined on all of `ℝ^{n+1}` with the global properties that
`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzOnWith_fderiv` asks of it: it
is Lipschitz and preserves volume, and the derivative of its inverse is bounded and Lipschitz along
it. -/
theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x₀ ν : E} {γ : E → ℝ}
    {G : ℝ≥0} {r : ℝ} (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z) (hG : ∀ z, ‖fderiv ℝ γ z‖ ≤ G)
    (hDγ : LipschitzWith G (fderiv ℝ γ))
    (hpatch : ball x₀ r ∩ (Omega : Set E) = ball x₀ r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) {K : Set E}
    (hK : IsCompact K) (hKr : K ⊆ ball x₀ r) {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ}
    (hlam : 0 < lam) (hell : ∀ y ∈ ball x₀ r, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E}
    {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ r →
        ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- The chart is the shear `Φ = shearAlong γ ν` with inverse `Ψ = shearAlong (-γ) ν`.
  have hν1 : ‖ν‖ ≤ 1 := hν.le
  have hγ1 : ContDiff ℝ 1 γ := contDiff_one_iff_fderiv.2 ⟨hγ, hDγ.continuous⟩
  have hD1 : fderiv ℝ (-γ) = -fderiv ℝ γ := funext fun _ => fderiv_neg
  have hDγ' : LipschitzWith G (fderiv ℝ (-γ)) := hD1 ▸ LipschitzWith.of_dist_le_mul fun y z => by
    rw [Pi.neg_apply, Pi.neg_apply, dist_neg_neg]
    exact hDγ.dist_le_mul y z
  have hΦΨ : Function.LeftInverse (shearAlong γ ν) (shearAlong (-γ) ν) :=
    shearAlong_shearAlong_neg hγν
  let U : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  let U' : Opens E := ⟨shearAlong γ ν ⁻¹' ball x₀ r,
    isOpen_ball.preimage (differentiable_shearAlong hγ).continuous⟩
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hΦ : IsChangeOfVariables 1 U' U (shearAlong γ ν) (1 + G) 1 :=
    isChangeOfVariables_one_shearAlong hν1 hγ1 hγν (fun z _ => hG z) fun _ hy => hy
  have hΨ : IsChangeOfVariables 1 U U' (shearAlong (-γ) ν) (1 + G) 1 :=
    isChangeOfVariables_one_shearAlong hν1 hγ1.neg (neg_apply_add_smul_eq hγν)
      (fun z _ => by rw [hD1, Pi.neg_apply, norm_neg]; exact hG z)
      fun z hz => mem_preimage.2 ((hΦΨ z).symm ▸ hz)
  -- `Φ` carries the half-space `{0 < ⟪y, ν⟫}` onto the region above the graph.
  have himage : shearAlong γ ν '' ((H : Set E) ∩ U') = (Omega : Set E) ∩ U := by
    simp only [H, U, U', Opens.coe_mk]
    rw [← preimage_shearAlong_setOf_lt_inner hν hγν, ← preimage_inter,
      image_preimage_eq _ hΦΨ.surjective, inter_comm, ← hpatch, inter_comm]
  -- The global properties of the chart.
  have hγG : LipschitzWith G γ := lipschitzWith_of_nnNorm_fderiv_le hγ fun z => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hG z
  have hΦL := lipschitzWith_shearAlong hν1 hγG
  have hmap : (volume : Measure E).map (shearAlong γ ν) ≤ (1 : ℝ≥0) • volume := by
    rw [(measurePreserving_shearAlong volume hγ.continuous.measurable hγν).map_eq, one_smul]
  exact exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzOnWith_fderiv hp hp_top
    (ne_zero_of_norm_ne_zero (hν ▸ one_ne_zero)) (fun _ => Iff.rfl) hΦ
    (lipschitzWith_fderiv_shearAlong hν1 hγ hDγ).lipschitzOnWith hΨ
    (lipschitzWith_fderiv_shearAlong hν1 hγ.neg hDγ').lipschitzOnWith
    (fun y _ => shearAlong_neg_shearAlong hγν y) (fun z _ => hΦΨ z) himage hΦL hmap
    ((lipschitzWith_fderiv_shearAlong hν1 hγ.neg hDγ').comp hΦL).uniformContinuous
    (N := 1 + G) (fun z => by exact_mod_cast norm_fderiv_shearAlong_neg_le hν1 (hγ _) (hG _))
    hK hKr hA hAΛ hlam hell hb hbβ hc hcκ

/-- **The interior Calderón–Zygmund estimate with lower-order terms, for VMO coefficients.** Let
`2 < p < ∞`, let `Ω ⊆ ℝ^{n+1}` be open and let the ball `B(x, ρ)` lie in `Ω`. Let `A` be a field
of endomorphisms of `ℝ^{n+1}` of vanishing mean oscillation, bounded by `Λ` on `ℝ^{n+1}` and
elliptic with constant `λ > 0` at every point of `B(x, ρ)`, and let `b` and `c` be measurable with
`‖b‖ ≤ β` and `|c| ≤ κ` almost everywhere on `Ω`. Then for every compact `K ⊆ B(x, ρ)` there is a
constant `C` such that every `u ∈ W^{2,p}(Ω)` solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)`
almost everywhere on `Ω` satisfies `‖D²u‖_{Lᵖ(K)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.
This is the estimate near a flat boundary portion
(`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq`) on a ball inside `Ω` and
inside a half-space, which meets no boundary of `Ω`. -/
theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_ball_subset {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x : E} {ρ : ℝ}
    (hρΩ : ball x ρ ⊆ (Omega : Set E)) {K : Set E} (hK : IsCompact K) (hKρ : K ⊆ ball x ρ)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ}
    (hlam : 0 < lam) (hell : ∀ y ∈ ball x ρ, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ)
    {b : E → E} {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- Inside `B(x, ρ) ⊆ Ω`, the domain agrees with the half-space `{⟪x, ν⟫ - ρ < ⟪y, ν⟫}`.
  set ν : E := EuclideanSpace.single 0 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  let B : Opens E := ⟨ball x ρ, isOpen_ball⟩
  let H : Opens E := ⟨{y | ⟪x, ν⟫_ℝ - ρ < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hBH : (B : Set E) ⊆ H := fun y hy => by
    have h : |⟪y - x, ν⟫_ℝ| < ρ := (abs_real_inner_le_norm _ _).trans_lt <| by
      rw [hν, mul_one, ← dist_eq_norm]
      exact hy
    rw [inner_sub_left] at h
    simp only [H, Opens.coe_mk, mem_ofPred_eq]
    linarith [(abs_lt.1 h).1]
  have hΩB : (Omega : Set E) ∩ B = (H : Set E) ∩ B := by
    have hBΩ : (B : Set E) ⊆ Omega := hρΩ
    rw [inter_eq_right.2 hBΩ, inter_eq_right.2 hBH]
  -- On `B(x, ρ)` the coefficients are elliptic and bounded, in the sense of `ellipticCLMSet`.
  have hellB : ∀ y ∈ (B : Set E), A y ∈ ellipticCLMSet lam Λ := fun y hy =>
    mem_ellipticCLMSet_iff.2 ⟨fun ξ => real_inner_comm (A y ξ) ξ ▸ hell y hy ξ,
      fun η ξ => (abs_real_inner_le_norm η (A y ξ)).trans <| by
        rw [mul_assoc, mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((A y).le_of_opNorm_le (hAΛ y) ξ) (norm_nonneg η)⟩
  obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq hp hp_top hA hlam
    (ne_zero_of_norm_ne_zero (hν ▸ one_ne_zero)) (fun _ => Iff.rfl) hΩB hellB hK hKρ hb hbβ hc hcκ
  refine ⟨C, fun u f heq => ?_⟩
  -- A cut-off supported in `B(x, ρ) ⊆ Ω` puts `ψ u` in `W^{1,p}_0(Ω)`.
  have hu : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
        =ᵐ[volume.restrict (Omega : Set E)] fun y => ψ y * Wkp.value 2 u y := by
    intro ψ hψ hψc hψB
    obtain ⟨M, hM, hψM, hgradM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
    refine ⟨⟨_, W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport hp_top hψ hM
      (fun y _ => hψM y) (fun y _ => hgradM y) hψc (hψB.trans hρΩ) (firstOrder 1 u)⟩, ?_⟩
    filter_upwards [W1p.value_contDiffSMul_ae hψ hM (fun y _ => hψM y) (fun y _ => hgradM y)
      (firstOrder 1 u)] with y hy
    rw [hy, smul_eq_mul, value_firstOrder]
  simpa only [inter_eq_right.2 (hKρ.trans hρΩ)] using hC u f hu heq

/-- **The estimate near a point of the closure, for VMO coefficients.** Under the hypotheses of
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_hasC11GraphBoundary`, every point `x` of
the closure of `Ω` has a neighbourhood `V` on whose part in `Ω` the `W^{2,p}` estimate holds for
solutions in `W^{1,p}_0(Ω)`: by the interior estimate at points of `Ω`, by flattening the boundary
at points of `∂Ω`. -/
private theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_mem_closure {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ} (hlam : 0 < lam) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ)
    {b : E → E} {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) {x : E}
    (hx : x ∈ closure (Omega : Set E)) :
    ∃ V ∈ 𝓝 x, ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2)
      (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ V)) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  by_cases hxΩ : x ∈ (Omega : Set E)
  · obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen x hxΩ
    obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_memVMO_of_ball_subset hp hp_top hρΩ
      (isCompact_closedBall x (ρ / 2)) (closedBall_subset_ball (half_lt_self hρ)) hA hAΛ hlam
      (fun y hy => hell y (hΩW (subset_closure (hρΩ hy)))) hb hbβ hc hcκ
    refine ⟨closedBall x (ρ / 2), closedBall_mem_nhds x (half_pos hρ), C,
      fun u f _ heq => ?_⟩
    rw [inter_eq_right.2 ((closedBall_subset_ball (half_lt_self hρ)).trans hρΩ)]
    exact hC u f heq
  · obtain ⟨ν, γ, G, r, hν, hγ, hγν, hG, hDγ, hr, hpatch⟩ :=
      hasC11GraphBoundary_iff.1 hbdry x ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
    -- Shrink the patch to a ball on which the coefficients are elliptic.
    obtain ⟨r', hr', hr'W⟩ := Metric.isOpen_iff.1 hW x (hΩW hx)
    have hpatch' : ball x (min r r') ∩ (Omega : Set E) =
        ball x (min r r') ∩ {z | γ z < ⟪z, ν⟫_ℝ} := by
      have hsub : ball x (min r r') ⊆ ball x r := ball_subset_ball (min_le_left r r')
      rw [← inter_eq_left.2 hsub, inter_assoc, hpatch, ← inter_assoc]
    obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph hp
      hp_top hν hγ hγν hG hDγ hpatch' (isCompact_closedBall x (min r r' / 2))
      (closedBall_subset_ball (half_lt_self (lt_min hr hr'))) hA hAΛ hlam
      (fun y hy => hell y (hr'W (ball_subset_ball (min_le_right r r') hy))) hb hbβ hc hcκ
    refine ⟨closedBall x (min r r' / 2), closedBall_mem_nhds x (half_pos (lt_min hr hr')), C,
      fun u f hu heq => hC u f (fun ψ hψ hψc _ => ?_) heq⟩
    simpa only [value_firstOrder] using
      W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu

/-- **The global Calderón–Zygmund estimate on a bounded `C^{1,1}` domain for VMO coefficients.**
Let `2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`). Let `A` be a field of endomorphisms of `ℝ^{n+1}` of vanishing mean
oscillation, neither symmetric nor continuous in general, bounded by `Λ` on `ℝ^{n+1}` and elliptic
with constant `λ > 0` on an open set `W` containing the closure of `Ω`, and let `b` and `c` be
measurable with `‖b‖ ≤ β` and `|c| ≤ κ` almost everywhere on `Ω`. Then there is a constant `C`,
independent of `u` and `f`, such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`‖D²u‖_{Lᵖ(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

This is the a priori estimate of Chiarenza, Frasca and Longo for the Dirichlet problem with VMO
coefficients, with the lower-order norms of `u` still on the right, and the VMO counterpart of
`TauCeti.exists_norm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`
(Gilbarg–Trudinger, Theorem 9.13). A domain with `C^{2,α}` boundary has `C^{1,1}` graph boundary
(`Set.HasC2HolderBoundary.hasC11GraphBoundary`). -/
theorem exists_norm_iteratedGradient_le_of_memVMO_of_hasC11GraphBoundary {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ}
    (hlam : 0 < lam) {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W)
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
  -- Every point of the closure of `Ω` has a neighbourhood on whose part in `Ω` the estimate
  -- holds; finitely many of them cover the compact closure of `Ω`.
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_forall_lpNorm_restrict_le_mul subset_closure
    (Fact.out : 1 ≤ p)
    (P := fun uf : Wkp volume Omega p 2 × Lp ℝ p (volume.restrict (Omega : Set E)) =>
      firstOrder 1 uf.1 ∈ w1p0Submodule volume Omega p ∧
        ∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 uf.1 x) +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 uf.1) x⟫_ℝ +
              c₀ x * Wkp.value 2 uf.1 x = uf.2 x)
    (fun uf _ => Lp.memLp (Wkp.iteratedGradient 1 uf.1)) fun x hx => by
      obtain ⟨V, hV, C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_memVMO_of_mem_closure hp
        hp_top hbdry hA hAΛ hlam hW hΩW hell hb hbβ hc hcκ hx
      exact ⟨V, hV, C, fun uf huf => hC uf.1 uf.2 huf.1 huf.2⟩
  refine ⟨C, fun u f hu heq => ?_⟩
  rw [Lp.norm_eq_lpNorm_of_ae_eq (Filter.EventuallyEq.refl _ _)]
  exact hC (u, f) ⟨hu, heq⟩

end PDE

end TauCeti
