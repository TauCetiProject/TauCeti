/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary
public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.VanishingMeanOscillation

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
the Dirichlet problem with VMO coefficients on a domain of class `C^{1,1}`.

Vanishing mean oscillation is a property of the coefficient field on the whole space, not only near
`K`, and it is carried along the chart only by a chart defined on the whole space. So, besides the
local properties of the chart on `U` and on the flat side `U'`, `Φ` is asked to be Lipschitz on
`ℝ^{n+1}` with `Φ_* vol ≤ K₀ vol`, and its inverse `Ψ` to have a derivative `DΨ ∘ Φ` that is
bounded and uniformly continuous on `ℝ^{n+1}`. The shear `(x', t) ↦ (x', t + γ x')` flattening the
graph of a function `γ` with bounded, uniformly continuous derivative satisfies these global
conditions: it preserves Lebesgue measure.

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
  set e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  set Ω' : Opens E := H ⊓ U'
  have hΩ'm : MeasurableSet (Ω' : Set E) := Ω'.isOpen.measurableSet
  have hΦ' := (hΦ.inf_of_image_eq hΨ hΨΦ himage).1
  have hΦc : ContinuousOn Φ U' := hΦ.differentiableOn.continuousOn
  have hD : ((Omega ⊓ U : Opens E) : Set E) ⊆ Omega := fun y hy => hy.1
  -- Composition with `Φ` preserves almost-everywhere properties and measurability.
  have hac : (volume.restrict (Ω' : Set E)).map Φ ≪ volume.restrict (Omega : Set E) :=
    (Measure.absolutelyContinuous_of_le_smul (hΦ'.map_restrict_le volume)).trans
      (Measure.restrict_mono hD le_rfl).absolutelyContinuous
  have hΦU : MapsTo Φ Ω' U := fun x hx => (hΦ'.mapsTo hx).2
  have hAΦ := ((hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (s := (Omega : Set E))).mono_ac hac).comp_aemeasurable hΦ'.aemeasurable
  -- The right inverse `DΨ ∘ Φ` of `DΦ` is continuous on `Ω'`, hence measurable there.
  have hN : AEStronglyMeasurable (fun x => fderiv ℝ Ψ (Φ x)) (volume.restrict (Ω' : Set E)) :=
    ((hΨ.contDiffOn.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).comp
      (hΦc.mono fun x (hx : x ∈ (Ω' : Set E)) => hx.2) hΦU).aestronglyMeasurable hΩ'm
  -- The first-order coefficient of the pulled-back equation is bounded.
  have hbβ' : ∀ᵐ x ∂volume.restrict (Ω' : Set E),
      ‖fderiv ℝ Ψ (Φ x) (b (Φ x) - ∑ i, fderiv ℝ (fderiv ℝ Φ) x (e i)
        (fderiv ℝ Ψ (Φ x) ((A (Φ x)).adjoint ((fderiv ℝ Ψ (Φ x)).adjoint (e i)))))‖ ≤
        L' * (β + Fintype.card (Fin (n + 1)) * (M * (L' ^ 2 * Λ))) := by
    filter_upwards [hΦ'.ae_comp (ae_restrict_of_ae_restrict_of_subset hD hbβ),
      ae_restrict_mem hΩ'm] with x hx hxΩ'
    exact e.norm_apply_sub_sum_le (hΨ.norm_fderiv_le _ (hΦU hxΩ'))
      (norm_fderiv_le_of_lipschitzOn ℝ (U'.isOpen.mem_nhds hxΩ'.2) hΦM) (hAΛ (Φ x)) hx
  exact exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq hp hp_top
    (memVMO_nondivPullbackPrincipal hA (ae_of_all _ hAΛ) hΦL hmap hDΨ hDΨN) (by positivity)
    (Omega := Ω') (U := U') hν hH (by simp [Ω'])
    (fun x hx => nondivPullbackPrincipal_mem_ellipticCLMSet hΦ hΨ hΨΦ hΦΨ hx hlam (hAΛ _)
      (hell _ (hΦ.mapsTo hx)))
    (hK.image_of_continuousOn (hΨ.differentiableOn.continuousOn.mono hKU))
    ((hΨ.mapsTo.mono_left hKU).image_subset)
    (e.aestronglyMeasurable_apply_sub_sum (Φ := Φ) (A := A) (b := b) hN hAΦ
      ((hb.mono_ac hac).comp_aemeasurable hΦ'.aemeasurable)) hbβ'
    ((hc.mono_ac hac).comp_aemeasurable hΦ'.aemeasurable)
    (hΦ'.ae_comp (ae_restrict_of_ae_restrict_of_subset hD hcγ))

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

end PDE

end TauCeti
