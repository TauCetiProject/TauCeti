/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.DiscMollification.Submersion
public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Topology.Discrete

/-!
# Stabilization of the disc charges along a submersive family of discs

Let `(bₖ, αₖ)` be a family of abelian Higgs pairs on a finite-dimensional real vector space `E`,
along a filter `l`, with cutoff currents `Θₖ = i F_{bₖ} + d(χ(|αₖ|²) τₖ)`
(`TauCeti.SeibergWitten.cutoffCurrent`), and let `σ` be a smooth disc whose boundary circle lies
in the vacuum region `{χ(|αₖ|²) = 1}`. Its charge `∫_D σ^* Θₖ` is `2π` times an integer
(`TauCeti.SeibergWitten.exists_int_integral_cutoffCurrent_comp_closedBall`). When the coefficients
of the `Θₖ` converge as distributions these integers are eventually constant: in a chart this
follows by averaging over the translated discs `σ + p`
(`TauCeti.SeibergWitten.exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq`).

This file proves the stabilization for an arbitrary family of discs `σ_p = F (p, ·)` through `σ`,
indexed by parameters `p` in a finite-dimensional space `X`, that is smooth and a submersion on an
open set `Ω ⊆ X × ℂ`: the form in which Taubes moves a disc of a manifold by the flows of finitely
many vector fields spanning the tangent spaces along it. Outside `Ω` the family need not be smooth,
so the results apply chart by chart. The hypotheses are:

* a weight `ρ` of integral one on parameters and a cutoff `ψ` on the source plane, equal to `1` on
  the closed disc `D` of the charge, with `supp ρ × supp ψ` inside `Ω`;
* a preconnected set `S` of parameters containing `supp ρ` and the parameter `p₀` of `σ`, whose
  discs `σ_p` are `C²` and depend continuously on `p` along the boundary circle;
* a **vacuum collar**: eventually along `l`, for every `p ∈ S`, every point of `supp ψ` outside the
  open disc is mapped by `σ_p` into the vacuum region, where `χ = 1` near `|αₖ|²`;
* convergence of the coefficients `Θₖ(y)(v, w)` as distributions.

Then the charges of `σ` are eventually `2π n` for one integer `n` (`TauCeti.SeibergWitten.`
`exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq_of_submersion`), and they are
eventually `0` when the coefficients tend to `0` (`TauCeti.SeibergWitten.`
`eventually_integral_cutoffCurrent_comp_closedBall_eq_zero_of_submersion`).

The proof combines three facts. The collar puts the boundary circle of every disc `σ_p`, `p ∈ S`,
in the vacuum, so by homotopy invariance all these discs carry the charge of `σ`
(`TauCeti.SeibergWitten.integral_cutoffCurrent_comp_closedBall_eq_of_continuousOn`). The cutoff
current vanishes on the collar (`TauCeti.SeibergWitten.cutoffCurrent_eq_zero`), so the smoothed
pairing `∫ ψ(z) σ_p^* Θₖ` is the charge of `σ_p` on `D`. And a pairing
common to the discs of a submersive family over the support of `ρ` is a pairing of `Θₖ` with fixed
test functions, the mollified disc (`TauCeti.exists_int_eventually_eq_mul_of_discFamily`).

## Main results

* `TauCeti.SeibergWitten.`
  `exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq_of_submersion`: stabilization of
  the integer charges along a submersive family.
* `TauCeti.SeibergWitten.eventually_integral_cutoffCurrent_comp_closedBall_eq_zero_of_submersion`:
  their vanishing when the coefficients tend to `0`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (Proposition 5.6) and §6 (Lemma 6.2).
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Filter Set MeasureTheory TopologicalSpace TestFunction
open scoped Topology Real ContDiff Distributions

namespace TauCeti.SeibergWitten

variable {χ : ℝ → ℝ} {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X × ℂ → E}

/-- **The smoothed pairing of a disc with a vacuum collar is its charge.** Let `ψ` equal `1` on
the closed disc `D` of radius `r` about `z₀`, and suppose that `σ = F (p, ·)` maps every point of
`supp ψ` outside the open disc into the vacuum region, where `χ = 1` near `|α|²`. Then the
pairing `∫ ψ(z) Θ(σ z)(∂ₛσ z, ∂ₜσ z) dz` of the cutoff current `Θ` with `σ` smoothed by `ψ` is the
charge `∫_D σ^* Θ`. -/
private theorem integral_mul_cutoffCurrent_eq_setIntegral {α : E → ℂ}
    {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {z₀ : ℂ} {r : ℝ} (hα : ContDiff ℝ 2 α) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    {ψ : ℂ → ℝ} (hψ : ∀ z ∈ Metric.closedBall z₀ r, ψ z = 1) {p : X}
    (hF : ∀ z ∈ tsupport ψ, DifferentiableAt ℝ F (p, z))
    (hvac : ∀ z ∈ tsupport ψ, r ≤ dist z z₀ → χ =ᶠ[𝓝 (normSq (α (F (p, z))))] 1) :
    ∫ z : ℂ, ψ z * cutoffCurrent χ b α (F (p, z))
        ![fderiv ℝ F (p, z) (0, 1), fderiv ℝ F (p, z) (0, I)] =
      ∫ z in Metric.closedBall z₀ r,
        (cutoffCurrent χ b α (F (p, z))).compContinuousLinearMap
          (fderiv ℝ (fun z ↦ F (p, z)) z) ![1, I] := by
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : z ∈ Metric.closedBall z₀ r
  · have hzψ : z ∈ tsupport ψ := subset_tsupport _ (by rw [Function.mem_support, hψ z hz]; simp)
    rw [indicator_of_mem hz, hψ z hz, one_mul, compContinuousLinearMap_apply_vecCons_two,
      fderiv_slice_right (hF z hzψ), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.inr_apply]
  rw [indicator_of_notMem hz]
  by_cases hzψ : z ∈ tsupport ψ
  · -- On the collar the cutoff current vanishes.
    have hv := hvac z hzψ (le_of_lt (not_le.1 (by simpa [Metric.mem_closedBall] using hz)))
    rw [cutoffCurrent_eq_zero hα.contDiffAt (ne_zero_of_cutoff_eq_one hχ₀ hv.eq_of_nhds) hv]
    simp
  · rw [image_eq_zero_of_notMem_tsupport hzψ, zero_mul]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The cutoff current of a pair with `α` of class `C²` and `b` of class `C¹` is continuous. -/
private theorem continuous_cutoffCurrent {α : E → ℂ} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    Continuous (cutoffCurrent χ b α) :=
  (contDiff_cutoffCurrent (m := 0) (n := 1) hα hb hχ hχ₀ (by norm_num)).continuous

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μX : Measure X} [μX.IsAddHaarMeasure] {ν : Measure E}
  [ν.IsAddHaarMeasure] {ι : Type*} {l : Filter ι} {α : ι → E → ℂ}
  {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {Ω : Opens (X × ℂ)} {z₀ : ℂ} {r : ℝ} {U : Opens X}
  {O : Opens ℂ} {S : Set X} {p₀ : X}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Eventually along `l`, all the discs of the family over the support of `ρ` carry the charge of
`F (p₀, ·)`, as their smoothed pairings, and this charge is `2π` times an integer. -/
private theorem eventually_forall_integral_mul_cutoffCurrent_eq (hr : 0 ≤ r)
    (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hF : ContDiffOn ℝ ∞ F Ω) (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω)
    (ρ : 𝓓(U, ℝ)) (ψ : 𝓓(O, ℝ))
    (hψ : ∀ z ∈ Metric.closedBall z₀ r, ψ z = 1) (hS : IsPreconnected S) (hρS : tsupport ρ ⊆ S)
    (hp₀ : p₀ ∈ S) (hσ : ∀ p ∈ S, ContDiff ℝ 2 fun z ↦ F (p, z))
    (hσc : ContinuousOn F (S ×ˢ Metric.sphere z₀ r))
    (hvac : ∀ᶠ k in l, ∀ p ∈ S, ∀ z ∈ tsupport ψ, r ≤ dist z z₀ →
      χ =ᶠ[𝓝 (normSq (α k (F (p, z))))] 1) :
    ∀ᶠ k in l, (∀ p ∈ tsupport ρ, ∫ z : ℂ, ψ z * cutoffCurrent χ (b k) (α k) (F (p, z))
        ![fderiv ℝ F (p, z) (0, 1), fderiv ℝ F (p, z) (0, I)] =
          ∫ z in Metric.closedBall z₀ r,
            (cutoffCurrent χ (b k) (α k) (F (p₀, z))).compContinuousLinearMap
              (fderiv ℝ (fun z ↦ F (p₀, z)) z) ![1, I]) ∧
      ∃ n : ℤ, ∫ z in Metric.closedBall z₀ r,
        (cutoffCurrent χ (b k) (α k) (F (p₀, z))).compContinuousLinearMap
          (fderiv ℝ (fun z ↦ F (p₀, z)) z) ![1, I] = 2 * π * n := by
  -- Over `supp ρ × supp ψ ⊆ Ω` the family is differentiable.
  have hF1 {p : X} (hp : p ∈ tsupport ρ) (z : ℂ) (hz : z ∈ tsupport ψ) :
      DifferentiableAt ℝ F (p, z) :=
    (hF.differentiableOn (by simp)).differentiableAt
      (Ω.isOpen.mem_nhds (hUO ⟨ρ.tsupport_subset hp, ψ.tsupport_subset hz⟩))
  -- The boundary circle lies in the support of `ψ`, so in the collar.
  have hcirc (θ : ℝ) : circleMap z₀ r θ ∈ tsupport ψ ∧ r ≤ dist (circleMap z₀ r θ) z₀ := by
    have hmem := circleMap_mem_sphere z₀ hr θ
    refine ⟨subset_tsupport _ ?_, (Metric.mem_sphere.1 hmem).ge⟩
    rw [Function.mem_support, hψ _ (Metric.sphere_subset_closedBall hmem)]
    exact one_ne_zero
  filter_upwards [hvac] with k hk
  have hbd (p : X) (hp : p ∈ S) (θ : ℝ) :
      χ (normSq (α k ((fun p z ↦ F (p, z)) p (circleMap z₀ r θ)))) = 1 :=
    (hk p hp _ (hcirc θ).1 (hcirc θ).2).eq_of_nhds
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rw [integral_mul_cutoffCurrent_eq_setIntegral (hα k) hχ₀ hψ (hF1 hp) (hk p (hρS hp))]
    exact integral_cutoffCurrent_comp_closedBall_eq_of_continuousOn hS hr (hα k) (hb k) hχ hχ₀
      hσ hσc hbd (hρS hp) hp₀
  · obtain ⟨n, -, hn⟩ := exists_int_integral_cutoffCurrent_comp_closedBall hr (hα k) (hb k) hχ
      hχ₀ (hσ p₀ hp₀) (hbd p₀ hp₀)
    exact ⟨n, hn⟩

/-- **Stabilization of the disc charges along a submersive family.** Let `F : X × ℂ → E` be a
family of discs through `σ = F (p₀, ·)`, smooth and submersive on an open set `Ω ⊆ X × ℂ`. Let `ρ`
be a weight of integral one on an open set `U` of parameters and `ψ` a cutoff on an open set
`O ⊆ ℂ`, equal to `1` on the closed disc `D` of radius `r` about `z₀`, with `U × O ⊆ Ω`, and let `S`
be a preconnected set of parameters containing `p₀` and the support of `ρ`, whose discs `F (p, ·)`
are `C²` and with `F` continuous on `S × ∂D`. Suppose that eventually
along `l` every disc `F (p, ·)`, `p ∈ S`, maps the points of `supp ψ` outside the open disc into the
vacuum region, where `χ = 1` near `|αₖ|²`, and that the coefficients of the cutoff currents `Θₖ`
converge as distributions. Then the integer charges of `σ` are eventually constant: there is an
integer `n` with `∫_D σ^* Θₖ = 2π n` eventually along `l`. -/
theorem exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq_of_submersion
    (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hF : ContDiffOn ℝ ∞ F Ω)
    (hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ F x))
    (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω) (ρ : 𝓓(U, ℝ)) (ψ : 𝓓(O, ℝ)) (hρ₁ : ∫ p, ρ p ∂μX = 1)
    (hψ : ∀ z ∈ Metric.closedBall z₀ r, ψ z = 1) (hS : IsPreconnected S) (hρS : tsupport ρ ⊆ S)
    (hp₀ : p₀ ∈ S) (hσ : ∀ p ∈ S, ContDiff ℝ 2 fun z ↦ F (p, z))
    (hσc : ContinuousOn F (S ×ˢ Metric.sphere z₀ r))
    (hvac : ∀ᶠ k in l, ∀ p ∈ S, ∀ z ∈ tsupport ψ, r ≤ dist z z₀ →
      χ =ᶠ[𝓝 (normSq (α k (F (p, z))))] 1)
    (hlim : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ m : Fin 2 → E,
      ∃ L, Tendsto (fun k ↦ ∫ y, φ y * cutoffCurrent χ (b k) (α k) y m ∂ν) l (𝓝 L)) :
    ∃ n : ℤ, ∀ᶠ k in l, ∫ z in Metric.closedBall z₀ r,
      (cutoffCurrent χ (b k) (α k) (F (p₀, z))).compContinuousLinearMap
        (fderiv ℝ (fun z ↦ F (p₀, z)) z) ![1, I] = 2 * π * n := by
  -- A disc of negative radius is empty and carries the charge `0`.
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨0, Eventually.of_forall fun k ↦ by simp [Metric.closedBall_eq_empty.2 hr]⟩
  have h := eventually_forall_integral_mul_cutoffCurrent_eq hr hα hb hχ hχ₀ hF hUO ρ ψ hψ hS hρS
    hp₀ hσ hσc hvac
  exact exists_int_eventually_eq_mul_of_discFamily (μX := μX) (Ω' := ⊤) hF (fun _ _ ↦ trivial)
    hsurj (fun k ↦ (continuous_cutoffCurrent (hα k) (hb k) hχ hχ₀).continuousOn)
    (fun φ m ↦ hlim φ φ.contDiff φ.hasCompactSupport m) hUO ρ ψ hρ₁ (h.mono fun _ hk ↦ hk.1)
    (h.mono fun _ hk ↦ hk.2)

/-- **Vanishing of the disc charges along a submersive family.** Under the hypotheses of
`TauCeti.SeibergWitten.`
`exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq_of_submersion`, suppose that
the coefficients of the cutoff currents `Θₖ` tend to `0` as distributions. Then the integer
charges of `σ = F (p₀, ·)` are eventually `0`. -/
theorem eventually_integral_cutoffCurrent_comp_closedBall_eq_zero_of_submersion
    (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hF : ContDiffOn ℝ ∞ F Ω)
    (hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ F x))
    (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω) (ρ : 𝓓(U, ℝ)) (ψ : 𝓓(O, ℝ)) (hρ₁ : ∫ p, ρ p ∂μX = 1)
    (hψ : ∀ z ∈ Metric.closedBall z₀ r, ψ z = 1) (hS : IsPreconnected S) (hρS : tsupport ρ ⊆ S)
    (hp₀ : p₀ ∈ S) (hσ : ∀ p ∈ S, ContDiff ℝ 2 fun z ↦ F (p, z))
    (hσc : ContinuousOn F (S ×ˢ Metric.sphere z₀ r))
    (hvac : ∀ᶠ k in l, ∀ p ∈ S, ∀ z ∈ tsupport ψ, r ≤ dist z z₀ →
      χ =ᶠ[𝓝 (normSq (α k (F (p, z))))] 1)
    (hlim : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ m : Fin 2 → E,
      Tendsto (fun k ↦ ∫ y, φ y * cutoffCurrent χ (b k) (α k) y m ∂ν) l (𝓝 0)) :
    ∀ᶠ k in l, ∫ z in Metric.closedBall z₀ r,
      (cutoffCurrent χ (b k) (α k) (F (p₀, z))).compContinuousLinearMap
        (fderiv ℝ (fun z ↦ F (p₀, z)) z) ![1, I] = 0 := by
  rcases lt_or_ge r 0 with hr | hr
  · exact Eventually.of_forall fun k ↦ by simp [Metric.closedBall_eq_empty.2 hr]
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have h := eventually_forall_integral_mul_cutoffCurrent_eq hr hα hb hχ hχ₀ hF hUO ρ ψ hψ hS hρS
    hp₀ hσ hσc hvac
  -- The charges are pairings with the mollified disc, so they tend to `0`.
  have hc := tendsto_sum_discFamilyMollification_of_forall_eq (μX := μX) (Ω' := ⊤)
    (hF := hF) (hFΩ := fun _ _ ↦ trivial) (hsurj := hsurj) (Module.finBasis ℝ E)
    (fun k ↦ (continuous_cutoffCurrent (hα k) (hb k) hχ hχ₀).continuousOn) (L := 0)
    (fun φ m ↦ hlim φ φ.contDiff φ.hasCompactSupport m) hUO ρ ψ hρ₁ (h.mono fun _ hk ↦ hk.1)
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hc
  -- Quantized charges tending to `0` are eventually one multiple of `2π`, which must be `0`.
  obtain ⟨n, hn⟩ := Tendsto.exists_eventually_eq_mul_intCast Real.two_pi_pos hc
    (h.mono fun _ hk ↦ hk.2)
  have hn0 : 2 * π * (n : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hn.mono fun k hk ↦ hk.symm)) hc
  filter_upwards [hn] with k hk
  rw [hk, hn0]

end TauCeti.SeibergWitten
