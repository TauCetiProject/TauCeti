/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Complex.CauchyRiemann.Similarity
public import TauCeti.Geometry.Symplectic.JHolomorphic.AdaptedChart
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.DerivedSet
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Calculus.ContDiff.LocalInjectivity
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.JHolomorphic.CriticalPoint
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.Separation.Hausdorff

/-!
# Accumulating coincidences of pseudoholomorphic discs

Let `J` be an almost complex structure of class `C²` on a finite-dimensional real normed space
`V`, written in coordinates, and let `u₀, u₁ : ℂ → V` be `J`-holomorphic discs,
`∂ₛu + J(u) ∂ₜu = 0`, with `u₀` immersed at `a₀`. If the images of `u₀` near `a₀` and of `u₁`
near `b₀` meet at points `u₁ ζ` with `ζ ≠ b₀` accumulating at `b₀`, then near `b₀` the disc `u₁`
is a reparametrization of `u₀`: `u₁ = u₀ ∘ φ` for a holomorphic `φ` with `φ b₀ = a₀`
(`TauCeti.exists_analyticAt_eventuallyEq_comp_of_frequently_mem_image`, and
`TauCeti.exists_analyticAt_eventuallyEq_comp_of_tendsto` for sequences of coincidences
`u₀ (z k) = u₁ (ζ k)` with `z k → a₀`, `ζ k → b₀` and `ζ k ≠ b₀`). The disc `u₁` may be
critical at `b₀`, and then so is `φ`: for `u₀ z = (z, 0)` and `u₁ ζ = (ζ², 0)` the factor is
`φ ζ = ζ²`.

This is McDuff–Salamon's Lemma 2.4.3, the local input for the factorization of a
pseudoholomorphic curve through a simple one. Their proof is followed here. In the coordinates
adapted to `u₀` of `TauCeti.exists_holomorphicAdaptedChart_norm_pullbackEnd_sub_le`, the disc `u₀`
is the zero section `a ↦ (a, 0)` of `ℂ × N`, and the structure read in the chart is `i` along it
and differs from `i` by at most `C ‖w‖` at `(a, w)`. Write `u₁ = (φ, b)` in these coordinates.

* The normal component satisfies `‖∂ₛb + i ∂ₜb‖ ≤ C ‖∂ₜ(φ, b)‖ ‖b‖`
  (`TauCeti.norm_fderiv_snd_add_I_smul_le_of_contDiffOn`), so by Carleman's similarity principle
  for this differential inequality (`TauCeti.hasSimilarityFactorizationAt_of_norm_le`) it has a
  similarity factorization (`TauCeti.hasSimilarityFactorizationAt_snd_of_norm_sub_le`).
* Hence `b` either vanishes near `b₀` or has no zeros in a punctured neighbourhood of `b₀`. A
  coincidence `u₁ ζ = u₀ a` with `a` near `a₀` is a zero of `b`, so `b` vanishes near `b₀`.
* Then `u₁ ζ = u₀ (φ ζ)`, and along the zero section the structure read in the chart is `i`, so
  the Cauchy–Riemann equation of `u₁` makes `φ` holomorphic.

The normal frame of the adapted coordinates is the orthogonal complement, in a complex frame of
`J(u₀ a₀)`, of the complex tangent line of `u₀` at `a₀`
(`TauCeti.exists_euclideanSpace_bijective_coprod`). The disc `u₀` is assumed of class `C²`,
the regularity of the adapted coordinates; for `J` of class `C²` this follows from elliptic
regularity, which is not used here.

## Main results

* `TauCeti.hasSimilarityFactorizationAt_snd_of_norm_sub_le`: in coordinates where the structure
  is `i` to first order along the zero section of `ℂ × N`, the normal component of a disc has a
  similarity factorization.
* `TauCeti.exists_analyticAt_eventuallyEq_comp_of_frequently_mem_image`: accumulating
  coincidences force `u₁ = u₀ ∘ φ` near `b₀` for a holomorphic `φ`.
* `TauCeti.exists_analyticAt_eventuallyEq_comp_of_tendsto`: the same for convergent sequences of
  coincidences.
* `TauCeti.finite_setOf_apply_eq_of_isCompact`: a compact set of coincidences `u₀ z = u₁ ζ`,
  relatively open in the set of all coincidences and at which `u₀` is immersed, is finite.
* `TauCeti.injective_fderiv_of_cauchyRiemann`: a disc is immersed wherever its derivative does not
  vanish.
* `TauCeti.eventually_apply_fst_ne_apply_snd_of_isCompact`: a disc whose double points stay in a
  compact subset of its domain has isolated double points, also if it has critical points.
* `TauCeti.finite_setOf_apply_eq_of_isCompact_of_differentiableOn`: the same for two holomorphic
  curves in a finite-dimensional complex normed space.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.4, Lemma 2.4.3.
-/

public section

open Complex Filter Metric Set Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → V →L[ℝ] V}
  {u₀ u₁ : ℂ → V} {U U₁ : Set ℂ} {Ω : Set V} {a₀ b₀ : ℂ}

section NormalComponent

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] [FiniteDimensional ℂ N]

/-- **The normal component of a nearly standard disc has a similarity factorization.** Let
`ψ : ℂ → ℂ × N` be `C¹` on an open set `Ω₁` and solve `∂ₛψ + A ∂ₜψ = 0` for a field `A` of
endomorphisms of `ℂ × N` which is multiplication by `i` to first order along the zero section:
`‖A ζ - i‖ ≤ C ‖(ψ ζ).2‖`. Then the normal component `b = (ψ ·).2` satisfies the differential
inequality `‖∂ₛb + i ∂ₜb‖ ≤ C ‖∂ₜψ‖ ‖b‖`, and so has a similarity factorization at every point
of `Ω₁`. -/
theorem hasSimilarityFactorizationAt_snd_of_norm_sub_le {ψ : ℂ → ℂ × N}
    {A : ℂ → ℂ × N →L[ℝ] ℂ × N} {Ω₁ : Set ℂ} {C : ℝ} (hΩ₁ : IsOpen Ω₁)
    (hψ : ContDiffOn ℝ 1 ψ Ω₁)
    (hA : ∀ ζ ∈ Ω₁, ‖A ζ - I • ContinuousLinearMap.id ℝ (ℂ × N)‖ ≤ C * ‖(ψ ζ).2‖)
    (hCR : ∀ ζ ∈ Ω₁, fderiv ℝ ψ ζ 1 + A ζ (fderiv ℝ ψ ζ I) = 0) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ Ω₁) :
    HasSimilarityFactorizationAt (fun ζ ↦ (ψ ζ).2) ζ₀ := by
  obtain ⟨hM, hle⟩ := norm_fderiv_snd_add_I_smul_le_of_contDiffOn hΩ₁ hψ hCR hA
  exact hasSimilarityFactorizationAt_of_norm_le hΩ₁ hψ.snd hM hle hζ₀

/-- **Accumulating coincidences in a prescribed normal frame.** The form of
`TauCeti.exists_analyticAt_eventuallyEq_comp_of_frequently_mem_image` in which the normal frame
`W` of the adapted coordinates is given. -/
private theorem exists_analyticAt_eventuallyEq_comp_of_frame [CompleteSpace V] [CompleteSpace N]
    {W : N →L[ℝ] V}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (ha₀ : a₀ ∈ U) (hu₀ : ContDiffOn ℝ 2 u₀ U)
    (hJ : ContDiffOn ℝ 2 J Ω) (hu₀Ω : MapsTo u₀ U Ω)
    (hsq : ∀ a ∈ U, ∀ v, J (u₀ a) (J (u₀ a) v) = -v)
    (hCR₀ : ∀ a ∈ U, fderiv ℝ u₀ a 1 + J (u₀ a) (fderiv ℝ u₀ a I) = 0)
    (hW : ∀ w, J (u₀ a₀) (W w) = W (I • w))
    (hbij : Function.Bijective ((fderiv ℝ u₀ a₀).coprod W)) (hU₁ : IsOpen U₁) (hb₀ : b₀ ∈ U₁)
    (hu₁ : ContDiffOn ℝ 1 u₁ U₁)
    (hCR₁ : ∀ ζ ∈ U₁, fderiv ℝ u₁ ζ 1 + J (u₁ ζ) (fderiv ℝ u₁ ζ I) = 0)
    (hub : u₁ b₀ = u₀ a₀) (hacc : ∀ S ∈ 𝓝 a₀, ∃ᶠ ζ in 𝓝[≠] b₀, u₁ ζ ∈ u₀ '' S) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ b₀ ∧ φ b₀ = a₀ ∧ u₁ =ᶠ[𝓝 b₀] u₀ ∘ φ := by
  obtain ⟨e, he, h₀, -, -, hc, hcs, hstd, C, hC⟩ :=
    exists_holomorphicAdaptedChart_norm_pullbackEnd_sub_le hU hΩ ha₀ le_rfl hu₀ hJ hu₀Ω hsq hCR₀
      hW hbij
  -- The chart sends the disc `u₀` to the zero section.
  have he0 (a : ℂ) : e (a, 0) = u₀ a := by rw [he, holomorphicNormalExtension_zero]
  have hsymm0 (a : ℂ) (ha : (a, (0 : N)) ∈ e.source) : e.symm (u₀ a) = (a, 0) := by
    rw [← he0 a, e.left_inv ha]
  -- An open set `Ω₁ ∋ b₀` on which `u₁` reads as `ψ` in the chart, with the normal control.
  obtain ⟨t, htC, ht, h₀t⟩ := _root_.eventually_nhds_iff.1 hC
  set Ω₁ := U₁ ∩ u₁ ⁻¹' (e.target ∩ e.symm ⁻¹' t)
  have hΩ₁o : IsOpen Ω₁ :=
    hu₁.continuousOn.isOpen_inter_preimage hU₁ (e.isOpen_inter_preimage_symm ht)
  have hb₀Ω₁ : b₀ ∈ Ω₁ := ⟨hb₀, by
    rw [mem_preimage, hub, ← he0 a₀, mem_inter_iff, mem_preimage, e.left_inv h₀]
    exact ⟨e.map_source h₀, h₀t⟩⟩
  set ψ : ℂ → ℂ × N := e.symm ∘ u₁ with hψ
  have hψc : ContDiffOn ℝ 1 ψ Ω₁ :=
    (hcs.of_le one_le_two).comp (hu₁.mono inter_subset_left) fun ζ hζ ↦ hζ.2.1
  have hCRψ {ζ : ℂ} (hζ : ζ ∈ Ω₁) :
      fderiv ℝ ψ ζ 1 + e.pullbackEnd J (ψ ζ) (fderiv ℝ ψ ζ I) = 0 := by
    have hζs : e.symm (u₁ ζ) ∈ e.source := e.map_target hζ.2.1
    exact e.fderiv_add_pullbackEnd_fderiv_eq_zero hζ.2.1
      ((hu₁.differentiableOn one_ne_zero ζ hζ.1).differentiableAt (hU₁.mem_nhds hζ.1))
      ((hc.differentiableOn two_ne_zero _ hζs).differentiableAt (e.open_source.mem_nhds hζs))
      ((hcs.differentiableOn two_ne_zero _ hζ.2.1).differentiableAt
        (e.open_target.mem_nhds hζ.2.1)) (hCR₁ ζ hζ.1)
  -- The normal component of `ψ` has a similarity factorization, and its zeros accumulate at
  -- `b₀`, so it vanishes near `b₀`.
  have hfac := hasSimilarityFactorizationAt_snd_of_norm_sub_le hΩ₁o hψc
    (fun ζ hζ ↦ htC (ψ ζ) hζ.2.2) (fun ζ hζ ↦ hCRψ hζ) hb₀Ω₁
  have hS : (fun a : ℂ ↦ (a, (0 : N))) ⁻¹' e.source ∈ 𝓝 a₀ :=
    (Continuous.prodMk_left (0 : N)).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h₀)
  have hb0 : ∀ᶠ ζ in 𝓝 b₀, (ψ ζ).2 = 0 :=
    hfac.eventually_eq_zero_or_eventually_ne_zero.resolve_right fun h ↦ by
      obtain ⟨ζ, ⟨a, ha, hζa⟩, h2⟩ := ((hacc _ hS).and_eventually h).exists
      exact h2 (by rw [hψ, Function.comp_apply, ← hζa, hsymm0 a ha])
  -- Where the normal component vanishes, `u₁ = u₀ ∘ φ` and `φ` is holomorphic.
  have hev : ∀ᶠ ζ in 𝓝 b₀, ζ ∈ Ω₁ ∧ ψ ζ = ((ψ ζ).1, 0) :=
    (hΩ₁o.eventually_mem hb₀Ω₁).and (hb0.mono fun ζ h ↦ Prod.ext rfl h)
  refine ⟨fun ζ ↦ (ψ ζ).1, analyticAt_iff_eventually_differentiableAt.2
    (hev.mono fun ζ ⟨hζ, hψeq⟩ ↦ ?_), ?_, hev.mono fun ζ ⟨hζ, hψeq⟩ ↦ ?_⟩
  · have hCR := hCRψ hζ
    rw [hψeq, hstd _ (hψeq ▸ e.map_target hζ.2.1)] at hCR
    refine ((differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
      ((hψc.differentiableOn one_ne_zero ζ hζ).differentiableAt (hΩ₁o.mem_nhds hζ))).2
      ((smul_eq_zero_iff_right (two_ne_zero' ℂ)).1 ?_)).fst
    rw [← fderiv_apply_one_add_I_smul_fderiv_apply_I]
    simpa using hCR
  · simp only [hψ, Function.comp_apply, hub, hsymm0 a₀ h₀]
  · rw [Function.comp_apply, ← he0 (ψ ζ).1, ← hψeq, hψ, Function.comp_apply, e.right_inv hζ.2.1]

end NormalComponent

/-- **Accumulating coincidences factor a pseudoholomorphic disc** (McDuff–Salamon, Lemma 2.4.3).
Let `J` be of class `C²` on an open set `Ω` of a finite-dimensional real normed space `V`, and let
`u₀` be a `J`-holomorphic disc of class `C²` on an open `U ∋ a₀` with values in `Ω`, where
`J(u₀ a)² = -1`, and with `du₀(a₀) ≠ 0`. Let `u₁` be a `J`-holomorphic disc of class `C¹` on an
open `U₁ ∋ b₀`. Suppose that for every neighbourhood `S` of `a₀` the points `ζ ≠ b₀` with
`u₁ ζ ∈ u₀ (S)` accumulate at `b₀`. Then there is a function `φ`, holomorphic at `b₀`, with
`φ b₀ = a₀` and `u₁ = u₀ ∘ φ` near `b₀`. -/
theorem exists_analyticAt_eventuallyEq_comp_of_frequently_mem_image [FiniteDimensional ℝ V]
    (hU : IsOpen U) (hΩ : IsOpen Ω) (ha₀ : a₀ ∈ U) (hu₀ : ContDiffOn ℝ 2 u₀ U)
    (hJ : ContDiffOn ℝ 2 J Ω) (hu₀Ω : MapsTo u₀ U Ω)
    (hsq : ∀ a ∈ U, ∀ v, J (u₀ a) (J (u₀ a) v) = -v)
    (hCR₀ : ∀ a ∈ U, fderiv ℝ u₀ a 1 + J (u₀ a) (fderiv ℝ u₀ a I) = 0)
    (hdu₀ : fderiv ℝ u₀ a₀ ≠ 0) (hU₁ : IsOpen U₁) (hb₀ : b₀ ∈ U₁) (hu₁ : ContDiffOn ℝ 1 u₁ U₁)
    (hCR₁ : ∀ ζ ∈ U₁, fderiv ℝ u₁ ζ 1 + J (u₁ ζ) (fderiv ℝ u₁ ζ I) = 0)
    (hacc : ∀ S ∈ 𝓝 a₀, ∃ᶠ ζ in 𝓝[≠] b₀, u₁ ζ ∈ u₀ '' S) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ b₀ ∧ φ b₀ = a₀ ∧ u₁ =ᶠ[𝓝 b₀] u₀ ∘ φ := by
  have := FiniteDimensional.completeSpace ℝ V
  have hub : u₁ b₀ = u₀ a₀ := eq_of_frequently_mem_image
    (hu₀.continuousOn.continuousAt (hU.mem_nhds ha₀))
    (hu₁.continuousOn.continuousAt (hU₁.mem_nhds hb₀))
    fun S hS ↦ (hacc S hS).filter_mono nhdsWithin_le_nhds
  obtain ⟨n, W, hW, hbij⟩ :=
    exists_euclideanSpace_bijective_coprod
      (ContinuousLinearMap.ext fun v ↦ by simpa using hsq a₀ ha₀ v) (hCR₀ a₀ ha₀) hdu₀
  exact exists_analyticAt_eventuallyEq_comp_of_frame hU hΩ ha₀ hu₀ hJ hu₀Ω hsq hCR₀ hW hbij hU₁
    hb₀ hu₁ hCR₁ hub hacc

/-- **Accumulating coincidences factor a pseudoholomorphic disc**, for sequences
(McDuff–Salamon, Lemma 2.4.3). Under the hypotheses on `J`, `u₀` and `u₁` of
`TauCeti.exists_analyticAt_eventuallyEq_comp_of_frequently_mem_image`, if
`u₀ (z k) = u₁ (ζ k)` with `z k → a₀`, `ζ k → b₀` and `ζ k ≠ b₀`, then `u₁ = u₀ ∘ φ` near `b₀`
for a function `φ` holomorphic at `b₀` with `φ b₀ = a₀`. -/
theorem exists_analyticAt_eventuallyEq_comp_of_tendsto [FiniteDimensional ℝ V]
    (hU : IsOpen U) (hΩ : IsOpen Ω) (ha₀ : a₀ ∈ U) (hu₀ : ContDiffOn ℝ 2 u₀ U)
    (hJ : ContDiffOn ℝ 2 J Ω) (hu₀Ω : MapsTo u₀ U Ω)
    (hsq : ∀ a ∈ U, ∀ v, J (u₀ a) (J (u₀ a) v) = -v)
    (hCR₀ : ∀ a ∈ U, fderiv ℝ u₀ a 1 + J (u₀ a) (fderiv ℝ u₀ a I) = 0)
    (hdu₀ : fderiv ℝ u₀ a₀ ≠ 0) (hU₁ : IsOpen U₁) (hb₀ : b₀ ∈ U₁) (hu₁ : ContDiffOn ℝ 1 u₁ U₁)
    (hCR₁ : ∀ ζ ∈ U₁, fderiv ℝ u₁ ζ 1 + J (u₁ ζ) (fderiv ℝ u₁ ζ I) = 0) {z ζ : ℕ → ℂ}
    (hz : Tendsto z atTop (𝓝 a₀)) (hζ : Tendsto ζ atTop (𝓝 b₀)) (hζb₀ : ∀ k, ζ k ≠ b₀)
    (hzζ : ∀ k, u₀ (z k) = u₁ (ζ k)) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ b₀ ∧ φ b₀ = a₀ ∧ u₁ =ᶠ[𝓝 b₀] u₀ ∘ φ := by
  refine exists_analyticAt_eventuallyEq_comp_of_frequently_mem_image hU hΩ ha₀ hu₀ hJ hu₀Ω hsq
    hCR₀ hdu₀ hU₁ hb₀ hu₁ hCR₁ fun S hS ↦ ?_
  have hζ' : Tendsto ζ atTop (𝓝[≠] b₀) := tendsto_nhdsWithin_iff.2 ⟨hζ, .of_forall hζb₀⟩
  exact hζ'.frequently ((hz.eventually hS).frequently.mono fun k hk ↦ ⟨z k, hk, hzζ k⟩)

/-- The derivative of a pseudoholomorphic disc is injective at every point where it does not
vanish. -/
theorem injective_fderiv_of_cauchyRiemann {u : ℂ → V} {a : ℂ}
    (hsq : ∀ v, J (u a) (J (u a) v) = -v)
    (hCR : fderiv ℝ u a 1 + J (u a) (fderiv ℝ u a I) = 0) (hdu : fderiv ℝ u a ≠ 0) :
    Function.Injective (fderiv ℝ u a) := by
  have hI : fderiv ℝ u a I = J (u a) (fderiv ℝ u a 1) := by
    rw [eq_neg_of_add_eq_zero_left hCR, map_neg, hsq, neg_neg]
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ by_contra fun hz0 ↦ hdu ?_
  exact ContinuousLinearMap.coe_injective (LinearMap.eq_zero_of_apply_I_eq_of_apply_eq_zero
    (fderiv ℝ u a : ℂ →ₗ[ℝ] V) (A := (J (u a) : V →ₗ[ℝ] V)) hI hsq hz0 hz)

/-- **An accumulating coincidence spreads.** Let `S ⊆ U × U₁` be the set of coincidences
`u₀ z = u₁ ζ` in an open set `W` of pairs, and let `u₀` be immersed at `a₀`. If `S` accumulates at
the coincidence `(a₀, b₀) ∈ W`, then every `ζ` near `b₀` is the second coordinate of a point of `W`
at which `S` accumulates. -/
private theorem eventually_mem_image_snd_derivedSet [FiniteDimensional ℝ V]
    (hU : IsOpen U) (hΩ : IsOpen Ω) (ha₀ : a₀ ∈ U) (hu₀ : ContDiffOn ℝ 2 u₀ U)
    (hJ : ContDiffOn ℝ 2 J Ω) (hu₀Ω : MapsTo u₀ U Ω)
    (hsq : ∀ a ∈ U, ∀ v, J (u₀ a) (J (u₀ a) v) = -v)
    (hCR₀ : ∀ a ∈ U, fderiv ℝ u₀ a 1 + J (u₀ a) (fderiv ℝ u₀ a I) = 0)
    (hdu₀ : fderiv ℝ u₀ a₀ ≠ 0) (hU₁ : IsOpen U₁) (hb₀ : b₀ ∈ U₁) (hu₁ : ContDiffOn ℝ 1 u₁ U₁)
    (hCR₁ : ∀ ζ ∈ U₁, fderiv ℝ u₁ ζ 1 + J (u₁ ζ) (fderiv ℝ u₁ ζ I) = 0)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W) (hW₀ : (a₀, b₀) ∈ W) (h₀ : u₀ a₀ = u₁ b₀)
    (hacc : (a₀, b₀) ∈ derivedSet {q ∈ W | u₀ q.1 = u₁ q.2}) :
    ∀ᶠ ζ in 𝓝 b₀, ζ ∈ Prod.snd '' (derivedSet {q ∈ W | u₀ q.1 = u₁ q.2} ∩ W) := by
  -- Since `u₀` is injective near `a₀`, the coincidences near `(a₀, b₀)` have `ζ ≠ b₀`.
  have hinj := injective_fderiv_of_cauchyRiemann (hsq a₀ ha₀) (hCR₀ a₀ ha₀) hdu₀
  have hne : ∀ᶠ z in 𝓝[≠] a₀, u₀ z ≠ u₀ a₀ :=
    ((hu₀.contDiffAt (hU.mem_nhds ha₀)).differentiableAt two_ne_zero).hasFDerivAt.eventually_ne
      (((fderiv ℝ u₀ a₀ : ℂ →ₗ[ℝ] V).injective_iff_antilipschitz.1 hinj).imp fun _ h ↦ h.2)
  obtain ⟨φ, hφ, hφ₀, hφu⟩ := exists_analyticAt_eventuallyEq_comp_of_frequently_mem_image hU hΩ ha₀
    hu₀ hJ hu₀Ω hsq hCR₀ hdu₀ hU₁ hb₀ hu₁ hCR₁ fun T hT ↦ by
      rw [frequently_nhdsWithin_iff]
      refine (continuous_snd.tendsto (a₀, b₀)).frequently
        (((accPt_iff_frequently.1 hacc).and_eventually
          ((continuous_fst.tendsto (a₀, b₀)).eventually
            (Filter.Eventually.and hT (eventually_nhdsWithin_iff.1 hne)))).mono ?_)
      rintro ⟨z, ζ⟩ ⟨⟨hq, -, hzζ⟩, hzT, hz⟩
      refine ⟨⟨z, hzT, hzζ⟩, fun hζ : ζ = b₀ ↦ ?_⟩
      subst hζ
      exact hz (fun h : z = a₀ ↦ hq (Prod.ext h rfl)) (hzζ.trans h₀.symm)
  -- The points `(φ ζ, ζ)` are coincidences in `W`, and accumulate at each other.
  have hgraph : ∀ᶠ ζ in 𝓝 b₀, (φ ζ, ζ) ∈ {q ∈ W | u₀ q.1 = u₁ q.2} := by
    have hc : ContinuousAt (fun ζ ↦ (φ ζ, ζ)) b₀ := hφ.continuousAt.prodMk continuousAt_id
    filter_upwards [hφu, hc.eventually_mem (hW.mem_nhds (by rwa [hφ₀]))] with ζ h₁ h₂
    exact ⟨h₂, h₁.symm⟩
  filter_upwards [hgraph.eventually_nhds, hφ.eventually_analyticAt] with ζ hζ hφζ
  refine ⟨(φ ζ, ζ), ⟨accPt_iff_frequently_nhdsNE.2 ?_, hζ.self_of_nhds.1⟩, rfl⟩
  have ht : Tendsto (fun ζ ↦ (φ ζ, ζ)) (𝓝[≠] ζ) (𝓝[≠] (φ ζ, ζ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hφζ.continuousAt.prodMk continuousAt_id).tendsto.mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ h h' ↦ h (congrArg Prod.snd h')⟩
  exact ht.frequently (hζ.filter_mono nhdsWithin_le_nhds).frequently

/-- **A compact set of coincidences is finite.** Let `u₀` and `u₁` be `J`-holomorphic discs, of
class `C²` on `U` and of class `C¹` on `U₁`, and let `S` be the set of pairs `(z, ζ)` in an open set
`W ⊆ U × U₁` with `u₀ z = u₁ ζ`. If `S` is compact and `u₀` is immersed at `z` for each
`(z, ζ) ∈ S`, then `S` is finite: near an accumulation point the disc `u₁` would run inside `u₀`,
so the second coordinates of the accumulation points would form a nonempty compact open subset of
the plane. -/
theorem finite_setOf_apply_eq_of_isCompact [FiniteDimensional ℝ V]
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hu₀ : ContDiffOn ℝ 2 u₀ U) (hJ : ContDiffOn ℝ 2 J Ω)
    (hu₀Ω : MapsTo u₀ U Ω) (hsq : ∀ a ∈ U, ∀ v, J (u₀ a) (J (u₀ a) v) = -v)
    (hCR₀ : ∀ a ∈ U, fderiv ℝ u₀ a 1 + J (u₀ a) (fderiv ℝ u₀ a I) = 0) (hU₁ : IsOpen U₁)
    (hu₁ : ContDiffOn ℝ 1 u₁ U₁)
    (hCR₁ : ∀ ζ ∈ U₁, fderiv ℝ u₁ ζ 1 + J (u₁ ζ) (fderiv ℝ u₁ ζ I) = 0)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W) (hWU : W ⊆ U ×ˢ U₁)
    (hS : IsCompact {q ∈ W | u₀ q.1 = u₁ q.2})
    (hdu₀ : ∀ q ∈ W, u₀ q.1 = u₁ q.2 → fderiv ℝ u₀ q.1 ≠ 0) :
    {q ∈ W | u₀ q.1 = u₁ q.2}.Finite := by
  set S := {q ∈ W | u₀ q.1 = u₁ q.2}
  by_contra hinf
  obtain ⟨q₀, -, hq₀⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hS subset_rfl
  have hsub : derivedSet S ⊆ S := (isClosed_iff_derivedSet_subset S).1 hS.isClosed
  have hcomp : IsCompact (Prod.snd '' derivedSet S) :=
    (hS.of_isClosed_subset (isClosed_derivedSet S) hsub).image continuous_snd
  have hopen : IsOpen (Prod.snd '' derivedSet S) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨a, b⟩, hq, rfl⟩
    obtain ⟨hqW, hab⟩ := hsub hq
    exact mem_of_superset (eventually_mem_image_snd_derivedSet hU hΩ (hWU hqW).1 hu₀ hJ hu₀Ω hsq
      hCR₀ (hdu₀ _ hqW hab) hU₁ (hWU hqW).2 hu₁ hCR₁ hW hqW hab hq) (image_mono inter_subset_left)
  have huniv := IsClopen.eq_univ ⟨hcomp.isClosed, hopen⟩ ⟨_, q₀, hq₀, rfl⟩
  exact noncompact_univ ℂ (huniv ▸ hcomp)

/-- A subset `D` of a compact set of the plane which is open and closed off a finite set `F` is
contained in `F`, since the complement of `F` is connected and unbounded. -/
private theorem subset_of_forall_mem_nhds_of_forall_mem_closure {D F K : Set ℂ} (hF : F.Finite)
    (hK : IsCompact K) (hDK : D ⊆ K) (hopen : ∀ ζ ∈ D, ζ ∉ F → D ∈ 𝓝 ζ)
    (hclosed : ∀ ζ ∈ closure D, ζ ∉ F → ζ ∈ D) : D ⊆ F := by
  by_contra h
  obtain ⟨ζ₀, h₀, h₀F⟩ := not_subset.1 h
  have hFc : IsPreconnected Fᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hF.countable).isPreconnected
  have hsub : Fᶜ ⊆ D \ F := hFc.subset_of_closure_inter_subset
    (isOpen_iff_mem_nhds.2 fun ζ hζ ↦ Filter.inter_mem (hopen ζ hζ.1 hζ.2)
      (hF.isClosed.isOpen_compl.mem_nhds hζ.2))
    ⟨ζ₀, h₀F, h₀, h₀F⟩ fun ζ hζ ↦ ⟨hclosed ζ (closure_mono sdiff_subset hζ.1) hζ.2, hζ.2⟩
  exact noncompact_univ ℂ ((hF.isCompact.union hK).of_isClosed_subset isClosed_univ fun ζ _ ↦
    or_iff_not_imp_left.2 fun hζ ↦ hDK (hsub hζ).1)

/-- Double points of a `C¹` disc do not accumulate at a point of the diagonal where the disc is
immersed. -/
private theorem notMem_derivedSet_of_injective_fderiv {u : ℂ → V} {a : ℂ} (hu : ContDiffAt ℝ 1 u a)
    (hdu : Function.Injective (fderiv ℝ u a)) {S : Set (ℂ × ℂ)}
    (hS : ∀ q ∈ S, q.1 ≠ q.2 ∧ u q.1 = u q.2) : (a, a) ∉ derivedSet S := by
  intro ha
  obtain ⟨T, hT, hTi⟩ := (hu.contDiffWithinAt (s := univ)).exists_nhdsWithin_injOn one_ne_zero
    convex_univ (mem_univ _) uniqueDiffWithinAt_univ (by rwa [fderivWithin_univ])
  rw [nhdsWithin_univ] at hT
  obtain ⟨p, ⟨-, hpS⟩, hpT⟩ :=
    ((accPt_iff_frequently.1 ha).and_eventually (prod_mem_nhds hT hT)).exists
  exact (hS p hpS).1 (hTi hpT.1 hpT.2 (hS p hpS).2)

/-- **The double points of a curve that is injective near its boundary are isolated.** Let `u` be a
nonconstant `J`-holomorphic disc of class `C²` on a connected open set `U`, all of whose double
points, the pairs `z ≠ w` in `U` with `u z = u w`, lie in `K × K` for a compact set `K ⊆ U`. Then no
double points accumulate at a pair `(z, w)` with `z ≠ w` and `du(z) ≠ 0`. The disc may have critical
points, and `w` may be one of them.

Otherwise the points `ζ` of pairs `(z', ζ)`, `z' ≠ ζ`, at which double points accumulate form a set
that is open and closed off the finitely many points of `K` over the critical values of `u`. As the
complement of a finite set is connected, this set would contain all of the plane but finitely many
points, although it lies in `K`. -/
theorem eventually_apply_fst_ne_apply_snd_of_isCompact [FiniteDimensional ℝ V] {u : ℂ → V}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u U)
    (hJ : ContDiffOn ℝ 2 J Ω) (huΩ : MapsTo u U Ω) (hsq : ∀ z ∈ U, ∀ v, J (u z) (J (u z) v) = -v)
    (hCR : ∀ z ∈ U, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (hne : ∃ z ∈ U, ∃ w ∈ U, u z ≠ u w) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U)
    (hD : ∀ q ∈ U.offDiag, u q.1 = u q.2 → q ∈ K ×ˢ K) {z w : ℂ} (hzw : (z, w) ∈ U.offDiag)
    (hz : fderiv ℝ u z ≠ 0) : ∀ᶠ p in 𝓝[≠] (z, w), u p.1 ≠ u p.2 := by
  have hW : IsOpen U.offDiag := hU.offDiag
  set S := {q ∈ U.offDiag | u q.1 = u q.2}
  have hSK : S ⊆ K ×ˢ K := fun q hq ↦ hD q hq.1 hq.2
  have hDK : derivedSet S ⊆ K ×ˢ K := (derivedSet_mono _ _ hSK).trans
    ((isClosed_iff_derivedSet_subset _).1 (hK.prod hK).isClosed)
  -- The finitely many points over critical values.
  set F := K ∩ u ⁻¹' (u '' (K ∩ {z | fderiv ℝ u z = 0}))
  have hF : F.Finite := finite_inter_preimage_image_inter_setOf_fderiv_eq_zero_of_cauchyRiemann_comp
    hU hUc (fun z hz ↦ (hJ.contDiffAt (hΩ.mem_nhds (huΩ hz))).of_le (by norm_num))
    (fun z hz ↦ ContinuousLinearMap.ext fun v ↦ by simpa using hsq z hz v)
    (hu.of_le (by norm_num)) (fun z hz ↦ by
      rw [eq_neg_of_add_eq_zero_left (hCR z hz), map_neg, hsq z hz, neg_neg]) hne hK hKU hK hKU
  have hcoin {q : ℂ × ℂ} (hq : q ∈ derivedSet S) : u q.1 = u q.2 := by
    have hc (z : ℂ) (hz : z ∈ K) : ContinuousAt u z := hu.continuousOn.continuousAt
      (hU.mem_nhds (hKU hz))
    exact tendsto_nhds_unique_of_frequently_eq
      ((hc _ (hDK hq).1).tendsto.comp continuousAt_fst)
      ((hc _ (hDK hq).2).tendsto.comp continuousAt_snd)
      ((accPt_iff_frequently.1 hq).mono fun p hp ↦ hp.2.2)
  have hopen {q : ℂ × ℂ} (hq : q ∈ derivedSet S ∩ U.offDiag) (hq0 : fderiv ℝ u q.1 ≠ 0) :
      Prod.snd '' (derivedSet S ∩ U.offDiag) ∈ 𝓝 q.2 :=
    eventually_mem_image_snd_derivedSet hU hΩ hq.2.1 hu hJ huΩ hsq hCR hq0 hU hq.2.2.1
      (hu.of_le (by norm_num)) hCR hW hq.2 (hcoin hq.1) hq.1
  have hDF : Prod.snd '' (derivedSet S ∩ U.offDiag) ⊆ F := by
    refine subset_of_forall_mem_nhds_of_forall_mem_closure hF hK
      (image_subset_iff.2 fun q hq ↦ (hDK hq.1).2) ?_ fun ζ hζ hζF ↦ ?_
    · -- Off `F` the partner of a double point is not critical.
      rintro _ ⟨q, hq, rfl⟩ hqF
      exact hopen hq fun h0 ↦ hqF ⟨(hDK hq.1).2, q.1, ⟨(hDK hq.1).1, h0⟩, hcoin hq.1⟩
    · have hcomp : IsCompact (derivedSet S) :=
        (hK.prod hK).of_isClosed_subset (isClosed_derivedSet S) hDK
      obtain ⟨q, hq, rfl⟩ := (hcomp.image continuous_snd).isClosed.closure_subset_iff.2
        (image_mono inter_subset_left) hζ
      refine ⟨q, ⟨hq, hKU (hDK hq).1, hKU (hDK hq).2, fun hdiag ↦ ?_⟩, rfl⟩
      have hq1 : q.1 ∈ U := hKU (hDK hq).1
      refine notMem_derivedSet_of_injective_fderiv (S := S)
        ((hu.contDiffAt (hU.mem_nhds hq1)).of_le (by norm_num))
        (injective_fderiv_of_cauchyRiemann (hsq _ hq1) (hCR _ hq1) fun h0 ↦
          hζF ⟨(hDK hq).2, q.1, ⟨(hDK hq).1, h0⟩, hcoin hq⟩)
        (fun p hp ↦ ⟨hp.1.2.2, hp.2⟩) (?_ : (q.1, q.1) ∈ _)
      rwa [show (q.1, q.1) = q from Prod.ext rfl hdiag]
  by_contra hacc
  have hzwD : (z, w) ∈ derivedSet S := accPt_iff_frequently_nhdsNE.2
    ((not_eventually.1 hacc).and_eventually (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hzw)) |>.mono
      fun p hp ↦ ⟨hp.2, not_not.1 hp.1⟩)
  exact infinite_of_mem_nhds w (hopen ⟨hzwD, hzw⟩ hz) (hF.subset hDF)

/-- **A compact set of coincidences of holomorphic curves is finite.** Let `v₀` and `v₁` be
holomorphic curves in a finite-dimensional complex normed space, defined on open sets `U` and `U₁`,
and let `S` be the set of pairs `(z, ζ)` in an open set `W ⊆ U × U₁` with `v₀ z = v₁ ζ`. If `S` is
compact and `v₀' z ≠ 0` for each `(z, ζ) ∈ S`, then `S` is finite. For `v₀ = v₁` and `W` the
off-diagonal of `U`, the set `S` consists of the double points of the curve. -/
theorem finite_setOf_apply_eq_of_isCompact_of_differentiableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {v₀ v₁ : ℂ → E} (hU : IsOpen U)
    (hv₀ : DifferentiableOn ℂ v₀ U) (hU₁ : IsOpen U₁) (hv₁ : DifferentiableOn ℂ v₁ U₁)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W) (hWU : W ⊆ U ×ˢ U₁)
    (hS : IsCompact {q ∈ W | v₀ q.1 = v₁ q.2})
    (hdv₀ : ∀ q ∈ W, v₀ q.1 = v₁ q.2 → deriv v₀ q.1 ≠ 0) :
    {q ∈ W | v₀ q.1 = v₁ q.2}.Finite := by
  have := FiniteDimensional.completeSpace ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hfd {v : ℂ → E} {O : Set ℂ} (hO : IsOpen O) (hv : DifferentiableOn ℂ v O) {z : ℂ}
      (hz : z ∈ O) (c : ℂ) : fderiv ℝ v z c = c • deriv v z :=
    (hv.differentiableAt (hO.mem_nhds hz)).fderiv_restrictScalars_eq_smul_deriv ℝ c
  have hCR {v : ℂ → E} {O : Set ℂ} (hO : IsOpen O) (hv : DifferentiableOn ℂ v O) :
      ∀ z ∈ O, fderiv ℝ v z 1 +
        (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ (fderiv ℝ v z I) = 0 := by
    intro z hz
    simp [hfd hO hv hz, smul_smul]
  refine finite_setOf_apply_eq_of_isCompact
    (J := fun _ ↦ (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ) hU isOpen_univ
    ((hv₀.contDiffOn hU).restrict_scalars ℝ) contDiffOn_const (mapsTo_univ _ _)
    (fun _ _ v ↦ by simp [smul_smul]) (hCR hU hv₀) hU₁
    ((hv₁.contDiffOn hU₁).restrict_scalars ℝ) (hCR hU₁ hv₁) hW hWU hS
    fun q hq h h0 ↦ hdv₀ q hq h ?_
  simpa [h0] using (hfd hU hv₀ (hWU hq).1 1).symm

end TauCeti
