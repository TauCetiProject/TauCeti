/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.Analysis.Complex.CauchyRiemann.Similarity
import TauCeti.Analysis.Complex.Conformal.LocalIndex
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.MeasureTheory.Function.RankOne

/-!
# Zeros of nearly holomorphic maps

A map `b : ℂ → N` into a finite-dimensional complex inner product space is *nearly holomorphic*
when its Cauchy–Riemann defect is controlled by its size, `‖∂ₛb + i ∂ₜb‖ ≤ M ‖b‖` for a locally
bounded `M`. Such a map solves the linear Cauchy–Riemann equation `∂ₛb + i ∂ₜb + C b = 0` for
the bounded rank-one coefficient `C = -(∂ₛb + i ∂ₜb) b* / ‖b‖²` (`TauCeti.rankOneDivNormSq`), so
by Carleman's similarity principle (`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_contDiffOn`)
its zeros are isolated unless it vanishes identically.

For a scalar nearly holomorphic map the similarity principle writes `b`, near a zero, as a
holomorphic function times a continuous nonvanishing one, so its zeros count positively: a map `f`
agreeing with `A ∘ b`, for a real-linear `A` of positive determinant, up to an error `o(‖b‖)` has
positive local index at a zero of `b` unless it vanishes identically near it
(`TauCeti.HomologicalOrientation.localIndex_pos_of_isLittleO_of_norm_le`). The index is the order
to which `f` vanishes
(`TauCeti.HomologicalOrientation.exists_localIndex_eq_and_isTheta_of_isLittleO_of_norm_le`), so it
is `1` exactly when `f` has nonzero derivative there
(`TauCeti.HomologicalOrientation.localIndex_eq_one_iff_of_isLittleO_of_norm_le`). This is how the
zeros of the normal component of a pseudoholomorphic disc, read through any oriented normal
coordinate of another disc, acquire positive multiplicities.

## Main results

* `TauCeti.eqOn_zero_of_frequently_eq_zero_of_norm_add_I_smul_le`: a `C¹` solution of
  `‖∂ₛb + i ∂ₜb‖ ≤ M ‖b‖` on a connected open set, `M` locally bounded above, whose zeros
  accumulate at a point of the set vanishes on the set.
* `TauCeti.HomologicalOrientation.exists_localIndex_eq_and_isTheta_of_isLittleO_of_norm_le`: a map
  `f` agreeing to first order with an orientation-preserving linear image of a scalar nearly
  holomorphic map, and not vanishing identically near a zero `z₀` of it, satisfies
  `‖f z‖ ≍ ‖z - z₀‖ ^ m` with `m ≥ 1` its local index at `z₀`.
* `TauCeti.HomologicalOrientation.localIndex_pos_of_isLittleO_of_norm_le`: in particular its local
  index at `z₀` is positive.
* `TauCeti.HomologicalOrientation.localIndex_eq_one_iff_of_isLittleO_of_norm_le`: its local index at
  `z₀` is `1` if and only if its derivative at `z₀` is nonzero.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.3 and the proof of Lemma 2.4.3.
-/

public section

open Set Filter Complex
open scoped Topology

namespace TauCeti

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] [FiniteDimensional ℂ N]

/-- **Accumulating zeros of a nearly holomorphic map.** Let `b : ℂ → N` be of class `C¹` on a
connected open set `Ω`, with values in a finite-dimensional complex inner product space, and
satisfy `‖∂ₛb + i ∂ₜb‖ ≤ M ‖b‖` on `Ω` for a function `M` locally bounded above. If the zeros of
`b` accumulate at a point of `Ω`, then `b` vanishes on `Ω`. In the proof of McDuff–Salamon's
Lemma 2.4.3, `b` is the normal component of a pseudoholomorphic disc in coordinates adapted to
another one. -/
theorem eqOn_zero_of_frequently_eq_zero_of_norm_add_I_smul_le {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {b : ℂ → N} {M : ℂ → ℝ} (hb : ContDiffOn ℝ 1 b Ω)
    (hM : ∀ z ∈ Ω, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K)
    (hineq : ∀ z ∈ Ω, ‖fderiv ℝ b z 1 + I • fderiv ℝ b z I‖ ≤ M z * ‖b z‖) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) (hfreq : ∃ᶠ z in 𝓝[≠] z₀, b z = 0) : EqOn b 0 Ω := by
  -- the defect `g = -(∂ₛb + i ∂ₜb)` is absorbed by the rank-one coefficient `C' = g b* / ‖b‖²`
  set g : ℂ → N := fun z ↦ -(fderiv ℝ b z 1 + I • fderiv ℝ b z I) with hg
  set C : ℂ → N →L[ℝ] N := fun z ↦ (rankOneDivNormSq ℂ (g z) (b z)).restrictScalars ℝ with hC
  have hDb : ContinuousOn (fderiv ℝ b) Ω := hb.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hgc : ContinuousOn g Ω :=
    ((hDb.clm_apply continuousOn_const).add
      ((hDb.clm_apply continuousOn_const).const_smul I)).neg
  have hCb (z : ℂ) (hz : z ∈ Ω) : C z (b z) = g z := by
    by_cases h0 : b z = 0
    · have h := hineq z hz
      rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at h
      have hg0 : g z = 0 := by simp only [hg, h, neg_zero]
      simp [hC, h0, hg0]
    · simp only [hC, ContinuousLinearMap.coe_restrictScalars', rankOneDivNormSq_apply_self _ h0]
  have hne := setOf_ne_zero_mem_codiscreteWithin_of_contDiffOn (C := C) hΩ hΩc hb
    ((ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℂ).continuous.comp_aestronglyMeasurable
      ((hgc.aestronglyMeasurable hΩ.measurableSet).rankOneDivNormSq
        (hb.continuousOn.aestronglyMeasurable hΩ.measurableSet)))
    (fun z hz ↦ ?_) (fun z hz ↦ by rw [hCb z hz, hg, add_neg_cancel])
  · -- the zeros accumulate at `z₀`, so the codiscreteness alternative fails
    by_contra hb0
    obtain ⟨z, hz, hbz⟩ : ∃ z ∈ Ω, b z ≠ 0 := by
      by_contra h
      push Not at h
      exact hb0 fun z hz ↦ h z hz
    have hdisj : ∀ᶠ w in 𝓝[≠] z₀, w ∉ Ω \ {w | b w ≠ 0} :=
      disjoint_principal_right.1 (mem_codiscreteWithin.1 (hne ⟨z, hz, hbz⟩) z₀ hz₀)
    have hΩz : ∀ᶠ w in 𝓝[≠] z₀, w ∈ Ω := nhdsWithin_le_nhds (hΩ.mem_nhds hz₀)
    obtain ⟨w, hbw, hdis, hwΩ⟩ := (hfreq.and_eventually (hdisj.and hΩz)).exists
    exact hdis ⟨hwΩ, fun h ↦ h hbw⟩
  · -- the coefficient is locally bounded, by `max K 0`
    obtain ⟨K, hK⟩ := hM z hz
    refine ⟨max K 0, ?_⟩
    filter_upwards [hK, hΩ.mem_nhds hz] with w hwK hwΩ
    rw [hC, ContinuousLinearMap.norm_restrictScalars, norm_rankOneDivNormSq]
    by_cases h0 : b w = 0
    · simp [h0]
    refine div_le_of_le_mul₀ (norm_nonneg _) (le_max_right _ _) ?_
    rw [hg, norm_neg]
    exact (hineq w hwΩ).trans (mul_le_mul_of_nonneg_right (le_max_of_le_left hwK) (norm_nonneg _))

namespace HomologicalOrientation

open TopologicalSpace Topology

variable (o : HomologicalOrientation ℂ ℂ 2)

/-- **The local index near a solution of a Cauchy–Riemann inequality is an order of vanishing.** Let
`b` be of class `C¹` on an open `Ω ∋ z₀`, with `b z₀ = 0`, satisfying `‖∂ₛb + i ∂ₜb‖ ≤ M ‖b‖` for a
function `M` bounded above near every point of `Ω`, and let `A` be a real-linear map of `ℂ` of
positive determinant. If `f` agrees with `A ∘ b` up to an error `o(‖b‖)` at `z₀` and does not vanish
identically near `z₀`, then `f` vanishes at `z₀` to a finite order `m ≥ 1`, in the sense that
`‖f z‖` is comparable to `‖z - z₀‖ ^ m`, and `m` is the local index of `f` at `z₀`, for the same
orientation `o` of `ℂ` on source and target. -/
theorem exists_localIndex_eq_and_isTheta_of_isLittleO_of_norm_le {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {b : ℂ → ℂ} (hb : ContDiffOn ℝ 1 b Ω) {M : ℂ → ℝ} (hM : ∀ z ∈ Ω, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K)
    (hle : ∀ z ∈ Ω, ‖fderiv ℝ b z 1 + I • fderiv ℝ b z I‖ ≤ M z * ‖b z‖) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (hb₀ : b z₀ = 0) {A : ℂ →L[ℝ] ℂ} (hA : 0 < A.det) {f : C(ℂ, ℂ)}
    (hf : (fun z ↦ f z - A (b z)) =o[𝓝 z₀] b) (hne : ∃ᶠ z in 𝓝 z₀, f z ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ o.localIndex o f z₀ = m ∧ f =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ m := by
  -- Read `f` and `b` on the open set `O = Ω`, where `b` is continuous.
  let O : Opens ℂ := ⟨Ω, hΩ⟩
  let x : O := ⟨z₀, hz₀⟩
  let B : C(O, ℂ) := ⟨fun z ↦ b z, hb.continuousOn.domRestrict⟩
  let F : C(O, ℂ) := f.comp ⟨Subtype.val, continuous_subtypeVal⟩
  have hF : (o.comap O.isOpenEmbedding').localIndex o F x = o.localIndex o f z₀ := by
    simpa [HomologicalOrientation.comap_id] using
      o.localIndex_comap o Complex.finrank_real_complex O.isOpenEmbedding' IsOpenEmbedding.id
        (f := F) (g := f) (x := x) (Eventually.of_forall fun _ ↦ rfl)
  -- `F` is `A ∘ B` up to `o(B)` and `A` preserves orientation, so `F` has the local index of `B`.
  -- By the definitions of `B` and `x`, `B x` is `b z₀`.
  have hB₀ : B x = 0 := hb₀
  rw [← hF, (o.comap O.isOpenEmbedding').localIndex_eq_sign_det_mul_of_isLittleO o
    Complex.finrank_real_complex (F := B) hB₀ hA.ne'
    (hf.comp_tendsto (continuous_subtypeVal.tendsto x)), sign_pos hA, SignType.coe_one, one_mul]
  -- By the similarity principle, `b` is near `z₀` a holomorphic function `σ` times a nonvanishing
  -- one, so its local index is the order of `σ`.
  obtain ⟨v, σ, hv, hv₀, hσ, hbvσ⟩ := exists_eventually_eq_mul_of_norm_le hΩ hb hM hle hz₀
  have hσ₀ : σ z₀ = 0 := (mul_eq_zero.1 (hbvσ.self_of_nhds.symm.trans hb₀)).resolve_left hv₀
  have key := o.localIndex_comap_eq_analyticOrderNatAt_of_eventually_eq_mul O.isOpenEmbedding'
    IsOpenEmbedding.id (f := B) (φ := b) (x := x) (Eventually.of_forall fun _ ↦ rfl) hv hv₀ hσ hσ₀
    hbvσ
  rw [HomologicalOrientation.comap_id] at key
  -- `f` is comparable to `A ∘ b`, hence to `b` and to `σ`.
  let A' := (LinearMap.equivOfDetNeZero (A : ℂ →ₗ[ℝ] ℂ) hA.ne').toContinuousLinearEquiv
  have hAb : (fun z ↦ A (b z)) =Θ[𝓝 z₀] b :=
    ⟨A'.isBigO_comp b (𝓝 z₀), A'.isBigO_comp_rev b (𝓝 z₀)⟩
  have hfσ : f =Θ[𝓝 z₀] σ := by
    have h₀ : f =ᶠ[𝓝 z₀] (fun z ↦ f z - A (b z)) + fun z ↦ A (b z) :=
      Eventually.of_forall fun z ↦ (sub_add_cancel (f z) _).symm
    have h₁ : f =Θ[𝓝 z₀] b :=
      h₀.trans_isTheta
        (((hf.trans_isTheta hAb.symm).add_isTheta (Asymptotics.isTheta_refl _ _)).trans hAb)
    have h₂ : b =Θ[𝓝 z₀] σ := by
      simpa using (EventuallyEq.isTheta hbvσ).trans
        ((hv.isTheta hv₀).mul (Asymptotics.isTheta_refl σ _))
    exact h₁.trans h₂
  have htop : analyticOrderAt σ z₀ ≠ ⊤ := fun htop ↦ by
    obtain ⟨z, hfz, hz, hσz⟩ :=
      (hne.and_eventually (hfσ.eq_zero_iff.and (analyticOrderAt_eq_top.1 htop))).exists
    exact hfz (hz.2 hσz)
  exact ⟨_, ENat.toNat_pos (hσ.analyticOrderAt_ne_zero.2 hσ₀) htop, key,
    hfσ.trans (AnalyticAt.isTheta_pow_sub hσ htop)⟩

/-- **Positivity of the local index near a solution of a Cauchy–Riemann inequality.** Let `b` be of
class `C¹` on an open `Ω ∋ z₀`, with `b z₀ = 0`, satisfying `‖∂ₛb + i ∂ₜb‖ ≤ M ‖b‖` for a function
`M` bounded above near every point of `Ω`, and let `A` be a real-linear map of `ℂ` of positive
determinant. If `f` agrees with `A ∘ b` up to an error `o(‖b‖)` at `z₀` and does not vanish
identically near `z₀`, the local index of `f` at `z₀`, for the same orientation `o` of `ℂ` on
source and target, is positive. -/
theorem localIndex_pos_of_isLittleO_of_norm_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {b : ℂ → ℂ}
    (hb : ContDiffOn ℝ 1 b Ω) {M : ℂ → ℝ} (hM : ∀ z ∈ Ω, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K)
    (hle : ∀ z ∈ Ω, ‖fderiv ℝ b z 1 + I • fderiv ℝ b z I‖ ≤ M z * ‖b z‖) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (hb₀ : b z₀ = 0) {A : ℂ →L[ℝ] ℂ} (hA : 0 < A.det) {f : C(ℂ, ℂ)}
    (hf : (fun z ↦ f z - A (b z)) =o[𝓝 z₀] b) (hne : ∃ᶠ z in 𝓝 z₀, f z ≠ 0) :
    0 < o.localIndex o f z₀ := by
  obtain ⟨m, hm, h, -⟩ :=
    o.exists_localIndex_eq_and_isTheta_of_isLittleO_of_norm_le hΩ hb hM hle hz₀ hb₀ hA hf hne
  rw [h]
  exact_mod_cast hm

/-- **The local index near a solution of a Cauchy–Riemann inequality is `1` exactly at a zero of
nonzero derivative.** Let `b`, `M` and `A` be as in
`TauCeti.HomologicalOrientation.localIndex_pos_of_isLittleO_of_norm_le`, and let `f` agree with
`A ∘ b` up to an error `o(‖b‖)` at `z₀`. If `f` has derivative `f'` at `z₀`, its local index there
is `1` if and only if `f' ≠ 0`. So a zero of zero derivative near which `f` does not vanish
identically has local index at least `2`. -/
theorem localIndex_eq_one_iff_of_isLittleO_of_norm_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {b : ℂ → ℂ}
    (hb : ContDiffOn ℝ 1 b Ω) {M : ℂ → ℝ} (hM : ∀ z ∈ Ω, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K)
    (hle : ∀ z ∈ Ω, ‖fderiv ℝ b z 1 + I • fderiv ℝ b z I‖ ≤ M z * ‖b z‖) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (hb₀ : b z₀ = 0) {A : ℂ →L[ℝ] ℂ} (hA : 0 < A.det) {f : C(ℂ, ℂ)}
    (hf : (fun z ↦ f z - A (b z)) =o[𝓝 z₀] b) {f' : ℂ →L[ℝ] ℂ} (hd : HasFDerivAt f f' z₀) :
    o.localIndex o f z₀ = 1 ↔ f' ≠ 0 := by
  have hf₀ : f z₀ = 0 := by simpa [hb₀] using (hf.bound one_pos).self_of_nhds
  by_cases hne : ∃ᶠ z in 𝓝 z₀, f z ≠ 0
  · obtain ⟨m, hm, h, hΘ⟩ :=
      o.exists_localIndex_eq_and_isTheta_of_isLittleO_of_norm_le hΩ hb hM hle hz₀ hb₀ hA hf hne
    have hd0 : f' = 0 ↔ f =o[𝓝 z₀] fun z ↦ z - z₀ := by
      refine ⟨fun h0 ↦ by simpa [hf₀, h0] using hd.isLittleO, fun h0 ↦ hd.unique ?_⟩
      simpa [hasFDerivAt_iff_isLittleO, hf₀] using h0
    rw [h, Nat.cast_eq_one, ne_eq, hd0, hΘ.isLittleO_congr_left]
    refine ⟨?_, fun h1 ↦ by_contra fun hm1 ↦ h1 ?_⟩
    · rintro rfl
      have hz : ∃ᶠ z in 𝓝 z₀, ‖z - z₀‖ ≠ 0 := by
        have h : ∀ᶠ z in 𝓝[≠] z₀, ‖z - z₀‖ ≠ 0 := by
          filter_upwards [self_mem_nhdsWithin] with z hz using norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
        exact h.frequently.filter_mono nhdsWithin_le_nhds
      simpa using Asymptotics.isLittleO_irrefl' hz
    · exact Asymptotics.isLittleO_norm_left.1
        (by simpa using Asymptotics.isLittleO_pow_sub_sub z₀ (by omega : 1 < m))
  · -- If `f` vanishes near `z₀`, its derivative and its local index are zero.
    rw [not_frequently] at hne
    simp only [ne_eq, not_not] at hne
    have h0 : f' = 0 := hd.unique ((hasFDerivAt_const (0 : ℂ) z₀).congr_of_eventuallyEq hne)
    have hne' : ∀ᶠ z in 𝓝[≠] z₀, f z = f z₀ :=
      nhdsWithin_le_nhds (hne.mono fun z hz ↦ hz.trans hf₀.symm)
    rw [o.localIndex_of_frequently_eq o f hne'.frequently]
    simp [h0]

end HomologicalOrientation

end TauCeti
