/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.CentredFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.LipschitzGraph
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.LinearMap.Coprod

/-!
# Sets met once by pseudoholomorphic discs are Lipschitz graphs

Let `J` be an almost complex structure on a four-dimensional real vector space `E`, such as a chart
of an almost complex four-manifold, and let `V` be a family of `J`-holomorphic discs with prescribed
centres and varying directions (`TauCeti.IsCentredDiscFamily`). Let `Z ⊆ E`, and let `q = (x, ξ)` be
a parameter of the family with `x ∈ Z`. This file shows that `Z` is near `x` the graph of a
Lipschitz function of one complex variable, as soon as

* every disc of the family near `V q` with centre in `Z` meets `Z`, within a fixed radius, only at
  its centre;
* every disc of the family near `V q` meets `Z`, close to its centre.

These are the properties of the discs of minimal intersection number with `Z`, when `Z` is the
support of a positive cohomology assignment in the sense of Taubes.

**The chart.** The discs with the direction `ξ` and centres on an affine plane transverse to `V q`
are the slices `z ↦ e (w, z)` of a local `C¹` chart `e` of `E` at `x`.

**The graph.** By the second property every slice near `V q` meets `Z`. Let `e (w, z)` and
`e (w', z')` be two points of `Z`. If `w' - w` were much smaller than `z' - z`, the vector between
them would lie in a thin cone about the tangent plane of `V q`. The directions of the discs centred
at `e (w, z)` cover such a cone (`TauCeti.IsCentredDiscFamily.exists_apply_eq`), so a disc of the
family would join the two points, against the first property. Hence `‖z' - z‖ ≤ C ‖w' - w‖`: each
slice meets `Z` exactly once, in a point `z = g w` which is a Lipschitz function of `w`.

**Affine coordinates.** The derivative of `e` at the origin can be taken complex linear for `J(x)`.
A Lipschitz graph in the chart `e` is also one in the affine chart tangent to it
(`HasStrictFDerivAt.exists_lipschitzOnWith_eventually_mem_iff`).

## Main results

* `TauCeti.IsCentredDiscFamily.exists_lipschitzOnWith_eventually_mem_iff`: near `x`, the set `Z` is
  the graph of a Lipschitz function in affine coordinates which are complex for `J(x)`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Complex Filter Function Metric Module Set Topology
open scoped ContDiff NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E → E →L[ℝ] E}
  {V : E × E → ℂ → E} {O : Set (E × E)} {ε : ℝ}

/-- A nonzero real-linear map `D : ℂ → E` which intertwines `i` with a complex structure `A` of a
real four-dimensional space extends to a complex coordinate system `ℂ × ℂ → E`. -/
private theorem exists_continuousLinearEquiv_prod_apply_zero_mk (hE : finrank ℝ E = 4)
    {A : E →L[ℝ] E} (hA : ∀ v, A (A v) = -v) {D : ℂ →L[ℝ] E} (h : D 1 + A (D I) = 0)
    (hD : D ≠ 0) : ∃ P : (ℂ × ℂ) ≃L[ℝ] E, (∀ p, A (P p) = P (I • p)) ∧ ∀ b, P (0, b) = D b := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  obtain ⟨n, Φ, hΦ⟩ := A.exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul
    (ContinuousLinearMap.ext hA)
  set F := EuclideanSpace ℂ (Fin n)
  have hΦI (x : F) : Φ (I • x) = A (Φ x) := by simpa using congr($hΦ x).symm
  have hI := (LinearMap.forall_apply_I_mul_eq_iff (D : ℂ →ₗ[ℝ] E) (A := (A : E →ₗ[ℝ] E)) hA).2 h
  have hDI : D I = A (D 1) := by simpa using hI 1
  -- In the frame `Φ` the map `D` is complex linear.
  set L : ℂ →ₗ[ℂ] F := LinearMap.toSpanSingleton ℂ F (Φ.symm (D 1))
  have hLb (b : ℂ) : L b = b • Φ.symm (D 1) := LinearMap.toSpanSingleton_apply ..
  have hL (b : ℂ) : Φ (L b) = D b := by
    have h₁ : L b = b.re • Φ.symm (D 1) + b.im • (I • Φ.symm (D 1)) := by
      rw [hLb]
      conv_lhs => rw [← re_add_im b, add_smul, mul_smul, coe_smul, coe_smul]
    have h₂ : b = b.re • (1 : ℂ) + b.im • I := by simp
    conv_rhs => rw [h₂, D.map_add, D.map_smul, D.map_smul, hDI]
    rw [h₁, Φ.map_add, Φ.map_smul, Φ.map_smul, hΦI, Φ.apply_symm_apply]
  have hLinj : Injective L := by
    have h0 : Φ.symm (D 1) ≠ 0 := fun h0 ↦ hD <| ContinuousLinearMap.ext fun b ↦ by
      rw [← hL, hLb, h0, smul_zero, map_zero, zero_apply]
    intro b b' hb
    rw [hLb, hLb] at hb
    exact smul_left_injective ℂ h0 hb
  have hF : finrank ℂ F = 2 := by
    have h4 : finrank ℝ F = 4 := Φ.toLinearEquiv.finrank_eq.trans hE
    rw [finrank_real_of_complex] at h4
    omega
  obtain ⟨ι, hι⟩ := L.exists_bijective_coprod_of_injective (N := ℂ) hLinj (by simp [hF])
  let e := ((LinearEquiv.ofBijective _ hι).restrictScalars ℝ).toContinuousLinearEquiv
  have he (p : ℂ × ℂ) : e p = ι p.1 + L p.2 := rfl
  refine ⟨e.trans Φ, fun p ↦ ?_, fun b ↦ ?_⟩
  · rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply, ← hΦI, he, he,
      Prod.smul_fst, Prod.smul_snd, ι.map_smul, L.map_smul, smul_add]
  · rw [ContinuousLinearEquiv.trans_apply, he, map_zero, zero_add, hL]

/-- The discs with direction `q.2` and centres on the plane `q.1 + ι w` form a map of `(w, z)`,
strictly differentiable at the origin. -/
private theorem IsCentredDiscFamily.hasStrictFDerivAt_slice (h : IsCentredDiscFamily J V O ε)
    {q : E × E} (hq : q ∈ O) (ι : ℂ →L[ℝ] E) :
    HasStrictFDerivAt (fun p : ℂ × ℂ ↦ V (q.1 + ι p.1, q.2) p.2)
      (ι.coprod (fderiv ℝ (V q) 0)) (0, 0) := by
  set b : ℂ × ℂ → (E × E) × ℂ := fun p ↦ ((q.1 + ι p.1, q.2), p.2)
  have hb : ContDiff ℝ 1 b := by fun_prop
  have hb0 : b (0, 0) = (q, 0) := by simp [b]
  set g : ℂ × ℂ → E := fun p ↦ V (q.1 + ι p.1, q.2) p.2
  have hnhds : O ×ˢ ball (0 : ℂ) ε ∈ 𝓝 (b (0, 0)) :=
    hb0 ▸ (h.isOpen.prod isOpen_ball).mem_nhds ⟨hq, mem_ball_self h.pos⟩
  have hgC : ContDiffAt ℝ 1 g (0, 0) :=
    ContDiffAt.comp (g := fun q : (E × E) × ℂ ↦ V q.1 q.2) (f := b) (0, 0)
      (h.contDiffOn.contDiffAt hnhds) hb.contDiffAt
  have hgd := hgC.differentiableAt one_ne_zero
  have hDι : fderiv ℝ (fun w ↦ g (w, 0)) 0 = ι := by
    have hc : ContinuousAt (fun w : ℂ ↦ b (w, 0)) 0 := by fun_prop
    have hslice : (fun w ↦ g (w, 0)) =ᶠ[𝓝 0] fun w ↦ q.1 + ι w := by
      filter_upwards [hc.preimage_mem_nhds hnhds] with w hw using h.apply_zero _ hw.1
    exact hslice.fderiv_eq.trans (ι.hasFDerivAt.const_add q.1).fderiv
  have hgV : (fun z ↦ g (0, z)) = V q := by simp [g]
  have hDg : fderiv ℝ g (0, 0) = ι.coprod (fderiv ℝ (V q) 0) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rw [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hgd, hDι, hgV,
      ContinuousLinearMap.coprod_apply]
  exact hDg ▸ hgC.hasStrictFDerivAt hgd.hasFDerivAt one_ne_zero

/-- A vector `X` near `ι a + D b`, with `a` much smaller than `b`, lies in the cone about the image
of `D`. -/
private theorem norm_sub_apply_le_of_norm_lt {ι D : ℂ →L[ℝ] E} {c : ℝ} {X : E}
    {a b : ℂ} (hX : ‖X - ι.coprod D (a, b)‖ ≤ c / 2 * ‖(a, b)‖)
    (hab : ‖a‖ < min 1 (c / (2 * (‖ι‖ + 1))) * ‖b‖) : ‖X - D b‖ ≤ c * ‖b‖ := by
  have hle : ‖a‖ ≤ ‖b‖ :=
    hab.le.trans (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _))
  have hιa : ‖ι a‖ ≤ c / 2 * ‖b‖ := by
    have h1 : ‖a‖ * (2 * (‖ι‖ + 1)) ≤ c * ‖b‖ := by
      have := hab.le.trans (mul_le_mul_of_nonneg_right (min_le_right 1 _) (norm_nonneg b))
      rwa [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    nlinarith [ι.le_opNorm a, norm_nonneg a]
  have hsplit : X - D b = (X - ι.coprod D (a, b)) + ι a := by
    simp only [ContinuousLinearMap.coprod_apply]
    abel
  rw [Prod.norm_mk, max_eq_right hle] at hX
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hX hιa).trans_eq ?_)
  ring

/-- Two points of `Z` in the foliated chart are separated in the base at least proportionally to
their distance in the leaves. -/
private theorem IsCentredDiscFamily.exists_pos_eventually_mul_norm_sub_le
    (h : IsCentredDiscFamily J V O ε) {q : E × E} (hq : q ∈ O) {Z : Set E} {R : ℝ} (hR : 0 < R)
    (hiso : ∀ᶠ q' in 𝓝 q, V q' 0 ∈ Z → ∀ z ∈ ball (0 : ℂ) R, V q' z ∈ Z → z = 0)
    {ι : ℂ →L[ℝ] E} {e : ℂ × ℂ → E} (he0 : e (0, 0) = q.1)
    (he : HasStrictFDerivAt e (ι.coprod (fderiv ℝ (V q) 0)) (0, 0)) :
    ∃ c > 0, ∃ η > 0, ∀ w ∈ ball (0 : ℂ) η, ∀ w' ∈ ball (0 : ℂ) η, ∀ z ∈ ball (0 : ℂ) η,
      ∀ z' ∈ ball (0 : ℂ) η, e (w, z) ∈ Z → e (w', z') ∈ Z → c * ‖z' - z‖ ≤ ‖w' - w‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (h.isOpen.mem_nhds hq) hiso)
  obtain ⟨c, hc, hcov⟩ := h.exists_apply_eq q hq r hr
  set D := fderiv ℝ (V q) 0
  have hec : ContinuousAt e (0, 0) := he.hasFDerivAt.continuousAt
  have ht : Tendsto (fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ (e p.1, p.2.2 - p.1.2)) (𝓝 ((0, 0), (0, 0)))
      (𝓝 (q.1, 0)) := by
    have h₁ : Tendsto (fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ e p.1) (𝓝 ((0, 0), (0, 0))) (𝓝 q.1) :=
      he0 ▸ hec.tendsto.comp (continuous_fst.tendsto _)
    have h₂ : Tendsto (fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ p.2.2 - p.1.2) (𝓝 ((0, 0), (0, 0))) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact h₁.prodMk_nhds h₂
  have hD : ∀ᶠ p : (ℂ × ℂ) × (ℂ × ℂ) in 𝓝 ((0, 0), (0, 0)),
      ‖e p.2 - e p.1 - ι.coprod D (p.2 - p.1)‖ ≤ c / 2 * ‖p.2 - p.1‖ :=
    (Continuous.tendsto' (f := Prod.swap) continuous_swap ((0, 0), (0, 0)) _ rfl).eventually
      (he.isLittleO.def (half_pos hc))
  have hnear : ∀ᶠ p : (ℂ × ℂ) × (ℂ × ℂ) in 𝓝 ((0, 0), (0, 0)),
      e p.1 ∈ ball q.1 r ∧ p.2.2 - p.1.2 ∈ ball (0 : ℂ) R :=
    ht.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_self hR⟩)
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff_ball.1
    ((ht.eventually hcov).and (hD.and hnear))
  refine ⟨min 1 (c / (2 * (‖ι‖ + 1))), by positivity, η, hη,
    fun w hw w' hw' z hz z' hz' hZ hZ' ↦ ?_⟩
  by_contra! hlt
  obtain ⟨hcov', hD', hx, hzR⟩ := hηball ((w, z), (w', z')) (by
    rw [← ball_prod_same, ← ball_prod_same]
    exact ⟨⟨hw, hz⟩, hw', hz'⟩)
  have hne : z' - z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, mul_zero] at hlt
    exact hlt.not_ge (norm_nonneg _)
  -- The vector between the two points lies in the cone about the tangent plane of the disc.
  have hX := norm_sub_apply_le_of_norm_lt hD' hlt
  obtain ⟨ξ, hξ, hξV⟩ := hcov' hne _ hX
  have hmem : (e (w, z), ξ) ∈ ball q r := by
    rw [← Prod.mk.eta (p := q), ← ball_prod_same]
    exact ⟨hx, hξ⟩
  refine hne ((hball hmem).2 ?_ _ hzR ?_)
  · rwa [h.apply_zero _ (hball hmem).1]
  · rwa [hξV, add_sub_cancel]

/-- **A set met once by the discs near `q` is a Lipschitz graph.** Let `V` be a centred disc family
for `J` in a four-dimensional space `E`, let `q = (x, ξ)` be one of its parameters, and suppose that
`J(x)² = -1`. Let `Z ⊆ E` contain `x`. Suppose that for some `R > 0` the discs `V q'` with `q'` near
`q` and centre in `Z` meet `Z` nowhere else on the disc of radius `R`, and that for every `ρ > 0`
the discs `V q'` with `q'` near `q` meet `Z` on the disc of radius `ρ`. Then `Z` is near `x` the
graph `{b = F a}` of a Lipschitz function `F`, with `F 0 = 0`, in affine coordinates
`(a, b) ↦ x + P (a, b)` which are complex for `J(x)`. -/
theorem IsCentredDiscFamily.exists_lipschitzOnWith_eventually_mem_iff
    (hE : finrank ℝ E = 4) (h : IsCentredDiscFamily J V O ε) {q : E × E} (hq : q ∈ O)
    (hJJ : ∀ v, J q.1 (J q.1 v) = -v) {Z : Set E} (hqZ : q.1 ∈ Z) {R : ℝ} (hR : 0 < R)
    (hiso : ∀ᶠ q' in 𝓝 q, V q' 0 ∈ Z → ∀ z ∈ ball (0 : ℂ) R, V q' z ∈ Z → z = 0)
    (hmeet : ∀ ρ > 0, ∀ᶠ q' in 𝓝 q, ∃ z ∈ ball (0 : ℂ) ρ, V q' z ∈ Z) :
    ∃ (P : (ℂ × ℂ) ≃L[ℝ] E) (F : ℂ → ℂ) (t : Set ℂ) (L : ℝ≥0),
      (∀ p, J q.1 (P p) = P (I • p)) ∧ t ∈ 𝓝 0 ∧ LipschitzOnWith L F t ∧ F 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), q.1 + P p ∈ Z ↔ p.2 = F p.1 := by
  have h0ε : (0 : ℂ) ∈ ball (0 : ℂ) ε := mem_ball_self h.pos
  have hCR := h.cauchyRiemann q hq 0 h0ε
  rw [h.apply_zero q hq] at hCR
  obtain ⟨P, hPI, hPD⟩ :=
    exists_continuousLinearEquiv_prod_apply_zero_mk hE hJJ hCR (h.fderiv_ne_zero q hq)
  -- The discs with the direction of `V q` and centres on the first coordinate plane.
  set ι : ℂ →L[ℝ] E := (P : ℂ × ℂ →L[ℝ] E) ∘L .inl ℝ ℂ ℂ
  set e : ℂ × ℂ → E := fun p ↦ V (q.1 + ι p.1, q.2) p.2
  have heD : HasStrictFDerivAt e (ι.coprod (fderiv ℝ (V q) 0)) (0, 0) :=
    h.hasStrictFDerivAt_slice hq ι
  have hP : ι.coprod (fderiv ℝ (V q) 0) = (P : ℂ × ℂ →L[ℝ] E) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rw [ContinuousLinearMap.coprod_apply, ← hPD]
    simp [ι, ← map_add]
  have he0 : e (0, 0) = q.1 := by simp [e, h.apply_zero q hq]
  obtain ⟨c, hc, ρ, hρ, hsep⟩ := h.exists_pos_eventually_mul_norm_sub_le hq hR hiso he0 heD
  have hb : Tendsto (fun w : ℂ ↦ (q.1 + ι w, q.2)) (𝓝 0) (𝓝 q) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hb.eventually (hmeet ρ hρ)).and (ball_mem_nhds (0 : ℂ) hρ))
  choose! g hg hgZ using fun w hw ↦ (hrball w hw).1
  have huniq (w) (hw : w ∈ ball (0 : ℂ) r) (z) (hz : z ∈ ball (0 : ℂ) ρ) (hzZ : e (w, z) ∈ Z) :
      z = g w := by
    have h := hsep w (hrball w hw).2 w (hrball w hw).2 _ (hg w hw) z hz (hgZ w hw) hzZ
    rw [sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h hc))
  have hglip : LipschitzOnWith c⁻¹.toNNReal g (ball 0 r) := by
    refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' ↦ ?_
    have h := hsep w' (hrball w' hw').2 w (hrball w hw).2 _ (hg w' hw') _ (hg w hw)
      (hgZ w' hw') (hgZ w hw)
    rwa [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), dist_eq_norm, dist_eq_norm, le_inv_mul_iff₀ hc]
  have hmem : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), e p ∈ Z ↔ p.2 = g p.1 := by
    filter_upwards [prod_mem_nhds (ball_mem_nhds (0 : ℂ) hr) (ball_mem_nhds (0 : ℂ) hρ)] with p hp
    exact ⟨huniq _ hp.1 _ hp.2, fun hp' ↦ by rw [← Prod.mk.eta (p := p), hp']; exact hgZ _ hp.1⟩
  obtain ⟨F, t, L, ht, hF, hF0, hFZ⟩ := (hP ▸ heD).exists_lipschitzOnWith_eventually_mem_iff
    (ball_mem_nhds 0 hr) hglip
    (huniq 0 (mem_ball_self hr) 0 (mem_ball_self hρ) (he0 ▸ hqZ)).symm hmem
  exact ⟨P, F, t, L, hPI, ht, hF, hF0, by rwa [← Prod.mk_zero_zero, he0] at hFZ⟩

end TauCeti
