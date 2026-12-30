/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.NormalDilationMap
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.FDeriv.Normal.FirstJet
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Topology.Instances.Real.SupremumRatio
import TauCeti.Topology.VectorBundle.Radius

/-!
# Changing the tube around a curve

Near an embedded curve `C`, Taubes reads fields in normal coordinates `(z, W) ∈ E × N` given by a
tubular map `F` with `F(z, 0) = z`, and dilates the normal directions:
`Φ_a(z, W) = F(z, a W)`. A second tube `F'` with the same zero section gives the coordinate change
`g = F'⁻¹ ∘ F`, a map defined near the zero section `E × {0}` that preserves it. In the dilated
coordinates the change is the conjugate of `g` by the normal dilation `δ_a(z, W) = (z, a W)`:

`(δ_a⁻¹ ∘ g ∘ δ_a)(z, W) = (g₁(z, a W), a⁻¹ g₂(z, a W))`

(`TauCeti.normalDilationMap g a`). As `a → 0` it converges, with its derivatives and uniformly on
compact sets, to the **normal linearization** of `g` along the zero section,

`g_N(z, W) = (g₁(z, 0), ∂_W g₂(z, 0) W)`

(`TauCeti.normalLinearizationMap g`), which is linear on each normal fibre. Two tubes are
**first-jet identical** along `C` when `g(z, 0) = (z, 0)` and `dg(z, 0) = id`; then `g_N` is the
identity, so the dilated coordinate changes converge to the identity. This is how statements
proved in one fixed tube (the foliation by pseudoholomorphic normal disks) transfer to any other
tube with the same first jet: in both the dilated coordinates agree up to an error that vanishes
as `a → 0`, while undilated the two normal coordinates of a point differ by `O(|ξ|²)` for `C²` tubes
and by `o(|ξ|)` for `C¹` tubes. In particular the largest normal distance from `C` of a set of
points shrinking to `C`, such as the zero set of a Seiberg–Witten section, is asymptotically the
same in both tubes.

The normal dilations and their convergence to the normal linearization are in
`TauCeti.Analysis.Calculus.IteratedFDeriv.NormalDilationMap`; this file specializes them to
changes of tube.

## Main results

* `TauCeti.tendstoUniformlyOn_iteratedFDeriv_normalDilationMap_of_isOpen_of_firstJet_eq_id`: the
  normal dilations of a first-jet identical change of tube converge to the identity in `Cⁱ`; with
  `i = 1`, this is rescaled `C¹` convergence to the identity. The uniform convergence of the
  dilations themselves is
  `TauCeti.tendstoUniformlyOn_normalDilationMap_of_isOpen_of_firstJet_eq_id`.
* `IsCompact.exists_pos_forall_norm_sub_le_mul_norm_sq`: a change of tube that is `C²` and first-jet
  identical over a compact set of base points satisfies `‖g(z, ξ) - (z, ξ)‖ ≤ C ‖ξ‖²` there.
* `IsCompact.exists_pos_forall_abs_norm_snd_sub_norm_le_mul`,
  `IsCompact.tendsto_sSup_norm_snd_div_sSup_norm_snd`: for a `C¹` change of tube, the normal
  distances `‖ξ‖` and `‖g₂(z, ξ)‖` of a point in the two tubes have ratio tending to one, uniformly;
  hence the largest normal distances of sets shrinking to the zero section have ratio tending to
  one.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *GR = SW: counting curves and connections*,
  J. Differential Geom. 52 (1999), 453–609.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace TauCeti

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N]
  [NormedSpace ℝ N] [CompleteSpace N] {g : E × N → E × N}

/-! ### First-jet identical tubes: rescaled convergence to the identity -/

/-- **First-jet identical tubes: rescaled `Cⁱ` convergence to the identity.** Let `g` be `Cⁿ` on
an open set `Ω`, with `i + 1 ≤ n`, and let `g(z, 0) = (z, 0)` and `dg(z, 0) (0, ξ) = (0, ξ)` where
`(z, 0)` lies in `Ω`; since `g` fixes the zero section near these points, this says that `g` has
the first jet of the identity there. Then the `i`-th derivatives of `δ_a⁻¹ ∘ g ∘ δ_a` converge to
those of the identity uniformly on every compact set `K` with `(z, 0) ∈ Ω` for `(z, W) ∈ K`, as
`a → 0`, `a ≠ 0`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_normalDilationMap_of_isOpen_of_firstJet_eq_id
    {Ω K : Set (E × N)} {n : WithTop ℕ∞} {i : ℕ} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ n g Ω)
    (hg₀ : ∀ z, (z, 0) ∈ Ω → g (z, 0) = (z, 0))
    (hg₁ : ∀ z, (z, 0) ∈ Ω → ∀ ξ, fderiv ℝ g (z, 0) (0, ξ) = (0, ξ))
    (hi : (i + 1 : WithTop ℕ∞) ≤ n) (hK : IsCompact K) (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    TendstoUniformlyOn (fun a ↦ iteratedFDeriv ℝ i (normalDilationMap g a))
      (iteratedFDeriv ℝ i id) (𝓝[≠] 0) K := by
  refine (tendstoUniformlyOn_iteratedFDeriv_normalDilationMap_of_isOpen hΩ hg
    (fun z hz ↦ by simp [hg₀ z hz]) hi hK hKΩ).congr_right fun p hp ↦ ?_
  -- Near `p`, the base points stay over `Ω`, where `g_N` is the identity.
  refine (EventuallyEq.iteratedFDeriv ℝ ?_ i).eq_of_nhds
  filter_upwards [(by fun_prop : Continuous fun q : E × N ↦ (q.1, (0 : N))).continuousAt
    |>.preimage_mem_nhds (hΩ.mem_nhds (hKΩ p hp))] with q hq
  exact normalLinearizationMap_eq_self (hg₀ q.1 hq) (hg₁ q.1 hq)

/-- **First-jet identical tubes: the normal dilations converge to the identity.** Let `g` be `C¹`
on an open set `Ω`, with `g(z, 0) = (z, 0)` and `dg(z, 0) (0, ξ) = (0, ξ)` where `(z, 0)` lies in
`Ω`. Then `δ_a⁻¹ ∘ g ∘ δ_a → id` uniformly on every compact set `K` with `(z, 0) ∈ Ω` for
`(z, W) ∈ K`, as `a → 0`, `a ≠ 0`. -/
theorem tendstoUniformlyOn_normalDilationMap_of_isOpen_of_firstJet_eq_id {Ω K : Set (E × N)}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 1 g Ω) (hg₀ : ∀ z, (z, 0) ∈ Ω → g (z, 0) = (z, 0))
    (hg₁ : ∀ z, (z, 0) ∈ Ω → ∀ ξ, fderiv ℝ g (z, 0) (0, ξ) = (0, ξ)) (hK : IsCompact K)
    (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    TendstoUniformlyOn (normalDilationMap g) id (𝓝[≠] 0) K :=
  (tendstoUniformlyOn_normalDilationMap_of_isOpen hΩ hg (fun z hz ↦ by simp [hg₀ z hz]) hK
    hKΩ).congr_right fun p hp ↦
      normalLinearizationMap_eq_self (hg₀ p.1 (hKΩ p hp)) (hg₁ p.1 (hKΩ p hp))

end TauCeti

/-! ### First-jet identical tubes differ quadratically -/

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N]
  [NormedSpace ℝ N] {g : E × N → E × N}

/-- **First-jet identical tubes differ quadratically.** Let `K` be a compact set of base points
such that `g` is `C²` at `(z, 0)` with `g(z, 0) = (z, 0)` and `dg(z, 0) (0, ξ) = (0, ξ)` for
`z ∈ K`. Then there are `r > 0` and `C` such that `‖g(z, ξ) - (z, ξ)‖ ≤ C ‖ξ‖²` for `z ∈ K`
and `‖ξ‖ ≤ r`. -/
theorem IsCompact.exists_pos_forall_norm_sub_le_mul_norm_sq {K : Set E} (hK : IsCompact K)
    (hg : ∀ z ∈ K, ContDiffAt ℝ 2 g (z, 0)) (hg₀ : ∀ z ∈ K, g (z, 0) = (z, 0))
    (hg₁ : ∀ z ∈ K, ∀ ξ, fderiv ℝ g (z, 0) (0, ξ) = (0, ξ)) :
    ∃ r > 0, ∃ C, ∀ z ∈ K, ∀ ξ : N, ‖ξ‖ ≤ r → ‖g (z, ξ) - (z, ξ)‖ ≤ C * ‖ξ‖ ^ 2 := by
  -- The normal slices `ξ ↦ g(z, ξ)` have a uniformly quadratic Taylor remainder at `ξ = 0`.
  obtain ⟨r, hr, C, hC⟩ := hK.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
    (F := fun z ξ ↦ g (z, ξ)) (x := fun _ ↦ (0 : N))
    (fun z hz ↦ by simpa only [Function.uncurry_def, Prod.mk.eta] using hg z hz) continuousOn_const
  refine ⟨r, hr, C, fun z hz ξ hξ ↦ ?_⟩
  -- The slice at `z` has derivative `ξ ↦ (0, ξ)` at `0`.
  have hd : fderiv ℝ (fun ξ ↦ g (z, ξ)) 0 ξ = (0, ξ) := by
    have h : HasFDerivAt (fun ξ ↦ g (z, ξ))
        (fderiv ℝ g (z, 0) ∘L ContinuousLinearMap.inr ℝ E N) 0 :=
      ((hg z hz).differentiableAt (by norm_num)).hasFDerivAt.comp (0 : N)
        (hasFDerivAt_prodMk_right z 0)
    rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hg₁ z hz]
  -- Since `g(z, 0) = (z, 0)`, the first-order remainder is `g(z, ξ) - (z, ξ)`.
  have hsub : g (z, ξ) - g (z, 0) - (0, ξ) = g (z, ξ) - (z, ξ) := by
    rw [hg₀ z hz, sub_sub, Prod.mk_add_mk, add_zero, zero_add]
  have hT : ‖g (z, ξ) - g (z, 0) - fderiv ℝ (fun ξ ↦ g (z, ξ)) 0 ξ‖ ≤
      C * max ‖ξ‖ 0 * ‖ξ‖ := by
    simpa only [zero_add, sub_zero, norm_zero] using hC z hz ξ 0 hξ (by simpa using hr.le)
  rwa [hd, hsub, max_eq_left (norm_nonneg ξ), mul_assoc, ← sq] at hT

/-- **Normal distances in first-jet identical tubes are asymptotic.** Let `K` be a compact set of
base points such that `g` is `C¹` at `(z, 0)` with `g(z, 0) = (z, 0)` and `dg(z, 0) (0, ξ) = (0, ξ)`
for `z ∈ K`. Then for every `ε > 0` there is `δ > 0` such that for `z ∈ K` and `‖ξ‖ < δ` the normal
coordinate of `g(z, ξ)` has norm within `ε ‖ξ‖` of `‖ξ‖`. -/
theorem IsCompact.exists_pos_forall_abs_norm_snd_sub_norm_le_mul {K : Set E} (hK : IsCompact K)
    (hg : ∀ z ∈ K, ContDiffAt ℝ 1 g (z, 0)) (hg₀ : ∀ z ∈ K, g (z, 0) = (z, 0))
    (hg₁ : ∀ z ∈ K, ∀ ξ, fderiv ℝ g (z, 0) (0, ξ) = (0, ξ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ ξ : N, ‖ξ‖ < δ → |‖(g (z, ξ)).2‖ - ‖ξ‖| ≤ ε * ‖ξ‖ := by
  suffices h : ∀ x ∈ K, ∃ r > 0, ∀ᶠ z in 𝓝 x, ∀ ξ : N, ‖ξ‖ ≤ r → z ∈ K →
      |‖(g (z, ξ)).2‖ - ‖ξ‖| ≤ ε * ‖ξ‖ by
    obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_le_of_eventually h
    exact ⟨δ, hδ, fun z hz ξ hξ ↦ h z hz ξ hξ.le hz⟩
  intro x hx
  -- Near `(x, 0)`, over `K`, the change of tube differs from the identity by at most `ε ‖ξ‖`.
  have ho := ((hg x hx).hasStrictFDerivAt_fderiv one_ne_zero).isLittleO_sub_snd
    (hasStrictFDerivAt_id _) (fun ξ ↦ by simpa using hg₁ x hx ξ)
    (l := 𝓝 (x, 0) ⊓ 𝓟 {p | p.1 ∈ K}) inf_le_left
    (eventually_inf_principal.2 (.of_forall fun p hp ↦ by simpa using hg₀ p.1 hp))
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (eventually_inf_principal.1 (ho.def hε))
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  refine ⟨r, hr, mem_of_superset hU fun z hz ξ hξ hzK ↦ ?_⟩
  exact ((abs_norm_sub_norm_le _ _).trans (norm_snd_le (g (z, ξ) - (z, ξ)))).trans
    (hUW (mk_mem_prod hz (hrW (by simpa using hξ))) hzK)

/-- **The largest normal distances in first-jet identical tubes have ratio tending to one.** Under
the hypotheses of `IsCompact.exists_pos_forall_abs_norm_snd_sub_norm_le_mul`, let `S i` be sets of
points over `K` whose largest normal distance `a i = sup_{(z, ξ) ∈ S i} ‖ξ‖` is eventually positive
and tends to zero. Then the largest normal distance of `g (S i)` divided by `a i` tends to one. -/
theorem IsCompact.tendsto_sSup_norm_snd_div_sSup_norm_snd {K : Set E} (hK : IsCompact K)
    (hg : ∀ z ∈ K, ContDiffAt ℝ 1 g (z, 0)) (hg₀ : ∀ z ∈ K, g (z, 0) = (z, 0))
    (hg₁ : ∀ z ∈ K, ∀ ξ, fderiv ℝ g (z, 0) (0, ξ) = (0, ξ)) {ι : Type*} {l : Filter ι}
    {S : ι → Set (E × N)} (hSK : ∀ i, ∀ p ∈ S i, p.1 ∈ K)
    (hS : Tendsto (fun i ↦ sSup ((fun p ↦ ‖p.2‖) '' S i)) l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < sSup ((fun p ↦ ‖p.2‖) '' S i)) :
    Tendsto (fun i ↦ sSup ((fun p ↦ ‖(g p).2‖) '' S i) / sSup ((fun p ↦ ‖p.2‖) '' S i)) l
      (𝓝 1) := by
  refine TauCeti.tendsto_sSup_image_div_sSup_image (fun ε hε ↦ ?_) hS hpos
  obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_abs_norm_snd_sub_norm_le_mul hg hg₀ hg₁ hε
  exact ⟨δ, hδ, fun i p hp ↦ h p.1 (hSK i p hp) p.2⟩
