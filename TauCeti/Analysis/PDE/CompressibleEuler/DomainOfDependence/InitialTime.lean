/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic
public import TauCeti.Analysis.PDE.HalfSpaceDomain
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Past-inextendible causal curves reach the initial time

Let `κ = (c, v)` be a continuous sound-cone field with `c > 0` on a half-space domain
`D ⊆ [t₀, ∞) × E`. Every point of `D` after the time `t₀` is the end of a straight causal segment,
so past-inextendible causal curves in `D` reach the time `t₀` if they stay in a complete subset of
`D` on which `‖v‖ + c` is bounded. On slabs this describes domains of dependence by acoustical
functions.

The main results are:

* `TauCeti.CompressibleEuler.IsPastInextendible.left_mem_of_isComplete`: let `(c, v)` be a
  continuous cone field with `c > 0` on a half-space domain `D ⊆ [t₀, ∞) × E`. Then a
  past-inextendible causal curve in `D` which stays in a complete subset of `D`, for example a
  compact one, on which `‖v‖ + c` is bounded reaches the time `t₀`;
* `TauCeti.CompressibleEuler.IsPastInextendible.left_mem_of_slab`: let `E` be a Banach space
  and `(c, v)` a continuous cone field with `c > 0` on a slab `[t₀, t₁) × E`, with `c` and `‖v‖`
  bounded on every closed subslab `[t₀, t₂] × E`. Then past-inextendible causal curves in the slab
  reach the time `t₀`;
* `TauCeti.CompressibleEuler.futureDomainOfDependence_eq_setOf_neg` and
  `TauCeti.CompressibleEuler.characteristicBoundary_setOf_neg`: the eikonal description of a
  domain of dependence. Let `E` be finite-dimensional, `(c, v)` a `C¹` cone field with `c > 0` on
  a slab `[t₀, t₁) × E`, with `c` and `‖v‖` bounded on every closed subslab `[t₀, t₂] × E`, and `u`
  a `C²` acoustical function of this field on the slab. Then the domain of dependence of
  `{t₀} × {u(t₀, ·) < 0}` is `{u < 0}`, and its characteristic boundary within `{t < t₁}` is the
  front `{u = 0}` in `{t₀ < t < t₁}`.

## References

* Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*, Surveys of
  Modern Mathematics 9, 2014 (arXiv:1212.2867): acoustical functions (§2.1) and the domains of
  dependence of initial data for the compressible Euler equations.
* Ettore Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019), Definition 3.1:
  the future domain of dependence.
* Tian-Wen Luo and Pin Yu, *On the stability of multi-dimensional rarefaction waves II: existence
  of solutions and applications to the Riemann problem* (arXiv:2305.06308): the domain of
  dependence `𝒟₀` of the right state of a rarefaction wave and its characteristic boundary `C₀`.
-/

public section

open Set Filter Topology

namespace TauCeti.CompressibleEuler

section InitialTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D S : Set (ℝ × E)} {p : ℝ × E} {J : Set ℝ} {x : ℝ → E} {t₀ t₁ : ℝ}

/-- **Past-inextendible causal curves reach the initial time.** Let `κ = (c, v)` be a continuous
cone field with `c > 0` on a half-space domain `D ⊆ [t₀, ∞) × E`. A past-inextendible past causal
curve in `D` which stays in a complete subset of `D`, for example a compact one, and along which
`‖v‖ + c` is bounded is defined at the time `t₀`. -/
theorem IsPastInextendible.left_mem_of_isComplete (hD : IsHalfSpaceDomain t₀ D)
    (hκ : ContinuousOn κ D) (hc : ∀ q ∈ D, 0 < (κ q).1) (hx : IsPastCausalCurve κ D p J x)
    (hinext : IsPastInextendible κ D p J x) {C : Set (ℝ × E)} (hC : IsComplete C) (hCD : C ⊆ D)
    (hxC : ∀ t ∈ J, (t, x t) ∈ C) {M : ℝ}
    (hM : ∀ t ∈ J, ‖(κ (t, x t)).2‖ + (κ (t, x t)).1 ≤ M) : t₀ ∈ J := by
  -- Straight segments with velocity `v` continue causal curves into the past.
  refine hinext.left_mem_of_forall_exists hD.subset (fun q hq hqt ↦ ?_) hx hC hCD hxC hM
  obtain ⟨δ, hδ, h⟩ := exists_isPastCausalCurve_add_smul
    (mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hq hqt)) (hκ q hq) (u := (κ q).2)
    (by simpa using hc q hq)
  exact ⟨q.1 - δ, by linarith, _, h⟩

/-- **A criterion for dependence on the initial slice.** Let `κ = (c, v)` be a continuous cone field
with `c > 0` on a half-space domain `D ⊆ [t₀, ∞) × E`. If all past causal curves in `D` ending at
`p` stay in one complete subset of `D` on which `‖v‖ + c` is bounded, then `p` lies in the domain of
dependence of every set containing the initial slice of `D`. -/
theorem mem_futureDomainOfDependence_of_isComplete (hD : IsHalfSpaceDomain t₀ D)
    (hκ : ContinuousOn κ D) (hc : ∀ q ∈ D, 0 < (κ q).1) (hp : p ∈ D) {C : Set (ℝ × E)}
    (hC : IsComplete C) (hCD : C ⊆ D) {M : ℝ} (hM : ∀ q ∈ C, ‖(κ q).2‖ + (κ q).1 ≤ M)
    (h : ∀ ⦃J : Set ℝ⦄ ⦃x : ℝ → E⦄, IsPastCausalCurve κ D p J x → ∀ t ∈ J, (t, x t) ∈ C)
    (hS : D ∩ {t₀} ×ˢ univ ⊆ S) : p ∈ futureDomainOfDependence κ D S := by
  refine mem_futureDomainOfDependence.2 ⟨hp, fun J x hx hinext ↦ ?_⟩
  have ht₀ := hinext.left_mem_of_isComplete hD hκ hc hx hC hCD (h hx) fun t ht ↦ hM _ (h hx t ht)
  exact ⟨t₀, ht₀, hS ⟨hx.mem t₀ ht₀, rfl, mem_univ _⟩⟩

/-- **Past-inextendible causal curves on a slab reach the initial time.** Let `κ = (c, v)` be a
continuous cone field with `c > 0` on the slab `[t₀, t₁) × E` over a Banach space `E`, with `c` and
`‖v‖` bounded on `[t₀, t₂] × E` for every `t₂ < t₁`. Then every past-inextendible past causal curve
in the slab is defined at the time `t₀`. -/
theorem IsPastInextendible.left_mem_of_slab [CompleteSpace E]
    (hκ : ContinuousOn κ (Ico t₀ t₁ ×ˢ univ))
    (hc : ∀ q ∈ Ico t₀ t₁ ×ˢ (univ : Set E), 0 < (κ q).1)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), (κ q).1 ≤ M ∧ ‖(κ q).2‖ ≤ M)
    (hx : IsPastCausalCurve κ (Ico t₀ t₁ ×ˢ univ) p J x)
    (hinext : IsPastInextendible κ (Ico t₀ t₁ ×ˢ univ) p J x) : t₀ ∈ J := by
  have hp₁ : p.1 < t₁ := (hx.mem _ hx.isGreatest.1).1.2
  have hC (t : ℝ) (ht : t ∈ J) : (t, x t) ∈ Icc t₀ p.1 ×ˢ (univ : Set E) :=
    ⟨⟨(hx.mem t ht).1.1, hx.isGreatest.2 ht⟩, mem_univ _⟩
  obtain ⟨M, hM⟩ := hbdd p.1 hp₁
  exact hinext.left_mem_of_isComplete (isHalfSpaceDomain_Ico_prod_univ t₀ t₁) hκ hc hx
    (isClosed_Icc.prod isClosed_univ).isComplete
    (prod_mono (Icc_subset_Ico_right hp₁) (subset_univ _)) hC (M := M + M)
    fun t ht ↦ add_le_add (hM _ (hC t ht)).2 (hM _ (hC t ht)).1

end InitialTime

/-! ### The eikonal description of a domain of dependence on a slab -/

section Eikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t₀ t₁ : ℝ}
  {u : ℝ × E → ℝ}

/-- **The domain of dependence of a sublevel set of initial values.** Let `(c, v)` be a `C¹` field
with `c > 0` on the slab `[t₀, t₁) × E`, with `c` and `‖v‖` bounded on `[t₀, t₂] × E` for every
`t₂ < t₁`, and `u` a `C²` acoustical function of this field on the slab. The future domain of
dependence of `{t₀} × {u(t₀, ·) < 0}` in the slab is `{u < 0}`. -/
theorem futureDomainOfDependence_eq_setOf_neg [FiniteDimensional ℝ E] {c : ℝ × E → ℝ}
    {v : ℝ × E → E} (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u)
    (hu₂ : ContDiffOn ℝ 2 u (Ico t₀ t₁ ×ˢ univ)) (hc : ContDiffOn ℝ 1 c (Ico t₀ t₁ ×ˢ univ))
    (hv : ContDiffOn ℝ 1 v (Ico t₀ t₁ ×ˢ univ)) (hc₀ : ∀ q ∈ Ico t₀ t₁ ×ˢ univ, 0 < c q)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), c q ≤ M ∧ ‖v q‖ ≤ M) :
    futureDomainOfDependence (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ)
      ({t₀} ×ˢ {y | u (t₀, y) < 0}) = {p ∈ Ico t₀ t₁ ×ˢ univ | u p < 0} := by
  have hD : UniqueDiffOn ℝ (Ico t₀ t₁ ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Ico t₀ t₁).prod uniqueDiffOn_univ
  ext p
  rw [mem_futureDomainOfDependence]
  refine ⟨fun ⟨hp, h⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hup⟩ ↦ ⟨hp, fun J x hx hinext ↦ ?_⟩⟩
  · -- From a point with `u ≥ 0` the null curve of constant `u` ends outside the set.
    obtain ⟨x, x', hxp, hx⟩ := hu.exists_null_curve_of_mem_slab hu₂ hc hv (fun q hq ↦ (hc₀ q hq).le)
      hbdd hp
    have hxD (t : ℝ) (ht : t ∈ Icc t₀ p.1) : (t, x t) ∈ Ico t₀ t₁ ×ˢ (univ : Set E) :=
      ⟨⟨ht.1, ht.2.trans_lt hp.1.2⟩, mem_univ _⟩
    obtain ⟨M, hM⟩ := hbdd p.1 hp.1.2
    have hLip : LipschitzOnWith (2 * M).toNNReal x (Icc t₀ p.1) := by
      refine (convex_Icc t₀ p.1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t ht ↦ (hx t ht).1) fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      have h1 := hM (t, x t) ⟨ht, mem_univ _⟩
      have h2 := norm_le_insert' (x' t) (v (t, x t))
      rw [(hx t ht).2.1] at h2
      exact (by linarith : ‖x' t‖ ≤ 2 * M).trans (Real.le_coe_toNNReal _)
    obtain ⟨t, ht, hts, hut⟩ := h _ x (isPastCausalCurve_Icc hp.1.1 hxD hLip.locallyLipschitzOn
      (fun t ht ↦ ⟨x' t, (hx t ht).1, (hx t ht).2.1.le⟩) hxp)
      (isPastInextendible_Icc fun q hq ↦ hq.1.1)
    obtain rfl : t = t₀ := hts
    exact (hx t ht).2.2 ▸ hut
  · -- Along a causal curve into the past `u` does not increase.
    have := FiniteDimensional.completeSpace ℝ E
    have hmem := hinext.left_mem_of_slab (hc.continuousOn.prodMk hv.continuousOn) hc₀ hbdd hx
    refine ⟨t₀, hmem, rfl, ?_⟩
    have := hx.monotoneOn hu hD hmem hx.isGreatest.1 (hx.isGreatest.2 hmem)
    simp only [hx.apply_fst] at this
    exact this.trans_lt hup

/-- **The characteristic boundary of a sublevel set of an acoustical function.** For an acoustical
function `u` on the slab `[t₀, t₁) × E`, the characteristic boundary of `{u < 0}` within
`{t < t₁}` is the front `{u = 0}` within `{t₀ < t < t₁}`. -/
theorem characteristicBoundary_setOf_neg {κ : ℝ × E → ℝ × E}
    (hu : IsAcousticalFunction κ (Ico t₀ t₁ ×ˢ univ) u) :
    characteristicBoundary t₀ {p ∈ Ico t₀ t₁ ×ˢ univ | u p < 0} ∩ {p | p.1 < t₁} =
      {p ∈ Ioo t₀ t₁ ×ˢ univ | u p = 0} := by
  ext p
  rw [mem_inter_iff, mem_characteristicBoundary]
  have hopen (hp : p ∈ Ioo t₀ t₁ ×ˢ univ) : Ico t₀ t₁ ×ˢ (univ : Set E) ∈ 𝓝 p :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) (prod_mono_left Ioo_subset_Ico_self)
  have hcont (hp : p ∈ Ioo t₀ t₁ ×ˢ univ) : ContinuousAt u p :=
    hu.contDiffOn.continuousOn.continuousAt (hopen hp)
  constructor
  · rintro ⟨⟨hfr, h0⟩, h1⟩
    have hp : p ∈ Ioo t₀ t₁ ×ˢ (univ : Set E) := ⟨⟨h0, h1⟩, mem_univ _⟩
    refine ⟨hp, le_antisymm ?_ (not_lt.1 fun hneg ↦ hfr.2 ?_)⟩
    · refine not_lt.1 fun hpos ↦ ?_
      obtain ⟨q, hq, hq'⟩ := (mem_closure_iff_frequently.1 hfr.1).and_eventually
        ((hcont hp).eventually (lt_mem_nhds hpos)) |>.exists
      exact hq.2.not_gt hq'
    · refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [hopen hp, (hcont hp).eventually (gt_mem_nhds hneg)] with q h1 h2
      exact ⟨h1, h2⟩
  · rintro ⟨hp, h0⟩
    refine ⟨⟨⟨?_, fun hint ↦ (interior_subset hint).2.ne h0⟩, hp.1.1⟩, hp.1.2⟩
    by_contra hcl
    -- Otherwise `u` has a local minimum at `p`, where its spatial differential is not zero.
    have hmin : IsLocalMin u p := by
      filter_upwards [hopen hp, isClosed_closure.isOpen_compl.mem_nhds hcl] with q h1 h2
      exact h0.trans_le (not_lt.1 fun h ↦ h2 (subset_closure ⟨h1, h⟩))
    refine hu.fderivWithin_comp_inr_ne_zero p ⟨Ioo_subset_Ico_self hp.1, mem_univ _⟩ ?_
    rw [fderivWithin_of_mem_nhds (hopen hp), hmin.fderiv_eq_zero, ContinuousLinearMap.zero_comp]

end Eikonal

end TauCeti.CompressibleEuler
