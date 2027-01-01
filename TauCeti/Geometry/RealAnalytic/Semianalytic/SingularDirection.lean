/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.SingularDirection
public import TauCeti.Geometry.RealAnalytic.Semianalytic.CommonZeros
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Calculus.FDeriv.RankDrop
import TauCeti.Geometry.Manifold.Sard.Meagre
import TauCeti.Geometry.RealAnalytic.Semianalytic.Decomposition
import TauCeti.Topology.Baire.Lindelof

/-!
# Singular directions: finite jets and meagreness

The incidence set in Łojasiewicz, *Triangulation of semi-analytic sets* (1964), §2, Lemma 3,
consists of the pairs `(x, v)` for which the restriction of `f` to the line `x + ξ • v`
vanishes near `ξ = 0`. Near any such pair, and also off the incidence set, there is a uniform
finite bound on the orders of the directional derivatives needed to test this condition.
The zeroth derivative is included. This holds over both `ℝ` and `ℂ`, so it applies also on a
complex neighbourhood for a holomorphic extension of `f`.

For a real analytic map the incidence set is therefore semianalytic at every pair based at a
point of analyticity. This allows local normal decomposition before projecting to directions.

Doing so proves Łojasiewicz's Lemma 3: if `f` is analytic on a preconnected set `G` and not
identically zero there, the directions singular for `f` at some point of `G` form a meagre subset
of `E` (`AnalyticOnNhd.isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero`). Locally the
incidence set is a finite union of analytic submanifolds, which countably many charts
parametrize. Along such a parametrization `y ↦ (a y, b y)` the function `f` vanishes on the swept
set `{a y + t • b y}` for small `t`, so the swept map has rank less than `dim E`. By the pencil
rank estimate behind Łojasiewicz's Lemma 2 (`HasFDerivAt.finrank_range_le_of_infinite`), so does
the direction map `b`, whose image is meagre
by Sard's theorem (Łojasiewicz's Lemma 1, `TauCeti.isMeagre_image_of_not_isRegularPoint`).
Lemma 4 follows by countable union: for countably many such functions the singular directions
still form a meagre set, and the directions nonsingular for all of them are dense
(`TauCeti.isMeagre_iUnion_setOf_exists_eventually_apply_add_smul_eq_zero`,
`TauCeti.dense_setOf_forall_forall_mem_not_eventually_apply_add_smul_eq_zero`).

Directions are represented by vectors. The set of singular vectors is invariant under
multiplication by nonzero scalars, so it is the cone over the singular directions in the space of
lines through the origin.

## Main results

* `AnalyticAt.semianalyticAt_setOf_eventually_apply_add_smul_eq_zero`: the incidence set is
  semianalytic at every pair based at a point of analyticity.
* `AnalyticOnNhd.isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero`: Łojasiewicz's
  Lemma 3, the singular directions of an analytic function not identically zero on a preconnected
  set are meagre.
* `TauCeti.isMeagre_iUnion_setOf_exists_eventually_apply_add_smul_eq_zero`,
  `TauCeti.dense_setOf_forall_forall_mem_not_eventually_apply_add_smul_eq_zero`: Łojasiewicz's
  Lemma 4, for countable families.

## References

* S. Łojasiewicz, *Triangulation of semi-analytic sets*, Annali della Scuola Normale Superiore di
  Pisa (3) 18 (1964), 449–474, §2, Lemmas 1–4.
-/

public section

open Filter Set Topology TauCeti

namespace AnalyticAt

/-- On a neighbourhood in the space of pairs of points and directions, vanishing on a line
as a germ is detected by the directional derivatives up to one fixed order. -/
theorem exists_eventually_apply_add_smul_eq_zero_iff_forall_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) (v : E) :
    ∃ N : ℕ, ∀ᶠ q : E × E in 𝓝 (x, v), (∀ᶠ ξ in 𝓝 (0 : 𝕜), f (q.1 + ξ • q.2) = 0) ↔
      ∀ n ≤ N, iteratedFDeriv 𝕜 n f q.1 (fun _ ↦ q.2) = 0 := by
  obtain ⟨U, hU, h⟩ := hf.exists_mem_nhds_analyticOnNhd
  have hV : U ×ˢ (univ : Set E) ∈ 𝓝 (x, v) := prod_mem_nhds hU univ_mem
  obtain ⟨I, hI, he⟩ := exists_finite_forall_eq_zero_iff_of_analyticOnNhd hV
    h.iteratedFDeriv_apply_diag
  obtain ⟨N, hN⟩ := hI.bddAbove
  refine ⟨N, ?_⟩
  filter_upwards [hV, he] with q hq hq'
  rw [(h q.1 hq.1).eventually_apply_add_smul_eq_zero_iff]
  exact ⟨fun ha n _ ↦ ha n, fun ha ↦ hq'.mpr fun n hn ↦ ha n (hN hn)⟩

/-- The incidence set of singular directions of a real analytic map is semianalytic locally
in the pair of base point and direction. -/
theorem semianalyticAt_setOf_eventually_apply_add_smul_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt ℝ f x) (v : E) :
    SemianalyticAt {q : E × E | ∀ᶠ ξ in 𝓝 (0 : ℝ), f (q.1 + ξ • q.2) = 0} (x, v) := by
  obtain ⟨U, hU, h⟩ := hf.exists_mem_nhds_analyticOnNhd
  have hV : U ×ˢ (univ : Set E) ∈ 𝓝 (x, v) := prod_mem_nhds hU univ_mem
  apply (semianalyticAt_setOf_forall_eq_zero hV h.iteratedFDeriv_apply_diag).congr
  filter_upwards [hV] with q hq
  exact (h q.1 hq.1).eventually_apply_add_smul_eq_zero_iff.symm

end AnalyticAt

/-! ### Meagreness of the singular directions -/

section Meagre

open Module
open scoped Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {G : Set E}

namespace TauCeti

/-- If `f` is analytic on a preconnected set `G` and not identically zero there, then a map `Ψ`
with strict derivative `Ψ'` at `q`, sending `q` into `G`, along which `f` vanishes near `q`, has
rank less than `finrank ℝ E` at `q`: otherwise `Ψ` would be open at `q`, and `f` would vanish on a
neighbourhood of a point of `G`. -/
private theorem finrank_range_lt_of_comp_eventuallyEq_zero {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [CompleteSpace Q] (hf : AnalyticOnNhd ℝ f G) (hG : IsPreconnected G)
    (hne : ∃ x ∈ G, f x ≠ 0) {Ψ : Q → E} {Ψ' : Q →L[ℝ] E} {q : Q} (hΨ : HasStrictFDerivAt Ψ Ψ' q)
    (hq : Ψ q ∈ G) (h0 : f ∘ Ψ =ᶠ[𝓝 q] 0) :
    finrank ℝ (LinearMap.range (Ψ' : Q →ₗ[ℝ] E)) < finrank ℝ E := by
  refine lt_of_le_of_ne (Submodule.finrank_le _) fun heq ↦ ?_
  have hsurj : LinearMap.range (Ψ' : Q →ₗ[ℝ] E) = ⊤ := Submodule.eq_top_of_finrank_eq heq
  have hmap := hΨ.map_nhds_eq_of_surj (by simpa using hsurj)
  have hf0 : f =ᶠ[𝓝 (Ψ q)] 0 := by
    rw [← hmap]
    exact Filter.eventually_map.2 h0
  obtain ⟨x, hx, hfx⟩ := hne
  exact hfx (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hG hq hf0 hx)

/-- **The rank drop along a family of singular directions.** Let `f` be analytic on an open
preconnected set `G` and not identically zero there, and let `a` and `b` be analytic at `y₀`,
with `a y₀ ∈ G`. If for every `y` near `y₀` the direction `b y` is singular for `f` at `a y`, then
the derivative of `b` at `y₀` has rank less than `finrank ℝ E`.

Near `(y₀, 0)` the function `f` vanishes along the swept map `(y, t) ↦ a y + t • b y`, by the
identity theorem on the segments `t ↦ a y + t • b y`. So the swept map is nowhere of full rank
there, and the rank bound passes to `b` (`HasFDerivAt.finrank_range_le_of_infinite`). -/
private theorem finrank_range_fderiv_lt_of_eventually_apply_add_smul_eq_zero
    [CompleteSpace F] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (hf : AnalyticOnNhd ℝ f G) (hGo : IsOpen G) (hG : IsPreconnected G)
    (hne : ∃ x ∈ G, f x ≠ 0) {a b : P → E} {y₀ : P} (ha : AnalyticAt ℝ a y₀)
    (hb : AnalyticAt ℝ b y₀) (hy₀ : a y₀ ∈ G)
    (h : ∀ᶠ y in 𝓝 y₀, ∀ᶠ ξ in 𝓝 (0 : ℝ), f (a y + ξ • b y) = 0) :
    finrank ℝ (LinearMap.range (fderiv ℝ b y₀ : P →ₗ[ℝ] E)) < finrank ℝ E := by
  set Ψ : P × ℝ → E := fun q ↦ a q.1 + q.2 • b q.1
  have hΨa (y : P) (t : ℝ) (hay : AnalyticAt ℝ a y) (hby : AnalyticAt ℝ b y) :
      AnalyticAt ℝ Ψ (y, t) :=
    (hay.comp analyticAt_fst).add (analyticAt_snd.smul (hby.comp analyticAt_fst))
  -- A product ball around `(y₀, 0)` on which `f ∘ Ψ` is analytic, `Ψ` lands in `G`, and the
  -- directions `b y` are singular at `a y`.
  have hS : ∀ᶠ q in 𝓝 (y₀, (0 : ℝ)), AnalyticAt ℝ (f ∘ Ψ) q ∧ Ψ q ∈ G ∧
      ∀ᶠ ξ in 𝓝 (0 : ℝ), f (a q.1 + ξ • b q.1) = 0 := by
    have hΨ₀ : Ψ (y₀, 0) = a y₀ := by simp [Ψ]
    have hΨc : ContinuousAt Ψ (y₀, 0) := (hΨa y₀ 0 ha hb).continuousAt
    refine ((hf _ (hΨ₀ ▸ hy₀)).comp (hΨa y₀ 0 ha hb)).eventually_analyticAt.and
      ((hΨc.eventually_mem (hGo.mem_nhds (hΨ₀ ▸ hy₀))).and ?_)
    exact (continuousAt_fst (p := (y₀, (0 : ℝ)))).eventually h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hS
  rw [← ball_prod_same] at hball
  -- On the segments `t ↦ a y + t • b y` with `|t| < r`, the function `f` vanishes identically.
  have hzero (y : P) (hy : y ∈ Metric.ball y₀ r) : EqOn (fun t ↦ f (Ψ (y, t))) 0
      (Metric.ball 0 r) := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (fun t ht ↦ ?_)
      (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr) ?_
    · exact (hball ⟨hy, ht⟩).1.comp₂ analyticAt_const analyticAt_id
    · exact (hball (a := (y, 0)) ⟨hy, Metric.mem_ball_self hr⟩).2.2
  -- Hence `Ψ` has rank less than `finrank ℝ E` at `(y₀, t)` for every `|t| < r`.
  have hrank (t : ℝ) (ht : t ∈ Metric.ball 0 r) :
      finrank ℝ (LinearMap.range (fderiv ℝ Ψ (y₀, t) : P × ℝ →ₗ[ℝ] E)) < finrank ℝ E := by
    have hopen : Metric.ball y₀ r ×ˢ Metric.ball 0 r ∈ 𝓝 (y₀, t) :=
      (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨Metric.mem_ball_self hr, ht⟩
    refine finrank_range_lt_of_comp_eventuallyEq_zero hf hG hne (hΨa y₀ t ha hb).hasStrictFDerivAt
      (hball ⟨Metric.mem_ball_self hr, ht⟩).2.1 ?_
    filter_upwards [hopen] with q hq
    exact hzero q.1 hq.1 hq.2
  have hE : 0 < finrank ℝ E := (Nat.zero_le _).trans_lt (hrank 0 (Metric.mem_ball_self hr))
  have hle := HasFDerivAt.finrank_range_le_of_infinite hb.differentiableAt.hasFDerivAt
    ha.differentiableAt.hasFDerivAt (p := finrank ℝ E - 1) <| by
      refine (Set.Ioo_infinite (neg_lt_self hr)).mono fun t ht ↦ ?_
      have := hrank t (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
      exact Nat.le_sub_one_of_lt this
  omega

/-- Let `f` be analytic on an open preconnected set `G` and not identically zero there, and let
`C ⊆ ℝᴺ` be an analytic submanifold that a continuous linear map `L : ℝᴺ → E × E` sends into the
incidence set of pairs `(x, v)` with `x ∈ G` and `v` singular for `f` at `x`. Then the directions
`(L z).2`, `z ∈ C`, form a meagre set. In a chart of `C` the direction map has rank less than
`finrank ℝ E`, so Sard's theorem applies to it. -/
private theorem isMeagre_image_snd_of_isAnalyticSubmanifold [CompleteSpace F]
    (hf : AnalyticOnNhd ℝ f G) (hGo : IsOpen G) (hG : IsPreconnected G)
    (hne : ∃ x ∈ G, f x ≠ 0) {N d : ℕ} {C : Set (Fin N → ℝ)} (hC : IsAnalyticSubmanifold d C)
    (L : (Fin N → ℝ) →L[ℝ] E × E)
    (hCZ : ∀ z ∈ C, (L z).1 ∈ G ∧ ∀ᶠ ξ in 𝓝 (0 : ℝ), f ((L z).1 + ξ • (L z).2) = 0) :
    IsMeagre ((fun z ↦ (L z).2) '' C) := by
  rw [← inter_self C]
  refine (HereditarilyLindelofSpace.isLindelof C).isMeagre_image_inter_of_forall_exists_mem_nhds
    fun x hx ↦ ?_
  obtain ⟨e, hxe, he⟩ := hC.exists_isAnalyticChart x hx
  refine ⟨e.source, e.open_source.mem_nhds hxe, ?_⟩
  -- The chart parametrizes `e.source ∩ C` by `φ u = e.symm (u, 0)` on the open set `V`.
  set V : Set (Fin d → ℝ) := firstCoords ℝ d N ⁻¹' e.target with hV
  set φ : (Fin d → ℝ) → Fin N → ℝ := fun u ↦ e.symm (firstCoords ℝ d N u) with hφ
  have hVo : IsOpen V := e.open_target.preimage (firstCoords ℝ d N).continuous
  have hφC (u : Fin d → ℝ) (hu : u ∈ V) : φ u ∈ C :=
    (he.mem_iff (e.map_target hu)).2 fun i hi ↦ by
      rw [e.right_inv hu]
      exact firstCoords_apply_of_le u hi
  have hφa (u : Fin d → ℝ) (hu : u ∈ V) : AnalyticAt ℝ (fun u ↦ L (φ u)) u :=
    (L.analyticAt _).comp ((he.analyticOnNhd_symm _ hu).comp ((firstCoords ℝ d N).analyticAt u))
  have hsub : (fun z ↦ (L z).2) '' (e.source ∩ C) ⊆ (fun u ↦ (L (φ u)).2) '' V := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨firstCoords ℝ N d (e z), ?_, ?_⟩
    · rw [hV, mem_preimage, he.firstCoords_firstCoords_apply hz.1 hz.2]
      exact e.map_source hz.1
    · simp only [hφ, he.symm_firstCoords_firstCoords_apply hz.1 hz.2]
  refine IsMeagre.mono hsub ?_
  have : LindelofSpace V := isLindelof_iff_lindelofSpace.1 (HereditarilyLindelofSpace.isLindelof V)
  refine isMeagre_image_of_not_isRegularPoint (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, E))
    (fun u hu ↦ (analyticAt_snd.comp (hφa u hu)).contDiffAt.contMDiffAt) fun u hu hreg ↦ ?_
  rw [isRegularPoint_iff_surjective_fderiv] at hreg
  have hlt := finrank_range_fderiv_lt_of_eventually_apply_add_smul_eq_zero hf hGo hG hne
    (a := fun u ↦ (L (φ u)).1) (b := fun u ↦ (L (φ u)).2)
    (analyticAt_fst.comp (hφa u hu)) (analyticAt_snd.comp (hφa u hu)) (hCZ _ (hφC u hu)).1
    (Filter.mem_of_superset (hVo.mem_nhds hu) fun y hy ↦ (hCZ _ (hφC y hy)).2)
  rw [LinearMap.range_eq_top.2 hreg, finrank_top] at hlt
  exact lt_irrefl _ hlt

/-- Łojasiewicz's Lemma 3 for an open domain, with a complete target. -/
private theorem isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero_of_isOpen
    [CompleteSpace F] (hf : AnalyticOnNhd ℝ f G) (hGo : IsOpen G) (hG : IsPreconnected G)
    (hne : ∃ x ∈ G, f x ≠ 0) :
    IsMeagre {v : E | ∃ x ∈ G, ∀ᶠ ξ in 𝓝 (0 : ℝ), f (x + ξ • v) = 0} := by
  -- The singular directions are the projection of the incidence set `Z`.
  set Z : Set (E × E) := {q | q.1 ∈ G ∧ ∀ᶠ ξ in 𝓝 (0 : ℝ), f (q.1 + ξ • q.2) = 0} with hZ
  have hset : {v : E | ∃ x ∈ G, ∀ᶠ ξ in 𝓝 (0 : ℝ), f (x + ξ • v) = 0} = Prod.snd '' (Z ∩ Z) := by
    ext v
    simp [hZ]
  rw [hset]
  refine (HereditarilyLindelofSpace.isLindelof Z).isMeagre_image_inter_of_forall_exists_mem_nhds
    fun q hq ↦ ?_
  -- Near each of its points, `Z` is semianalytic, so in coordinates it is a finite union of
  -- analytic submanifolds.
  let L : (E × E) ≃L[ℝ] (Fin (finrank ℝ (E × E)) → ℝ) :=
    (Module.finBasis ℝ (E × E)).equivFun.toContinuousLinearEquiv
  have hZq : SemianalyticAt Z q := by
    refine ((hf q.1 hq.1).semianalyticAt_setOf_eventually_apply_add_smul_eq_zero q.2).congr ?_
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [continuousAt_fst.preimage_mem_nhds (hGo.mem_nhds hq.1)] with q' hq'
    simp [hZ, hq'.out]
  have hZL : SemianalyticAt (L.symm ⁻¹' Z) (L q) :=
    (by simpa using hZq : SemianalyticAt Z (L.symm (L q))).preimage (L.symm.analyticAt _)
  obtain ⟨U, 𝒞, hUo, hqU, -, -, -, h𝒞fin, -, h𝒞cov, h𝒞⟩ :=
    hZL.exists_isAnalyticSubmanifold_partition_inter univ_mem
  refine ⟨L ⁻¹' U, L.continuous.continuousAt.preimage_mem_nhds (hUo.mem_nhds hqU), ?_⟩
  refine (isMeagre_biUnion (f := fun C ↦ (fun z ↦ (L.symm z).2) '' C) h𝒞fin.countable
    fun C hC ↦ ?_).mono ?_
  · obtain ⟨-, -, d, -, hCd⟩ := h𝒞 C hC
    exact isMeagre_image_snd_of_isAnalyticSubmanifold hf hGo hG hne hCd
      (L.symm : (Fin (finrank ℝ (E × E)) → ℝ) →L[ℝ] E × E)
      fun z hz ↦ (h𝒞cov ▸ mem_sUnion_of_mem hz hC : z ∈ L.symm ⁻¹' Z ∩ U).1
  · rintro _ ⟨p, ⟨hpU, hpZ⟩, rfl⟩
    obtain ⟨C, hC, hpC⟩ : L p ∈ ⋃₀ 𝒞 := h𝒞cov ▸ ⟨by simpa using hpZ, hpU⟩
    exact mem_iUnion₂.2 ⟨C, hC, L p, hpC, by simp⟩

end TauCeti

/-- **Łojasiewicz's Lemma 3: the singular directions of an analytic function are meagre.** Let
`f` be analytic on a preconnected set `G` and not identically zero there. Then the directions `v`
that are singular for `f` at some point `x ∈ G`, in the sense that `f (x + ξ • v) = 0` for all `ξ`
near `0`, form a meagre subset of `E`.

This set is invariant under multiplication by nonzero scalars
(`TauCeti.eventually_apply_add_smul_smul_eq_zero_iff`), so it is the cone over the set of singular
directions in the space of lines through the origin. -/
theorem AnalyticOnNhd.isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero
    (hf : AnalyticOnNhd ℝ f G) (hG : IsPreconnected G) (hne : ∃ x ∈ G, f x ≠ 0) :
    IsMeagre {v : E | ∃ x ∈ G, ∀ᶠ ξ in 𝓝 (0 : ℝ), f (x + ξ • v) = 0} := by
  -- Pass to the completion of `F`, which does not change the zeros of `f`.
  let j : F →L[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have hj (y : F) : j y = 0 ↔ y = 0 := by
    rw [← map_zero j]
    exact (UniformSpace.Completion.coe_injective F).eq_iff
  have hjf : AnalyticOnNhd ℝ (j ∘ f) G := fun x hx ↦ (j.analyticAt _).comp (hf x hx)
  -- Enlarge `G` to the connected component containing it of the open set where `j ∘ f` is
  -- analytic.
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  set G' := connectedComponentIn {x | AnalyticAt ℝ (j ∘ f) x} x₀
  have hGG' : G ⊆ G' := hG.subset_connectedComponentIn hx₀ hjf
  refine (TauCeti.isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero_of_isOpen (G := G')
    (fun x hx ↦ connectedComponentIn_subset _ _ hx) (isOpen_analyticAt ℝ _).connectedComponentIn
    isPreconnected_connectedComponentIn ⟨x₀, hGG' hx₀, (hj _).not.2 hfx₀⟩).mono ?_
  rintro v ⟨x, hx, hv⟩
  exact ⟨x, hGG' hx, hv.mono fun ξ hξ ↦ (hj _).2 hξ⟩

namespace TauCeti

/-- **Łojasiewicz's Lemma 4.** For countably many functions `f i`, each analytic on a
preconnected set `G i` and not identically zero there, the directions singular for some `f i` at
some point of `G i` form a meagre subset of `E`. -/
theorem isMeagre_iUnion_setOf_exists_eventually_apply_add_smul_eq_zero {ι : Sort*} [Countable ι]
    {f : ι → E → F} {G : ι → Set E} (hf : ∀ i, AnalyticOnNhd ℝ (f i) (G i))
    (hG : ∀ i, IsPreconnected (G i)) (hne : ∀ i, ∃ x ∈ G i, f i x ≠ 0) :
    IsMeagre (⋃ i, {v : E | ∃ x ∈ G i, ∀ᶠ ξ in 𝓝 (0 : ℝ), f i (x + ξ • v) = 0}) :=
  isMeagre_iUnion fun i ↦
    (hf i).isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero (hG i) (hne i)

/-- **Łojasiewicz's Lemma 4, common nonsingular directions.** For countably many functions `f i`,
each analytic on a preconnected set `G i` and not identically zero there, the directions
nonsingular for every `f i` at every point of `G i` are dense in `E`. By
`TauCeti.isMeagre_iUnion_setOf_exists_eventually_apply_add_smul_eq_zero`, they also form a
residual set. -/
theorem dense_setOf_forall_forall_mem_not_eventually_apply_add_smul_eq_zero {ι : Sort*}
    [Countable ι] {f : ι → E → F} {G : ι → Set E} (hf : ∀ i, AnalyticOnNhd ℝ (f i) (G i))
    (hG : ∀ i, IsPreconnected (G i)) (hne : ∀ i, ∃ x ∈ G i, f i x ≠ 0) :
    Dense {v : E | ∀ i, ∀ x ∈ G i, ¬ ∀ᶠ ξ in 𝓝 (0 : ℝ), f i (x + ξ • v) = 0} := by
  refine dense_of_mem_residual (Filter.mem_of_superset
    (isMeagre_iUnion_setOf_exists_eventually_apply_add_smul_eq_zero hf hG hne) ?_)
  exact fun v hv i x hx hsing ↦ hv (mem_iUnion.2 ⟨i, x, hx, hsing⟩)

end TauCeti

end Meagre
