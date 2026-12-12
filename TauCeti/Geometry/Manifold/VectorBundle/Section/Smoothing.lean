/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Smoothing
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Smooth sections are dense in the `C^N` sections of a vector bundle

Let `V` be a smooth vector bundle with Banach model fibre `F` over a σ-compact Hausdorff manifold
`M` without boundary, modelled on a finite-dimensional real space. For every specified family of
smooth frames on open frame domains, the smooth (`C^∞`) sections are dense in the `C^N` sections
for the compact derivative topology `ContMDiffSection.frameTopology` of these frames
(`ContMDiffSection.dense_setOf_contMDiff`): every `C^N` section is a limit of smooth sections,
with all chart derivatives of order at most `N` of its frame coefficients converging uniformly on
compact sets. For a covering frame system this topology does not depend on the frames
(`ContMDiffSection.frameTopology_eq_of_covers`). For a covering frame system and finite `N = k`
on a compact manifold it is the topology of the finite-atlas `C^k` norm
(`ContMDiffSection.withSeminorms_finiteAtlasSeminorm_of_cover`), so the smooth sections are dense
in the Banach space of `C^k` sections. Examples are the `C^k` vector fields, the sections of the
tangent bundle, and the `C^k` symmetric two-tensors, among which, on a compact manifold, the
Riemannian metrics form an open set
(`TauCeti.Manifold.isOpen_positiveDefiniteSymmetricSections_frameTopology`).

This is the bundle version of the density of smooth maps,
`ContMDiffMap.dense_setOf_contMDiff`, to which the proof reduces.

* **In one frame.** Let `t` be a smooth trivialization and `ψ` a `C^N` function with
  support in its base set. Choose a smooth cutoff `χ` equal to one on the support of `ψ`, with
  support in the base set. The operator sending a `C^N` map `g : M → F` to the section
  `x ↦ t.symm x (χ x • g x)` is continuous into the frame topology: in each frame `e i` its
  coefficients are the restriction of `g` multiplied by the smooth field of linear maps
  `x ↦ χ x • t.coordChangeL (e i) x`. It sends smooth maps to smooth sections, and it sends the
  `C^N` map `x ↦ ψ x • (t (s x)).2` to `ψ • s`. So `ψ • s` is a limit of smooth sections.
* **Compact supports.** For a compactly supported `C^N` function `ψ`, a partition of unity
  subordinate to the base sets of the trivializations `trivializationAt F V x` writes `ψ • s` as a
  finite sum of sections of the previous kind (`ContMDiffSection.smul_mem_closure_setOf_contMDiff`).
* **Density.** Along a compact exhaustion of `M`, smooth cutoffs `ψₙ` equal to one on larger and
  larger compact sets give sections `ψₙ • s` whose frame coefficients agree with those of `s` near
  any given compact set for large `n`, so they converge to `s`.

The approximation can be made relative to a closed set `S` near which the section is already
smooth: such a section is a limit of smooth sections equal to it near `S`
(`ContMDiffSection.mem_closure_setOf_contMDiff_and_eventually_eq`). For a smooth cutoff `χ` equal
to one near `S` and supported where `s` is smooth, the map `t ↦ χ • s + (1 - χ) • t` is continuous,
fixes `s`, sends smooth sections to smooth sections, and makes every section equal to `s` near `S`;
it carries the smooth approximations of `s` to relative ones. Perturbation arguments that must keep
a structure fixed near a prescribed region, such as the choice of almost complex structures with a
prescribed germ, use this form.

## Main results

* `ContMDiffSection.smul_mem_closure_setOf_contMDiff`: the product of a `C^N` section with a
  compactly supported `C^N` function is a limit of smooth sections.
* `ContMDiffSection.dense_setOf_contMDiff`: the smooth sections are dense in the `C^N` sections.
* `ContMDiffSection.mem_closure_setOf_contMDiff_and_eventually_eq`: a `C^N` section smooth near a
  closed set is a limit of smooth sections equal to it near that set.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Springer, 1976, Chapter 2, Theorem 2.6 (smooth maps
  are dense in the `C^r` maps), whose convolution and partition of unity argument applies to the
  coefficients of sections in local trivializations.
-/

public section

noncomputable section

open Bundle Set Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {N : ℕ∞}

section Frame

variable (t : Trivialization F (π F V)) [MemTrivializationAtlas t]

/-- The section `x ↦ t.symm x (χ x • g x)` built from a `C^N` map `g : M → F` and a smooth cutoff
`χ` with support in the base set of `t`. -/
private def cutoffSection {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hχt : _root_.tsupport χ ⊆ t.baseSet) (g : C^N⟮I, M; 𝓘(ℝ, F), F⟯) : Cₛ^N⟮I; F, V⟯ :=
  ⟨fun x ↦ t.symmL ℝ x (χ x • g x),
    t.contMDiff_section_symmL (𝕜 := ℝ) ((hχ.of_le (WithTop.coe_le_coe.2 le_top)).smul g.contMDiff)
      ((tsupport_smul_subset_left _ _).trans hχt)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem cutoffSection_apply {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hχt : _root_.tsupport χ ⊆ t.baseSet) (g : C^N⟮I, M; 𝓘(ℝ, F), F⟯) (x : M) :
    cutoffSection t hχ hχt g x = χ x • t.symmL ℝ x (g x) := by
  simp [cutoffSection]

variable [LocallyCompactSpace E] {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

omit [FiniteDimensional ℝ E] in
/-- The section built from a `C^N` map by `ContMDiffSection.cutoffSection` depends continuously
on the map, for the weak Whitney topology on maps and any frame topology on sections. In the
frame `e i` its coefficients are the restriction of the map multiplied by the smooth field of
linear maps `x ↦ χ x • t.coordChangeL (e i) x`. -/
private theorem continuous_cutoffSection {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hχt : _root_.tsupport χ ⊆ t.baseSet) :
    let _ := frameTopology (I := I) (n := N) e U hU
    Continuous (cutoffSection (N := N) t hχ hχt) := by
  let _ := frameTopology (I := I) (n := N) e U hU
  refine (continuous_frameTopology_iff_frameCoordinates e U hU).2 fun i ↦ ?_
  -- The smooth multiplier on `U i`, globalized from the base set of `t` by the cutoff.
  have hA : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) N fun x : U i ↦
      χ x • (t.coordChangeL ℝ (e i) x : F →L[ℝ] F) := by
    refine ContMDiffOn.contMDiff_smul_of_tsupport_subset (s := Subtype.val ⁻¹' t.baseSet)
      (fun x hx ↦ ?_) (t.open_baseSet.preimage continuous_subtypeVal)
      (hχ.of_le (WithTop.coe_le_coe.2 le_top) |>.comp contMDiff_subtypeVal).contMDiffOn
      ((tsupport_comp_subset_preimage χ continuous_subtypeVal).trans (preimage_mono hχt))
    exact ((contMDiffAt_coordChangeL (n := (N : ℕ∞ω)) hx (hU i x.property)).comp x
      contMDiff_subtypeVal.contMDiffAt).contMDiffWithinAt
  let A : C^N⟮I, U i; 𝓘(ℝ, F →L[ℝ] F), F →L[ℝ] F⟯ := ⟨_, hA⟩
  have hAx (x : U i) : A x = χ x • (t.coordChangeL ℝ (e i) x : F →L[ℝ] F) :=
    congrFun (ContMDiffMap.coeFn_mk _ hA) x
  refine ((ContMDiffMap.continuous_clmApplyLinearMap A).comp
    (ContMDiffMap.continuous_restrict (U i))).congr fun g ↦ ContMDiffMap.ext fun x ↦ ?_
  by_cases hχx : χ x = 0
  · simp [cutoffSection_apply, hAx, hχx,
      ← (e i).continuousLinearMapAt_apply_of_mem ℝ (hU i x.property)]
  · have hx : (x : M) ∈ t.baseSet := hχt (subset_tsupport _ hχx)
    simp [cutoffSection_apply, hAx, t.coordChangeL_apply (e i) ⟨hx, hU i x.property⟩,
      ← t.symmL_apply (R := ℝ) hx,
      ← (e i).continuousLinearMapAt_apply_of_mem ℝ (hU i x.property)]

/-- **Smoothing in one frame.** The product `ψ • s` of a `C^N` section `s` with a `C^N` function
`ψ` supported in the base set of a smooth trivialization is a limit of smooth sections, in every
frame topology. -/
private theorem smul_mem_closure_setOf_contMDiff_of_subset_baseSet [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [CompleteSpace F] (s : Cₛ^N⟮I; F, V⟯) {ψ : C^N⟮I, M; ℝ⟯}
    (hψt : _root_.tsupport ψ ⊆ t.baseSet) :
    let _ := frameTopology (I := I) (n := N) e U hU
    ψ • s ∈ closure
      {s : Cₛ^N⟮I; F, V⟯ | ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)} := by
  let _ := frameTopology (I := I) (n := N) e U hU
  -- A smooth cutoff `χ` equal to one on the support of `ψ`, with support in the base set.
  obtain ⟨χ, hχ, -, hχt, hχ1⟩ :=
    (_root_.isClosed_tsupport ψ).exists_contMDiff_tsupport_subset_eq_one_iff (I := I)
      t.open_baseSet hψt
  -- The coordinates `ψ • (t s).2` of `ψ • s`, a `C^N` map `M → F`.
  have hc : ContMDiff I 𝓘(ℝ, F) N fun x ↦ ψ x • (t ⟨x, s x⟩).2 :=
    ContMDiffOn.contMDiff_smul_of_tsupport_subset
      (fun x hx ↦ ((t.contMDiffAt_section_iff hx).1 (s.contMDiff x)).contMDiffWithinAt)
      t.open_baseSet ψ.contMDiff.contMDiffOn hψt
  let c : C^N⟮I, M; 𝓘(ℝ, F), F⟯ := ⟨_, hc⟩
  have hcs : cutoffSection t hχ hχt c = ψ • s := by
    ext x
    rw [cutoffSection_apply, smul_apply]
    by_cases hψx : ψ x = 0
    · simp [c, hψx]
    · have hx : x ∈ _root_.tsupport ψ := subset_tsupport _ hψx
      simp only [c, ContMDiffMap.coeFn_mk, (hχ1 x).1 hx, one_smul, map_smul]
      simp [t.symmL_apply (R := ℝ) (hψt hx), hψt hx]
  rw [← hcs]
  exact map_mem_closure (continuous_cutoffSection t e U hU hχ hχt)
    (ContMDiffMap.dense_setOf_contMDiff c) fun g hg ↦
      t.contMDiff_section_symmL (𝕜 := ℝ) (hχ.smul hg) ((tsupport_smul_subset_left _ _).trans hχt)

end Frame

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompleteSpace F]
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **Smoothing a compactly supported localization.** The product `ψ • s` of a `C^N` section `s`
with a compactly supported `C^N` function `ψ` is a limit of smooth sections, for the frame
topology of any specified family of smooth frames. -/
theorem smul_mem_closure_setOf_contMDiff (s : Cₛ^N⟮I; F, V⟯) {ψ : C^N⟮I, M; ℝ⟯}
    (hψc : HasCompactSupport ψ) :
    let _ := frameTopology (I := I) (n := N) e U hU
    ψ • s ∈ closure
      {s : Cₛ^N⟮I; F, V⟯ | ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)} := by
  let _ := frameTopology (I := I) (n := N) e U hU
  have : IsTopologicalAddGroup Cₛ^N⟮I; F, V⟯ := isTopologicalAddGroup_frameTopology e U hU
  let S : AddSubmonoid Cₛ^N⟮I; F, V⟯ :=
    { carrier := {s | ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)}
      add_mem' := fun {a b} ha hb ↦ by
        simpa only [mem_ofPred_eq, coe_add, coeFn_mk] using
          (⟨_, ha⟩ + ⟨_, hb⟩ : Cₛ^∞⟮I; F, V⟯).contMDiff
      zero_mem' := by simpa only [mem_ofPred_eq, coe_zero] using (0 : Cₛ^∞⟮I; F, V⟯).contMDiff }
  -- Finitely many smooth functions, subordinate to the base sets of the trivializations, summing
  -- to one on the compact support of `ψ`.
  obtain ⟨J, ρ, hρ, -, -, -, hρ1⟩ := hψc.isCompact.exists_finset_contMDiff_sum_eq_one I
    (n := (∞ : ℕ∞ω)) le_rfl (fun x : M ↦ (trivializationAt F V x).open_baseSet)
    fun x _ ↦ ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let φ (j : M) : C^N⟮I, M; ℝ⟯ :=
    ⟨fun y ↦ ρ j y * ψ y, ((ρ j).contMDiff.of_le (WithTop.coe_le_coe.2 le_top)).mul ψ.contMDiff⟩
  have hφ (j : M) (y : M) : (φ j • s) y = (ρ j y * ψ y) • s y := by
    rw [smul_apply, ContMDiffMap.coeFn_mk]
  have hs : ψ • s = ∑ j ∈ J, φ j • s := by
    ext y
    rw [coe_sum, Finset.sum_apply, smul_apply]
    by_cases hy : y ∈ _root_.tsupport ψ
    · calc ψ y • s y = (∑ j ∈ J, ρ j y) • (ψ y • s y) := by rw [hρ1 y hy, one_smul]
        _ = ∑ j ∈ J, ρ j y • (ψ y • s y) := Finset.sum_smul ..
        _ = ∑ j ∈ J, (φ j • s) y := Finset.sum_congr rfl fun j _ ↦ by rw [hφ, mul_smul]
    · simp [hφ, image_eq_zero_of_notMem_tsupport hy]
  have hmem : ψ • s ∈ S.topologicalClosure := by
    rw [hs]
    exact AddSubmonoid.sum_mem _ fun j _ ↦
      smul_mem_closure_setOf_contMDiff_of_subset_baseSet _ e U hU s
        ((tsupport_mul_subset_left).trans (hρ j))
  rwa [← SetLike.mem_coe, AddSubmonoid.coe_topologicalClosure] at hmem

/-- **Smooth sections are dense in the `C^N` sections** of a smooth vector bundle over a
σ-compact boundaryless manifold modelled on a finite-dimensional real space, for the frame
topology of any specified family of smooth frames: every `C^N` section is a limit of smooth
sections. For a covering frame system this topology does not depend on the frames, and for a
covering frame system and finite `N = k` on a compact manifold it is the topology of the
finite-atlas `C^k` norm (`ContMDiffSection.withSeminorms_finiteAtlasSeminorm_of_cover`). -/
theorem dense_setOf_contMDiff :
    let _ := frameTopology (I := I) (n := N) e U hU
    Dense {s : Cₛ^N⟮I; F, V⟯ |
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)} := by
  intro _ s
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- Smooth compactly supported cutoffs `ψ n`, equal to one on the `n + 1`-st compact set `K`
  -- of an exhaustion of `M`.
  let K := CompactExhaustion.choice M
  choose ψ hψc hψ1 using fun n ↦
    (K.isCompact (n + 1)).exists_contMDiffMap_one_nhds_hasCompactSupport I
  let ψ' (n : ℕ) : C^N⟮I, M; ℝ⟯ := ⟨ψ n, (ψ n).contMDiff.of_le (WithTop.coe_le_coe.2 le_top)⟩
  have hψ' (n : ℕ) (y : M) : (ψ' n • s) y = ψ n y • s y := by
    rw [smul_apply, ContMDiffMap.coeFn_mk]
  refine isClosed_closure.mem_of_tendsto (f := fun n ↦ ψ' n • s) (b := atTop) ?_
    (Eventually.of_forall fun n ↦ smul_mem_closure_setOf_contMDiff e U hU s (ψ := ψ' n) (hψc n))
  -- The frame coefficients of `ψ n • s` agree with those of `s` near each compact set, for `n`
  -- large.
  rw [(isInducing_sectionFrameCoordinates e U hU).tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  refine ContMDiffMap.tendsto_manifoldWeakWhitney_of_eventually_eventuallyEq_nhdsSet
    fun C hC ↦ ?_
  obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact (hC.image continuous_subtypeVal)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hsub : C ⊆ Subtype.val ⁻¹' interior (K (n + 1)) := fun x hx ↦
    K.subset_interior_succ n (K.subset hn (hm (mem_image_of_mem _ hx)))
  filter_upwards [(isOpen_interior.preimage continuous_subtypeVal).mem_nhdsSet.2 hsub]
    with x hx
  simp [hψ', (hψ1 n).self_of_nhdsSet _ (interior_subset hx)]

/-- **Relative smoothing.** A `C^N` section `s` that is smooth near a closed set `S` is a limit of
smooth sections equal to `s` near `S`, for the frame topology of any specified family of smooth
frames. -/
theorem mem_closure_setOf_contMDiff_and_eventually_eq (s : Cₛ^N⟮I; F, V⟯) {S : Set M}
    (hS : IsClosed S)
    (hs : ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y)) x) :
    let _ := frameTopology (I := I) (n := N) e U hU
    s ∈ closure {t : Cₛ^N⟮I; F, V⟯ |
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (t x)) ∧
        ∀ᶠ x in 𝓝ˢ S, t x = s x} := by
  intro _
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- A smooth cutoff `χ`, equal to one near `S`, supported where `s` is smooth.
  obtain ⟨W, hWo, hSW, hW⟩ := mem_nhdsSet_iff_exists.1 hs
  obtain ⟨O, hOo, hSO, hOW⟩ := normal_exists_closure_subset hS hWo hSW
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hS
    (hSO.trans (interior_maximal subset_closure hOo))
  have hχW : _root_.tsupport χ ⊆ W :=
    (closure_minimal (s := support χ) (fun x (hx : χ x ≠ 0) ↦ by_contra fun h ↦ hx (hχ0 x h))
      isClosed_closure).trans hOW
  have hχs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (χ x • s x) :=
    ContMDiffOn.smul_section_of_tsupport χ.contMDiff.contMDiffOn hWo hχW
      fun x hx ↦ (hW hx).contMDiffWithinAt
  -- The continuous map `t ↦ χ • s + (1 - χ) • t` fixes `s`, keeps smooth sections smooth and
  -- makes every section equal to `s` near `S`.
  have : IsTopologicalAddGroup Cₛ^N⟮I; F, V⟯ := isTopologicalAddGroup_frameTopology e U hU
  have hle : ((N : ℕ∞) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  let χN : C^N⟮I, M; ℝ⟯ := ⟨χ, χ.contMDiff.of_le hle⟩
  let ψN : C^N⟮I, M; ℝ⟯ := ⟨fun x ↦ 1 - χ x, (contMDiff_const.sub χ.contMDiff).of_le hle⟩
  let Φ (t : Cₛ^N⟮I; F, V⟯) : Cₛ^N⟮I; F, V⟯ := χN • s + ψN • t
  have hΦ (t : Cₛ^N⟮I; F, V⟯) (x : M) : Φ t x = χ x • s x + (1 - χ x) • t x := by
    rw [coe_add, Pi.add_apply, smul_apply, smul_apply, ContMDiffMap.coeFn_mk,
      ContMDiffMap.coeFn_mk]
  have hΦs : Φ s = s := ext fun x ↦ by rw [hΦ, ← add_smul, add_sub_cancel, one_smul]
  have h := map_mem_closure
    (continuous_const.add (continuous_smul_function_frameTopology e U hU ψN))
    (dense_setOf_contMDiff e U hU s) (f := Φ) (t := {t : Cₛ^N⟮I; F, V⟯ |
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (t x)) ∧
        ∀ᶠ x in 𝓝ˢ S, t x = s x}) fun t ht ↦ ⟨?_, ?_⟩
  · rwa [hΦs] at h
  · simpa only [hΦ, Pi.add_apply, Pi.smul_apply'] using
      hχs.add_section ((contMDiff_const.sub χ.contMDiff).smul_section ht)
  · filter_upwards [hχ1] with x hx
    rw [hΦ, hx, sub_self, zero_smul, one_smul, add_zero]

end ContMDiffSection
