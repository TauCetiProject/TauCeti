/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.LocalExtr
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Morse.Deformation
import TauCeti.Geometry.Manifold.Topology

/-!
# The mountain pass lemma

Let `g` be a smooth real function on a boundaryless finite-dimensional manifold `M`, let `x` be a
strict local minimum of `g`, and let `y` be a point with `g y < g x` in the same connected
component of the open sublevel `{g < b}`. If the bands `g⁻¹[c, d]`, `a < c`, `d < b`, are compact
for some `a < g y`, then `g` has a critical point `z` with `g x < g z < b` which is not a local
minimum (`TauCeti.exists_mfderiv_eq_zero_not_isLocalMin`).

The critical point lies at the mountain pass level

`c = inf { m | some compact connected set containing x and y lies in {g < m} }`.

A compact neighbourhood `N` of `x` on which `g > g x` away from `x` shows `c > g x`: every
connected set from `x` to `y` meets `N \ interior N`, where `g` has a minimum `> g x`. If every
critical point of `g` with value in `(g x, b)` were a local minimum, the deformation of
`TauCeti.exists_criticalLevelDeformation` would carry a connected set from `x` to `y` in
`{g < c + ε}` into `{g < c} ∪ U`, where `U` is a union of neighbourhoods of the critical points
of value `≥ c` on which `g` stays `≥ c`. These two open sets are disjoint, and the deformed set,
joined to `x` and `y` along their (descending) deformation paths, is connected and meets the
first one, so it lies in `{g < c}`, contradicting the definition of `c`.

No nondegeneracy, isolation or finiteness of the critical points is assumed, and `M` need not be
compact.

## Main results

* `TauCeti.exists_mfderiv_eq_zero_not_isLocalMin`: the mountain pass critical point.
* `TauCeti.exists_mfderiv_eq_zero_not_isLocalMin_of_contMDiffOn`: the same when `g` is continuous
  and smooth only on the open sublevel `{g < b}`.

## References

* A. Ambrosetti and P. H. Rabinowitz, *Dual variational methods in critical point theory and
  applications*, J. Funct. Anal. 14 (1973), 349–381.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- A strict local minimum `x` of a continuous function is enclosed by a ring of higher values:
every preconnected set from `x` to a lower point `y` reaches a value `≥ μ` for some `μ > g x`. -/
private theorem exists_gt_forall_isPreconnected_exists_le {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] {g : X → ℝ} (hgc : Continuous g) {x y : X}
    (hx : ∀ᶠ z in 𝓝[≠] x, g x < g z) (hyx : g y < g x) :
    ∃ μ, g x < μ ∧ ∀ K : Set X, IsPreconnected K → x ∈ K → y ∈ K → ∃ z ∈ K, μ ≤ g z := by
  have hxV : x ∈ interior {z | z ≠ x → g x < g z} := by
    rw [mem_interior_iff_mem_nhds]
    exact eventually_nhdsWithin_iff.1 hx
  obtain ⟨N, hN, hxN, hNV⟩ := exists_compact_subset isOpen_interior hxV
  have hyN : y ∉ N := fun hyN ↦ by
    have := interior_subset (hNV hyN) (fun h ↦ by rw [h] at hyx; exact lt_irrefl _ hyx)
    linarith
  have hring : ∀ K : Set X, IsPreconnected K → x ∈ K → y ∈ K → (K ∩ (N \ interior N)).Nonempty := by
    intro K hKc hxK hyK
    by_contra h
    have hsub : K ⊆ interior N ∪ Nᶜ := fun z hz ↦ by
      by_contra hz'
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hz'
      exact h ⟨z, hz, hz'.2, hz'.1⟩
    exact hyN (interior_subset (hKc.subset_left_of_subset_union isOpen_interior
      hN.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hsub
      ⟨x, hxK, hxN⟩ hyK))
  rcases (N \ interior N).eq_empty_or_nonempty with he | hne
  · refine ⟨g x + 1, by linarith, fun K hKc hxK hyK ↦ ?_⟩
    obtain ⟨z, -, hz⟩ := hring K hKc hxK hyK
    rw [he] at hz
    exact absurd hz (notMem_empty z)
  · obtain ⟨w, hwR, hwmin⟩ := (hN.diff isOpen_interior).exists_isMinOn hne hgc.continuousOn
    refine ⟨g w, interior_subset (hNV hwR.1) fun h ↦ hwR.2 (h ▸ hxN), fun K hKc hxK hyK ↦ ?_⟩
    obtain ⟨z, hzK, hzR⟩ := hring K hKc hxK hyK
    exact ⟨z, hzK, hwmin hzR⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [I.Boundaryless]
  [IsManifold I ∞ M] {g : M → ℝ}

/-- If every critical point of `g` with value in `[c, c + δ]` is a local minimum, a compact
preconnected set joining two points below `c` on which `g < c + ε` can be replaced by one on
which `g < c`: the deformation of `TauCeti.exists_criticalLevelDeformation` carries it into
`{g < c} ∪ U`, where `U` is a union of neighbourhoods of these critical points on which `g ≥ c`. -/
private theorem exists_pos_forall_isPreconnected_exists_lt (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    {c δ : ℝ} (hδ : 0 < δ) (hcompact : IsCompact (g ⁻¹' Icc (c - δ) (c + δ)))
    (hmin : ∀ z, c ≤ g z → g z ≤ c + δ → mfderiv I 𝓘(ℝ) g z = 0 → IsLocalMin g z) {x y : M}
    (hxc : g x < c) (hyc : g y < c) :
    ∃ ε > 0, ∀ K : Set M, IsCompact K → IsPreconnected K → x ∈ K → y ∈ K →
      (∀ z ∈ K, g z < c + ε) → ∃ K' : Set M, IsCompact K' ∧ IsPreconnected K' ∧ x ∈ K' ∧
        y ∈ K' ∧ ∀ z ∈ K', g z < c := by
  have hgc : Continuous g := hg.continuous
  set U := ⋃ z ∈ {z | c ≤ g z ∧ mfderiv I 𝓘(ℝ) g z = 0}, interior {w | g z ≤ g w} with hU
  have hUc : U ⊆ {w | c ≤ g w} := by
    simp only [hU, iUnion_subset_iff]
    intro z hz w hw
    exact hz.1.trans (interior_subset hw)
  have hUo : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_interior
  have hco : IsOpen {w | g w < c} := isOpen_lt hgc continuous_const
  have hcrit : ∀ z, c - δ ≤ g z → g z ≤ c + δ → mfderiv I 𝓘(ℝ) g z = 0 →
      z ∈ {w | g w < c} ∪ U := by
    intro z _ hz₂ hz
    rcases lt_or_ge (g z) c with hzc | hzc
    · exact Or.inl hzc
    refine Or.inr (mem_biUnion (x := z) ⟨hzc, hz⟩ ?_)
    rw [mem_interior_iff_mem_nhds]
    exact hmin z hzc hz₂ hz
  obtain ⟨ε, hε, -, Φ, hΦ0, hΦle, hΦ1⟩ :=
    exists_criticalLevelDeformation hg hδ hcompact (hco.union hUo) hcrit
  refine ⟨ε, hε, fun K hK hKc hxK hyK hKm ↦ ?_⟩
  set A := (fun w ↦ Φ (1, w)) '' K
  set B := range fun t ↦ Φ (t, x)
  set C := range fun t ↦ Φ (t, y)
  have hΦc : Continuous fun p : unitInterval × M ↦ Φ p := Φ.continuous
  have hKc' : IsPreconnected (A ∪ B ∪ C) :=
    IsPreconnected.union (Φ (1, y)) (Or.inl (mem_image_of_mem _ hyK))
      (mem_range_self (f := fun t ↦ Φ (t, y)) 1) (IsPreconnected.union (Φ (1, x))
        (mem_image_of_mem _ hxK) (mem_range_self (f := fun t ↦ Φ (t, x)) 1)
        (hKc.image _ (by fun_prop)) (isPreconnected_range (by fun_prop)))
      (isPreconnected_range (by fun_prop))
  have hxABC : x ∈ A ∪ B ∪ C := Or.inl (Or.inr ⟨0, hΦ0 x⟩)
  have hsub : A ∪ B ∪ C ⊆ {w | g w < c} ∪ U := by
    rintro _ ((⟨w, hw, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · rcases hΦ1 w (hKm w hw).le with h | h
      · exact Or.inl (show g _ < c by linarith)
      · exact h
    · exact Or.inl (show g _ < c by linarith [hΦle t x])
    · exact Or.inl (show g _ < c by linarith [hΦle t y])
  refine ⟨A ∪ B ∪ C, ((hK.image (by fun_prop)).union (isCompact_range (by fun_prop))).union
    (isCompact_range (by fun_prop)), hKc', hxABC, Or.inr ⟨0, hΦ0 y⟩, fun z hz ↦ ?_⟩
  exact hKc'.subset_left_of_subset_union hco hUo
    (Set.disjoint_left.2 fun w (hw : g w < c) hw' ↦ (not_le.2 hw) (hUc hw')) hsub
    ⟨x, hxABC, hxc⟩ hz

/-- **The mountain pass lemma.** Let `g` be smooth on a boundaryless finite-dimensional manifold,
let `x` be a strict local minimum of `g`, and let `y` lie in the connected component of `x` in
`{g < b}`, with `g y < g x`. If the bands `g⁻¹[c, d]` with `a < c` and `d < b` are compact, where
`a < g y`, then `g` has a critical point `z` with `g x < g z < b` which is not a local minimum. -/
theorem exists_mfderiv_eq_zero_not_isLocalMin (hg : ContMDiff I 𝓘(ℝ) ∞ g) {a b : ℝ}
    (hcpt : ∀ c d, a < c → d < b → IsCompact (g ⁻¹' Icc c d)) {x y : M}
    (hx : ∀ᶠ z in 𝓝[≠] x, g x < g z) (hyx : g y < g x) (hay : a < g y)
    (hy : y ∈ connectedComponentIn {z | g z < b} x) :
    ∃ z, g x < g z ∧ g z < b ∧ mfderiv I 𝓘(ℝ) g z = 0 ∧ ¬ IsLocalMin g z := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hgc : Continuous g := hg.continuous
  set S : Set ℝ := {m | ∃ K : Set M, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧ y ∈ K ∧
    ∀ z ∈ K, g z < m}
  have hSlt : ∀ K : Set M, IsCompact K → IsPreconnected K → x ∈ K → y ∈ K → ∀ m,
      (∀ z ∈ K, g z < m) → ∃ m' ∈ S, m' < m := by
    intro K hK hKc hxK hyK m hKm
    obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn ⟨x, hxK⟩ hgc.continuousOn
    have h₀ := hKm z₀ hz₀
    exact ⟨(g z₀ + m) / 2, ⟨K, hK, hKc, hxK, hyK, fun z hz ↦ by
      linarith [show g z ≤ g z₀ from hmax hz]⟩, by linarith⟩
  have hxb : g x < b := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  have hpc : IsPathConnected (connectedComponentIn {z | g z < b} x) :=
    (isOpen_lt hgc continuous_const).connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hxb)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn x (mem_connectedComponentIn hxb) y hy
  obtain ⟨m₀, hm₀S, hm₀b⟩ := hSlt (range γ) (isCompact_range γ.continuous)
    (isConnected_range γ.continuous).isPreconnected ⟨0, γ.source⟩ ⟨1, γ.target⟩ b
    (by rintro _ ⟨t, rfl⟩; exact connectedComponentIn_subset _ _ (hγ t))
  obtain ⟨μ, hxμ, hμ⟩ := exists_gt_forall_isPreconnected_exists_le hgc hx hyx
  have hlow : ∀ m ∈ S, μ ≤ m := by
    rintro m ⟨K, -, hKc, hxK, hyK, hKm⟩
    obtain ⟨z, hzK, hz⟩ := hμ K hKc hxK hyK
    exact hz.trans (hKm z hzK).le
  set c := sInf S
  have hSbdd : BddBelow S := ⟨μ, hlow⟩
  have hxc : g x < c := hxμ.trans_le (le_csInf ⟨m₀, hm₀S⟩ hlow)
  have hcb : c < b := (csInf_le hSbdd hm₀S).trans_lt hm₀b
  by_contra! hmin
  set δ := min ((c - g x) / 2) ((b - c) / 2)
  have hδ₁ : δ ≤ (c - g x) / 2 := min_le_left _ _
  have hδ₂ : δ ≤ (b - c) / 2 := min_le_right _ _
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨ε, hε, hdef⟩ := exists_pos_forall_isPreconnected_exists_lt hg hδ
    (hcpt (c - δ) (c + δ) (by linarith) (by linarith))
    (fun z hz₁ hz₂ hz ↦ hmin z (hxc.trans_le hz₁) (by linarith) hz) hxc (hyx.trans hxc)
  obtain ⟨m, ⟨K, hK, hKc, hxK, hyK, hKm⟩, hmc⟩ :=
    exists_lt_of_csInf_lt ⟨m₀, hm₀S⟩ (show c < c + ε by linarith)
  obtain ⟨K', hK', hKc', hxK', hyK', hK'c⟩ :=
    hdef K hK hKc hxK hyK fun z hz ↦ (hKm z hz).trans hmc
  obtain ⟨m', hm'S, hm'c⟩ := hSlt K' hK' hKc' hxK' hyK' c hK'c
  exact (not_le.2 hm'c) (csInf_le hSbdd hm'S)

/-- **The mountain pass lemma for a function smooth below a level.** The conclusion of
`TauCeti.exists_mfderiv_eq_zero_not_isLocalMin` holds when `g` is continuous and smooth only on
the open sublevel `{g < b}`. -/
theorem exists_mfderiv_eq_zero_not_isLocalMin_of_contMDiffOn (hgc : Continuous g) {a b : ℝ}
    (hg : ContMDiffOn I 𝓘(ℝ) ∞ g {z | g z < b})
    (hcpt : ∀ c d, a < c → d < b → IsCompact (g ⁻¹' Icc c d)) {x y : M}
    (hx : ∀ᶠ z in 𝓝[≠] x, g x < g z) (hyx : g y < g x) (hay : a < g y)
    (hy : y ∈ connectedComponentIn {z | g z < b} x) :
    ∃ z, g x < g z ∧ g z < b ∧ mfderiv I 𝓘(ℝ) g z = 0 ∧ ¬ IsLocalMin g z := by
  have hxb : g x < b := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  set W : TopologicalSpace.Opens M := ⟨{z | g z < b}, isOpen_lt hgc continuous_const⟩
  set g' : W → ℝ := g ∘ Subtype.val with hg'
  have hg's : ContMDiff I 𝓘(ℝ) ∞ g' := fun z ↦
    (hg.contMDiffAt (W.isOpen.mem_nhds z.property)).comp z contMDiff_subtypeVal.contMDiffAt
  have hcpt' : ∀ c d, a < c → d < b → IsCompact (g' ⁻¹' Icc c d) := fun c d hc hd ↦ by
    rw [Subtype.isCompact_iff, hg', preimage_comp, image_preimage_eq_inter_range,
      Subtype.range_coe_subtype]
    convert hcpt c d hc hd using 1
    exact inter_eq_left.2 fun z hz ↦ (show g z < b from hz.2.trans_lt hd)
  set x' : W := ⟨x, hxb⟩
  have hx' : ∀ᶠ z in 𝓝[≠] x', g' x' < g' z := by
    have ht : Filter.Tendsto (Subtype.val : W → M) (𝓝[≠] x') (𝓝[≠] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_subtypeVal.continuousAt.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun z (hz : z ≠ x') h ↦ hz (Subtype.ext h))
    exact ht.eventually hx
  have hyW : y ∈ W := connectedComponentIn_subset _ _ hy
  have hy' : (⟨y, hyW⟩ : W) ∈ connectedComponentIn {z : W | g' z < b} x' := by
    have huniv : {z : W | g' z < b} = univ := eq_univ_of_forall fun z ↦ z.property
    rw [huniv, connectedComponentIn_univ]
    have h := hy
    rw [connectedComponentIn_eq_image hxb] at h
    obtain ⟨w, hw, hwy⟩ := h
    have : w = ⟨y, hyW⟩ := Subtype.ext hwy
    exact this ▸ hw
  obtain ⟨z, hz₁, hz₂, hz, hz'⟩ :=
    exists_mfderiv_eq_zero_not_isLocalMin hg's hcpt' hx' (y := ⟨y, hyW⟩) hyx hay hy'
  refine ⟨z, hz₁, hz₂, ?_, fun hmin ↦
    hz' (hmin.comp_continuous continuous_subtypeVal.continuousAt)⟩
  rw [← mem_criticalPoints_iff_mfderiv_eq_zero, ← mem_criticalPoints_comp_subtypeVal (U := W),
    mem_criticalPoints_iff_mfderiv_eq_zero]
  exact hz

end TauCeti
