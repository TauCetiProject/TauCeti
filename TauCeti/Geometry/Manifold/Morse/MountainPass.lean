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
import Mathlib.Topology.Perfect
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Morse.Deformation
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Order.Sublevel

/-!
# The mountain pass lemma

Let `g` be a smooth real function on a boundaryless manifold `M`, and let `x` and `y` be two points
in the same connected component of the open sublevel `{g < b}`, separated by a barrier: `g x` and
`g y` are less than `μ`, and every connected set from `x` to `y` contains a point where `μ ≤ g`. If
the bands `g⁻¹[c, d]` with `max (g x) (g y) < c` and `d < b` are compact, then `g` has a critical
point `z` with `μ ≤ g z < b` which is not a local minimum
(`TauCeti.exists_mfderiv_eq_zero_not_isLocalMin`).

A strict local minimum `x` is separated by such a barrier from every other point `y`, since a
compact neighbourhood `N` of `x` on which `g > g x` away from `x` has a rim `N \ interior N` met by
every connected set from `x` to `y`. So if `y ≠ x` and `g y ≤ g x`, there is a critical point `z`
with `g x < g z < b` which is not a local minimum
(`TauCeti.exists_mfderiv_eq_zero_not_isLocalMin_of_strictLocalMin`).

The proof uses the mountain pass level

`c = inf { m | some compact connected set containing x and y lies in {g < m} }`,

which is at least `μ`. If every critical point of `g` with value in `[μ, b)` were a local minimum,
the deformation of `TauCeti.exists_criticalLevelDeformation` would carry a connected set from `x` to
`y` in `{g < c + ε}` into `{g < c} ∪ U`, where `U` is a union of neighbourhoods of the critical
points of value `≥ c` on which `g` stays `≥ c`. These two open sets are disjoint, and the deformed
set, joined to `x` and `y` along their (descending) deformation paths, is connected and meets the
first one, so it lies in `{g < c}`, contradicting the definition of `c`.

No nondegeneracy, isolation or finiteness of the critical points is assumed, and `M` need not be
compact. Finite-dimensionality of `M` is not assumed either: it follows from the compactness of the
bands.

## Main results

* `TauCeti.exists_mfderiv_eq_zero_not_isLocalMin`: the mountain pass critical point, for two points
  separated by a barrier.
* `TauCeti.exists_mfderiv_eq_zero_not_isLocalMin_of_contMDiffOn`: the same when `{g < b}` is open
  and `g` is smooth there.
* `TauCeti.exists_mfderiv_eq_zero_not_isLocalMin_of_strictLocalMin` and
  `TauCeti.exists_mfderiv_eq_zero_not_isLocalMin_of_strictLocalMin_of_contMDiffOn`: the case of a
  strict local minimum and another point at which `g` is not larger.

## References

The minimax over compact connected sets containing two points, and the conclusion that the critical
point is not a local minimum, are those of the finite-dimensional mountain pass theorem of Courant.
Struwe's book treats a modern form, for coercive `C¹` functions on `ℝⁿ` with two strict local
minima. Here `g` is a smooth function on a manifold of which only bands are compact, and the
connected sets are deformed by `TauCeti.exists_criticalLevelDeformation`.

* R. Courant, *Dirichlet's Principle, Conformal Mapping, and Minimal Surfaces*, Interscience, 1950,
  Chapter VI.
* M. Struwe, *Variational Methods*, Springer, Chapter II, §1 (the finite-dimensional case).
* A. Ambrosetti and P. H. Rabinowitz, *Dual variational methods in critical point theory and
  applications*, J. Funct. Anal. 14 (1973), 349–381.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [I.Boundaryless]
  [IsManifold I ∞ M] {g : M → ℝ}

/-- The interior of a compact set is locally compact. -/
private theorem locallyCompactSpace_interior {X : Type*} [TopologicalSpace X] [R1Space X]
    {K : Set X} (hK : IsCompact K) : LocallyCompactSpace (interior K) := by
  have := isCompact_iff_compactSpace.1 hK
  exact (IsOpenEmbedding.inclusion interior_subset
    (isOpen_interior.preimage continuous_subtypeVal)).locallyCompactSpace

omit [T2Space M] in
/-- A manifold containing a nonempty locally compact open subset is finite-dimensional. -/
private theorem finiteDimensional_of_mem_interior (I : ModelWithCorners ℝ E H) {K : Set M}
    [LocallyCompactSpace (interior K)] {z : M} (hz : z ∈ interior K) :
    FiniteDimensional ℝ E := by
  have : Nonempty (interior K) := ⟨⟨z, hz⟩⟩
  exact .of_locallyCompact_manifold (⟨interior K, isOpen_interior⟩ : TopologicalSpace.Opens M) I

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
  by_cases! hband : ∀ z, g z ∉ Ioo (c - δ) (c + δ)
  · -- No value lies in the open band, so a set on which `g < c + δ` already lies in `{g < c}`.
    exact ⟨δ, hδ, fun K hK hKc hxK hyK hKm ↦ ⟨K, hK, hKc, hxK, hyK, fun z hz ↦
      not_le.1 fun h ↦ hband z ⟨by linarith, hKm z hz⟩⟩⟩
  obtain ⟨z₀, hz₀⟩ := hband
  have := locallyCompactSpace_interior hcompact
  have : FiniteDimensional ℝ E := finiteDimensional_of_mem_interior I <|
    mem_interior_iff_mem_nhds.2 (hgc.continuousAt.preimage_mem_nhds (Icc_mem_nhds hz₀.1 hz₀.2))
  set U := ⋃ z ∈ {z | c ≤ g z ∧ mfderiv I 𝓘(ℝ) g z = 0}, interior {w | g z ≤ g w}
  have hUc : U ⊆ {w | c ≤ g w} := iUnion₂_subset fun z hz w hw ↦
    hz.1.trans (interior_subset (s := {w | g z ≤ g w}) hw)
  have hUo : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_interior
  have hco : IsOpen {w | g w < c} := isOpen_lt hgc continuous_const
  have hcrit : ∀ z, c - δ ≤ g z → g z ≤ c + δ → mfderiv I 𝓘(ℝ) g z = 0 →
      z ∈ {w | g w < c} ∪ U := by
    intro z _ hz₂ hz
    rcases lt_or_ge (g z) c with hzc | hzc
    · exact Or.inl hzc
    exact Or.inr (mem_biUnion (x := z) ⟨hzc, hz⟩
      (mem_interior_iff_mem_nhds.2 (hmin z hzc hz₂ hz)))
  obtain ⟨ε, hε, -, Φ, hΦ0, hΦle, hΦ1⟩ :=
    exists_criticalLevelDeformation hg hδ hcompact (hco.union hUo) hcrit
  refine ⟨ε, hε, fun K hK hKc hxK hyK hKm ↦ ?_⟩
  set A := (fun w ↦ Φ (1, w)) '' K
  set B := range fun t ↦ Φ (t, x)
  set C := range fun t ↦ Φ (t, y)
  have hΦ₁ : Continuous fun w ↦ Φ (1, w) := Φ.continuous.comp (Continuous.prodMk_right 1)
  have hΦt (w : M) : Continuous fun t ↦ Φ (t, w) := Φ.continuous.comp (Continuous.prodMk_left w)
  have hKc' : IsPreconnected (A ∪ B ∪ C) :=
    IsPreconnected.union (Φ (1, y)) (Or.inl (mem_image_of_mem _ hyK))
      (mem_range_self (f := fun t ↦ Φ (t, y)) 1) (IsPreconnected.union (Φ (1, x))
        (mem_image_of_mem _ hxK) (mem_range_self (f := fun t ↦ Φ (t, x)) 1)
        (hKc.image _ hΦ₁.continuousOn) (isPreconnected_range (hΦt x)))
      (isPreconnected_range (hΦt y))
  have hxABC : x ∈ A ∪ B ∪ C := Or.inl (Or.inr ⟨0, hΦ0 x⟩)
  have hsub : A ∪ B ∪ C ⊆ {w | g w < c} ∪ U := by
    rintro _ ((⟨w, hw, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · rcases hΦ1 w (hKm w hw).le with h | h
      · exact Or.inl (show g _ < c by linarith)
      · exact h
    · exact Or.inl (show g _ < c by linarith [hΦle t x])
    · exact Or.inl (show g _ < c by linarith [hΦle t y])
  refine ⟨A ∪ B ∪ C, ((hK.image hΦ₁).union (isCompact_range (hΦt x))).union
    (isCompact_range (hΦt y)), hKc', hxABC, Or.inr ⟨0, hΦ0 y⟩, fun z hz ↦ ?_⟩
  exact hKc'.subset_left_of_subset_union hco hUo
    (Set.disjoint_left.2 fun w (hw : g w < c) hw' ↦ (not_le.2 hw) (hUc hw')) hsub
    ⟨x, hxABC, hxc⟩ hz

/-- **The mountain pass lemma.** Let `g` be smooth on a boundaryless manifold, and let `x` and `y`
lie in the same connected component of `{g < b}` and be separated by a barrier: `g x < μ`, `g y < μ`
and every connected set containing `x` and `y` contains a point where `μ ≤ g`. Suppose the bands
`g⁻¹[c, d]` are compact whenever `max (g x) (g y) < c` and `d < b`. Then `g` has a critical point
`z` with `μ ≤ g z < b` that is not a local minimum. -/
theorem exists_mfderiv_eq_zero_not_isLocalMin (hg : ContMDiff I 𝓘(ℝ) ∞ g) {b μ : ℝ}
    {x y : M} (hcpt : ∀ c d, max (g x) (g y) < c → d < b → IsCompact (g ⁻¹' Icc c d))
    (hxμ : g x < μ) (hyμ : g y < μ)
    (hμ : ∀ K : Set M, IsPreconnected K → x ∈ K → y ∈ K → ∃ z ∈ K, μ ≤ g z)
    (hy : y ∈ connectedComponentIn {z | g z < b} x) :
    ∃ z, μ ≤ g z ∧ g z < b ∧ mfderiv I 𝓘(ℝ) g z = 0 ∧ ¬ IsLocalMin g z := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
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
  obtain ⟨γ, hγ⟩ := (isOpen_lt hgc continuous_const).joinedIn_of_mem_connectedComponentIn hy
  obtain ⟨m₀, hm₀S, hm₀b⟩ := hSlt (range γ) (isCompact_range γ.continuous)
    (isConnected_range γ.continuous).isPreconnected ⟨0, γ.source⟩ ⟨1, γ.target⟩ b
    (by rintro _ ⟨t, rfl⟩; exact connectedComponentIn_subset _ _ (hγ t))
  have hlow : ∀ m ∈ S, μ ≤ m := by
    rintro m ⟨K, -, hKc, hxK, hyK, hKm⟩
    obtain ⟨z, hzK, hz⟩ := hμ K hKc hxK hyK
    exact hz.trans (hKm z hzK).le
  set c := sInf S
  have hSbdd : BddBelow S := ⟨μ, hlow⟩
  have hμc : μ ≤ c := le_csInf ⟨m₀, hm₀S⟩ hlow
  have hcb : c < b := (csInf_le hSbdd hm₀S).trans_lt hm₀b
  have hxyc : max (g x) (g y) < c := (max_lt hxμ hyμ).trans_le hμc
  by_contra! hmin
  set δ := min ((c - max (g x) (g y)) / 2) ((b - c) / 2)
  have hδ₁ : δ ≤ (c - max (g x) (g y)) / 2 := min_le_left _ _
  have hδ₂ : δ ≤ (b - c) / 2 := min_le_right _ _
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨ε, hε, hdef⟩ := exists_pos_forall_isPreconnected_exists_lt hg hδ
    (hcpt (c - δ) (c + δ) (by linarith) (by linarith))
    (fun z hz₁ hz₂ hz ↦ hmin z (hμc.trans hz₁) (by linarith) hz) (hxμ.trans_le hμc)
    (hyμ.trans_le hμc)
  obtain ⟨m, ⟨K, hK, hKc, hxK, hyK, hKm⟩, hmc⟩ :=
    exists_lt_of_csInf_lt ⟨m₀, hm₀S⟩ (show c < c + ε by linarith)
  obtain ⟨K', hK', hKc', hxK', hyK', hK'c⟩ :=
    hdef K hK hKc hxK hyK fun z hz ↦ (hKm z hz).trans hmc
  obtain ⟨m', hm'S, hm'c⟩ := hSlt K' hK' hKc' hxK' hyK' c hK'c
  exact (not_le.2 hm'c) (csInf_le hSbdd hm'S)

/-- **The mountain pass lemma for a function smooth below a level.** The conclusion of
`TauCeti.exists_mfderiv_eq_zero_not_isLocalMin` holds when the sublevel `{g < b}` is open
and `g` is smooth there. -/
theorem exists_mfderiv_eq_zero_not_isLocalMin_of_contMDiffOn {b μ : ℝ}
    (hb : IsOpen {z | g z < b}) (hg : ContMDiffOn I 𝓘(ℝ) ∞ g {z | g z < b}) {x y : M}
    (hcpt : ∀ c d, max (g x) (g y) < c → d < b → IsCompact (g ⁻¹' Icc c d))
    (hxμ : g x < μ) (hyμ : g y < μ)
    (hμ : ∀ K : Set M, IsPreconnected K → x ∈ K → y ∈ K → ∃ z ∈ K, μ ≤ g z)
    (hy : y ∈ connectedComponentIn {z | g z < b} x) :
    ∃ z, μ ≤ g z ∧ g z < b ∧ mfderiv I 𝓘(ℝ) g z = 0 ∧ ¬ IsLocalMin g z := by
  set W : TopologicalSpace.Opens M := ⟨{z | g z < b}, hb⟩
  let g' : W → ℝ := g ∘ Subtype.val
  have hg's : ContMDiff I 𝓘(ℝ) ∞ g' := fun z ↦
    (hg.contMDiffAt (W.isOpen.mem_nhds z.property)).comp z contMDiff_subtypeVal.contMDiffAt
  set x' : W := ⟨x, connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩⟩
  set y' : W := ⟨y, connectedComponentIn_subset _ _ hy⟩
  have hcpt' : ∀ c d, max (g' x') (g' y') < c → d < b → IsCompact (g' ⁻¹' Icc c d) :=
    fun c d hc hd ↦ IsInducing.subtypeVal.isCompact_preimage' (hcpt c d hc hd)
      fun z hz ↦ ⟨(⟨z, hz.2.trans_lt hd⟩ : W), rfl⟩
  have hμ' : ∀ K : Set W, IsPreconnected K → x' ∈ K → y' ∈ K → ∃ z ∈ K, μ ≤ g' z := by
    intro K hK hxK hyK
    obtain ⟨_, ⟨z, hz, rfl⟩, hμz⟩ := hμ (Subtype.val '' K)
      (hK.image _ continuous_subtypeVal.continuousOn) (mem_image_of_mem _ hxK)
      (mem_image_of_mem _ hyK)
    exact ⟨z, hz, hμz⟩
  have hy' : y' ∈ connectedComponentIn {z : W | g' z < b} x' := by
    have h := IsInducing.subtypeVal.image_connectedComponentIn_preimage (F := {z | g z < b})
      (y := x') fun z hz ↦ ⟨(⟨z, connectedComponentIn_subset _ _ hz⟩ : W), rfl⟩
    exact Subtype.val_injective.mem_set_image.1 (h.symm ▸ hy)
  obtain ⟨z, hz₁, hz₂, hz, hz'⟩ :=
    exists_mfderiv_eq_zero_not_isLocalMin hg's hcpt' hxμ hyμ hμ' hy'
  refine ⟨z, hz₁, hz₂, ?_, fun hmin ↦
    hz' (hmin.comp_continuous continuous_subtypeVal.continuousAt)⟩
  rw [← mem_criticalPoints_iff_mfderiv_eq_zero, ← mem_criticalPoints_comp_subtypeVal (U := W),
    mem_criticalPoints_iff_mfderiv_eq_zero]
  exact hz

/-- **The mountain pass lemma at a strict local minimum, for a function smooth below a level.** The
conclusion of `TauCeti.exists_mfderiv_eq_zero_not_isLocalMin_of_strictLocalMin` holds when the
sublevel `{g < b}` is open and `g` is smooth there. -/
theorem exists_mfderiv_eq_zero_not_isLocalMin_of_strictLocalMin_of_contMDiffOn {b : ℝ}
    (hb : IsOpen {z | g z < b}) (hg : ContMDiffOn I 𝓘(ℝ) ∞ g {z | g z < b}) {x y : M}
    (hcpt : ∀ c d, g x < c → d < b → IsCompact (g ⁻¹' Icc c d))
    (hx : ∀ᶠ z in 𝓝[≠] x, g x < g z) (hyx : g y ≤ g x) (hyx' : y ≠ x)
    (hy : y ∈ connectedComponentIn {z | g z < b} x) :
    ∃ z, g x < g z ∧ g z < b ∧ mfderiv I 𝓘(ℝ) g z = 0 ∧ ¬ IsLocalMin g z := by
  have hxb : g x < b := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  have hxS : x ∈ connectedComponentIn {z | g z < b} x := mem_connectedComponentIn hxb
  have : FiniteDimensional ℝ E := by
    -- The component accumulates at `x`, so it contains a point `z` with `g x < g z`. It lies in the
    -- interior of a compact band.
    obtain ⟨z, hzS, hxz⟩ := ((accPt_iff_frequently_nhdsNE.1
      (isPreconnected_connectedComponentIn.preperfect_of_nontrivial ⟨x, hxS, y, hy, hyx'.symm⟩ x
        hxS)).and_eventually hx).exists
    have hzb : g z < b := connectedComponentIn_subset _ _ hzS
    have := locallyCompactSpace_interior (hcpt _ _ (left_lt_add_div_two.2 hxz)
      (add_div_two_lt_right.2 hzb))
    exact finiteDimensional_of_mem_interior I (mem_interior_iff_mem_nhds.2
      ((hg.continuousOn.continuousAt (hb.mem_nhds hzb)).preimage_mem_nhds
        (Icc_mem_nhds (add_div_two_lt_right.2 hxz) (left_lt_add_div_two.2 hzb))))
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨μ, hxμ, hμ⟩ := exists_gt_forall_isPreconnected_exists_le (hb.mem_nhds hxb)
    hg.continuousOn (not_isMax _) hx hyx'
  obtain ⟨z, hμz, hz⟩ := exists_mfderiv_eq_zero_not_isLocalMin_of_contMDiffOn hb hg
    (by rwa [max_eq_left hyx]) hxμ (hyx.trans_lt hxμ) hμ hy
  exact ⟨z, hxμ.trans_le hμz, hz⟩

/-- **The mountain pass lemma at a strict local minimum.** Let `g` be smooth on a boundaryless
manifold with a strict local minimum `x`, and let `y ≠ x` lie in the connected component of `x` in
`{g < b}`, with `g y ≤ g x`. Suppose the bands `g⁻¹[c, d]` are compact whenever `g x < c` and
`d < b`. Then `g` has a critical point `z` with `g x < g z < b` that is not a local minimum. -/
theorem exists_mfderiv_eq_zero_not_isLocalMin_of_strictLocalMin (hg : ContMDiff I 𝓘(ℝ) ∞ g) {b : ℝ}
    {x y : M} (hcpt : ∀ c d, g x < c → d < b → IsCompact (g ⁻¹' Icc c d))
    (hx : ∀ᶠ z in 𝓝[≠] x, g x < g z) (hyx : g y ≤ g x) (hyx' : y ≠ x)
    (hy : y ∈ connectedComponentIn {z | g z < b} x) :
    ∃ z, g x < g z ∧ g z < b ∧ mfderiv I 𝓘(ℝ) g z = 0 ∧ ¬ IsLocalMin g z :=
  exists_mfderiv_eq_zero_not_isLocalMin_of_strictLocalMin_of_contMDiffOn
    (isOpen_lt hg.continuous continuous_const) hg.contMDiffOn hcpt hx hyx hyx' hy

end TauCeti
