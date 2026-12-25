/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Dynamics.Flow.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Data.EReal.Operations
import TauCeti.Dynamics.Entropy.Equicontinuous
import TauCeti.Dynamics.TopologicalEntropy.Inverse
import TauCeti.Topology.Instances.EReal

/-!
# Topological entropy of the time-`t` maps of a continuous flow

For a continuous real flow `ϕ` on a compact uniform space, the topological entropy of the
time-`t` map is proportional to `|t|`:
`coverEntropy (ϕ t) univ = |t| * coverEntropy (ϕ 1) univ`. In particular the entropy of a flow
depends on its time scale: the time change `t ↦ ϕ (c * t)` multiplies it by `c > 0`.

The proof compares Bowen balls at two positive times `s` and `t`. By uniform continuity of
`(u, x) ↦ ϕ u x` on the compact set `[0, s] × X`, every entourage `U` has an entourage `V` such
that `V`-close points stay `U`-close under `ϕ u` for all `u ∈ [0, s]`. Then two points that are
`V`-close along `N` steps of `ϕ s` are `U`-close along the whole flow segment of length `N * s`,
hence along `m` steps of `ϕ t` whenever `m * t ≤ N * s`. Taking `N = ⌈(t / s) * m⌉₊` gives
`coverEntropy (ϕ t) F ≤ (t / s) * coverEntropy (ϕ s) F` for every set `F`; exchanging `s` and `t`
gives equality. Negative times reduce to positive ones through the inverse homeomorphism, and
time `0` is the identity, of entropy `0`.

## Main results

* `Flow.flowBowenEntourage`: continuous-orbit closeness through a closed time window.
* `Flow.flowBowenEntourage_mono` and `Flow.flowBowenEntourage_zero`: monotonicity in the relation
  and in the time, and the value at time `0`.
* `Flow.mem_ball_flowBowenEntourage_dist_lt`: the Bowen balls of a flow on a metric space.
* `Flow.mem_flowBowenEntourage_add`: closeness on two consecutive time blocks concatenates.
* `Flow.flowBowenEntourage_comp_subset` and `Flow.flowBowenEntourage_inv`: compatibility with
  composition and inversion of relations.
* `Flow.flowBowenEntourage_subset_dynEntourage` and
  `Flow.dynEntourage_subset_flowBowenEntourage`: comparison over the window `[0, n * r]` with `n`
  steps of the time-`r` map.
* `TauCeti.exists_mem_uniformity_forall_mem_flow_mem_of_isCompact_of_isCompact`: uniform
  equicontinuity, at the points of a compact set, of the time-`u` maps for `u` in a compact set of
  times.
* `TauCeti.exists_mem_uniformity_forall_mem_flow_mem_of_isCompact`: the same at all points of a
  compact space.
* `TauCeti.dynEntourage_flow_subset`: the comparison of dynamical entourages of `ϕ s` and `ϕ t`.
* `TauCeti.coverEntropy_flow_le`, `TauCeti.coverEntropyInf_flow_le`: for `0 < s` and `0 < t`, the
  entropy of `ϕ t` on any set is at most `t / s` times that of `ϕ s`.
* `TauCeti.coverEntropy_flow_eq_div_mul`, `TauCeti.coverEntropyInf_flow_eq_div_mul`: equality.
* `TauCeti.coverEntropy_flow_of_pos`: `coverEntropy (ϕ t) F = t * coverEntropy (ϕ 1) F` for
  `t > 0`.
* `TauCeti.coverEntropy_flow_univ`: `coverEntropy (ϕ t) univ = |t| * coverEntropy (ϕ 1) univ` for
  every real `t`, on a nonempty compact space.
* `TauCeti.coverEntropyInf_flow_univ`: the same for the `liminf` entropy `coverEntropyInf`.

## References

* R. Bowen, *Entropy for group endomorphisms and homogeneous spaces*, Trans. Amer. Math. Soc. 153
  (1971), 401–414: the entropy of the time-`t` maps of a continuous flow on a compact metric space
  is `|t|` times that of the time-`1` map.
-/

public section

namespace TauCeti

open Dynamics Set Filter ExpGrowth Topology
open scoped Uniformity

variable {X : Type*}

section Comparison

variable [TopologicalSpace X]

/-- If `V`-close points stay `U`-close under `ϕ u` for `u ∈ [0, s]`, then points `V`-close along
`N` steps of `ϕ s` are `U`-close along `m` steps of `ϕ t` whenever `m * t ≤ N * s`. -/
theorem dynEntourage_flow_subset (ϕ : Flow ℝ X) {s t : ℝ} (ht : 0 < t) {U V : SetRel X X}
    (hV : ∀ x y, (x, y) ∈ V → ∀ u ∈ Icc 0 s, (ϕ u x, ϕ u y) ∈ U) {m N : ℕ}
    (hmN : m * t ≤ N * s) :
    dynEntourage (ϕ s) V N ⊆ dynEntourage (ϕ t) U m := by
  rintro ⟨x, y⟩ hxy
  rw [mem_dynEntourage] at hxy ⊢
  intro j hj
  have hjt : (j : ℝ) * t < N * s :=
    (mul_lt_mul_of_pos_right (by exact_mod_cast hj) ht).trans_le hmN
  have hjt₀ : (0 : ℝ) ≤ j * t := by positivity
  have hs : 0 < s := pos_of_mul_pos_right (hjt₀.trans_lt hjt) N.cast_nonneg
  obtain ⟨k, -, u, hu, hku, key⟩ :=
    ϕ.exists_apply_eq_apply_iterate hs (N := 0) (t := j * t) (by simpa using hjt₀)
  rw [nsmul_eq_mul] at hku
  have hkN : k < N := by
    exact_mod_cast lt_of_mul_lt_mul_right (by linarith [hu.1] : (k : ℝ) * s < N * s) hs.le
  rw [← ϕ.map_nsmul, nsmul_eq_mul, key, key]
  exact hV _ _ (hxy k hkN) _ (Ico_subset_Icc_self hu)

/-- Minimal covers for `ϕ t` at `m` steps are no larger than those for `ϕ s` at `N` steps, under
the hypotheses of `dynEntourage_flow_subset`. -/
theorem coverMincard_flow_le (ϕ : Flow ℝ X) {s t : ℝ} (ht : 0 < t) {U V : SetRel X X}
    (hV : ∀ x y, (x, y) ∈ V → ∀ u ∈ Icc 0 s, (ϕ u x, ϕ u y) ∈ U) (F : Set X) {m N : ℕ}
    (hmN : m * t ≤ N * s) :
    coverMincard (ϕ t) F U m ≤ coverMincard (ϕ s) F V N :=
  biInf_mono fun _ h ↦ h.mono_entourage (dynEntourage_flow_subset ϕ ht hV hmN)

private theorem le_natCeil_mul {s t : ℝ} (hs : 0 < s) (m : ℕ) :
    (m : ℝ) * t ≤ ⌈t / s * m⌉₊ * s := by
  have := Nat.le_ceil (t / s * m)
  calc (m : ℝ) * t = t / s * m * s := by field_simp
    _ ≤ ⌈t / s * m⌉₊ * s := mul_le_mul_of_nonneg_right this hs.le

/-- The entourage-level `limsup` comparison between `ϕ t` and `ϕ s`. -/
theorem coverEntropyEntourage_flow_le (ϕ : Flow ℝ X) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {U V : SetRel X X}
    (hV : ∀ x y, (x, y) ∈ V → ∀ u ∈ Icc 0 s, (ϕ u x, ϕ u y) ∈ U) (F : Set X) :
    coverEntropyEntourage (ϕ t) F U ≤ ((t / s : ℝ) : EReal) * coverEntropyEntourage (ϕ s) F V := by
  have hts : (0 : ℝ) < t / s := div_pos ht hs
  calc coverEntropyEntourage (ϕ t) F U
      ≤ expGrowthSup ((fun N : ℕ ↦ (coverMincard (ϕ s) F V N : ENNReal)) ∘
          fun m : ℕ ↦ ⌈t / s * m⌉₊) :=
        expGrowthSup_monotone fun m ↦ ENat.toENNReal_mono
          (coverMincard_flow_le ϕ ht hV F (le_natCeil_mul hs m))
    _ = ((t / s : ℝ) : EReal) * coverEntropyEntourage (ϕ s) F V :=
        Monotone.expGrowthSup_comp
          (fun _ _ h ↦ ENat.toENNReal_mono (coverMincard_monotone_time _ F V h))
          (EReal.tendsto_natCeil_mul_div_atTop hts.le) (EReal.coe_ne_zero.2 hts.ne')
          (EReal.coe_ne_top _)

/-- The entourage-level `liminf` comparison between `ϕ t` and `ϕ s`. -/
theorem coverEntropyInfEntourage_flow_le (ϕ : Flow ℝ X) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {U V : SetRel X X}
    (hV : ∀ x y, (x, y) ∈ V → ∀ u ∈ Icc 0 s, (ϕ u x, ϕ u y) ∈ U) (F : Set X) :
    coverEntropyInfEntourage (ϕ t) F U ≤
      ((t / s : ℝ) : EReal) * coverEntropyInfEntourage (ϕ s) F V := by
  have hts : (0 : ℝ) < t / s := div_pos ht hs
  calc coverEntropyInfEntourage (ϕ t) F U
      ≤ expGrowthInf ((fun N : ℕ ↦ (coverMincard (ϕ s) F V N : ENNReal)) ∘
          fun m : ℕ ↦ ⌈t / s * m⌉₊) :=
        expGrowthInf_monotone fun m ↦ ENat.toENNReal_mono
          (coverMincard_flow_le ϕ ht hV F (le_natCeil_mul hs m))
    _ = ((t / s : ℝ) : EReal) * coverEntropyInfEntourage (ϕ s) F V :=
        Monotone.expGrowthInf_comp
          (fun _ _ h ↦ ENat.toENNReal_mono (coverMincard_monotone_time _ F V h))
          (EReal.tendsto_natCeil_mul_div_atTop hts.le) (EReal.coe_ne_zero.2 hts.ne')
          (EReal.coe_ne_top _)

end Comparison

/-- The time-`u` maps of a real flow for `u` in a compact set `K` of times are uniformly
equicontinuous at the points of a compact set `L`: every entourage `U` has an entourage `V` such
that the pairs `(x, y) ∈ V` with `x ∈ L` stay in `U` under all of them. The point `y` need not lie
in `L`. -/
theorem exists_mem_uniformity_forall_mem_flow_mem_of_isCompact_of_isCompact [UniformSpace X]
    (ϕ : Flow ℝ X) {K : Set ℝ} (hK : IsCompact K) {L : Set X} (hL : IsCompact L)
    {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    ∃ V ∈ 𝓤 X, ∀ x ∈ L, ∀ y, (x, y) ∈ V → ∀ u ∈ K, (ϕ u x, ϕ u y) ∈ U := by
  -- `(u, x) ↦ ϕ u x` is uniformly continuous at the compact set `K ×ˢ L`: the pairs of points of
  -- `ℝ × X` whose first point lies in it and whose images are `U`-close contain the
  -- (coordinate-reordered) product of an entourage `A` of `ℝ` and an entourage `B` of `X`.
  have h := (hK.prod hL).uniformContinuousAt_of_continuousAt (fun p : ℝ × X ↦ ϕ p.1 p.2)
    (fun _ _ ↦ ϕ.cont'.continuousAt) hU
  rw [uniformity_prod_eq_prod, mem_map, mem_prod_iff] at h
  obtain ⟨A, hA, B, hB, hAB⟩ := h
  -- For `(x, y) ∈ B` and `u ∈ K`, the pair `((u, x), (u, y))` lies in that product,
  -- because `(u, u) ∈ A`.
  exact ⟨B, hB, fun x hx y hxy u hu ↦ hAB (mk_mem_prod (refl_mem_uniformity hA) hxy) ⟨hu, hx⟩⟩

section Compact

variable [UniformSpace X] [CompactSpace X] (ϕ : Flow ℝ X)

/-- On a compact uniform space, the time-`u` maps of a real flow for `u` in a compact set `K` of
times are uniformly equicontinuous: every entourage `U` has an entourage `V` whose pairs stay in
`U` under all of them. -/
theorem exists_mem_uniformity_forall_mem_flow_mem_of_isCompact {K : Set ℝ} (hK : IsCompact K)
    {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    ∃ V ∈ 𝓤 X, ∀ x y, (x, y) ∈ V → ∀ u ∈ K, (ϕ u x, ϕ u y) ∈ U := by
  simpa only [mem_univ, true_imp_iff] using
    exists_mem_uniformity_forall_mem_flow_mem_of_isCompact_of_isCompact ϕ hK isCompact_univ hU

/-- For a continuous flow on a compact uniform space and `0 < s`, `0 < t`, the topological entropy
of `ϕ t` on any set is at most `t / s` times that of `ϕ s`. -/
theorem coverEntropy_flow_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (F : Set X) :
    coverEntropy (ϕ t) F ≤ ((t / s : ℝ) : EReal) * coverEntropy (ϕ s) F := by
  refine iSup₂_le fun U hU ↦ ?_
  obtain ⟨V, hV, hVU⟩ := exists_mem_uniformity_forall_mem_flow_mem_of_isCompact ϕ
    (isCompact_Icc : IsCompact (Icc 0 s)) hU
  exact (coverEntropyEntourage_flow_le ϕ hs ht hVU F).trans <|
    mul_le_mul_of_nonneg_left (coverEntropyEntourage_le_coverEntropy _ F hV)
      (EReal.coe_nonneg.2 (div_pos ht hs).le)

/-- For a continuous flow on a compact uniform space and `0 < s`, `0 < t`, the `liminf`
topological entropy of `ϕ t` on any set is at most `t / s` times that of `ϕ s`. -/
theorem coverEntropyInf_flow_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (F : Set X) :
    coverEntropyInf (ϕ t) F ≤ ((t / s : ℝ) : EReal) * coverEntropyInf (ϕ s) F := by
  refine iSup₂_le fun U hU ↦ ?_
  obtain ⟨V, hV, hVU⟩ := exists_mem_uniformity_forall_mem_flow_mem_of_isCompact ϕ
    (isCompact_Icc : IsCompact (Icc 0 s)) hU
  exact (coverEntropyInfEntourage_flow_le ϕ hs ht hVU F).trans <|
    mul_le_mul_of_nonneg_left (coverEntropyInfEntourage_le_coverEntropyInf _ F hV)
      (EReal.coe_nonneg.2 (div_pos ht hs).le)

/-- For a continuous flow on a compact uniform space and `0 < s`, `0 < t`, the topological entropy
of `ϕ t` on any set is `t / s` times that of `ϕ s`. -/
theorem coverEntropy_flow_eq_div_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (F : Set X) :
    coverEntropy (ϕ t) F = ((t / s : ℝ) : EReal) * coverEntropy (ϕ s) F :=
  (coverEntropy_flow_le ϕ hs ht F).antisymm
    ((EReal.coe_mul_le_iff_le_coe_inv_mul (div_pos ht hs)).2
      (inv_div t s ▸ coverEntropy_flow_le ϕ ht hs F))

/-- For a continuous flow on a compact uniform space and `0 < s`, `0 < t`, the `liminf`
topological entropy of `ϕ t` on any set is `t / s` times that of `ϕ s`. -/
theorem coverEntropyInf_flow_eq_div_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (F : Set X) :
    coverEntropyInf (ϕ t) F = ((t / s : ℝ) : EReal) * coverEntropyInf (ϕ s) F :=
  (coverEntropyInf_flow_le ϕ hs ht F).antisymm
    ((EReal.coe_mul_le_iff_le_coe_inv_mul (div_pos ht hs)).2
      (inv_div t s ▸ coverEntropyInf_flow_le ϕ ht hs F))

/-- For a continuous flow on a compact uniform space and `t > 0`, the topological entropy of the
time-`t` map on any set is `t` times that of the time-`1` map. -/
theorem coverEntropy_flow_of_pos {t : ℝ} (ht : 0 < t) (F : Set X) :
    coverEntropy (ϕ t) F = t * coverEntropy (ϕ 1) F := by
  simpa using coverEntropy_flow_eq_div_mul ϕ one_pos ht F

/-- For a continuous flow on a compact uniform space and `t > 0`, the `liminf` topological entropy
of the time-`t` map on any set is `t` times that of the time-`1` map. -/
theorem coverEntropyInf_flow_of_pos {t : ℝ} (ht : 0 < t) (F : Set X) :
    coverEntropyInf (ϕ t) F = t * coverEntropyInf (ϕ 1) F := by
  simpa using coverEntropyInf_flow_eq_div_mul ϕ one_pos ht F

/-- For a continuous flow on a nonempty compact uniform space, the topological entropy of the
time-`t` map is `|t|` times that of the time-`1` map, for every real `t`. -/
theorem coverEntropy_flow_univ [Nonempty X] (t : ℝ) :
    coverEntropy (ϕ t) univ = |t| * coverEntropy (ϕ 1) univ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht, ← coverEntropy_flow_of_pos ϕ (neg_pos.2 ht) univ,
      show ϕ t = ⇑(ϕ.toHomeomorph (-t)).symm by rw [ϕ.coe_toHomeomorph_symm, neg_neg],
      Homeomorph.coverEntropy_symm_univ, ϕ.coe_toHomeomorph]
  · rw [Flow.map_zero, abs_zero, EReal.coe_zero, zero_mul]
    exact coverEntropy_id_eq_zero isCompact_univ.totallyBounded univ_nonempty
  · rw [abs_of_pos ht]
    exact coverEntropy_flow_of_pos ϕ ht univ

/-- For a continuous flow on a nonempty compact uniform space, the `liminf` topological entropy of
the time-`t` map is `|t|` times that of the time-`1` map, for every real `t`. -/
theorem coverEntropyInf_flow_univ [Nonempty X] (t : ℝ) :
    coverEntropyInf (ϕ t) univ = |t| * coverEntropyInf (ϕ 1) univ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht, ← coverEntropyInf_flow_of_pos ϕ (neg_pos.2 ht) univ,
      show ϕ t = ⇑(ϕ.toHomeomorph (-t)).symm by rw [ϕ.coe_toHomeomorph_symm, neg_neg],
      Homeomorph.coverEntropyInf_symm_univ, ϕ.coe_toHomeomorph]
  · rw [Flow.map_zero, abs_zero, EReal.coe_zero, zero_mul]
    refine le_antisymm ?_ (coverEntropyInf_nonneg id univ_nonempty)
    exact (coverEntropyInf_le_coverEntropy id univ).trans
      (coverEntropy_id_eq_zero isCompact_univ.totallyBounded univ_nonempty).le
  · rw [abs_of_pos ht]
    exact coverEntropyInf_flow_of_pos ϕ ht univ

end Compact

end TauCeti

namespace Flow

open Dynamics Set
open scoped SetRel

variable {X : Type*} [TopologicalSpace X]

/-- Pairs whose flow orbits stay in `U` at each time in the closed interval `[0,t]`. -/
def flowBowenEntourage (ϕ : Flow ℝ X) (U : SetRel X X) (t : ℝ) : SetRel X X :=
  {p | ∀ s ∈ Icc 0 t, (ϕ s p.1, ϕ s p.2) ∈ U}

/-- Membership in a flow Bowen entourage means staying close at every time of the window. -/
@[simp]
theorem mem_flowBowenEntourage_iff (ϕ : Flow ℝ X) {U : SetRel X X} {t : ℝ} {x y : X} :
    (x, y) ∈ flowBowenEntourage ϕ U t ↔ ∀ s ∈ Icc 0 t, (ϕ s x, ϕ s y) ∈ U :=
  Iff.rfl

/-- Flow Bowen entourages grow with the relation and shrink as the time grows. -/
@[gcongr]
theorem flowBowenEntourage_mono (ϕ : Flow ℝ X) {U V : SetRel X X} {t t' : ℝ} (hUV : U ⊆ V)
    (ht : t' ≤ t) : flowBowenEntourage ϕ U t ⊆ flowBowenEntourage ϕ V t' :=
  fun _ hp s hs ↦ hUV (hp s ⟨hs.1, hs.2.trans ht⟩)

/-- At time `0` the flow Bowen entourage of a relation is the relation itself. -/
@[simp]
theorem flowBowenEntourage_zero (ϕ : Flow ℝ X) (U : SetRel X X) :
    flowBowenEntourage ϕ U 0 = U := by
  ext ⟨x, y⟩
  simp

/-- Bowen closeness on two consecutive time blocks concatenates: closeness through `[0, a]`,
followed by closeness of the time-`a` images through `[0, b]`, gives closeness through
`[0, a + b]`. -/
theorem mem_flowBowenEntourage_add (ϕ : Flow ℝ X) {U : SetRel X X} {a b : ℝ} {x y : X}
    (h₁ : (x, y) ∈ flowBowenEntourage ϕ U a) (h₂ : (ϕ a x, ϕ a y) ∈ flowBowenEntourage ϕ U b) :
    (x, y) ∈ flowBowenEntourage ϕ U (a + b) := by
  rw [mem_flowBowenEntourage_iff] at h₁ h₂ ⊢
  intro t ht
  by_cases hta : t ≤ a
  · exact h₁ t ⟨ht.1, hta⟩
  · have h := h₂ (t - a) ⟨by linarith, by linarith [ht.2]⟩
    rwa [← ϕ.map_add, ← ϕ.map_add, sub_add_cancel] at h

/-- Composing flow Bowen entourages over the same window lands in the Bowen entourage of the
composite relation. -/
theorem flowBowenEntourage_comp_subset (ϕ : Flow ℝ X) (U V : SetRel X X) (t : ℝ) :
    flowBowenEntourage ϕ U t ○ flowBowenEntourage ϕ V t ⊆ flowBowenEntourage ϕ (U ○ V) t := by
  rintro ⟨x, y⟩ ⟨z, hxz, hzy⟩ s hs
  exact SetRel.prodMk_mem_comp (hxz s hs) (hzy s hs)

/-- The inverse of a flow Bowen entourage is the Bowen entourage of the inverse relation. -/
@[simp]
theorem flowBowenEntourage_inv (ϕ : Flow ℝ X) (U : SetRel X X) (t : ℝ) :
    (flowBowenEntourage ϕ U t).inv = flowBowenEntourage ϕ U.inv t := by
  ext ⟨x, y⟩
  simp [SetRel.mem_inv]

/-- Closeness through the window `[0, n * r]` gives closeness along `n` steps of the time-`r`
map. -/
theorem flowBowenEntourage_subset_dynEntourage (ϕ : Flow ℝ X) (U : SetRel X X) {r : ℝ}
    (hr : 0 ≤ r) (n : ℕ) :
    flowBowenEntourage ϕ U (n * r) ⊆ dynEntourage (ϕ r) U n := by
  rintro ⟨x, y⟩ hxy
  rw [mem_dynEntourage]
  intro j hj
  rw [← ϕ.map_nsmul, nsmul_eq_mul]
  exact ϕ.mem_flowBowenEntourage_iff.1 hxy _ ⟨by positivity, by gcongr⟩

/-- If `V`-close points stay `U`-close through the time window `[0, r]`, then points `V`-close
along `n ≥ 1` steps of the time-`r` map are `U`-close through the window `[0, n * r]`. For `n = 0`
this fails, since the hypothesis on the pair of points is then empty. -/
theorem dynEntourage_subset_flowBowenEntourage (ϕ : Flow ℝ X) {U V : SetRel X X} {r : ℝ}
    (hV : ∀ x y, (x, y) ∈ V → ∀ u ∈ Icc 0 r, (ϕ u x, ϕ u y) ∈ U) {n : ℕ} (hn : 0 < n) :
    dynEntourage (ϕ r) V n ⊆ flowBowenEntourage ϕ U (n * r) := by
  rintro ⟨x, y⟩ hxy
  rw [mem_dynEntourage] at hxy
  induction n, hn using Nat.le_induction with
  | base =>
    simpa using hV x y (by simpa using hxy 0 one_pos)
  | succ n _ ih =>
    rw [Nat.cast_add_one, add_one_mul]
    refine ϕ.mem_flowBowenEntourage_add (ih fun k hk ↦ hxy k (hk.trans n.lt_succ_self)) ?_
    have h := hxy n n.lt_succ_self
    rw [← ϕ.map_nsmul, nsmul_eq_mul] at h
    exact ϕ.mem_flowBowenEntourage_iff.2 (hV _ _ h)

/-- Closeness through the window `[0,t]` for the time change by `c > 0` is closeness through the
window `[0,c * t]` for the original flow. -/
theorem flowBowenEntourage_timeChange (ϕ : Flow ℝ X) (U : SetRel X X) {c : ℝ} (hc : 0 < c)
    (t : ℝ) : flowBowenEntourage (ϕ.timeChange c) U t = flowBowenEntourage ϕ U (c * t) := by
  ext ⟨x, y⟩
  simp only [mem_flowBowenEntourage_iff, timeChange_apply, mem_Icc]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦
    h _ ⟨mul_nonneg hc.le hs.1, mul_le_mul_of_nonneg_left hs.2 hc.le⟩⟩
  have hs' : c * (s / c) = s := mul_div_cancel₀ s hc.ne'
  rw [← hs']
  exact h _ ⟨div_nonneg hs.1 hc.le, (div_le_iff₀' hc).2 hs.2⟩

section Metric

variable {X : Type*} [PseudoMetricSpace X] {ϕ : Flow ℝ X} {x y : X} {ε ε' t t' : ℝ}

/-- Membership in the Bowen ball of a flow: the orbits stay `ε`-close up to time `t`. -/
theorem mem_ball_flowBowenEntourage_dist_lt :
    y ∈ SetRel.ball (flowBowenEntourage ϕ {p | dist p.1 p.2 < ε} t) x ↔
      ∀ s ∈ Icc 0 t, dist (ϕ s y) (ϕ s x) < ε := by
  simp

/-- Bowen balls of a flow shrink as the time grows and grow with the scale. -/
theorem ball_flowBowenEntourage_dist_lt_subset (hε : ε ≤ ε') (ht : t' ≤ t) :
    SetRel.ball (flowBowenEntourage ϕ {p | dist p.1 p.2 < ε} t) x ⊆
      SetRel.ball (flowBowenEntourage ϕ {p | dist p.1 p.2 < ε'} t') x :=
  SetRel.ball_mono (flowBowenEntourage_mono ϕ (fun _ hp ↦ lt_of_lt_of_le hp hε) ht) x

/-- At time `0` the Bowen ball of a flow is the metric ball. -/
theorem ball_flowBowenEntourage_dist_lt_zero :
    SetRel.ball (flowBowenEntourage ϕ {p | dist p.1 p.2 < ε} 0) x = Metric.ball x ε := by
  ext y
  simp

end Metric

end Flow
