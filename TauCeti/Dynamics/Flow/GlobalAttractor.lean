/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Global attractors of continuous semiflows

This file develops the abstract theory of global attractors for semigroups of continuous self-maps
`S : ℝ≥0 → X → X` on a metric space `X`. Joint continuity in `(t, x)` is not assumed, nor is
`S 0 = id` required for the existence theorem.

## Main definitions

* `TauCeti.Attracts`: `S t '' D` eventually lies in every `ε`-thickening of `A`.
* `TauCeti.IsAbsorbing`: every bounded set is eventually mapped into `B`.
* `TauCeti.IsAsymptoticallyCompact`: every sequence `S (t n) (x n)` with `x n ∈ B` and `t n → ∞`
  has a cluster point.
* `TauCeti.IsGlobalAttractor`: a compact invariant set attracting every bounded set uniformly.

## Main results

* `TauCeti.mem_omegaLimit_atTop_iff_exists_tendsto`: sequential characterization of `ω(B)`.
* `TauCeti.nonempty_omegaLimit_of_isAsymptoticallyCompact`,
  `TauCeti.isCompact_omegaLimit_of_isAsymptoticallyCompact`,
  `TauCeti.image_omegaLimit_eq_of_isAsymptoticallyCompact`,
  `TauCeti.attracts_omegaLimit_of_isAsymptoticallyCompact`: properties of `ω(B)`.
* `TauCeti.isGlobalAttractor_omegaLimit`: Temam's existence criterion.
* `TauCeti.isGlobalAttractor_omegaLimit_of_isCompact`,
  `TauCeti.isGlobalAttractor_iInter_image_of_isCompact`: compact absorbing set corollaries.
* `TauCeti.IsGlobalAttractor.unique`, `TauCeti.IsGlobalAttractor.isGreatest_isBounded_invariant`,
  `TauCeti.IsGlobalAttractor.subset_of_isClosed_attracts`,
  `TauCeti.IsGlobalAttractor.omegaLimit_eq`, `TauCeti.exists_isGlobalAttractor_iff`: uniqueness,
  extremality, absorbing-set independence, and existence characterization.
* `TauCeti.IsGlobalAttractor.isPreconnected_of_subset_isPreconnected` and
  `TauCeti.IsGlobalAttractor.isConnected_of_normedSpace`: connectedness of global attractors.

## References

* R. Temam, *Infinite-Dimensional Dynamical Systems in Mechanics and Physics*, second edition,
  Springer, 1997, Chapter I, Theorem 1.1.
* M. B. Erdogan and N. Tzirakis, *Dispersive Partial Differential Equations*, Cambridge University
  Press, 2016, Section 5.4, Theorem 5.16.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace TauCeti

/-! ### Core definitions -/

/-- A set `A` attracts `D` uniformly under `S`: for every `ε > 0`, `S t` eventually maps `D` into
the `ε`-thickening of `A`. -/
@[expose] def Attracts {X : Type*} [PseudoMetricSpace X] (S : ℝ≥0 → X → X) (A D : Set X) : Prop :=
  ∀ ε > 0, ∀ᶠ t in Filter.atTop, MapsTo (S t) D (Metric.thickening ε A)

/-- A set `B` is absorbing for the maps `S t`: every bounded set is mapped into `B` from some time
on. -/
@[expose] def IsAbsorbing {X : Type*} [Bornology X] (S : ℝ≥0 → X → X) (B : Set X) : Prop :=
  ∀ D : Set X, Bornology.IsBounded D → ∀ᶠ t in Filter.atTop, MapsTo (S t) D B

/-- The maps `S t` are asymptotically compact on `B`: for `xₙ ∈ B` and `tₙ → ∞`, the sequence
`S tₙ xₙ` has a cluster point, and so a convergent subsequence. -/
@[expose] def IsAsymptoticallyCompact {X : Type*} [TopologicalSpace X] (S : ℝ≥0 → X → X)
    (B : Set X) : Prop :=
  ∀ (t : ℕ → ℝ≥0) (x : ℕ → X), Filter.Tendsto t Filter.atTop Filter.atTop → (∀ n, x n ∈ B) →
    ∃ y, MapClusterPt y Filter.atTop (fun n ↦ S (t n) (x n))

/-- `A` is a global attractor of the maps `S t`: a compact invariant set that attracts every bounded
set uniformly. -/
structure IsGlobalAttractor {X : Type*} [PseudoMetricSpace X] (S : ℝ≥0 → X → X) (A : Set X) :
    Prop where
  /-- The attractor is compact. -/
  isCompact : IsCompact A
  /-- The attractor is invariant. -/
  image_eq (t : ℝ≥0) : S t '' A = A
  /-- The attractor attracts every bounded set uniformly: from some time on, the image of the set
  lies in the `ε`-neighbourhood of the attractor. -/
  attracts (D : Set X) (hD : Bornology.IsBounded D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, MapsTo (S t) D (Metric.thickening ε A)

/-! ### Basic properties of attraction, absorption, and asymptotic compactness -/

section Basic

variable {X : Type*} {S : ℝ≥0 → X → X}

theorem Attracts.mono_left [PseudoMetricSpace X] {A A' D : Set X} (hsub : A ⊆ A')
    (h : Attracts S A D) : Attracts S A' D :=
  fun ε hε ↦ (h ε hε).mono fun _ ht ↦ ht.mono_right (Metric.thickening_subset_of_subset ε hsub)

theorem Attracts.mono_right [PseudoMetricSpace X] {A D D' : Set X} (hsub : D' ⊆ D)
    (h : Attracts S A D) : Attracts S A D' :=
  fun ε hε ↦ (h ε hε).mono fun _ ht ↦ ht.mono_left hsub

/-- For a nonempty set `A`, uniform attraction is equivalent to the `Metric.infDist` formulation. -/
theorem attracts_iff_infDist [PseudoMetricSpace X] {A D : Set X} (hA : A.Nonempty) :
    Attracts S A D ↔ ∀ ε > 0, ∀ᶠ t in atTop, ∀ x ∈ D, Metric.infDist (S t x) A < ε := by
  simp only [Attracts, MapsTo, Metric.mem_thickening_iff_infDist_lt hA]

/-- For a compact set `A`, uniform attraction is equivalent to entering every open neighbourhood. -/
theorem attracts_iff_isOpen [PseudoMetricSpace X] {A D : Set X} (hA : IsCompact A) :
    Attracts S A D ↔ ∀ U : Set X, IsOpen U → A ⊆ U → ∀ᶠ t in atTop, MapsTo (S t) D U := by
  refine ⟨fun h U hU hAU ↦ ?_, fun h ε hε ↦
    h (Metric.thickening ε A) Metric.isOpen_thickening (Metric.self_subset_thickening hε A)⟩
  obtain ⟨ε, hε, hthick⟩ := hA.exists_thickening_subset_open hU hAU
  exact (h ε hε).mono fun _ ht ↦ ht.mono_right hthick

theorem IsAbsorbing.mono [Bornology X] {B B' : Set X} (hsub : B ⊆ B') (habs : IsAbsorbing S B) :
    IsAbsorbing S B' := fun D hD ↦ (habs D hD).mono fun _ ht ↦ ht.mono_right hsub

theorem IsAbsorbing.nonempty [Bornology X] [Nonempty X] {B : Set X} (habs : IsAbsorbing S B) :
    B.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨t, ht⟩ := (habs {x₀} Bornology.isBounded_singleton).exists
  exact ⟨S t x₀, ht rfl⟩

theorem IsAsymptoticallyCompact.mono [TopologicalSpace X] {B B' : Set X} (hsub : B' ⊆ B)
    (hac : IsAsymptoticallyCompact S B) : IsAsymptoticallyCompact S B' :=
  fun t x ht hx ↦ hac t x ht fun n ↦ hsub (hx n)

/-- In a first-countable space, asymptotic compactness on `B` is equivalent to every sequence
`S (t n) (x n)` with `x n ∈ B` and `t n → ∞` admitting a convergent subsequence. -/
theorem isAsymptoticallyCompact_iff_exists_subseq [TopologicalSpace X] [FirstCountableTopology X]
    {B : Set X} :
    IsAsymptoticallyCompact S B ↔
      ∀ (t : ℕ → ℝ≥0) (x : ℕ → X), Tendsto t atTop atTop → (∀ n, x n ∈ B) →
        ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (fun n ↦ S (t (φ n)) (x (φ n))) atTop (𝓝 y) := by
  refine ⟨fun hac t x ht hx ↦ ?_, fun h t x ht hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hac t x ht hx; obtain ⟨φ, hφ, hlim⟩ := hy.tendsto_subseq
    exact ⟨y, φ, hφ, hlim⟩
  · obtain ⟨y, φ, hφ, hlim⟩ := h t x ht hx
    exact ⟨y, hlim.mapClusterPt.of_comp hφ.tendsto_atTop⟩

/-- If `S t` eventually carries `B` into a compact set `K`, then `S` is asymptotically compact
on `B`. -/
theorem isAsymptoticallyCompact_of_isCompact_eventually_mapsTo [TopologicalSpace X] {B K : Set X}
    (hK : IsCompact K) (hBK : ∀ᶠ t in atTop, MapsTo (S t) B K) : IsAsymptoticallyCompact S B :=
  fun _ _ ht hx ↦
    let ⟨y, _, hy⟩ := hK.exists_mapClusterPt
      (le_principal_iff.mpr ((ht.eventually hBK).mono fun n hn ↦ hn (hx n)))
    ⟨y, hy⟩

/-- Every compact absorbing set makes `S` asymptotically compact on itself. -/
theorem IsAbsorbing.isAsymptoticallyCompact_of_isCompact [PseudoMetricSpace X] {B : Set X}
    (habs : IsAbsorbing S B) (hB : IsCompact B) : IsAsymptoticallyCompact S B :=
  isAsymptoticallyCompact_of_isCompact_eventually_mapsTo hB (habs B hB.isBounded)

end Basic

/-! ### Properties of `omegaLimit` under asymptotic compactness -/

section OmegaLimit

variable {X : Type*} {S : ℝ≥0 → X → X}

private lemma exists_ge_dist_lt_of_mem_omegaLimit [PseudoMetricSpace X] {B : Set X} {y : X}
    (hy : y ∈ omegaLimit atTop S B) (T : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ≥0, T ≤ t ∧ ∃ x ∈ B, dist (S t x) y < r :=
  Filter.frequently_atTop.mp
    ((mem_omegaLimit_iff_frequently atTop S B y).mp hy _ (Metric.ball_mem_nhds y hr)) T

/-- Any cluster point of a sequence `S (t n) (x n)` with `x n ∈ B` and `t n → ∞` belongs to
`omegaLimit atTop S B`. -/
theorem mem_omegaLimit_atTop_of_mapClusterPt [TopologicalSpace X] {B : Set X} {t : ℕ → ℝ≥0}
    {x : ℕ → X} {y : X} (ht : Tendsto t atTop atTop) (hx : ∀ n, x n ∈ B)
    (hy : MapClusterPt y atTop (fun n ↦ S (t n) (x n))) :
    y ∈ omegaLimit atTop S B :=
  (mem_omegaLimit_iff_frequently atTop S B y).mpr fun U hU ↦ Filter.frequently_atTop.mpr fun T ↦
    let ⟨n, hnU, hnT⟩ := ((mapClusterPt_iff_frequently.mp hy U hU).and_eventually
      (ht.eventually (eventually_ge_atTop T))).exists
    ⟨t n, hnT, x n, hx n, hnU⟩

/-- Sequential characterization of `omegaLimit Filter.atTop S B` in a pseudometric space. -/
theorem mem_omegaLimit_atTop_iff_exists_tendsto [PseudoMetricSpace X] (S : ℝ≥0 → X → X)
    (B : Set X) (y : X) :
    y ∈ omegaLimit atTop S B ↔
      ∃ (t : ℕ → ℝ≥0) (x : ℕ → X), Tendsto t atTop atTop ∧ (∀ n, x n ∈ B) ∧
        Tendsto (fun n ↦ S (t n) (x n)) atTop (𝓝 y) := by
  refine ⟨fun hy ↦ ?_, fun ⟨_, _, ht, hx, hlim⟩ ↦
    mem_omegaLimit_atTop_of_mapClusterPt ht hx hlim.mapClusterPt⟩
  choose t ht x hx hdist using fun n : ℕ ↦
    exists_ge_dist_lt_of_mem_omegaLimit hy n (r := 1 / (n + 1 : ℝ)) (by positivity)
  refine ⟨t, x, tendsto_atTop_mono ht tendsto_natCast_atTop_atTop, hx, Metric.tendsto_atTop.mpr
    fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ (hdist n).trans_le
    (((one_div_le_one_div (by positivity) (by positivity)).mpr ?_).trans hN.le)⟩
  exact_mod_cast Nat.add_le_add_right hn 1

/-- If `S t` eventually maps `B` into a closed set `C`, then `omegaLimit atTop S B ⊆ C`. -/
theorem omegaLimit_subset_of_isClosed_of_eventually_mapsTo [TopologicalSpace X] {B C : Set X}
    (hC : IsClosed C) (hBC : ∀ᶠ t in atTop, MapsTo (S t) B C) :
    omegaLimit atTop S B ⊆ C :=
  (omegaLimit_subset_closure_image2 atTop S B hBC).trans
    (closure_minimal (image2_subset_iff.mpr fun _ ht _ hx ↦ ht hx) hC)

/-- If `S t` eventually maps `B` into `B`, then `omegaLimit atTop S B ⊆ closure B`. -/
theorem omegaLimit_subset_closure_of_eventually_mapsTo [TopologicalSpace X] {B : Set X}
    (hBB : ∀ᶠ t in atTop, MapsTo (S t) B B) : omegaLimit atTop S B ⊆ closure B :=
  omegaLimit_subset_of_isClosed_of_eventually_mapsTo isClosed_closure
    (hBB.mono fun _ ht ↦ ht.mono_right subset_closure)

/-- If `B` is nonempty and `S` is asymptotically compact on `B`, then `omegaLimit atTop S B` is
nonempty. -/
theorem nonempty_omegaLimit_of_isAsymptoticallyCompact [TopologicalSpace X] {B : Set X}
    (hB : B.Nonempty) (hac : IsAsymptoticallyCompact S B) :
    (omegaLimit atTop S B).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hB
  obtain ⟨y, hy⟩ := hac (fun n : ℕ ↦ (n : ℝ≥0)) (fun _ ↦ x₀) tendsto_natCast_atTop_atTop
    (fun _ ↦ hx₀)
  exact ⟨y, mem_omegaLimit_atTop_of_mapClusterPt tendsto_natCast_atTop_atTop (fun _ ↦ hx₀) hy⟩

private lemma tendsto_of_dist_lt_one_div_succ [PseudoMetricSpace X] {u y : ℕ → X} {z : X}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hu : Tendsto (u ∘ φ) atTop (𝓝 z))
    (hdist : ∀ k, dist (u k) (y k) < 1 / (k + 1 : ℝ)) :
    Tendsto (y ∘ φ) atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h2 : dist (u (φ n)) (y (φ n)) < ε / 2 := by
    refine (hdist (φ n)).trans_le
      (((one_div_le_one_div (by positivity) (by positivity)).mpr ?_).trans hN₂.le)
    exact_mod_cast Nat.add_le_add_right ((le_of_max_le_right hn).trans (hφ.id_le n)) 1
  calc dist (y (φ n)) z ≤ dist (u (φ n)) (y (φ n)) + dist (u (φ n)) z := dist_triangle_left _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 (hN₁ n (le_of_max_le_left hn))
    _ = ε := add_halves ε

/-- If `S` is asymptotically compact on `B`, then `omegaLimit atTop S B` is compact. -/
theorem isCompact_omegaLimit_of_isAsymptoticallyCompact [PseudoMetricSpace X] {B : Set X}
    (hac : IsAsymptoticallyCompact S B) : IsCompact (omegaLimit atTop S B) := by
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  choose t ht x hx hdist using fun k : ℕ ↦
    exists_ge_dist_lt_of_mem_omegaLimit (hy k) k (r := 1 / (k + 1 : ℝ)) (by positivity)
  obtain ⟨z, hz⟩ := hac t x (tendsto_atTop_mono ht tendsto_natCast_atTop_atTop) hx
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hz.tendsto_subseq
  have hy_lim := tendsto_of_dist_lt_one_div_succ hφ_mono hφ_lim hdist
  exact ⟨z, (isClosed_omegaLimit atTop S B).mem_of_tendsto hy_lim
    (Eventually.of_forall fun n ↦ hy (φ n)), φ, hφ_mono, hy_lim⟩

/-- Positive invariance of `omegaLimit atTop S B` under a continuous semigroup map `S t`. -/
theorem image_omegaLimit_subset [TopologicalSpace X] (hadd : ∀ s t x, S (s + t) x = S s (S t x))
    {t : ℝ≥0} (hcont : Continuous (S t)) (B : Set X) :
    S t '' omegaLimit atTop S B ⊆ omegaLimit atTop S B :=
  image_subset_iff.mpr
    ((mapsTo_omegaLimit B (mapsTo_id B) (fun s x ↦ (hadd t s x).symm) hcont).mono_right
      (omegaLimit_subset_of_tendsto S B (tendsto_atTop_mono (fun _ ↦ le_add_self) tendsto_id)))

/-- Full invariance `S t '' omegaLimit atTop S B = omegaLimit atTop S B` under asymptotic
compactness. -/
theorem image_omegaLimit_eq_of_isAsymptoticallyCompact [MetricSpace X]
    (hadd : ∀ s t x, S (s + t) x = S s (S t x)) {t : ℝ≥0} (hcont : Continuous (S t)) {B : Set X}
    (hac : IsAsymptoticallyCompact S B) :
    S t '' omegaLimit atTop S B = omegaLimit atTop S B := by
  refine Subset.antisymm (image_omegaLimit_subset hadd hcont B) fun y hy ↦ ?_
  obtain ⟨r, x, hr, hx, hlim⟩ := (mem_omegaLimit_atTop_iff_exists_tendsto S B y).mp hy
  obtain ⟨N, hN⟩ := (hr.eventually (eventually_ge_atTop t)).exists_forall_of_atTop
  let u : ℕ → ℝ≥0 := fun n ↦ r (n + N) - t
  have hu : Tendsto u atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hr) (M + t)
    exact ⟨K, fun n hn ↦ le_tsub_of_add_le_right (hK (n + N) (hn.trans (Nat.le_add_right n N)))⟩
  have hx' : ∀ n, x (n + N) ∈ B := fun n ↦ hx (n + N)
  obtain ⟨z, hz⟩ := hac u (fun n ↦ x (n + N)) hu hx'
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hz.tendsto_subseq
  have h2 : Tendsto (fun n ↦ S t (S (u (φ n)) (x (φ n + N)))) atTop (𝓝 y) := by
    have heq : (fun n ↦ S t (S (u (φ n)) (x (φ n + N)))) =
        fun n ↦ S (r (φ n + N)) (x (φ n + N)) := funext fun n ↦ by
      rw [← hadd, add_tsub_cancel_of_le (hN (φ n + N) (Nat.le_add_left N (φ n)))]
    rw [heq]; exact hlim.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
  exact ⟨z, mem_omegaLimit_atTop_of_mapClusterPt hu hx' hz,
    tendsto_nhds_unique ((hcont.tendsto z).comp hφ_lim) h2⟩

/-- Under asymptotic compactness on `B`, `omegaLimit atTop S B` attracts `B` uniformly. -/
theorem attracts_omegaLimit_of_isAsymptoticallyCompact [PseudoMetricSpace X] {B : Set X}
    (hac : IsAsymptoticallyCompact S B) : Attracts S (omegaLimit atTop S B) B := by
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ t in atTop, ∃ x ∈ B, S t x ∉ Metric.thickening ε (omegaLimit atTop S B) := by
    simpa only [Filter.not_eventually, MapsTo, not_forall, exists_prop] using hnot
  choose t ht x hx hnotmem using fun n : ℕ ↦ Filter.frequently_atTop.mp hfreq n
  have ht_top : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨y, hy⟩ := hac t x ht_top hx
  obtain ⟨n, hn⟩ := (mapClusterPt_iff_frequently.mp hy _ (Metric.ball_mem_nhds y hε)).exists
  exact hnotmem n (Metric.ball_subset_thickening (mem_omegaLimit_atTop_of_mapClusterPt ht_top hx hy)
    ε hn)

/-- If `B` is absorbing and `A` attracts `B`, then under the semigroup law `A` attracts every
bounded set. -/
theorem attracts_of_isAbsorbing [PseudoMetricSpace X] (hadd : ∀ s t x, S (s + t) x = S s (S t x))
    {A B : Set X} (habs : IsAbsorbing S B) (hatt : Attracts S A B) :
    ∀ D : Set X, Bornology.IsBounded D → Attracts S A D := by
  intro D hD ε hε
  obtain ⟨T₁, hT₁⟩ := (habs D hD).exists
  obtain ⟨T₂, hT₂⟩ := (hatt ε hε).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨T₂ + T₁, fun t ht x hx ↦ ?_⟩
  rw [← add_tsub_cancel_of_le ((le_add_left le_rfl).trans ht), add_comm, hadd]
  exact hT₂ (t - T₁) (le_tsub_of_add_le_right ht) (hT₁ hx)

end OmegaLimit

/-! ### Existence of global attractors (Temam's criterion) -/

section Existence

variable {X : Type*} [MetricSpace X] {S : ℝ≥0 → X → X}

/-- **Temam's criterion.** If the maps `S t` are continuous, satisfy `S (s + t) = S s ∘ S t`, and
have an absorbing set `B` on which they are asymptotically compact, then the ω-limit set of `B` is
a global attractor. Continuity in `t` is not assumed. -/
theorem isGlobalAttractor_omegaLimit (hadd : ∀ s t x, S (s + t) x = S s (S t x))
    (hcont : ∀ t, Continuous (S t)) {B : Set X} (habs : IsAbsorbing S B)
    (hac : IsAsymptoticallyCompact S B) : IsGlobalAttractor S (omegaLimit Filter.atTop S B) where
  isCompact := isCompact_omegaLimit_of_isAsymptoticallyCompact hac
  image_eq t := image_omegaLimit_eq_of_isAsymptoticallyCompact hadd (hcont t) hac
  attracts D hD :=
    attracts_of_isAbsorbing hadd habs (attracts_omegaLimit_of_isAsymptoticallyCompact hac) D hD

/-- Existence form of Temam's criterion. -/
theorem exists_isGlobalAttractor (hadd : ∀ s t x, S (s + t) x = S s (S t x))
    (hcont : ∀ t, Continuous (S t)) {B : Set X} (habs : IsAbsorbing S B)
    (hac : IsAsymptoticallyCompact S B) : ∃ A : Set X, IsGlobalAttractor S A :=
  ⟨omegaLimit atTop S B, isGlobalAttractor_omegaLimit hadd hcont habs hac⟩

/-- Compact absorbing set corollary: if `B` is compact and absorbing, then `omegaLimit atTop S B`
is a global attractor. -/
theorem isGlobalAttractor_omegaLimit_of_isCompact (hadd : ∀ s t x, S (s + t) x = S s (S t x))
    (hcont : ∀ t, Continuous (S t)) {B : Set X} (hB : IsCompact B) (habs : IsAbsorbing S B) :
    IsGlobalAttractor S (omegaLimit Filter.atTop S B) :=
  isGlobalAttractor_omegaLimit hadd hcont habs (habs.isAsymptoticallyCompact_of_isCompact hB)

/-- For a positively invariant compact set `B`, the ω-limit set equals `⋂ t : ℝ≥0, S t '' B`. -/
theorem omegaLimit_eq_iInter_image_of_isCompact_mapsTo
    (hadd : ∀ s t x, S (s + t) x = S s (S t x)) (hcont : ∀ t, Continuous (S t)) {B : Set X}
    (hB : IsCompact B) (hinv : ∀ t : ℝ≥0, MapsTo (S t) B B) :
    omegaLimit atTop S B = ⋂ t : ℝ≥0, S t '' B := by
  refine Subset.antisymm (subset_iInter fun t ↦ ?_) fun y hy ↦ ?_
  · refine omegaLimit_subset_of_isClosed_of_eventually_mapsTo (hB.image (hcont t)).isClosed
      (eventually_atTop.mpr ⟨t, fun s hs x hx ↦ ?_⟩)
    rw [← add_tsub_cancel_of_le hs, hadd]
    exact ⟨S (s - t) x, hinv (s - t) hx, rfl⟩
  · choose x hx hSx using fun n : ℕ ↦ mem_iInter.mp hy (n : ℝ≥0)
    refine (mem_omegaLimit_atTop_iff_exists_tendsto S B y).mpr
      ⟨fun n : ℕ ↦ (n : ℝ≥0), x, tendsto_natCast_atTop_atTop, hx, ?_⟩
    simp_rw [hSx]; exact tendsto_const_nhds

/-- If `B` is compact, positively invariant, and absorbing, then `⋂ t : ℝ≥0, S t '' B` is a global
attractor. -/
theorem isGlobalAttractor_iInter_image_of_isCompact (hadd : ∀ s t x, S (s + t) x = S s (S t x))
    (hcont : ∀ t, Continuous (S t)) {B : Set X} (hB : IsCompact B)
    (hinv : ∀ t : ℝ≥0, MapsTo (S t) B B) (habs : IsAbsorbing S B) :
    IsGlobalAttractor S (⋂ t : ℝ≥0, S t '' B) := by
  rw [← omegaLimit_eq_iInter_image_of_isCompact_mapsTo hadd hcont hB hinv]
  exact isGlobalAttractor_omegaLimit_of_isCompact hadd hcont hB habs

end Existence

/-! ### Uniqueness, maximality, minimality, and structure of global attractors -/

namespace IsGlobalAttractor

variable {X : Type*} {S : ℝ≥0 → X → X}

theorem isClosed [MetricSpace X] {A : Set X} (hA : IsGlobalAttractor S A) : IsClosed A :=
  hA.isCompact.isClosed

theorem isBounded [PseudoMetricSpace X] {A : Set X} (hA : IsGlobalAttractor S A) :
    Bornology.IsBounded A := hA.isCompact.isBounded

theorem attracts_bounded [PseudoMetricSpace X] {A D : Set X} (hA : IsGlobalAttractor S A)
    (hD : Bornology.IsBounded D) : Attracts S A D := hA.attracts D hD

/-- A global attractor of a nonempty metric space is nonempty. -/
theorem nonempty [PseudoMetricSpace X] [Nonempty X] {A : Set X} (hA : IsGlobalAttractor S A) :
    A.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨t, ht⟩ := (hA.attracts {x₀} Bornology.isBounded_singleton 1 zero_lt_one).exists
  exact (Metric.thickening_nonempty_iff.mp ⟨S t x₀, ht rfl⟩).right

/-- Every global attractor is contained in every absorbing set `B` (and hence in `closure B`). -/
theorem subset_of_isAbsorbing [PseudoMetricSpace X] {A B : Set X} (hA : IsGlobalAttractor S A)
    (habs : IsAbsorbing S B) : A ⊆ B := by
  obtain ⟨t, ht⟩ := (habs A hA.isBounded).exists
  rw [← hA.image_eq t]; exact image_subset_iff.mpr ht

/-- A global attractor contains every bounded negatively invariant set `Y` (`∀ t, Y ⊆ S t '' Y`). -/
theorem subset_of_isBounded_subset_image [MetricSpace X] {A Y : Set X} (hA : IsGlobalAttractor S A)
    (hY : Bornology.IsBounded Y) (hinv : ∀ t : ℝ≥0, Y ⊆ S t '' Y) : Y ⊆ A := by
  rw [← hA.isClosed.closure_eq, Metric.closure_eq_iInter_thickening]
  refine subset_iInter fun ε ↦ subset_iInter fun hε ↦ ?_
  obtain ⟨t, ht⟩ := (hA.attracts Y hY ε hε).exists
  exact (hinv t).trans (image_subset_iff.mpr ht)

/-- **Maximality.** A global attractor is the largest bounded invariant set. -/
theorem isGreatest_isBounded_invariant [MetricSpace X] {A Y : Set X} (hA : IsGlobalAttractor S A)
    (hY : Bornology.IsBounded Y) (hinv : ∀ t : ℝ≥0, S t '' Y = Y) : Y ⊆ A :=
  hA.subset_of_isBounded_subset_image hY fun t ↦ (hinv t).symm.subset

/-- A global attractor is the largest compact invariant set. -/
theorem isGreatest_isCompact_invariant [MetricSpace X] {A K : Set X} (hA : IsGlobalAttractor S A)
    (hK : IsCompact K) (hinv : ∀ t : ℝ≥0, S t '' K = K) : K ⊆ A :=
  hA.isGreatest_isBounded_invariant hK.isBounded hinv

/-- **Minimality.** A global attractor is contained in every closed set that attracts all bounded
sets. -/
theorem subset_of_isClosed_attracts [PseudoMetricSpace X] {A C : Set X} (hA : IsGlobalAttractor S A)
    (hC : IsClosed C) (hatt : ∀ D : Set X, Bornology.IsBounded D → Attracts S C D) : A ⊆ C := by
  rw [← hC.closure_eq, Metric.closure_eq_iInter_thickening]
  refine subset_iInter fun ε ↦ subset_iInter fun hε ↦ ?_
  obtain ⟨t, ht⟩ := (hatt A hA.isBounded ε hε).exists
  rw [← hA.image_eq t]; exact image_subset_iff.mpr ht

/-- **Uniqueness.** A semigroup on a metric space has at most one global attractor. -/
theorem unique [MetricSpace X] {A₁ A₂ : Set X} (h₁ : IsGlobalAttractor S A₁)
    (h₂ : IsGlobalAttractor S A₂) : A₁ = A₂ :=
  Subset.antisymm (h₂.isGreatest_isCompact_invariant h₁.isCompact h₁.image_eq)
    (h₁.isGreatest_isCompact_invariant h₂.isCompact h₂.image_eq)

/-- The ω-limit set of any bounded set is contained in the global attractor. -/
theorem omegaLimit_subset [MetricSpace X] {A D : Set X} (hA : IsGlobalAttractor S A)
    (hD : Bornology.IsBounded D) : omegaLimit atTop S D ⊆ A := by
  rw [← hA.isClosed.closure_eq, Metric.closure_eq_iInter_thickening]
  refine subset_iInter fun ε ↦ subset_iInter fun hε ↦
    (omegaLimit_subset_of_isClosed_of_eventually_mapsTo Metric.isClosed_cthickening
      ((hA.attracts D hD (ε / 2) (half_pos hε)).mono fun _ ht ↦
        ht.mono_right (Metric.thickening_subset_cthickening (ε / 2) A))).trans
      (Metric.cthickening_subset_thickening' hε (half_lt_self hε) A)

/-- The global attractor equals `omegaLimit atTop S B` for every bounded absorbing set `B`. -/
theorem omegaLimit_eq [MetricSpace X] {A B : Set X} (hA : IsGlobalAttractor S A)
    (hB : Bornology.IsBounded B) (habs : IsAbsorbing S B) : omegaLimit atTop S B = A := by
  refine Subset.antisymm (hA.omegaLimit_subset hB) fun y hy ↦ ?_
  have hAB : A ⊆ B := hA.subset_of_isAbsorbing habs
  have hstep : ∀ n : ℕ, ∃ x ∈ B, S (n : ℝ≥0) x = y := fun n ↦ by
    obtain ⟨x, hxA, hSx⟩ : y ∈ S (n : ℝ≥0) '' A := by rwa [hA.image_eq]
    exact ⟨x, hAB hxA, hSx⟩
  choose x hx hSx using hstep
  refine (mem_omegaLimit_atTop_iff_exists_tendsto S B y).mpr
    ⟨fun n : ℕ ↦ (n : ℝ≥0), x, tendsto_natCast_atTop_atTop, hx, ?_⟩
  simp_rw [hSx]; exact tendsto_const_nhds

/-- If `S` has a global attractor, then `S` is asymptotically compact on every bounded set. -/
theorem isAsymptoticallyCompact [PseudoMetricSpace X] {A D : Set X} (hA : IsGlobalAttractor S A)
    (hD : Bornology.IsBounded D) : IsAsymptoticallyCompact S D := by
  intro t x ht hx
  have hstep : ∀ k : ℕ, ∃ m : ℕ, ∀ n ≥ m,
      ∃ a ∈ A, dist (S (t n) (x n)) a < 1 / (k + 1 : ℝ) := fun k ↦ by
    obtain ⟨m, hm⟩ := (ht.eventually
      (hA.attracts D hD (1 / (k + 1 : ℝ)) (by positivity))).exists_forall_of_atTop
    exact ⟨m, fun n hn ↦ Metric.mem_thickening_iff.mp (hm n hn (hx n))⟩
  choose m hm using hstep
  let ψ : ℕ → ℕ := Nat.rec (m 0) fun k acc ↦ max (acc + 1) (m (k + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  choose a ha hdist using fun k ↦ hm k (ψ k) (by cases k <;> [exact le_rfl; exact le_max_right _ _])
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hA.isCompact.tendsto_subseq ha
  have hlim : Tendsto ((fun k ↦ S (t (ψ k)) (x (ψ k))) ∘ φ) atTop (𝓝 y) :=
    tendsto_of_dist_lt_one_div_succ hφ_mono hφ_lim fun k ↦ (dist_comm _ _).trans_lt (hdist k)
  exact ⟨y, hlim.mapClusterPt.of_comp (hψ_mono.comp hφ_mono).tendsto_atTop⟩

/-- Every positive thickening of a global attractor is a bounded absorbing set. -/
theorem isAbsorbing_thickening [PseudoMetricSpace X] {A : Set X} (hA : IsGlobalAttractor S A)
    {ε : ℝ} (hε : 0 < ε) : IsAbsorbing S (Metric.thickening ε A) :=
  fun D hD ↦ hA.attracts D hD ε hε

/-- **Connectedness.** If a global attractor lies inside a bounded preconnected set `B` and each
map `S t` is continuous, then the global attractor is preconnected. -/
theorem isPreconnected_of_subset_isPreconnected [MetricSpace X] {A B : Set X}
    (hA : IsGlobalAttractor S A) (hcont : ∀ t, Continuous (S t)) (hB : Bornology.IsBounded B)
    (hB_conn : IsPreconnected B) (hAB : A ⊆ B) : IsPreconnected A := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hA.isClosed]
  intro F₁ F₂ hF₁ hF₂ hsub hdisj
  obtain ⟨δ, hδ, hdisjU⟩ := (hdisj.mono inter_subset_right inter_subset_right).exists_thickenings
    (hA.isCompact.inter_right hF₁) (hA.isClosed.inter hF₂)
  obtain ⟨t, ht⟩ := (hA.attracts B hB δ hδ).exists
  have hthick : Metric.thickening δ A ⊆
      Metric.thickening δ (A ∩ F₁) ∪ Metric.thickening δ (A ∩ F₂) := fun z hz ↦ by
    obtain ⟨a, haA, hza⟩ := Metric.mem_thickening_iff.mp hz
    exact (hsub haA).imp (fun ha₁ ↦ Metric.mem_thickening_iff.mpr ⟨a, ⟨haA, ha₁⟩, hza⟩)
      fun ha₂ ↦ Metric.mem_thickening_iff.mpr ⟨a, ⟨haA, ha₂⟩, hza⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp (hB_conn.image (S t) (hcont t).continuousOn) _ _
      Metric.isOpen_thickening Metric.isOpen_thickening ((image_subset_iff.mpr ht).trans hthick)
      (by rw [hdisjU.inter_eq, inter_empty]) with h1 | h2
  · refine Or.inl fun a ha ↦ (hsub ha).resolve_right fun ha₂ ↦
      Set.disjoint_left.mp hdisjU (h1 (image_mono hAB ((hA.image_eq t).symm ▸ ha)))
        (Metric.self_subset_thickening hδ _ ⟨ha, ha₂⟩)
  · refine Or.inr fun a ha ↦ (hsub ha).resolve_left fun ha₁ ↦
      Set.disjoint_left.mp hdisjU (Metric.self_subset_thickening hδ _ ⟨ha, ha₁⟩)
        (h2 (image_mono hAB ((hA.image_eq t).symm ▸ ha)))

/-- On any real normed space, the global attractor of a continuous semigroup is connected. -/
theorem isConnected_of_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℝ≥0 → E → E} {A : Set E} (hA : IsGlobalAttractor S A)
    (hcont : ∀ t, Continuous (S t)) : IsConnected A := by
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall (0 : E)
  have hB_sub : A ⊆ Metric.closedBall (0 : E) (max R 0) :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  exact ⟨hA.nonempty, hA.isPreconnected_of_subset_isPreconnected hcont Metric.isBounded_closedBall
    (convex_closedBall (0 : E) (max R 0)).isPreconnected hB_sub⟩

end IsGlobalAttractor

/-- Independence of the bounded absorbing set: if `B₁` is absorbing and asymptotically compact and
`B₂` is bounded and absorbing, then `omegaLimit atTop S B₂ = omegaLimit atTop S B₁`. -/
theorem omegaLimit_eq_omegaLimit_of_isAbsorbing {X : Type*} [MetricSpace X] {S : ℝ≥0 → X → X}
    (hadd : ∀ s t x, S (s + t) x = S s (S t x)) (hcont : ∀ t, Continuous (S t))
    {B₁ B₂ : Set X} (habs₁ : IsAbsorbing S B₁) (hac₁ : IsAsymptoticallyCompact S B₁)
    (hB₂ : Bornology.IsBounded B₂) (habs₂ : IsAbsorbing S B₂) :
    omegaLimit atTop S B₂ = omegaLimit atTop S B₁ :=
  (isGlobalAttractor_omegaLimit hadd hcont habs₁ hac₁).omegaLimit_eq hB₂ habs₂

/-- Characterization of existence of a global attractor for a continuous semigroup. -/
theorem exists_isGlobalAttractor_iff {X : Type*} [MetricSpace X] {S : ℝ≥0 → X → X}
    (hadd : ∀ s t x, S (s + t) x = S s (S t x)) (hcont : ∀ t, Continuous (S t)) :
    (∃ A : Set X, IsGlobalAttractor S A) ↔
      ∃ B : Set X, Bornology.IsBounded B ∧ IsAbsorbing S B ∧ IsAsymptoticallyCompact S B :=
  ⟨fun ⟨A, hA⟩ ↦ ⟨Metric.thickening 1 A, hA.isBounded.thickening,
      hA.isAbsorbing_thickening zero_lt_one, hA.isAsymptoticallyCompact hA.isBounded.thickening⟩,
    fun ⟨_, _, habs, hac⟩ ↦ exists_isGlobalAttractor hadd hcont habs hac⟩

/-! ### Concrete checks and sharpness examples -/

section Examples

private lemma tendsto_coe_nnreal_atTop {α : Type*} {l : Filter α} {t : α → ℝ≥0}
    (ht : Tendsto t l atTop) : Tendsto (fun a ↦ (t a : ℝ)) l atTop :=
  tendsto_atTop.mpr fun r ↦ (ht.eventually (eventually_ge_atTop r.toNNReal)).mono fun _ h ↦
    (Real.le_coe_toNNReal r).trans h

/-! #### Contraction semiflow on a real normed space (including infinite dimensions) -/

private lemma exp_neg_smul_isAbsorbing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsAbsorbing (fun (t : ℝ≥0) (x : E) ↦ Real.exp (-(t : ℝ)) • x) (Metric.closedBall 0 1) := by
  intro D hD
  obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : E)
  have hR' : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine eventually_atTop.mpr ⟨⟨Real.log (max R 1), Real.log_nonneg (le_max_right R 1)⟩,
    fun t ht x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hxR : ‖x‖ ≤ max R 1 := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 1)
  have hexp : Real.exp (-(t : ℝ)) ≤ (max R 1)⁻¹ := by
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hR', ← Real.exp_log hR']
    exact Real.exp_le_exp.mpr ht
  calc Real.exp (-(t : ℝ)) * ‖x‖ ≤ (max R 1)⁻¹ * max R 1 :=
        mul_le_mul hexp hxR (norm_nonneg x) (inv_nonneg.mpr hR'.le)
    _ = 1 := inv_mul_cancel₀ hR'.ne'

private lemma exp_neg_smul_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℕ → ℝ≥0} {x : ℕ → E} (ht : Tendsto t atTop atTop)
    (hx : ∀ n, x n ∈ Metric.closedBall (0 : E) 1) :
    Tendsto (fun n ↦ Real.exp (-(t n : ℝ)) • x n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_coe_nnreal_atTop ht)))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (mem_closedBall_zero_iff.mp (hx n))

/-- For `S t x = exp (-t) • x` on any real normed space `E` (including infinite-dimensional
spaces where the unit ball is not compact), the closed unit ball is absorbing, `S` is
asymptotically compact on it, and `{0}` is the unique global attractor. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    let S : ℝ≥0 → E → E := fun t x ↦ Real.exp (-(t : ℝ)) • x
    IsGlobalAttractor S {0} ∧ omegaLimit atTop S (Metric.closedBall 0 1) = {0} := by
  intro S
  have hadd : ∀ s t x, S (s + t) x = S s (S t x) := fun s t x ↦ by
    simp only [S, NNReal.coe_add, neg_add, Real.exp_add, mul_smul]
  have hGA : IsGlobalAttractor S (omegaLimit atTop S (Metric.closedBall 0 1)) :=
    isGlobalAttractor_omegaLimit hadd (fun _ ↦ continuous_const.smul continuous_id)
      exp_neg_smul_isAbsorbing fun _ _ ht hx ↦ ⟨0, (exp_neg_smul_tendsto_zero ht hx).mapClusterPt⟩
  have hω : omegaLimit atTop S (Metric.closedBall 0 1) = {0} := by
    ext y
    rw [mem_omegaLimit_atTop_iff_exists_tendsto, mem_singleton_iff]
    refine ⟨fun ⟨_, _, ht, hx, hlim⟩ ↦ tendsto_nhds_unique hlim (exp_neg_smul_tendsto_zero ht hx),
      fun hy ↦ ⟨fun n : ℕ ↦ (n : ℝ≥0), fun _ ↦ 0, tendsto_natCast_atTop_atTop,
        fun _ ↦ Metric.mem_closedBall_self zero_le_one, by simp [S, hy]⟩⟩
  exact ⟨hω ▸ hGA, hω⟩

/-- Sharpness of `Bornology.IsBounded B` in `IsGlobalAttractor.omegaLimit_eq`: for
`S t x = exp (-t) * x` on `ℝ`, `Set.univ` is absorbing (not bounded), yet
`omegaLimit atTop S Set.univ = Set.univ ≠ {0}`. -/
example :
    let S : ℝ≥0 → ℝ → ℝ := fun t x ↦ Real.exp (-(t : ℝ)) * x
    IsAbsorbing S Set.univ ∧ omegaLimit atTop S Set.univ = Set.univ := by
  intro S
  refine ⟨fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ trivial, Set.eq_univ_iff_forall.mpr fun y ↦
    (mem_omegaLimit_atTop_iff_exists_tendsto S Set.univ y).mpr
      ⟨fun n : ℕ ↦ (n : ℝ≥0), fun n ↦ Real.exp (n : ℝ) * y, tendsto_natCast_atTop_atTop,
        fun _ ↦ trivial, by simp [S, ← mul_assoc, ← Real.exp_add]⟩⟩

/-- The empty set is compact and invariant for `S t x = exp (-t) * x` on `ℝ`, yet is not a global
attractor because `ℝ` is nonempty. -/
example :
    let S : ℝ≥0 → ℝ → ℝ := fun t x ↦ Real.exp (-(t : ℝ)) * x
    IsCompact (∅ : Set ℝ) ∧ (∀ t, S t '' ∅ = ∅) ∧ ¬ IsGlobalAttractor S ∅ :=
  ⟨isCompact_empty, fun _ ↦ image_empty _, fun hA ↦ Set.not_nonempty_empty hA.nonempty⟩

/-! #### Bistable flow of `x' = x - x^3` on `ℝ` -/

private noncomputable def bistableFlow (t : ℝ≥0) (x : ℝ) : ℝ :=
  Real.exp (t : ℝ) * x / Real.sqrt (1 + (Real.exp (2 * (t : ℝ)) - 1) * x ^ 2)

private lemma bistableDenom_pos (t : ℝ≥0) (x : ℝ) :
    0 < 1 + (Real.exp (2 * (t : ℝ)) - 1) * x ^ 2 := by
  have : 0 ≤ Real.exp (2 * (t : ℝ)) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  positivity

private lemma bistableFlow_sq (t : ℝ≥0) (x : ℝ) :
    bistableFlow t x ^ 2 =
      Real.exp (2 * (t : ℝ)) * x ^ 2 / (1 + (Real.exp (2 * (t : ℝ)) - 1) * x ^ 2) := by
  rw [bistableFlow, div_pow, mul_pow, Real.sq_sqrt (bistableDenom_pos t x).le, sq, ← Real.exp_add,
    two_mul]

private lemma bistableFlow_add (s t : ℝ≥0) (x : ℝ) :
    bistableFlow (s + t) x = bistableFlow s (bistableFlow t x) := by
  have hdt := bistableDenom_pos t x
  have hcomb : 1 + (Real.exp (2 * (s : ℝ)) - 1) * bistableFlow t x ^ 2 =
      (1 + (Real.exp (2 * ((s + t : ℝ≥0) : ℝ)) - 1) * x ^ 2) /
        (1 + (Real.exp (2 * (t : ℝ)) - 1) * x ^ 2) := by
    rw [bistableFlow_sq, eq_div_iff hdt.ne', add_mul, one_mul, mul_div_assoc',
      div_mul_cancel₀ _ hdt.ne', NNReal.coe_add, mul_add, Real.exp_add]; ring
  conv_rhs => rw [bistableFlow]
  rw [hcomb, Real.sqrt_div (bistableDenom_pos (s + t) x).le]
  simp only [bistableFlow, NNReal.coe_add, Real.exp_add]
  rw [← mul_div_assoc, div_div_div_eq,
    mul_comm (Real.sqrt (1 + (Real.exp (2 * (t : ℝ)) - 1) * x ^ 2)),
    mul_div_mul_right _ _ (Real.sqrt_pos.mpr hdt).ne', mul_assoc]

private lemma bistableFlow_eq_self {t : ℝ≥0} {x : ℝ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    bistableFlow t x = x := by
  have hsq : Real.sqrt (Real.exp (2 * (t : ℝ))) = Real.exp (t : ℝ) := by
    rw [two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  rcases hx with rfl | rfl | rfl <;> simp [bistableFlow, hsq]

private lemma bistableFlow_mem_Icc {t : ℝ≥0} {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    bistableFlow t x ∈ Icc (-1) 1 := by
  have : bistableFlow t x ^ 2 ≤ 1 := by
    rw [bistableFlow_sq, div_le_one (bistableDenom_pos t x)]; nlinarith [hx.left, hx.right]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma bistableFlow_image_Icc (t : ℝ≥0) : bistableFlow t '' Icc (-1) 1 = Icc (-1) 1 := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hx ↦ bistableFlow_mem_Icc hx) ?_
  have hcont : Continuous (bistableFlow t) :=
    (continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).sqrt)
      fun x ↦ (Real.sqrt_pos.mpr (bistableDenom_pos t x)).ne'
  have hiv := intermediate_value_Icc (a := (-1 : ℝ)) (b := 1) (by norm_num) hcont.continuousOn
  rwa [bistableFlow_eq_self (Or.inl rfl), bistableFlow_eq_self (Or.inr (Or.inr rfl))] at hiv

private lemma mem_thickening_Icc_of_abs_lt {y ε : ℝ} (hε : 0 < ε) (hy : |y| < 1 + ε) :
    y ∈ Metric.thickening ε (Icc (-1) 1) := by
  rw [Metric.mem_thickening_iff]
  by_cases hle : y ≤ -1
  · exact ⟨-1, ⟨le_rfl, by norm_num⟩, by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [(abs_lt.mp hy).left]⟩
  · by_cases hge : 1 ≤ y
    · exact ⟨1, ⟨by norm_num, le_rfl⟩, by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [(abs_lt.mp hy).right]⟩
    · exact ⟨y, ⟨le_of_not_ge hle, le_of_not_ge hge⟩, by simpa using hε⟩

private lemma bistableFlow_attracts_Icc :
    ∀ D : Set ℝ, Bornology.IsBounded D → ∀ ε > 0,
      ∀ᶠ t in atTop, MapsTo (bistableFlow t) D (Metric.thickening ε (Icc (-1) 1)) := by
  intro D _ ε hε
  have hden : 0 < (1 + ε) ^ 2 - 1 := by nlinarith
  let M : ℝ := 1 + 1 / ((1 + ε) ^ 2 - 1)
  have hM : 1 < M := by simp only [M]; linarith [div_pos one_pos hden]
  refine eventually_atTop.mpr ⟨⟨Real.log M / 2 + 1, by
    have := Real.log_nonneg hM.le; positivity⟩, fun t ht x _ ↦ ?_⟩
  by_cases hx : x ^ 2 ≤ 1
  · exact Metric.self_subset_thickening hε _ (bistableFlow_mem_Icc ⟨by nlinarith, by nlinarith⟩)
  · push Not at hx
    have hexp_gt : M < Real.exp (2 * (t : ℝ)) := by
      rw [← Real.exp_log (zero_lt_one.trans hM)]
      exact Real.exp_lt_exp.mpr (by have : Real.log M / 2 + 1 ≤ (t : ℝ) := ht; linarith)
    have hsq : bistableFlow t x ^ 2 < (1 + ε) ^ 2 := by
      rw [bistableFlow_sq, div_lt_iff₀ (bistableDenom_pos t x)]
      have h1 : 1 / ((1 + ε) ^ 2 - 1) < Real.exp (2 * (t : ℝ)) - 1 := by
        simp only [M] at hexp_gt; linarith
      have : 1 < (Real.exp (2 * (t : ℝ)) - 1) * ((1 + ε) ^ 2 - 1) :=
        ((div_lt_iff₀ hden).mp h1).trans_eq (by ring)
      nlinarith
    exact mem_thickening_Icc_of_abs_lt hε (abs_lt_of_sq_lt_sq hsq (by linarith))

private lemma bistableFlow_eq_div_sqrt (t : ℝ≥0) (x : ℝ) :
    bistableFlow t x =
      x / Real.sqrt (Real.exp (-(2 * (t : ℝ))) + (1 - Real.exp (-(2 * (t : ℝ)))) * x ^ 2) := by
  have hd2 : 0 < Real.exp (-(2 * (t : ℝ))) + (1 - Real.exp (-(2 * (t : ℝ)))) * x ^ 2 := by
    have : Real.exp (-(2 * (t : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have : 0 ≤ (1 - Real.exp (-(2 * (t : ℝ)))) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    linarith [Real.exp_pos (-(2 * (t : ℝ)))]
  rw [bistableFlow, div_eq_div_iff (Real.sqrt_pos.mpr (bistableDenom_pos t x)).ne'
    (Real.sqrt_pos.mpr hd2).ne']
  have hmul : Real.exp (t : ℝ) *
      Real.sqrt (Real.exp (-(2 * (t : ℝ))) + (1 - Real.exp (-(2 * (t : ℝ)))) * x ^ 2) =
      Real.sqrt (1 + (Real.exp (2 * (t : ℝ)) - 1) * x ^ 2) := by
    rw [← Real.sqrt_sq (Real.exp_pos (t : ℝ)).le, ← Real.sqrt_mul (sq_nonneg _), sq,
      ← Real.exp_add, ← two_mul]
    congr 1; rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← mul_assoc, mul_sub,
      mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [mul_right_comm, hmul, mul_comm]

private lemma bistableFlow_tendsto_sign (x : ℝ) :
    ∃ p ∈ ({-1, 0, 1} : Set ℝ), Tendsto (fun t : ℝ≥0 ↦ bistableFlow t x) atTop (𝓝 p) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Or.inr (Or.inl rfl), by simp [hx0, bistableFlow_eq_self]⟩
  have hexp0 : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(2 * (t : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_coe_nnreal_atTop tendsto_id).const_mul_atTop zero_lt_two))
  have hden : Tendsto (fun t : ℝ≥0 ↦
      Real.sqrt (Real.exp (-(2 * (t : ℝ))) + (1 - Real.exp (-(2 * (t : ℝ)))) * x ^ 2))
      atTop (𝓝 |x|) := by
    rw [← Real.sqrt_sq_eq_abs x]
    simpa using (hexp0.add ((tendsto_const_nhds (x := (1 : ℝ)).sub hexp0).mul_const (x ^ 2))).sqrt
  have hlim : Tendsto (fun t : ℝ≥0 ↦ bistableFlow t x) atTop (𝓝 (x / |x|)) := by
    simp_rw [bistableFlow_eq_div_sqrt]; exact tendsto_const_nhds.div hden (abs_ne_zero.mpr hx0)
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · exact ⟨-1, Or.inl rfl, by simpa [abs_of_neg hneg, div_neg_self hneg.ne] using hlim⟩
  · exact ⟨1, Or.inr (Or.inr rfl), by simpa [abs_of_pos hpos, div_self hpos.ne'] using hlim⟩

private lemma bistableFlow_half_mem_image (t : ℝ≥0) :
    (1 / 2 : ℝ) ∈ bistableFlow t '' Icc (0 : ℝ) 1 := by
  have hpos : 0 < 3 * Real.exp (2 * (t : ℝ)) + 1 := by positivity
  let x : ℝ := 1 / Real.sqrt (3 * Real.exp (2 * (t : ℝ)) + 1)
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (Real.sqrt_pos.mpr hpos)).mpr
    (Real.one_le_sqrt.mpr (by linarith [Real.exp_pos (2 * (t : ℝ))]))⟩
  refine ⟨x, hxIcc, ?_⟩
  have hfx2 : bistableFlow t x ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [bistableFlow_sq, div_eq_iff (bistableDenom_pos t x).ne']
    have hx2 : x ^ 2 = 1 / (3 * Real.exp (2 * (t : ℝ)) + 1) := by
      simp only [x, div_pow, one_pow, Real.sq_sqrt hpos.le]
    rw [hx2]; have hne : 3 * Real.exp (2 * (t : ℝ)) + 1 ≠ 0 := hpos.ne'; field_simp [hne]; ring
  have : 0 ≤ bistableFlow t x :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le hxIcc.left) (Real.sqrt_nonneg _)
  nlinarith

/-- Acceptance example (`x' = x - x^3` on `ℝ`): the unique global attractor is `[-1, 1]`. The set
`{-1, 0, 1}` is compact, invariant, and attracts every single point, yet fails to attract `[0, 1]`
uniformly and is therefore not a global attractor. -/
example :
    (∀ s t x, bistableFlow (s + t) x = bistableFlow s (bistableFlow t x)) ∧
    IsGlobalAttractor bistableFlow (Icc (-1) 1) ∧
    IsCompact ({-1, 0, 1} : Set ℝ) ∧
    (∀ t, bistableFlow t '' ({-1, 0, 1} : Set ℝ) = {-1, 0, 1}) ∧
    (∀ x, Attracts bistableFlow ({-1, 0, 1} : Set ℝ) {x}) ∧
    ¬ Attracts bistableFlow ({-1, 0, 1} : Set ℝ) (Icc 0 1) := by
  refine ⟨bistableFlow_add, ⟨isCompact_Icc, bistableFlow_image_Icc, bistableFlow_attracts_Icc⟩,
    isCompact_singleton.union (isCompact_singleton.union isCompact_singleton), fun t ↦ ?_,
    fun x ε hε ↦ ?_, fun hatt ↦ ?_⟩
  · ext y; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [bistableFlow_eq_self hx],
      fun hy ↦ ⟨y, hy, bistableFlow_eq_self hy⟩⟩
  · obtain ⟨p, hp, hlim⟩ := bistableFlow_tendsto_sign x
    exact (hlim.eventually (Metric.ball_mem_nhds p hε)).mono fun t ht y hy ↦ by
      rw [mem_singleton_iff.mp hy]; exact Metric.ball_subset_thickening hp ε ht
  · obtain ⟨t, ht⟩ := (hatt (1 / 2) (by norm_num)).exists
    obtain ⟨x, hx, hfx⟩ := bistableFlow_half_mem_image t
    obtain ⟨z, hz, hdist⟩ := Metric.mem_thickening_iff.mp (hfx ▸ ht hx)
    rcases hz with rfl | rfl | rfl <;> · rw [Real.dist_eq] at hdist; norm_num at hdist

/-! #### Sharpness of `IsAbsorbing`, `IsAsymptoticallyCompact`, and `Continuous` -/

/-- Sharpness of `IsAbsorbing`: the identity semiflow on `ℝ` is continuous and asymptotically
compact on every bounded set, yet has no global attractor. -/
example :
    let S : ℝ≥0 → ℝ → ℝ := fun _ x ↦ x
    (∀ s t x, S (s + t) x = S s (S t x)) ∧ (∀ t, Continuous (S t)) ∧
    (∀ B : Set ℝ, Bornology.IsBounded B → IsAsymptoticallyCompact S B) ∧
    ¬ ∃ A : Set ℝ, IsGlobalAttractor S A := by
  intro S
  refine ⟨fun _ _ _ ↦ rfl, fun _ ↦ continuous_id, fun B hB ↦
    isAsymptoticallyCompact_of_isCompact_eventually_mapsTo hB.isCompact_closure
      (Eventually.of_forall fun _ _ hx ↦ subset_closure hx), fun ⟨A, hA⟩ ↦ ?_⟩
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall (0 : ℝ)
  have hsub : Icc (-(|R| + 1)) (|R| + 1) ⊆ A :=
    hA.isGreatest_isCompact_invariant isCompact_Icc fun _ ↦ image_id _
  have hmem := hR (hsub ⟨by linarith [abs_nonneg R], le_rfl⟩)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hmem
  linarith [le_abs_self R]

/-- Sharpness of `IsAsymptoticallyCompact`: on `(0, 1)`, `S t x = exp (-t) * x` is continuous and
has the bounded absorbing set `Set.univ`, yet has no global attractor. -/
example :
    let X := Ioo (0 : ℝ) 1
    let S : ℝ≥0 → X → X := fun t x ↦
      ⟨Real.exp (-(t : ℝ)) * x.val, mul_pos (Real.exp_pos _) x.prop.left,
        (mul_le_of_le_one_left x.prop.left.le (Real.exp_le_one_iff.mpr (by simp))).trans_lt
          x.prop.right⟩
    (∀ s t x, S (s + t) x = S s (S t x)) ∧ (∀ t, Continuous (S t)) ∧
    Bornology.IsBounded (Set.univ : Set X) ∧ IsAbsorbing S Set.univ ∧
    ¬ ∃ A : Set X, IsGlobalAttractor S A := by
  intro X S
  refine ⟨fun s t x ↦ Subtype.ext (by simp only [S, NNReal.coe_add, neg_add, Real.exp_add]; ring),
    fun t ↦ (continuous_const.mul continuous_subtypeVal).subtype_mk _, ?_,
    fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ trivial, fun ⟨A, hA⟩ ↦ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall ⟨1 / 2, by norm_num, by norm_num⟩]
    exact ⟨1, fun x _ ↦ by
      rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
      dsimp; constructor <;> linarith [x.prop.left, x.prop.right]⟩
  · have : Nonempty X := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    obtain ⟨a, haA, ha_max⟩ :=
      hA.isCompact.exists_isMaxOn hA.nonempty continuous_subtypeVal.continuousOn
    obtain ⟨b, hbA, hSb⟩ : a ∈ S 1 '' A := by rwa [hA.image_eq 1]
    have hval : Real.exp (-1) * b.val = a.val := congrArg Subtype.val hSb
    have hba : b.val ≤ a.val := ha_max hbA
    have hlt : Real.exp (-1) * b.val < 1 * b.val :=
      mul_lt_mul_of_pos_right (Real.exp_lt_one_iff.mpr (by norm_num)) b.prop.left
    linarith

/-- Sharpness of `Continuous (S t)` in `isConnected_of_normedSpace`: a discontinuous semigroup on
`ℝ` can have the disconnected global attractor `{-1, 1}`. -/
example :
    let S : ℝ≥0 → ℝ → ℝ := fun _ x ↦ if 0 ≤ x then 1 else -1
    (∀ s t x, S (s + t) x = S s (S t x)) ∧ IsGlobalAttractor S ({-1, 1} : Set ℝ) ∧
    ¬ IsConnected ({-1, 1} : Set ℝ) := by
  intro S
  refine ⟨fun _ _ x ↦ by simp only [S]; split_ifs <;> linarith,
    ⟨isCompact_singleton.union isCompact_singleton, fun _ ↦ ?_,
      fun _ _ ε hε ↦ Eventually.of_forall fun _ x _ ↦ by
        simp only [S]; split_ifs <;> exact Metric.self_subset_thickening hε _ (by simp)⟩,
    fun hconn ↦ ?_⟩
  · ext y; simp only [mem_image, mem_insert_iff, mem_singleton_iff, S]
    refine ⟨by rintro ⟨x, rfl | rfl, rfl⟩ <;> norm_num, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨-1, Or.inl rfl, by norm_num⟩
    · exact ⟨1, Or.inr rfl, by norm_num⟩
  · rcases hconn.Icc_subset (Or.inl rfl) (Or.inr rfl) (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num) with
      h | h <;> norm_num at h

private noncomputable def discontIccFlow (t : ℝ≥0) (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  if x.val = 0 ∨ x.val = 1 then ⟨1, by norm_num, le_rfl⟩
  else ⟨Real.exp (-(t : ℝ)) * x.val, mul_nonneg (Real.exp_pos _).le x.prop.left,
    (mul_le_of_le_one_left x.prop.left (Real.exp_le_one_iff.mpr (by simp))).trans x.prop.right⟩

private lemma discontIccFlow_add (s t : ℝ≥0) (x : Icc (0 : ℝ) 1) :
    discontIccFlow (s + t) x = discontIccFlow s (discontIccFlow t x) := by
  simp only [discontIccFlow]
  by_cases hx : x.val = 0 ∨ x.val = 1
  · simp only [hx, ↓reduceIte]; simp
  have hpos : 0 < x.val := lt_of_le_of_ne x.prop.left fun h ↦ hx (Or.inl h.symm)
  have hlt1 : x.val < 1 := lt_of_le_of_ne x.prop.right fun h ↦ hx (Or.inr h)
  have hne : ¬ (Real.exp (-(t : ℝ)) * x.val = 0 ∨ Real.exp (-(t : ℝ)) * x.val = 1) := by
    rintro (h0 | h1)
    · exact (mul_pos (Real.exp_pos _) hpos).ne' h0
    · linarith [(mul_le_of_le_one_left hpos.le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg))).trans_lt hlt1]
  simp only [hx, ↓reduceIte, hne]
  exact Subtype.ext (by simp only [NNReal.coe_add, neg_add, Real.exp_add]; ring)

/-- Sharpness of `Continuous (S t)` in `isGlobalAttractor_omegaLimit`: on `[0, 1]`, a discontinuous
semigroup has `0 ∈ omegaLimit atTop S Set.univ` with `0 ∉ S 1 '' omegaLimit atTop S Set.univ`. -/
example :
    (∀ s t x, discontIccFlow (s + t) x = discontIccFlow s (discontIccFlow t x)) ∧
    IsAbsorbing discontIccFlow Set.univ ∧ IsAsymptoticallyCompact discontIccFlow Set.univ ∧
    ¬ IsGlobalAttractor discontIccFlow (omegaLimit atTop discontIccFlow Set.univ) := by
  refine ⟨discontIccFlow_add, fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ trivial,
    isAsymptoticallyCompact_of_isCompact_eventually_mapsTo isCompact_univ
      (Eventually.of_forall fun _ _ _ ↦ trivial), fun hGA ↦ ?_⟩
  let z0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, by norm_num⟩
  let xhalf : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hz0 : z0 ∈ omegaLimit atTop discontIccFlow Set.univ :=
    (mem_omegaLimit_atTop_iff_exists_tendsto discontIccFlow Set.univ z0).mpr
      ⟨fun n : ℕ ↦ (n : ℝ≥0), fun _ ↦ xhalf, tendsto_natCast_atTop_atTop, fun _ ↦ trivial, by
        rw [tendsto_subtype_rng]
        have hhalf : ¬ (xhalf.val = 0 ∨ xhalf.val = 1) := by norm_num [xhalf]
        have h0 := Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        simpa only [discontIccFlow, hhalf, ↓reduceIte, xhalf, NNReal.coe_natCast, z0, zero_mul,
          Function.comp_apply] using h0.mul_const (1 / 2 : ℝ)⟩
  obtain ⟨y, _, hSy⟩ : z0 ∈ discontIccFlow 1 '' omegaLimit atTop discontIccFlow Set.univ := by
    rwa [hGA.image_eq 1]
  have hval : (discontIccFlow 1 y).val = 0 := congrArg Subtype.val hSy
  simp only [discontIccFlow] at hval
  by_cases hy : y.val = 0 ∨ y.val = 1
  · simp only [hy, ↓reduceIte] at hval; norm_num at hval
  · simp only [hy, ↓reduceIte] at hval
    exact (mul_pos (Real.exp_pos _)
      (lt_of_le_of_ne y.prop.left fun h ↦ hy (Or.inl h.symm))).ne' hval

end Examples

end TauCeti
