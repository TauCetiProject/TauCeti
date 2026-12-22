/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.LocalProduct
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Topological entropy at a fixed scale and the points tracking an orbit

For a continuous map `T` of a compact metric space and `ε`, the topological entropy of a set `F` is
at most its entropy at the closed entourage `{p | dist p.1 p.2 ≤ ε}` plus the supremum over `x` of
the entropies of the sets `W^s_ε(x)` of points whose forward orbit stays within `ε` of that of `x`
(`TauCeti.coverEntropy_le_coverEntropyEntourage_add_iSup`). So the entropy missed at the scale `ε`
is carried by the points that track one orbit.

For a homeomorphism `f`, the forward sets `W^s_ε(x)` have entropy at most the supremum over `y` of
the entropies of the two-sided sets `W^s_ε(y) ∩ W^u_ε(y)` of points whose orbit stays within `ε` of
that of `y` at all integer times (`Homeomorph.coverEntropy_localStableSet_le_iSup`).

## Proof

Let `K` exceed the exponential growth rates of the sets tracking an orbit. By compactness there is
`N` such that the points tracking the orbit of any `x` for a time `N` follow, for some time
`1 ≤ m ≤ N`, one of at most `K ^ m` orbit segments. Applying this repeatedly along the orbit of `x`
codes the points tracking it for a time `n` by at most `C * K ^ n` symbols, such that points with
the same symbol are close for the time `n`.

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331, Theorem 2.4 and
  Corollary 2.3.
-/

public section

open Dynamics ExpGrowth Filter Function Set
open scoped ENNReal Topology Uniformity

universe u

namespace TauCeti

section Coding

variable {X : Type u} [PseudoMetricSpace X] {T : X → X} {A B F : Set X} {δ ε : ℝ} {m n : ℕ}
  {c : ℝ≥0∞}

/-- The points of `A` can be coded by at most `c` symbols, in such a way that the orbits of two
points with the same symbol stay `δ`-close for the time `n`. -/
private def HasCoding (T : X → X) (A : Set X) (δ : ℝ) (n : ℕ) (c : ℝ≥0∞) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (φ : A → ι), (Fintype.card ι : ℝ≥0∞) ≤ c ∧
    ∀ a b : A, φ a = φ b → ∀ k < n, dist (T^[k] a) (T^[k] b) < δ

/-- One symbol for each orbit segment of a finite cover. -/
private theorem hasCoding_of_forall_exists {E : Finset X}
    (hE : ∀ a ∈ A, ∃ z ∈ E, ∀ k < n, dist (T^[k] a) (T^[k] z) < δ / 2) :
    HasCoding T A δ n E.card := by
  choose z hz hzk using fun a : A ↦ hE a a.property
  refine ⟨E, inferInstance, fun a ↦ ⟨z a, hz a⟩, by simp, fun a b hab k hk ↦ ?_⟩
  have h₁ := hzk a k hk
  rw [show z a = z b from congrArg Subtype.val hab] at h₁
  linarith [dist_triangle_right (T^[k] a) (T^[k] b) (T^[k] (z b)), hzk b k hk]

/-- A coding for the time `m`, followed by a coding of the images for the time `n`. -/
private theorem HasCoding.comp {c₁ c₂ : ℝ≥0∞} (h₁ : HasCoding T A δ m c₁)
    (h₂ : HasCoding T B δ n c₂) (hAB : MapsTo T^[m] A B) :
    HasCoding T A δ (m + n) (c₁ * c₂) := by
  obtain ⟨ι₁, _, φ₁, hc₁, hφ₁⟩ := h₁
  obtain ⟨ι₂, _, φ₂, hc₂, hφ₂⟩ := h₂
  refine ⟨ι₁ × ι₂, inferInstance, fun a ↦ (φ₁ a, φ₂ ⟨T^[m] a, hAB a.property⟩), ?_,
    fun a b hab k hk ↦ ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    gcongr
  · obtain ⟨hab₁, hab₂⟩ := Prod.ext_iff.1 hab
    rcases lt_or_ge k m with hkm | hkm
    · exact hφ₁ a b hab₁ k hkm
    · have := hφ₂ _ _ hab₂ (k - m) (by omega)
      rwa [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel hkm] at this

/-- A coding for each of the sets covering `F` gives a coding of `F`. -/
private theorem hasCoding_of_cover {s : Finset X} {A : X → Set X}
    (hF : ∀ a ∈ F, ∃ x ∈ s, a ∈ A x) (hA : ∀ x, HasCoding T (A x) δ n c) :
    HasCoding T F δ n (s.card * c) := by
  choose ι _ φ hc hφ using hA
  choose x hx hxA using fun a : F ↦ hF a a.property
  refine ⟨Σ x : s, ι x, inferInstance, fun a ↦ ⟨⟨x a, hx a⟩, φ (x a) ⟨a, hxA a⟩⟩, ?_,
    fun a b hab ↦ ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum]
    calc ∑ x : s, (Fintype.card (ι x) : ℝ≥0∞) ≤ ∑ _x : s, c :=
          Finset.sum_le_sum fun x _ ↦ hc x
      _ = s.card * c := by simp
  · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 hab
    have h₁ : x a = x b := congrArg Subtype.val h₁
    have key : ∀ y (hya : (a : X) ∈ A y), y = x b → HEq (φ y ⟨a, hya⟩) (φ (x b) ⟨b, hxA b⟩) →
        ∀ k < n, dist (T^[k] a) (T^[k] b) < δ := by
      rintro y hya rfl h
      exact hφ _ _ _ (eq_of_heq h)
    exact key _ (hxA a) h₁ h₂

/-- The minimal cardinality of a dynamical cover is at most the number of symbols of a coding. -/
private theorem HasCoding.coverMincard_le (h : HasCoding T A δ n c) :
    (coverMincard T A {p | dist p.1 p.2 < δ} n : ℝ≥0∞) ≤ c := by
  classical
  obtain ⟨ι, _, φ, hc, hφ⟩ := h
  rcases isEmpty_or_nonempty A with hA | hA
  · simp [isEmpty_coe_sort.1 hA, coverMincard_empty]
  refine le_trans ?_ hc
  let t : Finset X := Finset.univ.image fun i : ι ↦ ((invFun φ i : A) : X)
  have ht : IsDynCoverOf T A {p | dist p.1 p.2 < δ} n t := fun a ha ↦ by
    refine ⟨((invFun φ (φ ⟨a, ha⟩) : A) : X), by simp [t], mem_dynEntourage.2 fun k hk ↦ ?_⟩
    exact hφ ⟨a, ha⟩ _ (invFun_eq ⟨_, rfl⟩).symm k hk
  have hcard : coverMincard T A {p | dist p.1 p.2 < δ} n ≤ (Fintype.card ι : ℕ∞) :=
    ht.coverMincard_le_card.trans (by exact_mod_cast Finset.card_image_le)
  simpa using ENat.toENNReal_le.2 hcard

end Coding

section Compact

variable {X : Type u} [PseudoMetricSpace X] [CompactSpace X] {T : X → X}

/-- Over a compact space, if the fibre over `y` of the intersection of a decreasing sequence of
closed relations lies in an open set `U`, then so do the fibres of one of the relations over all
points near `y`. -/
private theorem exists_eventually_forall_mem_of_antitone {P : ℕ → Set (X × X)} (hP : Antitone P)
    (hcl : ∀ N, IsClosed (P N)) {U : Set X} (hU : IsOpen U) {y : X}
    (hy : ∀ w, (∀ N, (y, w) ∈ P N) → w ∈ U) :
    ∃ N, ∀ᶠ u in 𝓝 y, ∀ w, (u, w) ∈ P N → w ∈ U := by
  obtain ⟨N, hN⟩ := (isCompact_univ (X := X)).elim_directed_family_closed
    (fun N ↦ {w | (y, w) ∈ P N} ∩ Uᶜ)
    (fun N ↦ ((hcl N).preimage (by fun_prop)).inter hU.isClosed_compl)
    (by
      refine Set.disjoint_left.2 fun w _ hw ↦ ?_
      rw [mem_iInter] at hw
      exact (hw 0).2 (hy w fun N ↦ (hw N).1))
    (directed_of_isDirected_le fun N N' h ↦ inter_subset_inter_left _ fun w hw ↦ hP h hw)
  refine ⟨N, ?_⟩
  have := (isCompact_univ (X := X)).eventually_forall_of_forall_eventually (x₀ := y)
    (P := fun u w ↦ (u, w) ∈ P N → w ∈ U) fun w _ ↦ by
      by_cases hw : w ∈ U
      · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hw)]
          with z hz _ using hz
      · have hw' : (y, w) ∉ P N := fun h ↦ by
          exact Set.disjoint_left.1 hN (mem_univ w) ⟨h, hw⟩
        filter_upwards [(hcl N).isOpen_compl.mem_nhds hw'] with z hz h using (hz h).elim
  filter_upwards [this] with u hu w using hu w (mem_univ w)

/-- If the sets `⋂ N, P N` tracking the orbit of a point have entropy less than `log K` at a scale
`δ`, there is `N` such that the points related to any `x` by `P N` follow, for some time
`1 ≤ m ≤ N`, one of at most `K ^ m` orbit segments. -/
private theorem exists_forall_exists_segments (hT : Continuous T) {P : ℕ → Set (X × X)}
    (hP : Antitone P) (hcl : ∀ N, IsClosed (P N)) {b : EReal}
    (hb : ∀ y, coverEntropy T {w | ∀ N, (y, w) ∈ P N} < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ x, ∃ m, 0 < m ∧ m ≤ N ∧ ∃ E : Finset X, (E.card : ℝ≥0∞) ≤ EReal.exp b ^ m ∧
      ∀ w, (x, w) ∈ P N → ∃ z ∈ E, ∀ k < m, dist (T^[k] w) (T^[k] z) < δ := by
  have hloc (y : X) : ∃ N m, 0 < m ∧ ∃ E : Finset X, (E.card : ℝ≥0∞) ≤ EReal.exp b ^ m ∧
      ∀ᶠ u in 𝓝 y, ∀ w, (u, w) ∈ P N → ∃ z ∈ E, ∀ k < m, dist (T^[k] w) (T^[k] z) < δ := by
    have hlt := (coverEntropyEntourage_le_coverEntropy T {w | ∀ N, (y, w) ∈ P N}
      (Metric.dist_mem_uniformity hδ)).trans_lt (hb y)
    obtain ⟨m, hm, hm₀⟩ := ((eventually_le_exp hlt).and (eventually_gt_atTop 0)).exists
    rw [mul_comm, EReal.exp_nmul] at hm
    obtain ⟨E, hE, hcard⟩ := (coverMincard_finite_iff _ _ _ m).1
      (coverMincard_finite_of_isCompact_uniformContinuous
        (F := {w | ∀ N, (y, w) ∈ P N}) (IsClosed.isCompact (by
          simp only [ofPred_forall]
          exact isClosed_iInter fun N ↦ (hcl N).preimage (by fun_prop)))
        (CompactSpace.uniformContinuous_of_continuous hT) (Metric.dist_mem_uniformity hδ) m)
    have hopen : IsOpen {w | ∃ z ∈ E, ∀ k < m, dist (T^[k] w) (T^[k] z) < δ} := by
      simp only [ofPred_exists, ofPred_and, ofPred_forall]
      refine isOpen_iUnion fun z ↦ isOpen_const.inter ?_
      exact (finite_lt_nat m).isOpen_biInter fun k _ ↦
        isOpen_lt ((hT.iterate k).dist continuous_const) continuous_const
    obtain ⟨N, hN⟩ := exists_eventually_forall_mem_of_antitone hP hcl hopen (y := y)
      fun w hw ↦ by
        obtain ⟨z, hz, hwz⟩ := hE hw
        exact ⟨z, hz, fun k hk ↦ mem_dynEntourage.1 hwz k hk⟩
    refine ⟨N, m, hm₀, E, ?_, hN⟩
    rw [← hcard] at hm
    simpa using hm
  choose N m hm E hE hnhds using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun y _ ↦ hnhds y
  refine ⟨t.sup fun y ↦ max (N y) (m y), fun x ↦ ?_⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  have hle : max (N y) (m y) ≤ t.sup fun y ↦ max (N y) (m y) :=
    Finset.le_sup (f := fun y ↦ max (N y) (m y)) hyt
  exact ⟨m y, hm y, (le_max_right _ _).trans hle, E y, hE y,
    fun w hw ↦ hxy w (hP ((le_max_left _ _).trans hle) hw)⟩

/-- On a compact space, for each time `N` all sets are coded by a common number of symbols. -/
private theorem exists_forall_hasCoding (hT : Continuous T) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ A : Set X, HasCoding T A δ N C := by
  obtain ⟨s, hs⟩ := exists_isDynCoverOf_of_isCompact_uniformContinuous (isCompact_univ (X := X))
    (CompactSpace.uniformContinuous_of_continuous hT) (Metric.dist_mem_uniformity (half_pos hδ)) N
  refine ⟨s.card + 1, Nat.succ_pos _, fun A ↦ ?_⟩
  obtain ⟨ι, h, φ, hc, hφ⟩ :=
    hasCoding_of_forall_exists (T := T) (A := A) (E := s) (n := N) (δ := δ) fun a _ ↦ by
      obtain ⟨z, hz, haz⟩ := hs (mem_univ a)
      exact ⟨z, hz, fun k hk ↦ mem_dynEntourage.1 haz k hk⟩
  exact ⟨ι, h, φ, hc.trans (by exact_mod_cast Nat.le_succ _), hφ⟩

/-- **Coding along an orbit.** Let `A n x` be sets of points tracking the orbit of `x` for the time
`n`, compatible with the map. If the points of `A n x`, for `n ≥ N`, follow one of at most `K ^ m`
orbit segments for some time `1 ≤ m ≤ N`, then `A n x` is coded by at most `C * K ^ n` symbols. -/
private theorem exists_forall_hasCoding_mul_pow (hT : Continuous T) {A : ℕ → X → Set X}
    (hA : ∀ m n x, MapsTo T^[m] (A (m + n) x) (A n (T^[m] x))) {K : ℝ≥0∞} (hK : 1 ≤ K) {δ : ℝ}
    (hδ : 0 < δ) {N : ℕ}
    (hseg : ∀ x, ∃ m, 0 < m ∧ m ≤ N ∧ ∃ E : Finset X, (E.card : ℝ≥0∞) ≤ K ^ m ∧
      ∀ n ≥ N, ∀ w ∈ A n x, ∃ z ∈ E, ∀ k < m, dist (T^[k] w) (T^[k] z) < δ / 2) :
    ∃ C : ℕ, 0 < C ∧ ∀ n x, HasCoding T (A n x) δ n (C * K ^ n) := by
  obtain ⟨C, hC₀, hC⟩ := exists_forall_hasCoding hT hδ N
  refine ⟨C, hC₀, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x
    rcases le_or_gt n N with hn | hn
    · obtain ⟨ι, h, φ, hc, hφ⟩ := hC (A n x)
      exact ⟨ι, h, φ, hc.trans (le_mul_of_one_le_right' (one_le_pow₀ hK)),
        fun a b hab k hk ↦ hφ a b hab k (hk.trans_le hn)⟩
    · obtain ⟨m, hm₀, hmN, E, hE, hw⟩ := hseg x
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (hmN.trans hn.le)
      obtain ⟨ι, h, φ, hc, hφ⟩ := (hasCoding_of_forall_exists (hw _ hn.le)).comp
        (ih l (by omega) (T^[m] x)) (hA m l x)
      refine ⟨ι, h, φ, hc.trans ?_, hφ⟩
      calc (E.card : ℝ≥0∞) * (C * K ^ l) ≤ K ^ m * (C * K ^ l) := by gcongr
        _ = C * K ^ (m + l) := by ring

/-- If the sets of points tracking an orbit have entropy less than `b`, then the points `ε`-close to
the orbit of `x` for the time `n` are coded by at most `C * exp b ^ n` symbols. -/
private theorem exists_forall_hasCoding_localStableSet (hT : Continuous T) {ε : ℝ} (hε : 0 ≤ ε)
    {b : EReal} (hb : ∀ y, coverEntropy T (localStableSet T y ε) < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n x,
      HasCoding T {w | ∀ k < n, dist (T^[k] x) (T^[k] w) ≤ ε} δ n (C * EReal.exp b ^ n) := by
  -- the points `ε`-close to the orbit of `x` for the time `n`
  let P (N : ℕ) : Set (X × X) := {p | ∀ k < N, dist (T^[k] p.1) (T^[k] p.2) ≤ ε}
  have hcl (N : ℕ) : IsClosed (P N) := by
    simp only [P, ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_le
      (((hT.iterate k).comp continuous_fst).dist ((hT.iterate k).comp continuous_snd))
      continuous_const
  have hanti : Antitone P := fun N N' h p hp k hk ↦ hp k (hk.trans_le h)
  have hΦ (y : X) : {w | ∀ N, (y, w) ∈ P N} = localStableSet T y ε := by
    ext w
    exact ⟨fun h ↦ mem_localStableSet_iff.2 fun n ↦ h (n + 1) n (Nat.lt_succ_self n),
      fun h N k _ ↦ mem_localStableSet_iff.1 h k⟩
  obtain ⟨N, hN⟩ := exists_forall_exists_segments hT hanti hcl (b := b)
    (fun y ↦ by rw [hΦ]; exact hb y) (half_pos hδ)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun n x ↦ hX.elim x⟩
  have hK : 1 ≤ EReal.exp b := by
    rw [← EReal.exp_zero]
    exact EReal.exp_monotone
      ((coverEntropy_nonneg T ⟨x₀, mem_localStableSet_self hε⟩).trans (hb x₀).le)
  exact exists_forall_hasCoding_mul_pow (A := fun n x ↦ {w | (x, w) ∈ P n}) hT
    (fun m n x w hw k hk ↦ by
      simpa only [← iterate_add_apply] using hw (k + m) (by omega)) hK hδ
    fun x ↦ (hN x).imp fun m ⟨hm₀, hm, E, hE, hw⟩ ↦
      ⟨hm₀, hm, E, hE, fun n hn w hwn ↦ hw w (hanti hn hwn)⟩

/-- **Entropy at a fixed scale** (Bowen). For a continuous map `T` of a compact space, the
topological entropy of a set `F` is at most its entropy at the entourage
`{p | dist p.1 p.2 ≤ ε}` plus the supremum over `x` of the entropies of the sets
`localStableSet T x ε` of points whose forward orbit stays within `ε` of that of `x`. -/
theorem coverEntropy_le_coverEntropyEntourage_add_iSup (hT : Continuous T) (F : Set X) {ε : ℝ}
    (hε : 0 ≤ ε) :
    coverEntropy T F ≤ coverEntropyEntourage T F {p | dist p.1 p.2 ≤ ε} +
      ⨆ x, coverEntropy T (localStableSet T x ε) := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp [coverEntropy_empty]
  have hh := coverEntropyEntourage_nonneg T hF {p | dist p.1 p.2 ≤ ε}
  have ha : 0 ≤ ⨆ x, coverEntropy T (localStableSet T x ε) :=
    (coverEntropy_nonneg T ⟨hF.some, mem_localStableSet_self hε⟩).trans
      (le_iSup (fun x ↦ coverEntropy T (localStableSet T x ε)) hF.some)
  refine EReal.le_add_of_forall_gt (.inl (ne_bot_of_le_ne_bot EReal.zero_ne_bot hh))
    (.inr (ne_bot_of_le_ne_bot EReal.zero_ne_bot ha)) fun h' hh' b hb ↦ ?_
  refine le_trans ?_ (add_le_add_left hh'.le b)
  rw [coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
  refine iSup₂_le fun δ hδ ↦ ?_
  obtain ⟨C, hC₀, hC⟩ := exists_forall_hasCoding_localStableSet hT hε (b := b)
    (fun y ↦ (le_iSup (fun x ↦ coverEntropy T (localStableSet T x ε)) y).trans_lt hb) hδ
  have hbound (n : ℕ) : (coverMincard T F {p | dist p.1 p.2 < δ} n : ℝ≥0∞) ≤
      C * ((coverMincard T F {p | dist p.1 p.2 ≤ ε} n : ℝ≥0∞) * EReal.exp b ^ n) := by
    rcases eq_or_ne (coverMincard T F {p | dist p.1 p.2 ≤ ε} n) ⊤ with htop | htop
    · rw [htop, ENat.toENNReal_top,
        ENNReal.top_mul (pow_ne_zero _ (EReal.exp_eq_zero_iff.not.2 hb.ne_bot)),
        ENNReal.mul_top (by exact_mod_cast hC₀.ne')]
      exact le_top
    · obtain ⟨s, hs, hcard⟩ := (coverMincard_finite_iff _ _ _ n).1 (lt_top_iff_ne_top.2 htop)
      have hcov : ∀ a ∈ F, ∃ x ∈ s, a ∈ {w | ∀ k < n, dist (T^[k] x) (T^[k] w) ≤ ε} := fun a ha ↦ by
        obtain ⟨x, hx, hax⟩ := hs ha
        exact ⟨x, hx, fun k hk ↦ by simpa [dist_comm] using mem_dynEntourage.1 hax k hk⟩
      refine (hasCoding_of_cover hcov (hC n)).coverMincard_le.trans_eq ?_
      rw [← hcard, ENat.toENNReal_coe]
      ring
  calc coverEntropyEntourage T F {p | dist p.1 p.2 < δ}
      ≤ expGrowthSup ((fun n ↦ (coverMincard T F {p | dist p.1 p.2 ≤ ε} n : ℝ≥0∞)) *
          fun n ↦ EReal.exp b ^ n) :=
        expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top C) (.of_forall hbound)
    _ ≤ coverEntropyEntourage T F {p | dist p.1 p.2 ≤ ε} + expGrowthSup fun n ↦ EReal.exp b ^ n :=
        expGrowthSup_mul_le (.inl (ne_bot_of_le_ne_bot EReal.zero_ne_bot hh))
          (.inr (by rw [expGrowthSup_pow, EReal.log_exp]; exact hb.ne_bot))
    _ = coverEntropyEntourage T F {p | dist p.1 p.2 ≤ ε} + b := by
        rw [expGrowthSup_pow, EReal.log_exp]

end Compact

end TauCeti

namespace Homeomorph

open TauCeti

variable {X : Type u} [PseudoMetricSpace X] [CompactSpace X]

/-- If the sets of points tracking an orbit at all integer times have entropy less than `b`, then
for some `N` the points `ε`-close to the orbit of `x` at the integer times `-N < k < n` are coded by
at most `C * exp b ^ n` symbols. -/
private theorem exists_forall_hasCoding_twoSided (f : X ≃ₜ X) {ε : ℝ} (hε : 0 ≤ ε) {b : EReal}
    (hb : ∀ y, coverEntropy f (localStableSet f y ε ∩ f.localUnstableSet y ε) < b) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N C : ℕ, ∀ (n : ℕ) (x : X), HasCoding f
      {w | ∀ k : ℤ, -(N : ℤ) < k → k < n → dist ((f ^ k) x) ((f ^ k) w) ≤ ε} δ n
      (C * EReal.exp b ^ n) := by
  -- the points `ε`-close to the orbit of `x` at the integer times `|k| < N`
  let P (N : ℕ) : Set (X × X) := {p | ∀ k : ℤ, |k| < N → dist ((f ^ k) p.1) ((f ^ k) p.2) ≤ ε}
  have hcl (N : ℕ) : IsClosed (P N) := by
    simp only [P, ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_le
      (((f ^ k).continuous.comp continuous_fst).dist ((f ^ k).continuous.comp continuous_snd))
      continuous_const
  have hanti : Antitone P := fun N N' h p hp k hk ↦ hp k (hk.trans_le (by exact_mod_cast h))
  have hΓ (y : X) : {w | ∀ N, (y, w) ∈ P N} = localStableSet f y ε ∩ f.localUnstableSet y ε := by
    ext w
    rw [mem_localStableSet_inter_localUnstableSet_iff]
    exact ⟨fun h k ↦ h (k.natAbs + 1) k (by rw [Int.abs_eq_natAbs]; omega),
      fun h N k _ ↦ h k⟩
  obtain ⟨N, hN⟩ := exists_forall_exists_segments f.continuous hanti hcl (b := b)
    (fun y ↦ by rw [hΓ]; exact hb y) (half_pos hδ)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, 0, fun n x ↦ hX.elim x⟩
  have hK : 1 ≤ EReal.exp b := by
    rw [← EReal.exp_zero]
    exact EReal.exp_monotone ((coverEntropy_nonneg f
      (F := localStableSet f x₀ ε ∩ f.localUnstableSet x₀ ε)
      ⟨x₀, mem_localStableSet_self hε, mem_localUnstableSet_self hε⟩).trans (hb x₀).le)
  obtain ⟨C, -, hC⟩ := exists_forall_hasCoding_mul_pow (T := f) (K := EReal.exp b) (N := N)
    (A := fun n x ↦ {w | ∀ k : ℤ, -(N : ℤ) < k → k < n → dist ((f ^ k) x) ((f ^ k) w) ≤ ε})
    f.continuous
    (fun m n x w hw k hk hkn ↦ by
      rw [zpow_iterate_apply, zpow_iterate_apply]
      exact hw (k + m) (by omega) (by push_cast; omega)) hK hδ
    fun x ↦ (hN x).imp fun m ⟨hm₀, hm, E, hE, hw⟩ ↦
      ⟨hm₀, hm, E, hE, fun n hn w hwn ↦ hw w fun k hk ↦
        hwn k (abs_lt.1 hk).1 ((abs_lt.1 hk).2.trans_le (by exact_mod_cast hn))⟩
  exact ⟨N, C, hC⟩

/-- For a homeomorphism `f` of a compact space, the entropy of the set of points whose forward
orbit stays within `ε` of that of `x` is at most the supremum over `y` of the entropies of the
sets of points whose orbit stays within `ε` of that of `y` at all integer times. -/
theorem coverEntropy_localStableSet_le_iSup (f : X ≃ₜ X) (x : X) (ε : ℝ) :
    coverEntropy f (localStableSet f x ε) ≤
      ⨆ y, coverEntropy f (localStableSet f y ε ∩ f.localUnstableSet y ε) := by
  rcases lt_or_ge ε 0 with hε | hε
  · have : localStableSet f x ε = ∅ := eq_empty_of_forall_notMem fun w hw ↦
      (dist_nonneg.trans (dist_le_of_mem_localStableSet hw)).not_gt hε
    rw [this, coverEntropy_empty]
    exact bot_le
  have ha : 0 ≤ ⨆ y, coverEntropy f (localStableSet f y ε ∩ f.localUnstableSet y ε) :=
    (coverEntropy_nonneg f (F := localStableSet f x ε ∩ f.localUnstableSet x ε)
      ⟨x, mem_localStableSet_self hε, mem_localUnstableSet_self hε⟩).trans
      (le_iSup (fun y ↦ coverEntropy f (localStableSet f y ε ∩ f.localUnstableSet y ε)) x)
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rw [coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
  refine iSup₂_le fun δ hδ ↦ ?_
  obtain ⟨N, C, hC⟩ := exists_forall_hasCoding_twoSided f hε (b := b)
    (fun y ↦ (le_iSup (fun y ↦ coverEntropy f (localStableSet f y ε ∩ f.localUnstableSet y ε))
      y).trans_lt hb) hδ
  obtain ⟨C₀, -, hC₀⟩ := exists_forall_hasCoding f.continuous hδ N
  have hK : 1 ≤ EReal.exp b := by
    rw [← EReal.exp_zero]
    exact EReal.exp_monotone (ha.trans hb.le)
  -- after the time `N`, the forward orbits are close on both sides
  have hbound (n : ℕ) : (coverMincard f (localStableSet f x ε) {p | dist p.1 p.2 < δ} (N + n) :
      ℝ≥0∞) ≤ C₀ * C * EReal.exp b ^ (N + n) := by
    refine ((hC₀ (localStableSet f x ε)).comp (hC n (f^[N] x)) fun w hw k hk _ ↦ ?_
      ).coverMincard_le.trans ?_
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + N := ⟨(k + N).toNat, Int.toNat_of_nonneg (by omega)⟩
      rw [zpow_iterate_apply, zpow_iterate_apply, ← hj, zpow_natCast, coe_pow]
      exact mem_localStableSet_iff.1 hw j
    · rw [mul_assoc]
      gcongr
      exact Nat.le_add_left n N
  calc coverEntropyEntourage f (localStableSet f x ε) {p | dist p.1 p.2 < δ}
      ≤ expGrowthSup fun n ↦ EReal.exp b ^ n := by
        refine expGrowthSup_le_of_eventually_le (b := C₀ * C) (by finiteness) ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact hbound l
    _ = b := by rw [expGrowthSup_pow, EReal.log_exp]

end Homeomorph
