/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Mass.Compactness
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Logic.Equiv.List
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Geometry.Manifold.Current.DenseTests
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Weakly convergent subsequences of mass-bounded currents

Let `M` be a second countable manifold without boundary, with a continuous Riemannian metric.

**A countable uniformly dense set of test forms.** There are countably many test `k`-forms such
that every test `k`-form `s` is within every `ε > 0` of one of them in comass, uniformly on `M`
(`TauCeti.TestForm.exists_countable_forall_exists_norm_formEquiv_sub_le`).

**Weak sequential compactness.** The currents of mass at most `C` are weakly compact, for
convergence on each test form (`TauCeti.Current.isCompact_image_coe_mass_le`). A current of mass at
most `C` is determined by its values on the countable set above, so the weak topology on these
currents is metrizable, and every sequence of them has a weakly convergent subsequence
(`TauCeti.Current.exists_strictMono_tendsto_of_mass_le`). A subsequence, unlike a cluster point
along a filter, can be extracted together with limits of other objects attached to the same
sequence. This is how the limits of the curvature currents, of the energy measures and of the zero
sets of Seiberg–Witten solutions are taken simultaneously in Taubes's large-parameter analysis.

## Main results

* `TauCeti.TestForm.exists_countable_forall_exists_norm_formEquiv_sub_le`: the countable set
  of test forms.
* `TauCeti.Current.exists_strictMono_tendsto_of_mass_le`: a sequence of currents of mass at most `C`
  has a weakly convergent subsequence, with limit of mass at most `C`.

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1969, §4.1.7 (mass and weak convergence of
  currents).
-/

public section

open Bundle Filter Set TopologicalSpace Topology
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] {k : ℕ}

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The error at a point `x` in replacing a test form `s = ∑ χ i • s` by `∑ f i • b i`, where `b i`
is close to `s` at `x` if `χ i x ≠ 0`, and `f i x` is close to `χ i x`. -/
private theorem norm_formEquiv_sub_sum_smulLeftCLM_le {ι : Type*} {t : Finset ι}
    {χ f : ι → C^∞⟮I, M; ℝ⟯} {s : TestForm I M k} {b : ι → TestForm I M k} {ε δ : ℝ} (hε : 0 ≤ ε)
    (hsum : ∑ i ∈ t, BundleTest.smulLeftCLM (χ i) s = s) {x : M} (hχ : ∀ i, 0 ≤ χ i x)
    (hχ₁ : ∑ i ∈ t, χ i x ≤ 1) (hb : ∀ i, χ i x ≠ 0 → ‖TestForm.formEquiv (s - b i) x‖ ≤ ε)
    (hf : ∀ i, |χ i x - f i x| * ‖TestForm.formEquiv (b i) x‖ ≤ δ) :
    ‖TestForm.formEquiv (s - ∑ i ∈ t, BundleTest.smulLeftCLM (f i) (b i)) x‖ ≤
      ε + t.card * δ := by
  have hs : ∑ i ∈ t, χ i x • TestForm.formEquiv s x = TestForm.formEquiv s x := by
    rw [← TestForm.formEquiv_sum_smulLeftCLM_apply, hsum]
  have hχ₁' : ∑ i ∈ t, ‖χ i x‖ ≤ 1 := by simpa only [Real.norm_of_nonneg (hχ _)] using hχ₁
  -- Stated for a normed space: instance search does not find `IsBoundedSMul` on the fibre.
  have h (W : Type _) [NormedAddCommGroup W] [NormedSpace ℝ W] {a : W} {c : ι → W}
      (ha : ∑ i ∈ t, χ i x • a = a) (hc : ∀ i ∈ t, χ i x ≠ 0 → ‖a - c i‖ ≤ ε)
      (hf : ∀ i ∈ t, ‖χ i x - f i x‖ * ‖c i‖ ≤ δ) :
      ‖a - ∑ i ∈ t, f i x • c i‖ ≤ ε + t.card * δ := norm_sub_sum_smul_le hε hχ₁' ha hc hf
  rw [TestForm.formEquiv_sub_apply, TestForm.formEquiv_sum_smulLeftCLM_apply]
  refine h (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) hs (fun i _ hi ↦ ?_) fun i _ ↦ hf i
  rw [← TestForm.formEquiv_sub_apply]
  exact hb i hi

omit [I.Boundaryless] [SecondCountableTopology M] in
/-- Given test forms `w c` with dense values at every point, a test form `s` is cut into finitely
many pieces `χ c • s` by smooth functions with sum at most one, such that where `χ c ≠ 0` the form
`s` is close to `w c`. -/
private theorem exists_smulLeftCLM_partition {κ : Type*} {w : κ → TestForm I M k}
    (hw : ∀ x : M, DenseRange fun c ↦ TestForm.formEquiv (w c) x) (s : TestForm I M k) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (t : Finset κ) (χ : κ → C^∞⟮I, M; ℝ⟯), (∀ c x, 0 ≤ χ c x) ∧
      (∀ x, ∑ c ∈ t, χ c x ≤ 1) ∧ ∑ c ∈ t, BundleTest.smulLeftCLM (χ c) s = s ∧
      ∀ c x, χ c x ≠ 0 → ‖TestForm.formEquiv (s - w c) x‖ ≤ ε := by
  -- The open sets where `w c` is close to `s` cover the manifold.
  have hU (c : κ) : IsOpen {y | ‖TestForm.formEquiv (s - w c) y‖ < ε} :=
    isOpen_lt (TestForm.continuous_norm_formEquiv _) continuous_const
  have hclose (x : M) : ∃ c, ‖TestForm.formEquiv (s - w c) x‖ < ε := by
    obtain ⟨c, hc⟩ := (hw x).exists_dist_lt (TestForm.formEquiv s x) hε
    refine ⟨c, ?_⟩
    rw [TestForm.formEquiv_sub_apply]
    exact (dist_eq_norm (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) _ _).symm.trans_lt hc
  obtain ⟨t, χ, hχ, -, hχ₀, hχ₁, hχsum⟩ :=
    s.isCompact_tsupport.exists_finset_contMDiff_sum_eq_one I (n := ∞) le_rfl hU
      fun x _ ↦ hclose x
  exact ⟨t, χ, hχ₀, hχ₁, BundleTest.sum_smulLeftCLM_eq_self _ hχsum, fun c x hx ↦
    (hχ c (subset_tsupport _ hx)).le⟩

omit [I.Boundaryless] [SecondCountableTopology M] in
/-- Every test form is uniformly close to a finite sum of products `g n • w c`, for functions `g n`
which approximate every smooth function on compact sets and test forms `w c` with dense values at
every point. -/
private theorem exists_forall_norm_formEquiv_sub_sum_le {κ : Type*} {g : ℕ → C^∞⟮I, M; ℝ⟯}
    (hg : ∀ (f : C^∞⟮I, M; ℝ⟯) (K : Set M), IsCompact K → ∀ ε > 0, ∃ n, ∀ x ∈ K, |f x - g n x| < ε)
    {w : κ → TestForm I M k} (hw : ∀ x : M, DenseRange fun c ↦ TestForm.formEquiv (w c) x)
    (s : TestForm I M k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Finset κ) (n : κ → ℕ), ∀ x,
      ‖TestForm.formEquiv (s - ∑ c ∈ t, BundleTest.smulLeftCLM (g (n c)) (w c)) x‖ ≤ ε := by
  obtain ⟨t, χ, hχ, hχ₁, hsum, hclose⟩ := exists_smulLeftCLM_partition hw s (half_pos hε)
  choose B hB using fun c ↦ TestForm.exists_bound_norm_formEquiv (w c)
  set δ := ε / 2 / (t.card + 1)
  have hδ : 0 < δ := by positivity
  -- On the support of `w c`, replace `χ c` by one of the functions `g n`.
  choose n hn using fun c ↦ hg (χ c) _ (w c).isCompact_tsupport (δ / (B c + 1)) (by positivity)
  refine ⟨t, n, fun x ↦ ?_⟩
  have hg' (c : κ) : |χ c x - g (n c) x| * ‖TestForm.formEquiv (w c) x‖ ≤ δ := by
    by_cases hx : x ∈ closure {x | w c x ≠ 0}
    · calc |χ c x - g (n c) x| * ‖TestForm.formEquiv (w c) x‖
          ≤ δ / (B c + 1) * (B c + 1) :=
            mul_le_mul (hn c x hx).le ((hB c x).trans (by simp))
              (norm_nonneg (TestForm.formEquiv (w c) x)) (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
    · rw [TestForm.norm_formEquiv_eq_zero (Bundle.apply_eq_zero_of_notMem_closure hx), mul_zero]
      exact hδ.le
  have hcard : t.card * δ ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith [norm_formEquiv_sub_sum_smulLeftCLM_le (half_pos hε).le hsum (hχ · x) (hχ₁ x)
    (fun c ↦ hclose c x) hg']

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- On a second countable manifold there is a sequence of smooth functions which approximates every
smooth function uniformly on every compact set. -/
private theorem exists_seq_forall_isCompact_abs_sub_lt :
    ∃ g : ℕ → C^∞⟮I, M; ℝ⟯, ∀ (f : C^∞⟮I, M; ℝ⟯) (K : Set M), IsCompact K → ∀ ε > 0,
      ∃ n, ∀ x ∈ K, |f x - g n x| < ε := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- A dense sequence among the smooth functions, in the compact-open topology.
  let c (f : C^∞⟮I, M; ℝ⟯) : C(M, ℝ) := ⟨f, f.contMDiff.continuous⟩
  have : Nonempty (range c) := ⟨⟨_, mem_range_self 0⟩⟩
  choose g hg using fun n ↦ (denseSeq (range c) n).property
  refine ⟨g, fun f K hK ε hε ↦ ?_⟩
  have hnhds : ∀ᶠ h : C(M, ℝ) in 𝓝 (c f), ∀ x ∈ K, dist (c f x) (h x) < ε :=
    Metric.tendstoUniformlyOn_iff.1
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 tendsto_id K hK) ε hε
  obtain ⟨n, hn⟩ := (denseRange_denseSeq (range c)).exists_mem_open
    (isOpen_interior.preimage continuous_subtypeVal)
    ⟨⟨_, mem_range_self f⟩, mem_interior_iff_mem_nhds.2 hnhds⟩
  refine ⟨n, fun x hx ↦ ?_⟩
  have h := interior_subset hn x hx
  rwa [← hg n, Real.dist_eq] at h

/-- **A countable uniformly dense set of test forms.** On a second countable manifold without
boundary, with a continuous Riemannian metric, there is a countable set of test `k`-forms such that
every test `k`-form is within every `ε > 0` of a member of the set in comass, uniformly on the
manifold. -/
theorem TestForm.exists_countable_forall_exists_norm_formEquiv_sub_le :
    ∃ D : Set (TestForm I M k), D.Countable ∧ ∀ s : TestForm I M k, ∀ ε > 0, ∃ t ∈ D,
      ∀ x, ‖formEquiv (s - t) x‖ ≤ ε := by
  obtain ⟨Φ, hΦ⟩ := exists_addMonoidHom_forall_denseRange (I := I) (M := M) (k := k)
  obtain ⟨g, hdense⟩ := exists_seq_forall_isCompact_abs_sub_lt (I := I) (M := M)
  -- The finite sums of products of a function `g n` and a form `Φ c`.
  let S (l : List (ℕ × (ℕ →₀ ℚ))) : TestForm I M k :=
    (l.map fun p ↦ BundleTest.smulLeftCLM (g p.1) (Φ p.2)).sum
  refine ⟨range S, countable_range S, fun s ε hε ↦ ?_⟩
  obtain ⟨t, n, h⟩ := exists_forall_norm_formEquiv_sub_sum_le hdense hΦ s hε
  have hS : S (t.toList.map fun c ↦ (n c, c)) =
      ∑ c ∈ t, BundleTest.smulLeftCLM (g (n c)) (Φ c) := by
    simp only [S, List.map_map]
    exact Finset.sum_map_toList _ _
  exact ⟨_, mem_range_self (t.toList.map fun c ↦ (n c, c)), fun x ↦ hS ▸ h x⟩

namespace Current

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Two currents of mass at most `C` which agree on a set `D` of test forms are equal, if every test
form is uniformly within every `ε > 0` of a member of `D` in comass. -/
private theorem eq_of_mass_le_of_forall_mem_eq {D : Set (TestForm I M k)}
    (hD : ∀ s : TestForm I M k, ∀ ε > 0, ∃ t ∈ D, ∀ x, ‖TestForm.formEquiv (s - t) x‖ ≤ ε)
    {C : ℝ≥0} {S S' : Current I M k} (hS : mass S ≤ C) (hS' : mass S' ≤ C)
    (h : ∀ t ∈ D, S t = S' t) : S = S' := by
  refine DFunLike.ext _ _ fun s ↦ eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨t, ht, hst⟩ := hD s (ε / (2 * (C + 1))) (by positivity)
  -- Both currents change by at most `ε / 2` from `s` to the nearby `t`.
  have hbound {R : Current I M k} (hR : mass R ≤ C) : |R (s - t)| ≤ ε / 2 := by
    have h : |R (s - t)| ≤ C * (ε / (2 * (C + 1))) :=
      TestForm.abs_apply_le_mul_of_forall_norm_formEquiv_le (t := R.toLinearMap)
        (mass_le_coe_iff.1 hR) (c := ⟨ε / (2 * (C + 1)), by positivity⟩) hst
    refine h.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [C.coe_nonneg]
  have h₁ := hbound hS
  have h₂ := hbound hS'
  rw [map_sub] at h₁ h₂
  rw [Real.dist_eq]
  calc |S s - S' s| = |(S s - S t) - (S' s - S' t)| := by rw [h t ht]; ring_nf
    _ ≤ ε / 2 + ε / 2 := (abs_sub _ _).trans (add_le_add h₁ h₂)
    _ = ε := add_halves ε

/-- **Weak sequential compactness of mass-bounded currents.** On a second countable manifold without
boundary, with a continuous Riemannian metric, a sequence of `k`-currents of mass at most `C` has a
subsequence which converges on every test form to a current of mass at most `C`. -/
theorem exists_strictMono_tendsto_of_mass_le {T : ℕ → Current I M k} {C : ℝ≥0}
    (hT : ∀ n, mass (T n) ≤ C) :
    ∃ (T₀ : Current I M k) (φ : ℕ → ℕ), mass T₀ ≤ C ∧ StrictMono φ ∧
      ∀ s, Tendsto (fun n ↦ T (φ n) s) atTop (𝓝 (T₀ s)) := by
  obtain ⟨D, hD, hdense⟩ :=
    TestForm.exists_countable_forall_exists_norm_formEquiv_sub_le (I := I) (M := M) (k := k)
  set K := (fun S : Current I M k ↦ (S : TestForm I M k → ℝ)) '' {S | mass S ≤ C}
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_image_coe_mass_le C)
  have : Countable D := hD.to_subtype
  -- Restriction to the countable dense set is injective on the currents of mass at most `C`.
  let ρ : K → D → ℝ := fun S d ↦ S.val d
  have hρ : Continuous ρ :=
    continuous_pi fun d ↦ (continuous_apply (d : TestForm I M k)).comp continuous_subtypeVal
  have hinj : Function.Injective ρ := by
    rintro ⟨_, S, hS, rfl⟩ ⟨_, S', hS', rfl⟩ h
    exact Subtype.ext (congrArg DFunLike.coe (eq_of_mass_le_of_forall_mem_eq hdense hS hS'
      fun t ht ↦ congrFun h ⟨t, ht⟩))
  have : FirstCountableTopology K :=
    (hρ.isClosedEmbedding hinj).isInducing.firstCountableTopology
  obtain ⟨⟨_, T₀, hT₀, rfl⟩, φ, hφ, hlim⟩ :=
    CompactSpace.tendsto_subseq fun n ↦ (⟨_, T n, hT n, rfl⟩ : K)
  exact ⟨T₀, φ, hT₀, hφ, fun s ↦
    ((continuous_apply s).comp continuous_subtypeVal).continuousAt.tendsto.comp hlim⟩

end Current

end TauCeti
