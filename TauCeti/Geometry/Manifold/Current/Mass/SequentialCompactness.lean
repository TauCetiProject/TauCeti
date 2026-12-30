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
import TauCeti.Geometry.Manifold.Current.DenseTests
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Weakly convergent subsequences of mass-bounded currents

Let `M` be a second countable manifold without boundary, with a continuous Riemannian metric.

**A countable uniformly dense set of test forms.** There are countably many test `k`-forms such
that every test `k`-form `s` is within every `ε > 0` of one of them in comass, uniformly on `M`
(`TauCeti.TestForm.exists_countable_forall_exists_norm_sub_le`).

**Weak sequential compactness.** The currents of mass at most `C` are weakly compact, for
convergence on each test form (`TauCeti.Current.isCompact_image_coe_mass_le`). A current of mass at
most `C` is determined by its values on the countable set above, so the weak topology on these
currents is metrizable, and every sequence of them has a weakly convergent subsequence
(`TauCeti.Current.exists_strictMono_tendsto_of_mass_le`). A subsequence, unlike a cluster point
along a filter, can be extracted together with limits of other objects attached to the same
sequence. This is how the limits of the curvature currents, of the energy measures and of the zero
sets of Seiberg–Witten solutions are taken simultaneously in Taubes's large-parameter analysis.

## Main results

* `TauCeti.TestForm.exists_countable_forall_exists_norm_sub_le`: the countable set of test forms.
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

/-- The error in replacing a vector `a = ∑ χ i • a` by `∑ g i • b i`, where `b i` is close to `a` if
`χ i ≠ 0`, and `g i` is close to `χ i`. -/
private theorem norm_sub_sum_smul_le {W ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Fintype ι] {a : W} {b : ι → W} {χ g : ι → ℝ} {ε δ : ℝ} (hε : 0 ≤ ε) (hχ : ∀ i, 0 ≤ χ i)
    (hχ₁ : ∑ i, χ i ≤ 1) (ha : ∑ i, χ i • a = a) (hb : ∀ i, χ i ≠ 0 → ‖a - b i‖ ≤ ε)
    (hg : ∀ i, |χ i - g i| * ‖b i‖ ≤ δ) :
    ‖a - ∑ i, g i • b i‖ ≤ ε + Fintype.card ι * δ := by
  have h : a - ∑ i, g i • b i = ∑ i, χ i • (a - b i) + ∑ i, (χ i - g i) • b i := by
    simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, ha]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖∑ i, χ i • (a - b i)‖ ≤ ∑ i, χ i * ε := norm_sum_le_of_le _ fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hχ i)]
          rcases eq_or_ne (χ i) 0 with h₀ | h₀
          · simp [h₀]
          · exact mul_le_mul_of_nonneg_left (hb i h₀) (hχ i)
      _ ≤ ε := by
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left hε hχ₁
  · calc ‖∑ i, (χ i - g i) • b i‖ ≤ ∑ _i : ι, δ := norm_sum_le_of_le _ fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact hg i
      _ = Fintype.card ι * δ := by simp

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The comass of a difference of test forms, as the norm of the difference of the values. -/
private theorem norm_formEquiv_sub (s t : TestForm I M k) (x : M) :
    ‖TestForm.formEquiv (s - t) x‖ = ‖(TestForm.formEquiv s x - TestForm.formEquiv t x :
      TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)‖ := by
  rw [TestForm.formEquiv.map_sub, BundleTest.sub_apply]

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The value at a point of the form of a finite sum of multiples of test forms. -/
private theorem formEquiv_sum_smulLeftCLM_apply {κ : Type*} (t : Finset κ) (f : κ → C^∞⟮I, M; ℝ⟯)
    (w : κ → TestForm I M k) (x : M) :
    TestForm.formEquiv (∑ i ∈ t, BundleTest.smulLeftCLM (f i) (w i)) x =
      ∑ i ∈ t, f i x • TestForm.formEquiv (w i) x := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, TestForm.formEquiv.map_zero,
      BundleTest.zero_apply]
  | insert i t hi h => rw [Finset.sum_insert hi, Finset.sum_insert hi, TestForm.formEquiv.map_add,
      BundleTest.add_apply, h, TestForm.formEquiv_smulLeftCLM, BundleTest.smulLeftCLM_apply]

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The error at a point `x` in replacing a test form `s = ∑ χ i • s` by `∑ f i • b i`, where `b i`
is close to `s` at `x` if `χ i x ≠ 0`, and `f i x` is close to `χ i x`. -/
private theorem norm_formEquiv_sub_sum_smulLeftCLM_le {ι : Type*} [Fintype ι]
    {χ f : ι → C^∞⟮I, M; ℝ⟯} {s : TestForm I M k} {b : ι → TestForm I M k} {ε δ : ℝ} (hε : 0 ≤ ε)
    (hsum : ∑ i, BundleTest.smulLeftCLM (χ i) s = s) {x : M} (hχ : ∀ i, 0 ≤ χ i x)
    (hχ₁ : ∑ i, χ i x ≤ 1) (hb : ∀ i, χ i x ≠ 0 → ‖TestForm.formEquiv (s - b i) x‖ ≤ ε)
    (hf : ∀ i, |χ i x - f i x| * ‖TestForm.formEquiv (b i) x‖ ≤ δ) :
    ‖TestForm.formEquiv (s - ∑ i, BundleTest.smulLeftCLM (f i) (b i)) x‖ ≤
      ε + Fintype.card ι * δ := by
  have hs : ∑ i, χ i x • TestForm.formEquiv s x = TestForm.formEquiv s x := by
    rw [← formEquiv_sum_smulLeftCLM_apply, hsum]
  rw [norm_formEquiv_sub, formEquiv_sum_smulLeftCLM_apply]
  exact norm_sub_sum_smul_le (W := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) hε hχ hχ₁ hs
    (fun i hi ↦ (norm_formEquiv_sub s (b i) x).symm.trans_le (hb i hi)) hf

omit [I.Boundaryless] in
/-- Given test forms `w c` with dense values at every point, a test form `s` is cut into finitely
many pieces `χ i • s` by smooth functions with sum at most one, such that where `χ i ≠ 0` the form
`s` is close to one of the forms `w c`. -/
private theorem exists_smulLeftCLM_partition {κ : Type*} {w : κ → TestForm I M k}
    (hw : ∀ x : M, DenseRange fun c ↦ TestForm.formEquiv (w c) x) (s : TestForm I M k) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (t : Finset M) (χ : t → C^∞⟮I, M; ℝ⟯) (c : t → κ), (∀ i x, 0 ≤ χ i x) ∧
      (∀ x, ∑ i, χ i x ≤ 1) ∧ ∑ i, BundleTest.smulLeftCLM (χ i) s = s ∧
      ∀ i x, χ i x ≠ 0 → ‖TestForm.formEquiv (s - w (c i)) x‖ ≤ ε := by
  have hclose (x : M) : ∃ c, ‖TestForm.formEquiv (s - w c) x‖ < ε := by
    obtain ⟨c, hc⟩ := (hw x).exists_dist_lt (TestForm.formEquiv s x) hε
    exact ⟨c, (norm_formEquiv_sub s (w c) x).trans_lt
      ((dist_eq_norm (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) _ _).symm.trans_lt hc)⟩
  choose c hc using hclose
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- Finitely many of the open sets where `w (c i)` is close to `s` cover the support of `s`.
  let U (i : M) : Set M := {y | ‖TestForm.formEquiv (s - w (c i)) y‖ < ε}
  have hU (i : M) : IsOpen (U i) :=
    isOpen_lt (TestForm.continuous_norm_formEquiv _) continuous_const
  obtain ⟨t, -, ht⟩ := s.isCompact_tsupport.elim_nhds_subcover U fun i _ ↦
    (hU i).mem_nhds (hc i)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (s := closure {x | s x ≠ 0})
    isClosed_closure (fun i : t ↦ U i) (fun i ↦ hU i)
    (ht.trans (iUnion₂_subset fun i hi ↦ subset_iUnion (fun i : t ↦ U i) ⟨i, hi⟩))
  refine ⟨t, fun i ↦ χ i, fun i ↦ c i, fun i x ↦ χ.nonneg i x, fun x ↦ ?_, ?_, fun i x hx ↦
    (hχ i (subset_tsupport _ hx)).le⟩
  · rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_le_one x
  · refine BundleTest.sum_smulLeftCLM_eq_self _ fun x hx ↦ ?_
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one hx

omit [I.Boundaryless] in
/-- Every test form is uniformly close to a finite sum of products `g n • w c`, for functions `g n`
which approximate every smooth function on compact sets and test forms `w c` with dense values at
every point. -/
private theorem exists_forall_norm_formEquiv_sub_sum_le {κ : Type*} {g : ℕ → C^∞⟮I, M; ℝ⟯}
    (hg : ∀ (f : C^∞⟮I, M; ℝ⟯) (K : Set M), IsCompact K → ∀ ε > 0, ∃ n, ∀ x ∈ K, |f x - g n x| < ε)
    {w : κ → TestForm I M k} (hw : ∀ x : M, DenseRange fun c ↦ TestForm.formEquiv (w c) x)
    (s : TestForm I M k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Finset M) (n : t → ℕ) (c : t → κ), ∀ x,
      ‖TestForm.formEquiv (s - ∑ i, BundleTest.smulLeftCLM (g (n i)) (w (c i))) x‖ ≤ ε := by
  obtain ⟨t, χ, c, hχ, hχ₁, hsum, hclose⟩ := exists_smulLeftCLM_partition hw s (half_pos hε)
  choose B hB using fun i : t ↦ TestForm.exists_bound_norm_formEquiv (w (c i))
  set δ := ε / 2 / (Fintype.card t + 1)
  have hδ : 0 < δ := by positivity
  -- On the support of `w (c i)`, replace `χ i` by one of the functions `g n`.
  choose n hn using fun i : t ↦
    hg (χ i) _ (w (c i)).isCompact_tsupport (δ / (B i + 1)) (by positivity)
  refine ⟨t, n, c, fun x ↦ ?_⟩
  have hg' (i : t) : |χ i x - g (n i) x| * ‖TestForm.formEquiv (w (c i)) x‖ ≤ δ := by
    by_cases hx : x ∈ closure {x | w (c i) x ≠ 0}
    · calc |χ i x - g (n i) x| * ‖TestForm.formEquiv (w (c i)) x‖
          ≤ δ / (B i + 1) * (B i + 1) :=
            mul_le_mul (hn i x hx).le ((hB i x).trans (by simp))
              (norm_nonneg (TestForm.formEquiv (w (c i)) x)) (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
    · rw [TestForm.norm_formEquiv_eq_zero (Bundle.apply_eq_zero_of_notMem_closure hx), mul_zero]
      exact hδ.le
  have hcard : Fintype.card t * δ ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith [norm_formEquiv_sub_sum_smulLeftCLM_le (half_pos hε).le hsum (hχ · x) (hχ₁ x)
    (fun i ↦ hclose i x) hg']

/-- **A countable uniformly dense set of test forms.** On a second countable manifold without
boundary, with a continuous Riemannian metric, there is a countable set of test `k`-forms such that
every test `k`-form is within every `ε > 0` of a member of the set in comass, uniformly on the
manifold. -/
theorem TestForm.exists_countable_forall_exists_norm_sub_le :
    ∃ D : Set (TestForm I M k), D.Countable ∧ ∀ s : TestForm I M k, ∀ ε > 0, ∃ t ∈ D,
      ∀ x, ‖formEquiv (s - t) x‖ ≤ ε := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨Φ, hΦ⟩ := exists_addMonoidHom_forall_denseRange (I := I) (M := M) (k := k)
  -- Countably many smooth functions, dense among the smooth functions in the compact-open topology.
  let c (f : C^∞⟮I, M; ℝ⟯) : C(M, ℝ) := ⟨f, f.contMDiff.continuous⟩
  have : Nonempty (range c) := ⟨⟨_, mem_range_self 0⟩⟩
  choose g hg using fun n ↦ (denseSeq (range c) n).property
  have hdense (f : C^∞⟮I, M; ℝ⟯) (K : Set M) (hK : IsCompact K) (ε : ℝ) (hε : ε > 0) :
      ∃ n, ∀ x ∈ K, |f x - g n x| < ε := by
    have hnhds : ∀ᶠ h : C(M, ℝ) in 𝓝 (c f), ∀ x ∈ K, dist (c f x) (h x) < ε :=
      Metric.tendstoUniformlyOn_iff.1
        (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 tendsto_id K hK) ε hε
    obtain ⟨n, hn⟩ := (denseRange_denseSeq (range c)).exists_mem_open
      (isOpen_interior.preimage continuous_subtypeVal)
      ⟨⟨_, mem_range_self f⟩, mem_interior_iff_mem_nhds.2 hnhds⟩
    refine ⟨n, fun x hx ↦ ?_⟩
    have h := interior_subset hn x hx
    rwa [← hg n, Real.dist_eq] at h
  -- The finite sums of products of a function `g n` and a form `Φ c`.
  let S (l : List (ℕ × (ℕ →₀ ℚ))) : TestForm I M k :=
    (l.map fun p ↦ BundleTest.smulLeftCLM (g p.1) (Φ p.2)).sum
  refine ⟨range S, countable_range S, fun s ε hε ↦ ?_⟩
  obtain ⟨t, n, c, h⟩ := exists_forall_norm_formEquiv_sub_sum_le hdense hΦ s hε
  have hS : S (Finset.univ.toList.map fun i ↦ (n i, c i)) =
      ∑ i, BundleTest.smulLeftCLM (g (n i)) (Φ (c i)) := by
    simp only [S, List.map_map]
    exact Finset.sum_map_toList _ _
  exact ⟨_, mem_range_self (Finset.univ.toList.map fun i ↦ (n i, c i)), fun x ↦ hS ▸ h x⟩

namespace Current

/-- **Weak sequential compactness of mass-bounded currents.** On a second countable manifold without
boundary, with a continuous Riemannian metric, a sequence of `k`-currents of mass at most `C` has a
subsequence which converges on every test form to a current of mass at most `C`. -/
theorem exists_strictMono_tendsto_of_mass_le {T : ℕ → Current I M k} {C : ℝ≥0}
    (hT : ∀ n, mass (T n) ≤ C) :
    ∃ (T₀ : Current I M k) (φ : ℕ → ℕ), mass T₀ ≤ C ∧ StrictMono φ ∧
      ∀ s, Tendsto (fun n ↦ T (φ n) s) atTop (𝓝 (T₀ s)) := by
  obtain ⟨D, hD, hdense⟩ :=
    TestForm.exists_countable_forall_exists_norm_sub_le (I := I) (M := M) (k := k)
  set K := (fun S : Current I M k ↦ (S : TestForm I M k → ℝ)) '' {S | mass S ≤ C}
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_image_coe_mass_le C)
  have : Countable D := hD.to_subtype
  -- Restriction to the countable dense set is injective on the currents of mass at most `C`.
  let ρ : K → D → ℝ := fun S d ↦ S.val d
  have hρ : Continuous ρ :=
    continuous_pi fun d ↦ (continuous_apply (d : TestForm I M k)).comp continuous_subtypeVal
  have hinj : Function.Injective ρ := by
    rintro ⟨_, S, hS, rfl⟩ ⟨_, S', hS', rfl⟩ h
    refine Subtype.ext (funext fun s ↦ ?_)
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨t, ht, hst⟩ := hdense s (ε / (2 * (C + 1))) (by positivity)
    have hbound {R : Current I M k} (hR : mass R ≤ C) : |R (s - t)| ≤ ε / 2 := by
      have h : |R (s - t)| ≤ C * (ε / (2 * (C + 1))) :=
        TestForm.abs_apply_le_mul_of_forall_norm_formEquiv_le (t := R.toLinearMap)
          (mass_le_coe_iff.1 hR) (c := ⟨ε / (2 * (C + 1)), by positivity⟩) hst
      refine h.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [C.coe_nonneg]
    have hSt : S t = S' t := congrFun h ⟨t, ht⟩
    have h₁ := hbound hS
    have h₂ := hbound hS'
    rw [map_sub] at h₁ h₂
    rw [Real.dist_eq]
    calc |S s - S' s| = |(S s - S t) - (S' s - S' t)| := by rw [hSt]; ring_nf
      _ ≤ ε / 2 + ε / 2 := (abs_sub _ _).trans (add_le_add h₁ h₂)
      _ = ε := add_halves ε
  have : FirstCountableTopology K :=
    (hρ.isClosedEmbedding hinj).isInducing.firstCountableTopology
  obtain ⟨⟨_, T₀, hT₀, rfl⟩, φ, hφ, hlim⟩ :=
    CompactSpace.tendsto_subseq fun n ↦ (⟨_, T n, hT n, rfl⟩ : K)
  exact ⟨T₀, φ, hT₀, hφ, fun s ↦
    ((continuous_apply s).comp continuous_subtypeVal).continuousAt.tendsto.comp hlim⟩

end Current

end TauCeti
