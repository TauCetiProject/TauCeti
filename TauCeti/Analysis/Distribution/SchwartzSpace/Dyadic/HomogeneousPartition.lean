/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Smooth homogeneous dyadic partitions acting on Schwartz functions

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`). All the pieces `ψⱼ` vanish near the origin, so the series
`∑ⱼ ψⱼ f` cannot converge to every Schwartz function `f` in the Schwartz topology: the derivatives
of its partial sums vanish at the origin. This is the only obstruction. The series converges to `f`,
unconditionally, if and only if all derivatives of `f` vanish at the origin
(`TauCeti.IsHomogeneousDyadicPartition.hasSum_smulLeftCLM_iff`).

There is a version for finitely many derivatives. If the derivatives of `f` of order at most `n`
vanish at the origin, then the partial sums converge to `f` in the Schwartz seminorms of order `n`
(`TauCeti.IsHomogeneousDyadicPartition.tendsto_seminorm_sum_smulLeftCLM_sub`). This is the form
needed for testing against a tempered distribution, which has finite order.

## The argument

Fix a Schwartz seminorm `p` of order `n`. Where `ψⱼ ≠ 0` one has `‖ξ‖ ≥ 2^j a`, and trading one
power of `‖ξ‖` gives `p (ψⱼ f) = O(2^{-j})` for `j ≥ 0` and every `f`. For `j ≤ 0` the function `ψⱼ`
is a cutoff to a ball of radius comparable to `2^j`, so by Taylor's theorem `p (ψⱼ f) = O(2^j)` if
`f` is flat to order `n` at the origin. Hence `∑ⱼ p (ψⱼ f) < ∞` for such `f`. Near a point `x ≠ 0`
only finitely many `ψⱼ` are nonzero, and the remainder `f - ∑_{j ∈ t} ψⱼ f` is there a finite sum of
terms `ψⱼ f` with `j ∉ t`. So `p (f - ∑_{j ∈ t} ψⱼ f) ≤ ∑_{j ∉ t} p (ψⱼ f)`, which tends to zero.
No completeness of the space of values is needed.

## Main declarations

* `TauCeti.IsHomogeneousDyadicFamily.hasTemperateGrowth`: the pieces have temperate growth.
* `TauCeti.IsHomogeneousDyadicFamily.exists_seminorm_smulLeftCLM_le` and
  `TauCeti.IsHomogeneousDyadicFamily.exists_seminorm_smulLeftCLM_le_of_iteratedFDeriv_eq_zero`: the
  bounds `O(2^{-j})` for `j ≥ 0` and `O(2^j)` for `j ≤ 0` on the seminorms of `ψⱼ f`.
* `TauCeti.IsHomogeneousDyadicFamily.summable_seminorm_smulLeftCLM`: the seminorms are summable.
* `TauCeti.IsHomogeneousDyadicPartition.tendsto_seminorm_sum_smulLeftCLM_sub`: convergence of
  `∑ⱼ ψⱼ f` to `f` in the seminorms of order `n`, for `f` flat to order `n` at the origin.
* `TauCeti.IsHomogeneousDyadicPartition.hasSum_smulLeftCLM_iff`: `∑ⱼ ψⱼ f = f` in `𝓢(E, F)` if and
  only if all derivatives of `f` vanish at the origin.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.2.
* J. Peetre, *New Thoughts on Besov Spaces*, Duke University Mathematics Series 1, 1976, Chapter 3.
-/

public section

open Filter Metric Topology
open scoped ContDiff SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ψ : ℤ → E → ℝ}

namespace IsHomogeneousDyadicFamily

/-- The pieces of a homogeneous dyadic family have temperate growth, since all their derivatives are
bounded. -/
theorem hasTemperateGrowth (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) :
    (ψ j).HasTemperateGrowth :=
  .of_norm_iteratedFDeriv_le (hψ.contDiff j) fun k ↦
    have ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
    ⟨B / (2 ^ j) ^ k, hB j⟩

/-- The remainder `∑_{j ∈ t} ψⱼ f - f` has the same derivatives at the origin as `-f`. -/
private theorem iteratedFDeriv_sum_smulLeftCLM_sub_zero (hψ : IsHomogeneousDyadicFamily ψ)
    (t : Finset ℤ) (f : 𝓢(E, F)) (n : ℕ) :
    iteratedFDeriv ℝ n (∑ j ∈ t, SchwartzMap.smulLeftCLM F (ψ j) f - f) 0 =
      -iteratedFDeriv ℝ n f 0 := by
  have h : ⇑(∑ j ∈ t, SchwartzMap.smulLeftCLM F (ψ j) f - f) =ᶠ[𝓝 0] -⇑f := by
    filter_upwards [(eventually_all_finset t).2 fun j _ ↦ hψ.eventuallyEq_zero j] with ξ hξ
    rw [sub_apply, sum_apply, Finset.sum_eq_zero fun j hj ↦ ?_, zero_sub,
      Pi.neg_apply]
    rw [SchwartzMap.smulLeftCLM_apply_apply (hψ.hasTemperateGrowth j), hξ j hj, Pi.zero_apply,
      zero_smul]
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_neg, Pi.neg_apply]

/-- **High-frequency pieces of a Schwartz function.** For a homogeneous dyadic family `ψ`, the
Schwartz seminorm `p_{k,n} = SchwartzMap.seminorm ℝ k n` of `ψⱼ f`, `j ≥ 0`, is at most
`C 2^{-j}` times the sum of the seminorms `p_{k+1,i}(f)`, `i ≤ n`, with a constant `C` independent
of `j` and `f`. -/
theorem exists_seminorm_smulLeftCLM_le (hψ : IsHomogeneousDyadicFamily ψ) (k n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ j : ℤ, 0 ≤ j → ∀ f : 𝓢(E, F),
      SchwartzMap.seminorm ℝ k n (SchwartzMap.smulLeftCLM F (ψ j) f) ≤
        C * (∑ i ∈ Finset.range (n + 1), SchwartzMap.seminorm ℝ (k + 1) i f) * 2 ^ (-j) := by
  choose B hB using hψ.exists_norm_iteratedFDeriv_le
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  have hB0 (i : ℕ) : 0 ≤ B i := by simpa using (norm_nonneg _).trans (hB i 0 0)
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 i)
  refine ⟨(∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i) / a, by positivity,
    fun j hj f ↦ ?_⟩
  have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_zpow₀ one_le_two hj
  -- The derivatives of `ψⱼ` are bounded independently of `j ≥ 0`.
  refine (SchwartzMap.seminorm_le_of_eq_smul_of_eq_zero (hψ.contDiff j) (B := B)
    (fun i ξ ↦ (hB i j ξ).trans (div_le_self (hB0 i) (one_le_pow₀ h2)))
    (ρ := 2 ^ j * a) (by positivity) (fun ξ hξ ↦ by_contra fun h ↦ (hab j ξ h).2.not_gt hξ)
    (SchwartzMap.smulLeftCLM_apply_apply (hψ.hasTemperateGrowth j) f) k n).trans ?_
  calc _ ≤ (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i *
          ∑ i ∈ Finset.range (n + 1), SchwartzMap.seminorm ℝ (k + 1) i f) / (2 ^ j * a) := by
        gcongr with i
        · exact mul_nonneg (Nat.cast_nonneg _) (hB0 i)
        · exact Finset.single_le_sum (f := fun i ↦ SchwartzMap.seminorm ℝ (k + 1) i f)
            (fun i _ ↦ apply_nonneg _ _) (Finset.mem_range.2 (by omega))
    _ = _ := by
        rw [← Finset.sum_mul, zpow_neg]
        field_simp

/-- **Low-frequency pieces of a flat Schwartz function.** Let `ψ` be a homogeneous dyadic family. If
the derivatives of the Schwartz function `f` of order at most `n` vanish at the origin, then the
Schwartz seminorm `p_{k,n} = SchwartzMap.seminorm ℝ k n` of `ψⱼ f`, `j ≤ 0`, is at most
`C 2^j p_{0,n+1}(f)`, with a constant `C` independent of `j` and `f`. -/
theorem exists_seminorm_smulLeftCLM_le_of_iteratedFDeriv_eq_zero
    (hψ : IsHomogeneousDyadicFamily ψ) (k n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ j : ℤ, j ≤ 0 → ∀ f : 𝓢(E, F), (∀ i ≤ n, iteratedFDeriv ℝ i f 0 = 0) →
      SchwartzMap.seminorm ℝ k n (SchwartzMap.smulLeftCLM F (ψ j) f) ≤
        C * SchwartzMap.seminorm ℝ 0 (n + 1) f * 2 ^ j := by
  choose B hB using hψ.exists_norm_iteratedFDeriv_le
  obtain ⟨a, b₀, -, hab⟩ := hψ.exists_norm_le_and_le_norm
  have hB0 (i : ℕ) : 0 ≤ B i := by simpa using (norm_nonneg _).trans (hB i 0 0)
  set b := max b₀ 1
  have hb : 0 < b := lt_max_of_lt_right one_pos
  set c := ∑ l ∈ Finset.range (n + 1), b ^ l * B l
  have hc (l : ℕ) (hl : l ≤ n) : b ^ l * B l ≤ c :=
    Finset.single_le_sum (f := fun l ↦ b ^ l * B l)
      (fun l _ ↦ mul_nonneg (by positivity) (hB0 l)) (Finset.mem_range.2 (by omega))
  have hc0 : 0 ≤ c := (mul_nonneg (by positivity) (hB0 0)).trans (hc 0 n.zero_le)
  refine ⟨b ^ k * (2 ^ n * c * b), by positivity, fun j hj f hf ↦ ?_⟩
  have h21 : (2 : ℝ) ^ j ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hj
  set M := SchwartzMap.seminorm ℝ 0 (n + 1) f
  have hM : 0 ≤ M := apply_nonneg _ _
  -- The piece `ψⱼ` is supported in the ball of radius `2^j b`.
  have hsupp : tsupport (ψ j) ⊆ closedBall 0 (2 ^ j * b) :=
    closure_minimal (fun ξ hξ ↦ mem_closedBall_zero_iff.2 <|
      (hab j ξ hξ).1.trans (by gcongr; exact le_max_left _ _)) isClosed_closedBall
  have key := norm_iteratedFDeriv_smul_le_of_iteratedFDeriv_eq_zero (A := {(0 : E)}) (r := n)
    (ε := 2 ^ j * b) (c := c) (M := M) (by positivity) ((hψ.contDiff j).of_le (mod_cast le_top))
    (fun ξ hξ ↦ ⟨0, rfl, hsupp hξ⟩) (fun l hl ξ ↦ (hB l j ξ).trans ?_) (f.smooth _)
    (by simpa using hf)
    (fun _ _ ξ _ ↦ f.norm_iteratedFDeriv_le_seminorm ℝ (n + 1) ξ) (le_refl n)
  · refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun ξ ↦ ?_
    rw [SchwartzMap.smulLeftCLM_apply (hψ.hasTemperateGrowth j)]
    by_cases hξ : ξ ∈ tsupport (ψ j)
    · have hξb : ‖ξ‖ ≤ b := (mem_closedBall_zero_iff.1 (hsupp hξ)).trans
        (mul_le_of_le_one_left hb.le h21)
      calc _ ≤ b ^ k * (2 ^ n * c * |M| * (2 ^ j * b) ^ (n + 1 - n)) := by
            gcongr
            exact key ξ
        _ = b ^ k * (2 ^ n * c * b) * M * 2 ^ j := by
            rw [abs_of_nonneg hM, Nat.add_sub_cancel_left, pow_one]
            ring
    · -- Off the support of `ψⱼ` the product vanishes near `ξ`.
      have h0 : ξ ∉ tsupport fun x ↦ ψ j x • f x := fun h ↦ hξ (tsupport_smul_subset_left _ _ h)
      rw [Function.notMem_support.1 fun h ↦ h0 (support_iteratedFDeriv_subset n h), norm_zero,
        mul_zero]
      positivity
  · calc B l / (2 ^ j) ^ l = (2 ^ j * b)⁻¹ ^ l * (b ^ l * B l) := by
          rw [inv_pow, mul_pow]
          field_simp
      _ ≤ (2 ^ j * b)⁻¹ ^ l * c := by
          gcongr
          exact hc l hl

/-- **The pieces of a flat Schwartz function are summable.** Let `ψ` be a homogeneous dyadic family.
If the derivatives of the Schwartz function `f` of order at most `n` vanish at the origin, then the
Schwartz seminorms of order `n` of the products `ψⱼ f` are summable over `j ∈ ℤ`. -/
theorem summable_seminorm_smulLeftCLM (hψ : IsHomogeneousDyadicFamily ψ) (k : ℕ) {n : ℕ}
    {f : 𝓢(E, F)} (hf : ∀ i ≤ n, iteratedFDeriv ℝ i f 0 = 0) :
    Summable fun j ↦ SchwartzMap.seminorm ℝ k n (SchwartzMap.smulLeftCLM F (ψ j) f) := by
  obtain ⟨C₁, -, h₁⟩ := hψ.exists_seminorm_smulLeftCLM_le (F := F) k n
  obtain ⟨C₂, -, h₂⟩ :=
    hψ.exists_seminorm_smulLeftCLM_le_of_iteratedFDeriv_eq_zero (F := F) k n
  have hgeom : Summable fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ)) := by
    simpa [zpow_neg, inv_pow] using summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)
  exact .of_nat_of_neg
    (.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (fun m ↦ h₁ m m.cast_nonneg f)
      (hgeom.mul_left _))
    (.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (fun m ↦ h₂ (-m) (by simp) f hf)
      (hgeom.mul_left _))

end IsHomogeneousDyadicFamily

namespace IsHomogeneousDyadicPartition

/-- **Homogeneous dyadic partitions of flat Schwartz functions, for finitely many derivatives.** Let
`ψ` be a homogeneous dyadic partition. If the derivatives of the Schwartz function `f` of order at
most `n` vanish at the origin, then the partial sums of `∑ⱼ ψⱼ f` converge to `f` in the Schwartz
seminorms of order `n`. -/
theorem tendsto_seminorm_sum_smulLeftCLM_sub (hψ : IsHomogeneousDyadicPartition ψ) (k : ℕ) {n : ℕ}
    {f : 𝓢(E, F)} (hf : ∀ i ≤ n, iteratedFDeriv ℝ i f 0 = 0) :
    Tendsto (fun t : Finset ℤ ↦
      SchwartzMap.seminorm ℝ k n (∑ j ∈ t, SchwartzMap.smulLeftCLM F (ψ j) f - f))
        atTop (𝓝 0) := by
  have hsum := hψ.summable_seminorm_smulLeftCLM k hf
  refine squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun t ↦ ?_)
    (tendsto_tsum_compl_atTop_zero fun j ↦
      SchwartzMap.seminorm ℝ k n (SchwartzMap.smulLeftCLM F (ψ j) f))
  have htail : 0 ≤ ∑' j : {j // j ∉ t},
      SchwartzMap.seminorm ℝ k n (SchwartzMap.smulLeftCLM F (ψ j) f) :=
    tsum_nonneg fun _ ↦ apply_nonneg _ _
  refine SchwartzMap.seminorm_le_bound ℝ k n _ htail fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · -- At the origin the derivatives of order `n` of `f` and of every `ψⱼ f` vanish.
    rw [hψ.iteratedFDeriv_sum_smulLeftCLM_sub_zero, hf n le_rfl, neg_zero, norm_zero, norm_zero,
      mul_zero]
    exact htail
  -- Near `x ≠ 0`, `f` is the sum of finitely many `ψⱼ f`, and those with `j ∈ t` cancel.
  obtain ⟨s, hs⟩ := hψ.exists_forall_eventually_sum_eq_one hx
  have heq : ⇑(∑ j ∈ t, SchwartzMap.smulLeftCLM F (ψ j) f - f) =ᶠ[𝓝 x]
      ⇑(-∑ j ∈ s \ t, SchwartzMap.smulLeftCLM F (ψ j) f) := by
    filter_upwards [hs (t ∪ s) Finset.subset_union_right] with y hy
    rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff] at hy
    simp only [sub_apply, neg_apply, sum_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hψ.hasTemperateGrowth _), ← Finset.sum_smul]
    rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, ← add_smul, hy, one_smul, sub_self]
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
  refine (SchwartzMap.le_seminorm ℝ k n _ x).trans ?_
  rw [map_neg_eq_map]
  refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans ?_
  rw [← Finset.sum_subtype_of_mem (p := (· ∉ t)) _ fun j hj ↦ (Finset.mem_sdiff.1 hj).2]
  exact (hsum.subtype _).sum_le_tsum _ fun _ _ ↦ apply_nonneg _ _

/-- **Homogeneous dyadic partitions of flat Schwartz functions.** For a homogeneous dyadic partition
`ψ` and a Schwartz function `f`, the series `∑ⱼ ψⱼ f` converges unconditionally to `f` in `𝓢(E, F)`
if and only if all derivatives of `f` vanish at the origin. -/
theorem hasSum_smulLeftCLM_iff (hψ : IsHomogeneousDyadicPartition ψ) {f : 𝓢(E, F)} :
    HasSum (fun j ↦ SchwartzMap.smulLeftCLM F (ψ j) f) f ↔
      ∀ n, iteratedFDeriv ℝ n f 0 = 0 := by
  refine ⟨fun h n ↦ ?_, fun hf ↦ ?_⟩
  · have hlim := (((schwartz_withSeminorms ℝ E F).continuous_seminorm (0, n)).tendsto _).comp
      (tendsto_sub_nhds_zero_iff.2 h)
    rw [map_zero] at hlim
    refine norm_le_zero_iff.1 (ge_of_tendsto' hlim fun t ↦ ?_)
    have ht := SchwartzMap.le_seminorm ℝ 0 n (∑ j ∈ t, SchwartzMap.smulLeftCLM F (ψ j) f - f) 0
    rwa [hψ.iteratedFDeriv_sum_smulLeftCLM_sub_zero, norm_neg, pow_zero, one_mul] at ht
  · rw [HasSum, (schwartz_withSeminorms ℝ E F).tendsto_nhds]
    exact fun ⟨k, n⟩ ε hε ↦
      (hψ.tendsto_seminorm_sum_smulLeftCLM_sub k fun i _ ↦ hf i).eventually (gt_mem_nhds hε)

end IsHomogeneousDyadicPartition

end TauCeti
