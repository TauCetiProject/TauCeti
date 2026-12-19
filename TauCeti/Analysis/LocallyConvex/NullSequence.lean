/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.LocallyConvex.DominatedSeries
public import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import TauCeti.Analysis.Normed.Group.Seminorm

/-!
# Null sequences as images of the unit vectors of `ℓ¹`

Two facts let a null sequence of a complete metrizable space defined by seminorms, such as a
Fréchet space, be reached by a single continuous linear map from a Banach space, along a null
sequence of parameters.

* **Rescaling.** In a topological vector space whose neighbourhoods of zero are countably
  generated, every null sequence `y` stays a null sequence after multiplication by suitable
  scalars `r n` tending to infinity (`TauCeti.exists_tendsto_atTop_and_tendsto_smul_nhds_zero`).
  This is the Mackey convergence property of metrizable spaces.
* **`ℓ¹` sums.** In a complete space defined by seminorms, a von Neumann bounded family `v`
  defines the continuous linear map `ℓ¹ → E`, `c ↦ ∑' m, c m • v m`
  (`WithSeminorms.lpOneTsumCLM`), which sends the unit vector `lp.single 1 m a` to `a • v m`
  (`WithSeminorms.lpOneTsumCLM_single`) and is the only continuous linear map doing so
  (`ContinuousLinearMap.eq_lpOneTsumCLM_iff`). The series converges to it
  (`WithSeminorms.hasSum_lpOneTsumCLM`), and each seminorm of `T c` is at most `‖c‖` times a bound
  of that seminorm on `v` (`WithSeminorms.seminorm_lpOneTsumCLM_le`).

Together: if `y n → 0`, then `y n = lpOneTsumCLM (lp.single 1 n (r n)⁻¹)` for the bounded family
`v n = r n • y n`, and the parameters `lp.single 1 n (r n)⁻¹` tend to zero in `ℓ¹`. Results about
families indexed by Banach spaces, such as implicit function arguments, then apply to the
sequence `y`.

## References

* H. Jarchow, *Locally Convex Spaces*, Teubner, 1981, §10.1 (the Mackey convergence of null
  sequences in metrizable spaces).
-/

public section

noncomputable section

open Filter Topology Set

namespace TauCeti

/-- **Null sequences can be rescaled by scalars tending to infinity.** In a real topological
vector space whose neighbourhood filter of zero is countably generated, for every sequence `y`
tending to zero there are scalars `r n` tending to infinity such that `r n • y n` still tends to
zero. -/
theorem exists_tendsto_atTop_and_tendsto_smul_nhds_zero {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousConstSMul ℝ E] [(𝓝 (0 : E)).IsCountablyGenerated]
    {y : ℕ → E} (hy : Tendsto y atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ Tendsto (fun n ↦ r n • y n) atTop (𝓝 0) := by
  classical
  obtain ⟨V, hV⟩ := (𝓝 (0 : E)).exists_antitone_basis
  -- For each `j`, from some index `N j` on, `j • y n` lies in `V j`.
  have hj (j : ℕ) : ∀ᶠ n in atTop, (j : ℝ) • y n ∈ V j := by
    have h : Tendsto (fun n ↦ (j : ℝ) • y n) atTop (𝓝 0) := by
      simpa using hy.const_smul (j : ℝ)
    exact h.eventually (hV.mem j)
  choose N hN using fun j ↦ eventually_atTop.1 (hj j)
  -- The scale at `n` is the largest `j ≤ n` all of whose predecessors have passed their index.
  let φ : ℕ → ℕ := fun n ↦ Nat.findGreatest (fun j ↦ ∀ i ≤ j, N i ≤ n) n
  have hφ (n : ℕ) : ((φ n : ℕ) : ℝ) • y n ∈ V (φ n) := by
    rcases Nat.eq_zero_or_pos (φ n) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_smul]
      exact mem_of_mem_nhds (hV.mem 0)
    · exact hN _ _ (Nat.findGreatest_of_ne_zero rfl hpos.ne' (φ n) le_rfl)
  have hφtop : Tendsto φ atTop atTop := by
    refine tendsto_atTop_atTop.2 fun J ↦ ⟨max J ((Finset.range (J + 1)).sup N), fun n hn ↦ ?_⟩
    refine Nat.le_findGreatest (le_of_max_le_left hn) fun i hi ↦ ?_
    exact (Finset.le_sup (f := N) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans
      (le_of_max_le_right hn)
  refine ⟨fun n ↦ φ n, tendsto_natCast_atTop_atTop.comp hφtop, ?_⟩
  rw [hV.tendsto_right_iff]
  intro i _
  filter_upwards [hφtop.eventually_ge_atTop i] with n hn
  exact hV.antitone hn (hφ n)

end TauCeti

namespace WithSeminorms

variable {𝕜 E κ ι : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] {p : SeminormFamily 𝕜 E κ} {v : ι → E}

/-- A bounded family is bounded in each seminorm, by a nonnegative constant. -/
private theorem exists_nonneg_forall_seminorm_le (hp : WithSeminorms p)
    (hv : Bornology.IsVonNBounded 𝕜 (range v)) (k : κ) :
    ∃ B, 0 ≤ B ∧ ∀ m, p k (v m) ≤ B := by
  obtain ⟨B, hB⟩ := hp.isVonNBounded_iff_seminorm_bddAbove.1 hv k
  refine ⟨max B 0, le_max_right _ _, fun m ↦ ?_⟩
  exact (hB (mem_image_of_mem _ (mem_range_self m))).trans (le_max_left _ _)

/-- The series `∑' m, c m • v m` of an element `c` of `ℓ¹` and a bounded family `v` converges. -/
private theorem summable_lpOne_smul [IsUniformAddGroup E] [CompleteSpace E] (hp : WithSeminorms p)
    (hv : Bornology.IsVonNBounded 𝕜 (range v)) (c : lp (fun _ : ι ↦ 𝕜) 1) :
    Summable fun m ↦ c m • v m := by
  choose B _ hB using exists_nonneg_forall_seminorm_le hp hv
  exact hp.summable_smul_of_le (b := fun k m ↦ ‖c m‖ * B k)
    (fun k ↦ (lp.hasSum_norm_one c).summable.mul_right _)
    fun k m ↦ mul_le_mul_of_nonneg_left (hB k m) (norm_nonneg _)

/-- Each seminorm of `∑' m, c m • v m` is at most the `ℓ¹` norm of `c` times a bound of that
seminorm on the family `v`. -/
private theorem seminorm_tsum_lpOne_smul_le (hp : WithSeminorms p) {k : κ} {B : ℝ}
    (hB : ∀ m, p k (v m) ≤ B)
    (c : lp (fun _ : ι ↦ 𝕜) 1) :
    p k (∑' m, c m • v m) ≤ B * ‖c‖ := by
  have hterm (m : ι) : p k (c m • v m) ≤ ‖c m‖ * B := by
    rw [map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m) (norm_nonneg _)
  have hc := lp.hasSum_norm_one c
  have hsum : Summable fun m ↦ ‖c m‖ * B := hc.summable.mul_right B
  calc p k (∑' m, c m • v m) ≤ ∑' m, p k (c m • v m) :=
        TauCeti.map_tsum_le ((hp.continuous_seminorm k).lowerSemicontinuous _)
          (hsum.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) hterm)
    _ ≤ ∑' m, ‖c m‖ * B :=
        (hsum.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) hterm).tsum_le_tsum hterm hsum
    _ = B * ‖c‖ := by rw [tsum_mul_right, hc.tsum_eq, mul_comm]

/-- **The `ℓ¹` sums of a bounded family.** In a complete space defined by a family of seminorms,
a von Neumann bounded family `v` defines the continuous linear map `c ↦ ∑' m, c m • v m` on
`ℓ¹`. -/
def lpOneTsumCLM [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] (hp : WithSeminorms p)
    (hv : Bornology.IsVonNBounded 𝕜 (range v)) :
    lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E :=
  letI L : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] E :=
    { toFun c := ∑' m, c m • v m
      map_add' c d := by
        simp only [FunLike.coe_add, Pi.add_apply, add_smul]
        exact (summable_lpOne_smul hp hv c).tsum_add (summable_lpOne_smul hp hv d)
      map_smul' a c := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        have := hp.continuousSMul
        exact (summable_lpOne_smul hp hv c).tsum_const_smul a }
  { L with
    cont := continuous_normedSpace_dom _ hp L fun k ↦ by
      obtain ⟨B, hB0, hB⟩ := exists_nonneg_forall_seminorm_le hp hv k
      refine ⟨⟨B, hB0⟩, fun c ↦ ?_⟩
      exact seminorm_tsum_lpOne_smul_le hp hB c }

variable [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]

theorem lpOneTsumCLM_apply (hp : WithSeminorms p) (hv : Bornology.IsVonNBounded 𝕜 (range v))
    (c : lp (fun _ : ι ↦ 𝕜) 1) : lpOneTsumCLM hp hv c = ∑' m, c m • v m :=
  (rfl)

/-- The series `∑ m, c m • v m` converges to the `ℓ¹` sum map of `v` at `c`. -/
theorem hasSum_lpOneTsumCLM (hp : WithSeminorms p) (hv : Bornology.IsVonNBounded 𝕜 (range v))
    (c : lp (fun _ : ι ↦ 𝕜) 1) : HasSum (fun m ↦ c m • v m) (lpOneTsumCLM hp hv c) :=
  (summable_lpOne_smul hp hv c).hasSum

/-- Each seminorm of the `ℓ¹` sum map of `v` at `c` is at most the `ℓ¹` norm of `c` times a bound
of that seminorm on the family `v`. -/
theorem seminorm_lpOneTsumCLM_le (hp : WithSeminorms p)
    (hv : Bornology.IsVonNBounded 𝕜 (range v)) {k : κ} {B : ℝ} (hB : ∀ m, p k (v m) ≤ B)
    (c : lp (fun _ : ι ↦ 𝕜) 1) : p k (lpOneTsumCLM hp hv c) ≤ B * ‖c‖ :=
  seminorm_tsum_lpOne_smul_le hp hB c

/-- The `ℓ¹` sum map of a bounded family `v` sends the unit vector `lp.single 1 m a` to
`a • v m`. -/
@[simp]
theorem lpOneTsumCLM_single [DecidableEq ι] (hp : WithSeminorms p)
    (hv : Bornology.IsVonNBounded 𝕜 (range v)) (m : ι) (a : 𝕜) :
    lpOneTsumCLM hp hv (lp.single 1 m a) = a • v m := by
  rw [lpOneTsumCLM_apply, tsum_eq_single m fun j hj ↦ by
    simp [lp.single_apply_ne (E := fun _ : ι ↦ 𝕜) 1 m a hj],
    lp.single_apply_self]

/-- **Universal property of `WithSeminorms.lpOneTsumCLM`.** A continuous linear map out of scalar
`ℓ¹` equals the `ℓ¹` sum map of `v` if and only if it maps each unit vector `lp.single 1 m 1` to
`v m`. -/
theorem _root_.ContinuousLinearMap.eq_lpOneTsumCLM_iff [DecidableEq ι] (hp : WithSeminorms p)
    (hv : Bornology.IsVonNBounded 𝕜 (range v)) (U : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E) :
    U = lpOneTsumCLM hp hv ↔ ∀ m, U (lp.single 1 m 1) = v m := by
  refine ⟨fun h m ↦ by simp [h], fun h ↦ U.ext_lp_of_ne_top ENNReal.one_ne_top fun m ↦ ?_⟩
  simp [h m]

end WithSeminorms
