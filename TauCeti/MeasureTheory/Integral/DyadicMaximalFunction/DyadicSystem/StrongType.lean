/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.DyadicSystem
import TauCeti.MeasureTheory.Integral.Lebesgue.Superlevel

/-!
# Weak and strong type bounds for the dyadic maximal function of a dyadic system

Let `𝒟` be a dyadic system on a pseudometric measurable space `X`, let `ν` be any measure on `X`,
and let `M_𝒟 f` be the dyadic maximal function of `f : X → F` for `ν`. The cubes of `𝒟` that are
maximal among those of level at least `-N` on which the average of `‖f‖ₑ` exceeds `t` are pairwise
disjoint, and as `N → ∞` they exhaust `{t < M_𝒟 f}`. This gives the bounds below with the constants
of the standard dyadic cubes on `ℝⁿ`. The measure `ν` need be neither doubling nor locally finite,
and `f` need not be measurable.

## Main results

* `TauCeti.DyadicSystem.mul_measure_lt_dyadicMaximalFunction_le_setLIntegral`: the weak type
  `(1, 1)` bound on the superlevel set, `t * ν {t < M_𝒟 f} ≤ ∫⁻ x in {t < M_𝒟 f}, ‖f x‖ₑ ∂ν`.
* `TauCeti.DyadicSystem.mul_measure_lt_dyadicMaximalFunction_le`: the weak type `(1, 1)` bound
  `t * ν {t < M_𝒟 f} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν`.
* `TauCeti.DyadicSystem.rpow_mul_measure_lt_dyadicMaximalFunction_le`: the weak type `(p, p)` bound
  with constant `1`, for `1 ≤ p < ∞`.
* `TauCeti.DyadicSystem.lintegral_dyadicMaximalFunction_rpow_le`: the strong type `(p, p)` bound
  `∫⁻ x, M_𝒟 f x ^ p ∂ν ≤ (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν`, for `1 < p < ∞`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Princeton University Press, 1993, Chapter I and Chapter IV.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.DyadicSystem

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [ENorm F]

/-- If the average of `f` is at least `t` on each of a set of cubes of one level, then `t` times
the measure of their union is at most the integral of `f` over it. -/
private theorem mul_measure_biUnion_cube_le_setLIntegral (𝒟 : DyadicSystem X μ) {ν : Measure X}
    {f : X → ℝ≥0∞} {t : ℝ≥0∞} {k : ℤ} {Z : Set (𝒟.centers k)}
    (hZ : ∀ z ∈ Z, t ≤ ⨍⁻ y in 𝒟.cube k z, f y ∂ν) :
    t * ν (⋃ z ∈ Z, 𝒟.cube k z) ≤ ∫⁻ x in ⋃ z ∈ Z, 𝒟.cube k z, f x ∂ν := by
  have := (𝒟.countable_centers k).to_subtype
  have hdisj : Z.PairwiseDisjoint (𝒟.cube k) := (𝒟.pairwiseDisjoint_cube k).set_pairwise Z
  rw [measure_biUnion Z.to_countable hdisj fun z _ ↦ 𝒟.measurableSet_cube k z,
    lintegral_biUnion Z.to_countable (fun z _ ↦ 𝒟.measurableSet_cube k z) hdisj,
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun z ↦ mul_measure_le_setLIntegral_of_le_setLAverage (hZ z z.property)

/-- **Weak type `(1, 1)` on the superlevel set.** For every measure `ν`, every `f : X → F` and every
`t`, `t * ν {t < M_𝒟 f} ≤ ∫⁻ x in {t < M_𝒟 f}, ‖f x‖ₑ ∂ν`. -/
theorem mul_measure_lt_dyadicMaximalFunction_le_setLIntegral (𝒟 : DyadicSystem X μ)
    (ν : Measure X) (f : X → F) (t : ℝ≥0∞) :
    t * ν {x | t < 𝒟.dyadicMaximalFunction ν f x} ≤
      ∫⁻ x in {x | t < 𝒟.dyadicMaximalFunction ν f x}, ‖f x‖ₑ ∂ν := by
  -- `B k` is the union of the cubes of level `k` on which the average exceeds `t`.
  let B (k : ℤ) : Set X := {x | t < ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν}
  have hB {k l : ℤ} (hlk : l ≤ k) {x y : X} (hy : y ∈ 𝒟.cube k (𝒟.centerOf k x)) :
      y ∈ B l ↔ x ∈ B l := by
    change t < _ ↔ t < _
    rw [← 𝒟.mem_cube_iff_eq_centerOf.1 (𝒟.cube_centerOf_subset_cube_centerOf hlk x hy)]
  -- `D N n` is the union of the maximal ones among the cubes of level at least `-N`, at level
  -- `n - N`.
  let D (N : ℕ) : ℕ → Set X := disjointed fun n : ℕ ↦ B (n - N)
  have hmem {N n : ℕ} {x : X} : x ∈ D N n ↔ x ∈ B (n - N) ∧ ∀ m < n, x ∉ B (m - N) := by
    simp [D, disjointed_eq_inter_compl]
  have hD (N n : ℕ) :
      ⋃ z ∈ 𝒟.centerOf (n - N) '' D N n, 𝒟.cube (n - N) z = D N n := by
    refine Subset.antisymm (iUnion₂_subset (forall_mem_image.2 fun x hx y hy ↦ ?_)) fun x hx ↦
      mem_biUnion (mem_image_of_mem _ hx) (𝒟.mem_cube_centerOf _ x)
    exact hmem.2 ⟨(hB le_rfl hy).2 (hmem.1 hx).1, fun m hm ↦
      mt (hB (by lia) hy).1 ((hmem.1 hx).2 m hm)⟩
  have hDmeas (N n : ℕ) : MeasurableSet (D N n) := by
    have := (𝒟.countable_centers (n - N)).to_subtype
    exact hD N n ▸ .biUnion (to_countable _) fun z _ ↦ 𝒟.measurableSet_cube _ z
  have hle (N : ℕ) : t * ν (⋃ n : ℕ, B (n - N)) ≤
      ∫⁻ x in {x | t < 𝒟.dyadicMaximalFunction ν f x}, ‖f x‖ₑ ∂ν := by
    have hunion : ⋃ n, D N n = ⋃ n : ℕ, B (n - N) := iUnion_disjointed
    calc t * ν (⋃ n : ℕ, B (n - N))
        = ∑' n, t * ν (D N n) := by
          rw [← hunion, measure_iUnion (disjoint_disjointed _) (hDmeas N), ENNReal.tsum_mul_left]
      _ ≤ ∑' n, ∫⁻ x in D N n, ‖f x‖ₑ ∂ν := tsum_le_tsum fun n ↦ by
          have h := 𝒟.mul_measure_biUnion_cube_le_setLIntegral
            (Z := 𝒟.centerOf (n - N) '' D N n) (forall_mem_image.2 fun x hx ↦ (hmem.1 hx).1.le)
          rwa [hD] at h
      _ = ∫⁻ x in ⋃ n : ℕ, B (n - N), ‖f x‖ₑ ∂ν := by
          rw [← hunion, lintegral_iUnion (hDmeas N) (disjoint_disjointed _)]
      _ ≤ _ := lintegral_mono_set <| iUnion_subset fun n x hx ↦
          lt_of_lt_of_le hx (𝒟.setLAverage_le_dyadicMaximalFunction ν f (𝒟.mem_cube_centerOf _ x))
  -- The levels at least `-N` exhaust all levels as `N → ∞`.
  have hmono : Monotone fun N : ℕ ↦ ⋃ n : ℕ, B (n - N) :=
    monotone_nat_of_le_succ fun N ↦ iUnion_subset fun n ↦
      subset_iUnion_of_subset (n + 1) (by simp)
  have hcover : {x | t < 𝒟.dyadicMaximalFunction ν f x} ⊆ ⋃ N : ℕ, ⋃ n : ℕ, B (n - N) := by
    intro x hx
    rw [mem_ofPred_eq, 𝒟.dyadicMaximalFunction_eq_iSup_centerOf] at hx
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 hx
    refine mem_iUnion₂.2 ⟨(-k).toNat, k.toNat, ?_⟩
    rw [Int.toNat_sub_toNat_neg]
    exact hk
  calc t * ν {x | t < 𝒟.dyadicMaximalFunction ν f x}
      ≤ t * ν (⋃ N : ℕ, ⋃ n : ℕ, B (n - N)) := by gcongr
    _ = ⨆ N : ℕ, t * ν (⋃ n : ℕ, B (n - N)) := by rw [hmono.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ _ := iSup_le hle

/-- **The weak type `(1, 1)` bound for the dyadic maximal function of a dyadic system**, with
constant `1`, for every measure `ν`, every `f : X → F` and every `t`. -/
theorem mul_measure_lt_dyadicMaximalFunction_le (𝒟 : DyadicSystem X μ) (ν : Measure X)
    (f : X → F) (t : ℝ≥0∞) :
    t * ν {x | t < 𝒟.dyadicMaximalFunction ν f x} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν :=
  (𝒟.mul_measure_lt_dyadicMaximalFunction_le_setLIntegral ν f t).trans
    (setLIntegral_le_lintegral _ _)

/-- **The weak type `(p, p)` bound for the dyadic maximal function of a dyadic system**, with
constant `1`, for `1 ≤ p < ∞`, every measure `ν`, every `f : X → F` and every `t`. -/
theorem rpow_mul_measure_lt_dyadicMaximalFunction_le (𝒟 : DyadicSystem X μ) (ν : Measure X)
    (f : X → F) {p : ℝ} (hp : 1 ≤ p) (t : ℝ≥0∞) :
    t ^ p * ν {x | t < 𝒟.dyadicMaximalFunction ν f x} ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
  -- By Jensen's inequality, `t < M_𝒟 f x` implies `t ^ p < M_𝒟 (‖f‖ₑ ^ p) x`.
  have hsub : {x | t < 𝒟.dyadicMaximalFunction ν f x} ⊆
      {x | t ^ p < 𝒟.dyadicMaximalFunction ν (fun y ↦ ‖f y‖ₑ ^ p) x} := fun x hx ↦ by
    obtain ⟨k, z, hxz, hlt⟩ := (𝒟.lt_dyadicMaximalFunction_iff ν).1 hx
    refine (𝒟.lt_dyadicMaximalFunction_iff ν).2 ⟨k, z, hxz, ?_⟩
    simpa only [eNorm_eq_self] using
      (ENNReal.rpow_lt_rpow hlt (one_pos.trans_le hp)).trans_le (rpow_laverage_le_laverage_rpow hp)
  calc t ^ p * ν {x | t < 𝒟.dyadicMaximalFunction ν f x}
      ≤ t ^ p * ν {x | t ^ p < 𝒟.dyadicMaximalFunction ν (fun y ↦ ‖f y‖ₑ ^ p) x} := by gcongr
    _ ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
      simpa only [eNorm_eq_self] using
        𝒟.mul_measure_lt_dyadicMaximalFunction_le ν (fun y ↦ ‖f y‖ₑ ^ p) (t ^ p)

/-- Every `f : X → F` admits a measurable minorant `v ≤ ‖f ·‖ₑ` with the same dyadic maximal
function. The measure `ν` need not be s-finite, since there are only countably many cubes. -/
private theorem exists_measurable_le_dyadicMaximalFunction_eq (𝒟 : DyadicSystem X μ)
    (ν : Measure X) (f : X → F) :
    ∃ v : X → ℝ≥0∞, Measurable v ∧ (∀ x, v x ≤ ‖f x‖ₑ) ∧
      𝒟.dyadicMaximalFunction ν v = 𝒟.dyadicMaximalFunction ν f := by
  have (k : ℤ) := (𝒟.countable_centers k).to_subtype
  choose g hgm hgle hg using fun q : Σ k, 𝒟.centers k ↦
    exists_measurable_le_lintegral_eq (ν.restrict (𝒟.cube q.1 q.2)) fun x ↦ ‖f x‖ₑ
  have hle (x : X) : ⨆ q, g q x ≤ ‖f x‖ₑ := iSup_le fun q ↦ hgle q x
  refine ⟨fun x ↦ ⨆ q, g q x, .iSup hgm, hle, funext fun x ↦ le_antisymm
    (𝒟.dyadicMaximalFunction_mono_ae ν (.of_forall fun y ↦ by simpa using hle y))
    (𝒟.dyadicMaximalFunction_le ν fun k z hx ↦ ?_)⟩
  refine le_trans ?_ (𝒟.setLAverage_le_dyadicMaximalFunction ν _ hx)
  rw [setLAverage_eq, setLAverage_eq, hg ⟨k, z⟩]
  gcongr with y
  exact le_iSup (fun q ↦ g q y) ⟨k, z⟩

/-- **The strong type `(p, p)` bound for the dyadic maximal function of a dyadic system.** For
`1 < p < ∞`, every measure `ν` and every `f : X → F`,
`∫⁻ x, M_𝒟 f x ^ p ∂ν ≤ (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν`. -/
theorem lintegral_dyadicMaximalFunction_rpow_le (𝒟 : DyadicSystem X μ) (ν : Measure X)
    (f : X → F) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, 𝒟.dyadicMaximalFunction ν f x ^ p ∂ν ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
  have hp0 : 0 < p := one_pos.trans hp
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (div_pos hp0 (sub_pos.2 hp)))
      ENNReal.ofReal_ne_top).ne']
    exact le_top
  obtain ⟨v, hvm, hvle, hvM⟩ := 𝒟.exists_measurable_le_dyadicMaximalFunction_eq ν f
  rw [← hvM]
  refine (lintegral_rpow_le_of_mul_meas_ofReal_lt_le_setLIntegral hp
    (𝒟.measurable_dyadicMaximalFunction ν v).aemeasurable hvm.aemeasurable (fun t ht ↦ ?_)
    fun t _ ↦ by simpa only [eNorm_eq_self] using
      𝒟.mul_measure_lt_dyadicMaximalFunction_le_setLIntegral ν v (ENNReal.ofReal t)).trans ?_
  · rw [hvM]
    exact (ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top htop
      (𝒟.rpow_mul_measure_lt_dyadicMaximalFunction_le ν f hp.le _))
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht) ENNReal.ofReal_ne_top).ne').ne
  · gcongr with x
    exact hvle x

end TauCeti.DyadicSystem
