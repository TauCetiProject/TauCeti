/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Approximation.HaarSpace.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.UrysohnsLemma

/-!
# Haar's theorem on unique best uniform approximation

Let `K` be a compact Hausdorff space and `V` an `N`-dimensional subspace of `C(K, ℝ)`.
**Haar's theorem** (`TauCeti.forall_existsUnique_bestApprox_iff_isHaarSpace`) characterizes
the Haar spaces `TauCeti.IsHaarSpace V N` as precisely those subspaces from which every
`f ∈ C(K, ℝ)` admits a unique best uniform approximation `v ∈ V` minimizing `‖f - v‖`.

The two directions require different topological hypotheses and are stated separately as well:

* **Sufficiency** (`TauCeti.existsUnique_bestApprox_of_isHaarSpace`): on any compact space `K`
  (without assuming Hausdorff), if `V` is a Haar space of dimension `N` with `N ≤ finrank ℝ V`,
  then `K` automatically has at least `N` points (`TauCeti.exists_injective_of_le_finrank`), `V`
  is finite-dimensional, and every `f ∈ C(K, ℝ)` has a unique best uniform approximation from `V`.
  If two distinct best approximations existed, their midpoint would still be best, their difference
  would vanish on the set of extremal points of the midpoint error, the Haar zero count would force
  fewer than `N` extremal points, and Haar interpolation would produce a descent direction
  strictly lowering the uniform error.
* **Necessity** (`TauCeti.exists_segment_bestApprox_of_not_isHaarSpace`): on a compact Hausdorff
  space `K`, if an `N`-dimensional subspace `V` fails to be a Haar space, then singular collocation
  at `N` distinct points yields both a unit-norm `u ∈ V` vanishing at the points and a nonzero
  annihilating linear relation `∑ i, c i * v (x i) = 0` on `V`. Urysohn's lemma separates the
  positive and negative support of `c` by a continuous `g : C(K, ℝ)` with `|g| ≤ 1`, and
  `f z = g z * (1 - |u z|)` has error `1` with every `t • u` for `t ∈ [-1, 1]` as a best
  approximation.

## Main results

* `TauCeti.exists_injective_of_le_finrank`: a subspace of `C(K, ℝ)` of dimension at least `N`
  forces `K` to contain `N` distinct points.
* `TauCeti.eq_of_norm_sub_eq_infDist_of_isHaarSpace`: uniqueness of best uniform approximation from
  a Haar space on a compact space.
* `TauCeti.existsUnique_bestApprox_of_isHaarSpace`: existence and uniqueness of best uniform
  approximation from a Haar space on a compact space.
* `TauCeti.exists_segment_bestApprox_of_not_isHaarSpace`: any non-Haar `N`-dimensional subspace on
  a compact Hausdorff space admits a function with a full segment `[-1, 1] • u` of best
  approximations.
* `TauCeti.forall_existsUnique_bestApprox_iff_isHaarSpace`: **Haar's theorem**, characterizing
  `N`-dimensional Haar spaces on compact Hausdorff spaces by unique best uniform approximation.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 3,
  Section 4, Theorems 4.2 and 4.3, p. 72.
* E. W. Cheney, *Introduction to Approximation Theory*, McGraw–Hill, 1966, Chapter 3, Section 4.
-/

public section

noncomputable section

open Filter Finset Metric Module Set

namespace TauCeti

variable {K : Type*} [TopologicalSpace K]

/-- A subspace `V` of `C(K, ℝ)` with `N ≤ finrank ℝ V` forces `K` to contain `N` distinct points,
since `C(K, ℝ)` injects linearly into `K → ℝ`. -/
theorem exists_injective_of_le_finrank {V : Submodule ℝ C(K, ℝ)} {N : ℕ}
    (hdim : N ≤ Module.finrank ℝ V) : ∃ x : Fin N → K, Function.Injective x := by
  rcases eq_or_ne N 0 with rfl | _
  · exact ⟨Fin.elim0, fun i ↦ i.elim0⟩
  rcases finite_or_infinite K with hfin | hinf
  · have := Fintype.ofFinite K
    let φ : V →ₗ[ℝ] K → ℝ :=
      { toFun v z := (v : C(K, ℝ)) z
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hφ : Function.Injective φ := fun u v h ↦ Subtype.ext (ContinuousMap.ext (congrFun h))
    have := Module.Finite.of_injective φ hφ
    have hle : Module.finrank ℝ V ≤ Fintype.card K := by
      simpa using LinearMap.finrank_le_finrank_of_injective hφ
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (by simpa using hdim.trans hle : Fintype.card (Fin N) ≤ Fintype.card K)
    exact ⟨e, e.injective⟩
  · exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding K),
      (Fin.valEmbedding.trans (Infinite.natEmbedding K)).injective⟩

/-! ### Sufficiency: Haar spaces have unique best uniform approximation -/

/-- Every continuous function on a compact space admits a best uniform approximation from any
finite-dimensional subspace `V` of `C(K, ℝ)`. -/
private theorem exists_bestApprox_of_finiteDimensional [CompactSpace K]
    (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V] (f : C(K, ℝ)) :
    ∃ v ∈ V, ‖f - v‖ = Metric.infDist f (V : Set C(K, ℝ)) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have htend : Tendsto (fun v : V ↦ dist f (v : C(K, ℝ))) (cocompact V) atTop := by
    refine tendsto_atTop_mono (fun v ↦ ?_)
      (tendsto_atTop_add_const_right _ (-‖f‖) tendsto_norm_cocompact_atTop)
    rw [dist_comm, dist_eq_norm, ← sub_eq_add_neg]
    exact norm_sub_norm_le (v : C(K, ℝ)) f
  have hcont : Continuous fun v : V ↦ dist f (v : C(K, ℝ)) :=
    continuous_const.dist continuous_subtypeVal
  obtain ⟨v, hv⟩ := hcont.exists_forall_le htend
  refine ⟨v, v.property, ?_⟩
  rw [← dist_eq_norm]
  exact le_antisymm ((le_infDist ⟨0, V.zero_mem⟩).mpr fun w hw ↦ hv ⟨w, hw⟩)
    (infDist_le_dist_of_mem v.property)

/-- On a compact space, if `w` agrees with `e` on every extremal point where `|e z| = ‖e‖`,
then `|e|` is bounded strictly below `‖e‖` on the closed region `e z * w z ≤ ‖e‖ ^ 2 / 2`. -/
private theorem exists_sublevel_lt_norm_of_eq_on_extremal [CompactSpace K] {e w : C(K, ℝ)}
    (he : 0 < ‖e‖) (hw : ∀ z, |e z| = ‖e‖ → w z = e z) :
    ∃ M < ‖e‖, ∀ z, e z * w z ≤ ‖e‖ ^ 2 / 2 → |e z| ≤ M := by
  set F : Set K := {z | e z * w z ≤ ‖e‖ ^ 2 / 2}
  have hF : IsClosed F := isClosed_le (by fun_prop) continuous_const
  have hlt (z : K) (hz : z ∈ F) : |e z| < ‖e‖ := by
    have habs : |e z| ≤ ‖e‖ := Real.norm_eq_abs (e z) ▸ e.norm_coe_le_norm z
    refine habs.lt_of_ne fun heq ↦ ?_
    have hmul : e z * w z = ‖e‖ ^ 2 := by
      rw [hw z heq, ← sq, ← sq_abs, heq]
    have hle : e z * w z ≤ ‖e‖ ^ 2 / 2 := hz
    nlinarith [sq_pos_of_pos he]
  rcases F.eq_empty_or_nonempty with hF₀ | hF₁
  · exact ⟨0, he, fun z hz ↦ (hF₀.subset hz).elim⟩
  · obtain ⟨z₁, hz₁, hmax⟩ := hF.isCompact.exists_isMaxOn hF₁
      (f := fun z ↦ |e z|) (by fun_prop)
    exact ⟨|e z₁|, hlt z₁ hz₁, fun z hz ↦ hmax hz⟩

/-- If `w` agrees with `e` at every extremal point of `e`, then subtracting a small positive
multiple of `w` from `e` strictly lowers the uniform norm. -/
private theorem exists_pos_norm_sub_smul_lt_of_eq_on_extremal [CompactSpace K] {e w : C(K, ℝ)}
    (he : 0 < ‖e‖) (hw : ∀ z, |e z| = ‖e‖ → w z = e z) :
    ∃ ε : ℝ, 0 < ε ∧ ‖e - ε • w‖ < ‖e‖ := by
  obtain ⟨M, hM, hMb⟩ := exists_sublevel_lt_norm_of_eq_on_extremal he hw
  set Q : ℝ := ‖w‖ + 1
  have hQ : 1 ≤ Q := by linarith [norm_nonneg w]
  have hQ0 : 0 < Q := by linarith
  have hwQ (z : K) : |w z| ≤ Q := by
    linarith [Real.norm_eq_abs (w z) ▸ w.norm_coe_le_norm z]
  set δ : ℝ := min (‖e‖ - M) (‖e‖ ^ 2)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hM) (sq_pos_of_pos he)
  set ε : ℝ := δ / (2 * Q ^ 2)
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, (ContinuousMap.norm_lt_iff _ he).mpr fun z ↦ ?_⟩
  have hεQ2 : ε * Q ^ 2 = δ / 2 := by simp only [ε]; field_simp
  have hεQ : ε * Q ≤ δ / 2 := hεQ2 ▸ mul_le_mul_of_nonneg_left (by nlinarith) hε.le
  rw [sub_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
  by_cases hz : e z * w z ≤ ‖e‖ ^ 2 / 2
  · have hδM : δ ≤ ‖e‖ - M := min_le_left _ _
    calc |e z - ε * w z| ≤ |e z| + ε * |w z| := by
          simpa [abs_mul, abs_of_pos hε] using abs_sub (e z) (ε * w z)
      _ ≤ M + ε * Q := add_le_add (hMb z hz) (mul_le_mul_of_nonneg_left (hwQ z) hε.le)
      _ < ‖e‖ := by linarith
  · have hex : |e z| ≤ ‖e‖ := Real.norm_eq_abs (e z) ▸ e.norm_coe_le_norm z
    have hwx : w z ^ 2 ≤ Q ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hQ0]; exact hwQ z)
    have hδe : δ ≤ ‖e‖ ^ 2 := min_le_right _ _
    have h1 : ε * (ε * w z ^ 2) ≤ ε * (δ / 2) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hwx hε.le).trans_eq hεQ2) hε.le
    have hsq : (e z - ε * w z) ^ 2 < ‖e‖ ^ 2 := by
      nlinarith [sq_abs (e z), sq_le_sq.mpr (by rwa [abs_of_pos he] : |e z| ≤ |‖e‖|)]
    exact abs_lt_of_sq_lt_sq hsq he.le

/-- Strict convexity of `|·|` on `ℝ` at extreme values: if `|a| ≤ E`, `|b| ≤ E`, and
`|(a + b) / 2| = E`, then `a = b`. -/
private theorem eq_of_abs_le_of_abs_midpoint_eq {E a b : ℝ} (ha : |a| ≤ E) (hb : |b| ≤ E)
    (hab : |(a + b) / 2| = E) : a = b := by
  rcases abs_le.mp ha with ⟨_, _⟩
  rcases abs_le.mp hb with ⟨_, _⟩
  rcases eq_or_eq_neg_of_abs_eq hab with _ | _ <;> linarith

/-- The midpoint of two best uniform approximations in a subspace `V` is again a best uniform
approximation. -/
private theorem norm_sub_midpoint_eq_infDist [CompactSpace K] {V : Submodule ℝ C(K, ℝ)}
    {f v₁ v₂ : C(K, ℝ)} (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    (h₁ : ‖f - v₁‖ = Metric.infDist f (V : Set C(K, ℝ)))
    (h₂ : ‖f - v₂‖ = Metric.infDist f (V : Set C(K, ℝ))) :
    ‖f - (2⁻¹ : ℝ) • (v₁ + v₂)‖ = Metric.infDist f (V : Set C(K, ℝ)) := by
  have hv₀ : (2⁻¹ : ℝ) • (v₁ + v₂) ∈ V := V.smul_mem _ (V.add_mem hv₁ hv₂)
  refine le_antisymm ?_ ((infDist_le_dist_of_mem hv₀).trans_eq (dist_eq_norm f _))
  calc ‖f - (2⁻¹ : ℝ) • (v₁ + v₂)‖ = ‖(2⁻¹ : ℝ) • ((f - v₁) + (f - v₂))‖ := by
        congr 1; simp only [smul_add]; module
    _ ≤ 2⁻¹ * (‖f - v₁‖ + ‖f - v₂‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = Metric.infDist f (V : Set C(K, ℝ)) := by rw [h₁, h₂]; ring

/-- If `v₁ ≠ v₂` are two best uniform approximations of `f` from a Haar space `V` of dimension `N`,
then `v₁ - v₂` vanishes on the extremal set `A` of the midpoint error, so `A` is finite of
cardinality strictly less than `N`. -/
private theorem exists_finset_extremal_card_lt [CompactSpace K]
    {V : Submodule ℝ C(K, ℝ)} {N : ℕ} (hV : IsHaarSpace V N) {f v₁ v₂ : C(K, ℝ)}
    (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V) (hv12 : v₁ ≠ v₂)
    (h₁ : ‖f - v₁‖ = Metric.infDist f (V : Set C(K, ℝ)))
    (h₂ : ‖f - v₂‖ = Metric.infDist f (V : Set C(K, ℝ))) :
    ∃ s : Finset K, s.card < N ∧
      ∀ z : K, |(f - (2⁻¹ : ℝ) • (v₁ + v₂)) z| = Metric.infDist f (V : Set C(K, ℝ)) → z ∈ s := by
  set E := Metric.infDist f (V : Set C(K, ℝ))
  set v₀ : C(K, ℝ) := (2⁻¹ : ℝ) • (v₁ + v₂)
  set A : Set K := {z | |(f - v₀) z| = E}
  have hzero (z : K) (hz : z ∈ A) : (v₁ - v₂) z = 0 := by
    have h1z : |(f - v₁) z| ≤ E := h₁ ▸ (Real.norm_eq_abs _ ▸ (f - v₁).norm_coe_le_norm z)
    have h2z : |(f - v₂) z| ≤ E := h₂ ▸ (Real.norm_eq_abs _ ▸ (f - v₂).norm_coe_le_norm z)
    have hmid : (f - v₀) z = ((f - v₁) z + (f - v₂) z) / 2 := by
      simp only [v₀, sub_apply, smul_apply, add_apply, smul_eq_mul]; ring
    have heq := eq_of_abs_le_of_abs_midpoint_eq h1z h2z (hmid ▸ hz)
    simp only [sub_apply] at heq ⊢
    linarith
  have hAfin : A.Finite := by
    by_contra hinf
    obtain ⟨s, hsA, hscard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    exact hv12 (sub_eq_zero.mp (hV.eq_zero_of_card_le hscard.ge (V.sub_mem hv₁ hv₂)
      fun z hz ↦ hzero z (hsA hz)))
  refine ⟨hAfin.toFinset, ?_, fun z hz ↦ hAfin.mem_toFinset.mpr hz⟩
  by_contra! hge
  exact hv12 (sub_eq_zero.mp (hV.eq_zero_of_card_le hge (V.sub_mem hv₁ hv₂)
    fun z hz ↦ hzero z (hAfin.mem_toFinset.mp hz)))

/-- **Uniqueness of best uniform approximation from a Haar space.** On any compact space `K`
(not necessarily Hausdorff), if `V` is a Haar space of dimension `N` with `N ≤ finrank ℝ V`,
then any two best uniform approximations of `f` from `V` coincide. -/
theorem eq_of_norm_sub_eq_infDist_of_isHaarSpace [CompactSpace K]
    {V : Submodule ℝ C(K, ℝ)} {N : ℕ} (hV : IsHaarSpace V N)
    (hdim : N ≤ Module.finrank ℝ V) {f v₁ v₂ : C(K, ℝ)}
    (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    (h₁ : ‖f - v₁‖ = Metric.infDist f (V : Set C(K, ℝ)))
    (h₂ : ‖f - v₂‖ = Metric.infDist f (V : Set C(K, ℝ))) : v₁ = v₂ := by
  by_contra hv12
  set E := Metric.infDist f (V : Set C(K, ℝ))
  have hE : 0 < E := Metric.infDist_nonneg.lt_of_ne' fun hE0 ↦ hv12 <| by
    have h10 : f - v₁ = 0 := norm_eq_zero.mp (h₁.trans hE0)
    have h20 : f - v₂ = 0 := norm_eq_zero.mp (h₂.trans hE0)
    exact (sub_eq_zero.mp h10).symm.trans (sub_eq_zero.mp h20)
  set v₀ : C(K, ℝ) := (2⁻¹ : ℝ) • (v₁ + v₂)
  have hv₀ : v₀ ∈ V := V.smul_mem _ (V.add_mem hv₁ hv₂)
  have h₀ : ‖f - v₀‖ = E := norm_sub_midpoint_eq_infDist hv₁ hv₂ h₁ h₂
  obtain ⟨s, hscard, hsA⟩ := exists_finset_extremal_card_lt hV hv₁ hv₂ hv12 h₁ h₂
  obtain ⟨x, hx⟩ := exists_injective_of_le_finrank hdim
  obtain ⟨w, hw, hweq⟩ := hV.exists_mem_forall_eq hx hscard.le fun z ↦ (f - v₀) z
  obtain ⟨ε, -, hε⟩ := exists_pos_norm_sub_smul_lt_of_eq_on_extremal (h₀.symm ▸ hE)
    fun z hz ↦ hweq z (hsA z (hz.trans h₀))
  have hle : E ≤ ‖(f - v₀) - ε • w‖ := by
    simpa [sub_sub, dist_eq_norm] using
      infDist_le_dist_of_mem (x := f) (V.add_mem hv₀ (V.smul_mem ε hw))
  linarith

/-- **Existence and uniqueness of best uniform approximation from a Haar space**
(DeVore–Lorentz, Chapter 3, Theorem 4.2). On any compact space `K`, if `V` is a Haar space of
dimension `N` with `N ≤ finrank ℝ V`, then every `f ∈ C(K, ℝ)` has a unique best uniform
approximation from `V`. -/
theorem existsUnique_bestApprox_of_isHaarSpace [CompactSpace K]
    {V : Submodule ℝ C(K, ℝ)} {N : ℕ} (hV : IsHaarSpace V N)
    (hdim : N ≤ Module.finrank ℝ V) (f : C(K, ℝ)) :
    ∃! v : V, ‖f - (v : C(K, ℝ))‖ = Metric.infDist f (V : Set C(K, ℝ)) := by
  obtain ⟨x, hx⟩ := exists_injective_of_le_finrank hdim
  have := hV.finiteDimensional hx
  obtain ⟨v, hv, hfv⟩ := exists_bestApprox_of_finiteDimensional V f
  exact ⟨⟨v, hv⟩, hfv, fun ⟨w, hw⟩ hfw ↦
    Subtype.ext (eq_of_norm_sub_eq_infDist_of_isHaarSpace hV hdim hw hv hfw hfv)⟩

/-! ### Necessity: non-Haar subspaces fail uniqueness -/

/-- A vector `c` in the kernel of the transpose of the collocation matrix of a basis `b`
annihilates point evaluation at `x` on the entire subspace `V`. -/
private theorem sum_mul_apply_eq_zero_of_transpose_mulVec_eq_zero {V : Submodule ℝ C(K, ℝ)}
    {N : ℕ} (b : Basis (Fin N) ℝ V) {x : Fin N → K} {c : Fin N → ℝ}
    (hMtc : (Matrix.of fun i j ↦ ((b j : V) : C(K, ℝ)) (x i)).transpose.mulVec c = 0)
    {v : C(K, ℝ)} (hv : v ∈ V) : ∑ i, c i * v (x i) = 0 := by
  have hv' : v = ∑ j, b.repr ⟨v, hv⟩ j • (b j : C(K, ℝ)) := by
    have hsum := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
    rw [Submodule.coe_sum] at hsum
    exact hsum.symm
  rw [hv']
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj := congrFun hMtc j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Pi.zero_apply] at hj
  calc ∑ i, c i * (b.repr ⟨v, hv⟩ j * (b j : C(K, ℝ)) (x i))
      = b.repr ⟨v, hv⟩ j * ∑ i, (b j : C(K, ℝ)) (x i) * c i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by rw [hj, mul_zero]

/-- If an `N`-dimensional subspace `V` of `C(K, ℝ)` is not a Haar space, then at some `N`
distinct points `x` there exist a unit-norm `u ∈ V` vanishing on `x` and a nonzero linear
relation `∑ i, c i * v (x i) = 0` satisfied by every `v ∈ V`. -/
private theorem exists_vanishing_and_annihilating_of_not_isHaarSpace [CompactSpace K]
    {V : Submodule ℝ C(K, ℝ)} [FiniteDimensional ℝ V] {N : ℕ}
    (hdim : Module.finrank ℝ V = N) (hV : ¬ IsHaarSpace V N) :
    ∃ (x : Fin N → K) (u : C(K, ℝ)) (c : Fin N → ℝ),
      Function.Injective x ∧ u ∈ V ∧ ‖u‖ = 1 ∧ (∀ i, u (x i) = 0) ∧
        c ≠ 0 ∧ ∀ v ∈ V, ∑ i, c i * v (x i) = 0 := by
  let b : Basis (Fin N) ℝ V := finBasisOfFinrankEq ℝ V hdim
  rw [isHaarSpace_iff_det_ne_zero V b] at hV
  push Not at hV
  obtain ⟨x, hx, hdet⟩ := hV
  set M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ ((b j : V) : C(K, ℝ)) (x i)
  obtain ⟨a, ha0, hMa⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set v₀ : V := ∑ j, a j • b j
  have hv₀ : v₀ ≠ 0 := fun hv ↦ ha0 <| funext fun j ↦ by
    simpa [v₀, Finsupp.single_apply] using congrArg (fun v ↦ b.repr v j) hv
  have hnorm_ne : ‖(v₀ : C(K, ℝ))‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hv₀ (Subtype.ext h)
  set u : C(K, ℝ) := ‖(v₀ : C(K, ℝ))‖⁻¹ • (v₀ : C(K, ℝ))
  have hux (i : Fin N) : u (x i) = 0 := by
    have hi := congrFun hMa i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    have hvi : (v₀ : C(K, ℝ)) (x i) = 0 := by simpa [v₀, Submodule.coe_sum, mul_comm] using hi
    simp [u, hvi]
  have hdetT : M.transpose.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨c, hc0, hMtc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  refine ⟨x, u, c, hx, V.smul_mem _ v₀.property, ?_, hux, hc0,
    fun _ hv ↦ sum_mul_apply_eq_zero_of_transpose_mulVec_eq_zero b hMtc hv⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hnorm_ne]

/-- On a compact Hausdorff space `K`, given `N` distinct points `x` and real weights `c`, there
exists a continuous function `g : C(K, ℝ)` bounded by `1` whose value at each `x i` has the sign
of `c i`, so `c i * g (x i) = |c i|`. -/
private theorem exists_continuous_sign_on_fin [CompactSpace K] [T2Space K] {N : ℕ}
    {x : Fin N → K} (hx : Function.Injective x) (c : Fin N → ℝ) :
    ∃ g : C(K, ℝ), (∀ z, |g z| ≤ 1) ∧ ∀ i, c i * g (x i) = |c i| := by
  set A : Set K := x '' {i : Fin N | 0 < c i}
  set B : Set K := x '' {i : Fin N | c i < 0}
  have hA : IsClosed A := ((Set.toFinite _).image x).isClosed
  have hB : IsClosed B := ((Set.toFinite _).image x).isClosed
  have hdisj : Disjoint B A := Set.disjoint_left.mpr fun z hzB hzA ↦ by
    obtain ⟨i, hi, rfl⟩ := hzB
    obtain ⟨j, hj, hij⟩ := hzA
    have : j = i := hx hij
    subst this
    linarith [show c j < 0 from hi, show 0 < c j from hj]
  obtain ⟨h, hB0, hA1, h01⟩ := exists_continuous_zero_one_of_isClosed hB hA hdisj
  let g : C(K, ℝ) := ⟨fun z ↦ 2 * h z - 1, by fun_prop⟩
  refine ⟨g, fun z ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := h01 z
    change |2 * h z - 1| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rcases lt_trichotomy (c i) 0 with hneg | hzero | hpos
    · have hhi : h (x i) = 0 := hB0 ⟨i, hneg, rfl⟩
      simp [g, hhi, abs_of_neg hneg]
    · simp [hzero]
    · have hhi : h (x i) = 1 := hA1 ⟨i, hpos, rfl⟩
      simp [g, hhi, abs_of_pos hpos]
      ring

/-- For `|g| ≤ 1`, `‖u‖ ≤ 1`, and `t ∈ [-1, 1]`, the continuous function `g * (1 - |u|) - t • u`
has uniform norm at most `1`. -/
private theorem norm_sub_smul_le_one_of_abs_le_one [CompactSpace K] {g u : C(K, ℝ)}
    (hg : ∀ z, |g z| ≤ 1) (hu : ‖u‖ ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(⟨fun z ↦ g z * (1 - |u z|), by fun_prop⟩ : C(K, ℝ)) - t • u‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun z ↦ ?_
  have huz : |u z| ≤ 1 := (Real.norm_eq_abs (u z) ▸ u.norm_coe_le_norm z).trans hu
  have ht1 : |t| ≤ 1 := abs_le.mpr ht
  rw [sub_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
  calc |g z * (1 - |u z|) - t * u z|
      ≤ |g z * (1 - |u z|)| + |t * u z| := abs_sub _ _
    _ = |g z| * (1 - |u z|) + |t| * |u z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr huz)]
    _ ≤ 1 * (1 - |u z|) + 1 * |u z| := add_le_add
        (mul_le_mul_of_nonneg_right (hg z) (sub_nonneg.mpr huz))
        (mul_le_mul_of_nonneg_right ht1 (abs_nonneg _))
    _ = 1 := by ring

/-- **Failure of uniqueness for non-Haar subspaces** (DeVore–Lorentz, Chapter 3, Theorem 4.3).
If an `N`-dimensional subspace `V` of `C(K, ℝ)` on a compact Hausdorff space `K` is not a Haar
space, then there exist `f ∈ C(K, ℝ)` and a nonzero `u ∈ V` such that `infDist f V = 1` and
every `t • u` with `t ∈ [-1, 1]` is a best uniform approximation of `f` from `V`. -/
theorem exists_segment_bestApprox_of_not_isHaarSpace [CompactSpace K] [T2Space K]
    {V : Submodule ℝ C(K, ℝ)} [FiniteDimensional ℝ V] {N : ℕ}
    (hdim : Module.finrank ℝ V = N) (hV : ¬ IsHaarSpace V N) :
    ∃ f : C(K, ℝ), ∃ u ∈ V, u ≠ 0 ∧ Metric.infDist f (V : Set C(K, ℝ)) = 1 ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f - t • u‖ = Metric.infDist f (V : Set C(K, ℝ)) := by
  obtain ⟨x, u, c, hx, huV, hunorm, hux, hc0, hcV⟩ :=
    exists_vanishing_and_annihilating_of_not_isHaarSpace hdim hV
  obtain ⟨g, hg1, hgc⟩ := exists_continuous_sign_on_fin hx c
  let f : C(K, ℝ) := ⟨fun z ↦ g z * (1 - |u z|), by fun_prop⟩
  have hupper (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : ‖f - t • u‖ ≤ 1 :=
    norm_sub_smul_le_one_of_abs_le_one hg1 hunorm.le ht
  have hlower (v : C(K, ℝ)) (hv : v ∈ V) : 1 ≤ ‖f - v‖ := by
    have hsum_pos : 0 < ∑ i, |c i| := by
      obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.mp hc0
      exact Finset.sum_pos' (fun i _ ↦ abs_nonneg (c i)) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
    have hbound : ∑ i, |c i| ≤ (∑ i, |c i|) * ‖f - v‖ := by
      calc ∑ i, |c i| = ∑ i, c i * g (x i) := Finset.sum_congr rfl fun i _ ↦ (hgc i).symm
        _ = ∑ i, c i * f (x i) := Finset.sum_congr rfl fun i _ ↦ by simp [f, hux i]
        _ = ∑ i, c i * (f - v) (x i) := by
            have := hcV v hv
            simp only [sub_apply, mul_sub, Finset.sum_sub_distrib, this, sub_zero]
        _ ≤ ∑ i, |c i * (f - v) (x i)| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ ≤ ∑ i, |c i| * ‖f - v‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (Real.norm_eq_abs _ ▸ (f - v).norm_coe_le_norm (x i)) (abs_nonneg _)
        _ = (∑ i, |c i|) * ‖f - v‖ := (Finset.sum_mul _ _ _).symm
    nlinarith
  have hinf : Metric.infDist f (V : Set C(K, ℝ)) = 1 := le_antisymm
    (((infDist_le_dist_of_mem V.zero_mem).trans_eq (dist_eq_norm f 0)).trans
      (by simpa using hupper 0 ⟨by norm_num, by norm_num⟩))
    ((le_infDist ⟨0, V.zero_mem⟩).mpr fun v hv ↦ (dist_eq_norm f v).symm ▸ hlower v hv)
  refine ⟨f, u, huV, fun h ↦ by simp [h] at hunorm, hinf, fun t ht ↦ ?_⟩
  exact le_antisymm ((hupper t ht).trans hinf.symm.le) (hinf ▸ hlower (t • u) (V.smul_mem t huV))

/-- **Haar's theorem** (DeVore–Lorentz, Chapter 3, Theorems 4.2 and 4.3). On a compact Hausdorff
space `K`, every continuous function has a unique best uniform approximation from the
`N`-dimensional subspace `V` of `C(K, ℝ)` if and only if `V` is a Haar space of dimension `N`. -/
theorem forall_existsUnique_bestApprox_iff_isHaarSpace [CompactSpace K] [T2Space K]
    (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V] {N : ℕ}
    (hdim : Module.finrank ℝ V = N) :
    (∀ f : C(K, ℝ), ∃! v : V, ‖f - (v : C(K, ℝ))‖ = Metric.infDist f (V : Set C(K, ℝ))) ↔
      IsHaarSpace V N := by
  refine ⟨fun h ↦ ?_, fun hV f ↦ existsUnique_bestApprox_of_isHaarSpace hV hdim.ge f⟩
  by_contra hV
  obtain ⟨f, u, hu, hu0, -, hseg⟩ := exists_segment_bestApprox_of_not_isHaarSpace hdim hV
  have h0 : ‖f - ((0 : V) : C(K, ℝ))‖ = Metric.infDist f (V : Set C(K, ℝ)) := by
    simpa using hseg 0 ⟨by norm_num, by norm_num⟩
  have h1 : ‖f - ((⟨u, hu⟩ : V) : C(K, ℝ))‖ = Metric.infDist f (V : Set C(K, ℝ)) := by
    simpa using hseg 1 ⟨by norm_num, by norm_num⟩
  exact hu0 (congrArg Subtype.val ((h f).unique h1 h0))

/-! ### Concrete checks and sharpness examples -/

/-- Negative control: `span {x}` on `[-1, 1]` is not a Haar space of dimension `1`, and
`f x = 1 - |x|` has `t • x` as a best uniform approximation (of error `1`) for every
`t ∈ [-1, 1]`. -/
example :
    let idMap : C(Icc (-1 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
    let V : Submodule ℝ C(Icc (-1 : ℝ) 1, ℝ) := Submodule.span ℝ {idMap}
    let f : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ 1 - |(x : ℝ)|, by fun_prop⟩
    ¬ IsHaarSpace V 1 ∧ Metric.infDist f (V : Set C(Icc (-1 : ℝ) 1, ℝ)) = 1 ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f - t • idMap‖ = 1 := by
  intro idMap V f
  have hnotHaar : ¬ IsHaarSpace V 1 := fun h ↦ by
    obtain ⟨⟨v, hv⟩, hv0, -⟩ := (isHaarSpace_iff V 1).mp h
      (fun _ ↦ ⟨0, by norm_num, by norm_num⟩) (fun _ ↦ 1) (Function.injective_of_subsingleton _)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have := hv0 0
    simp [idMap] at this
  have hupper (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : ‖f - t • idMap‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
    have hx : |(x : ℝ)| ≤ 1 := abs_le.mpr x.property
    have ht1 : |t| ≤ 1 := abs_le.mpr ht
    rw [sub_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
    calc |(1 - |(x : ℝ)|) - t * (x : ℝ)|
        ≤ |1 - (|(x : ℝ)|)| + |t * (x : ℝ)| := abs_sub _ _
      _ = (1 - |(x : ℝ)|) + |t| * |(x : ℝ)| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_mul]
      _ ≤ (1 - |(x : ℝ)|) + 1 * |(x : ℝ)| := by gcongr
      _ = 1 := by ring
  have hlower (v : C(Icc (-1 : ℝ) 1, ℝ)) (hv : v ∈ V) : 1 ≤ ‖f - v‖ := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have h0 := (f - c • idMap).norm_coe_le_norm ⟨0, by norm_num, by norm_num⟩
    simpa [f, idMap] using h0
  have hinf : Metric.infDist f (V : Set C(Icc (-1 : ℝ) 1, ℝ)) = 1 := le_antisymm
    (((infDist_le_dist_of_mem V.zero_mem).trans_eq (dist_eq_norm f 0)).trans
      (by simpa using hupper 0 ⟨by norm_num, by norm_num⟩))
    ((le_infDist ⟨0, V.zero_mem⟩).mpr fun v hv ↦ (dist_eq_norm f v).symm ▸ hlower v hv)
  refine ⟨hnotHaar, hinf, fun t ht ↦ le_antisymm (hupper t ht) ?_⟩
  exact hlower (t • idMap) (Submodule.smul_mem V t (Submodule.subset_span (Set.mem_singleton _)))

/-- Boundary check: on a one-point space `Unit`, the whole space `⊤` has dimension `1`, is a Haar
space of dimension `1`, and yields unique best approximations. -/
example :
    IsHaarSpace (⊤ : Submodule ℝ C(Unit, ℝ)) 1 ∧
      ∀ f : C(Unit, ℝ), ∃! v : (⊤ : Submodule ℝ C(Unit, ℝ)),
        ‖f - (v : C(Unit, ℝ))‖ =
          Metric.infDist f ((⊤ : Submodule ℝ C(Unit, ℝ)) : Set C(Unit, ℝ)) := by
  have hhaar : IsHaarSpace (⊤ : Submodule ℝ C(Unit, ℝ)) 1 :=
    (isHaarSpace_iff _ _).mpr fun x y _ ↦
      ⟨⟨ContinuousMap.const Unit (y 0), trivial⟩, fun i ↦ by rw [Fin.eq_zero i]; rfl,
        fun ⟨v, _⟩ hv ↦ Subtype.ext (ContinuousMap.ext fun u ↦ by
          simpa [Subsingleton.elim u (x 0)] using hv 0)⟩
  refine ⟨hhaar, fun f ↦ ?_⟩
  have hdim : 1 ≤ Module.finrank ℝ (⊤ : Submodule ℝ C(Unit, ℝ)) :=
    (hhaar.finrank_eq (x := fun _ ↦ ()) (Function.injective_of_subsingleton _)).ge
  exact existsUnique_bestApprox_of_isHaarSpace hhaar hdim f

/-- Boundary check: for `N = 0`, the trivial subspace `⊥` is a Haar space of dimension `0` and
gives unique best approximations on every compact space. -/
example [CompactSpace K] :
    IsHaarSpace (⊥ : Submodule ℝ C(K, ℝ)) 0 ∧
      ∀ f : C(K, ℝ), ∃! v : (⊥ : Submodule ℝ C(K, ℝ)),
        ‖f - (v : C(K, ℝ))‖ =
          Metric.infDist f ((⊥ : Submodule ℝ C(K, ℝ)) : Set C(K, ℝ)) := by
  have hhaar : IsHaarSpace (⊥ : Submodule ℝ C(K, ℝ)) 0 :=
    (isHaarSpace_iff _ _).mpr fun _ _ _ ↦
      ⟨0, fun i ↦ i.elim0, fun v _ ↦ Subsingleton.elim v 0⟩
  exact ⟨hhaar, fun f ↦ existsUnique_bestApprox_of_isHaarSpace hhaar (Nat.zero_le _) f⟩

/-- Sharpness of `[T2Space K]` in `TauCeti.forall_existsUnique_bestApprox_iff_isHaarSpace`:
on `Fin 3` with the non-Hausdorff topology identifying `0` and `1`, the whole space `⊤` has
dimension `2` and gives unique best approximations to every continuous function, yet is not a
Haar space of dimension `2`. -/
example :
    let t : TopologicalSpace (Fin 3) :=
      TopologicalSpace.induced (fun i : Fin 3 ↦ i == 2) inferInstance
    @CompactSpace (Fin 3) t ∧ ¬ @T2Space (Fin 3) t ∧
      letI := t
      Module.finrank ℝ (⊤ : Submodule ℝ C(Fin 3, ℝ)) = 2 ∧
      (∀ f : C(Fin 3, ℝ), ∃! v : (⊤ : Submodule ℝ C(Fin 3, ℝ)),
        ‖f - (v : C(Fin 3, ℝ))‖ =
          Metric.infDist f ((⊤ : Submodule ℝ C(Fin 3, ℝ)) : Set C(Fin 3, ℝ))) ∧
      ¬ IsHaarSpace (⊤ : Submodule ℝ C(Fin 3, ℝ)) 2 := by
  let t : TopologicalSpace (Fin 3) :=
    TopologicalSpace.induced (fun i : Fin 3 ↦ i == 2) inferInstance
  let : TopologicalSpace (Fin 3) := t
  have h01 (f : C(Fin 3, ℝ)) : f 0 = f 1 := by
    have hnhds : nhds (0 : Fin 3) = nhds (1 : Fin 3) := by simp [t, nhds_induced]
    have hlim : Tendsto f (nhds 0) (nhds (f 1)) := hnhds ▸ f.continuous.continuousAt
    exact tendsto_nhds_unique f.continuous.continuousAt hlim
  have hnotT2 : ¬ T2Space (Fin 3) := fun h ↦ by
    have hnhds : nhds (0 : Fin 3) = nhds (1 : Fin 3) := by simp [t, nhds_induced]
    have hnebot : (nhds (0 : Fin 3) ⊓ nhds 1).NeBot := by
      rw [← hnhds, inf_idem]
      infer_instance
    exact (by decide : (0 : Fin 3) ≠ 1) (eq_of_nhds_neBot hnebot)
  let e : C(Fin 3, ℝ) ≃ₗ[ℝ] Bool → ℝ :=
    { toFun f b := if b then f 2 else f 0
      invFun g := ⟨fun i ↦ g (i == 2), continuous_of_discreteTopology.comp continuous_induced_dom⟩
      map_add' _ _ := by ext b; cases b <;> rfl
      map_smul' _ _ := by ext b; cases b <;> rfl
      left_inv f := ContinuousMap.ext fun i ↦ by fin_cases i <;> simp [h01 f]
      right_inv g := by ext b; cases b <;> rfl }
  have hdim : Module.finrank ℝ (⊤ : Submodule ℝ C(Fin 3, ℝ)) = 2 := by
    rw [finrank_top, e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_bool]
  refine ⟨inferInstance, hnotT2, hdim, fun f ↦ ?_, fun hhaar ↦ ?_⟩
  · have hinf0 : Metric.infDist f ((⊤ : Submodule ℝ C(Fin 3, ℝ)) : Set C(Fin 3, ℝ)) = 0 :=
      Metric.infDist_zero_of_mem (Set.mem_univ f)
    refine ⟨⟨f, trivial⟩, by rw [hinf0]; simp, fun ⟨v, _⟩ hv ↦ Subtype.ext ?_⟩
    exact (sub_eq_zero.mp (norm_eq_zero.mp (hv.trans hinf0))).symm
  · obtain ⟨⟨v, _⟩, hv, -⟩ := (isHaarSpace_iff _ _).mp hhaar ![0, 1] ![0, 1]
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide))
    have h0 := hv 0
    have h1 := hv 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith [h01 v]

/-- Sharpness of `N ≤ finrank ℝ V` in `TauCeti.existsUnique_bestApprox_of_isHaarSpace`: on
discrete `Fin 2`, `V = span {![1, 0]}` is vacuously a Haar space of dimension `3`, yet `![0, 1]`
has both `0` and `![1, 0]` as best approximations in `V`. -/
example :
    let e₀ : C(Fin 2, ℝ) := ⟨![1, 0], continuous_of_discreteTopology⟩
    let V : Submodule ℝ C(Fin 2, ℝ) := Submodule.span ℝ {e₀}
    let f : C(Fin 2, ℝ) := ⟨![0, 1], continuous_of_discreteTopology⟩
    IsHaarSpace V 3 ∧
      ¬ ∃! v : V, ‖f - (v : C(Fin 2, ℝ))‖ = Metric.infDist f (V : Set C(Fin 2, ℝ)) := by
  intro e₀ V f
  refine ⟨(isHaarSpace_iff _ _).mpr fun x _ hx ↦ False.elim ?_, fun huniq ↦ ?_⟩
  · have hle := Fintype.card_le_of_injective x hx
    simp at hle
  · have hlower (v : C(Fin 2, ℝ)) (hv : v ∈ V) : 1 ≤ ‖f - v‖ := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      simpa [f, e₀] using (f - c • e₀).norm_coe_le_norm 1
    have hle0 : ‖f - 0‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun i ↦ by
      fin_cases i <;> simp [f]
    have hle1 : ‖f - e₀‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun i ↦ by
      fin_cases i <;> simp [f, e₀]
    have hinf : Metric.infDist f (V : Set C(Fin 2, ℝ)) = 1 := le_antisymm
      (((infDist_le_dist_of_mem V.zero_mem).trans_eq (dist_eq_norm f 0)).trans hle0)
      ((le_infDist ⟨0, V.zero_mem⟩).mpr fun v hv ↦ (dist_eq_norm f v).symm ▸ hlower v hv)
    have h0 : ‖f - ((0 : V) : C(Fin 2, ℝ))‖ = Metric.infDist f (V : Set C(Fin 2, ℝ)) :=
      le_antisymm (hle0.trans hinf.symm.le) (hinf ▸ hlower 0 V.zero_mem)
    have h1 : ‖f - ((⟨e₀, Submodule.subset_span (Set.mem_singleton _)⟩ : V) : C(Fin 2, ℝ))‖ =
        Metric.infDist f (V : Set C(Fin 2, ℝ)) :=
      le_antisymm (hle1.trans hinf.symm.le)
        (hinf ▸ hlower e₀ (Submodule.subset_span (Set.mem_singleton _)))
    have heq := congrArg (fun v : V ↦ (v : C(Fin 2, ℝ)) 0) (huniq.unique h1 h0)
    simp [e₀] at heq

/-- Sharpness of `Module.finrank ℝ V = N` in `forall_existsUnique_bestApprox_iff_isHaarSpace`:
the constant functions on `Fin 2` form a `1`-dimensional Haar space, so every function has a unique
best approximation from them, yet they are neither a `0`-dimensional nor a `2`-dimensional Haar
space. -/
example :
    let V : Submodule ℝ C(Fin 2, ℝ) := Submodule.span ℝ {ContinuousMap.const (Fin 2) (1 : ℝ)}
    (∀ f : C(Fin 2, ℝ), ∃! v : V,
      ‖f - (v : C(Fin 2, ℝ))‖ = Metric.infDist f (V : Set C(Fin 2, ℝ))) ∧
      ¬ IsHaarSpace V 0 ∧ ¬ IsHaarSpace V 2 := by
  intro V
  have hhaar1 : IsHaarSpace V 1 := (isHaarSpace_iff _ _).mpr fun x y _ ↦ by
    refine ⟨⟨y 0 • ContinuousMap.const (Fin 2) 1,
      Submodule.smul_mem V _ (Submodule.subset_span (Set.mem_singleton _))⟩, fun i ↦ by
        rw [Fin.eq_zero i]; simp, fun ⟨v, hv⟩ hvy ↦ Subtype.ext ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc : c = y 0 := by simpa using hvy 0
    simp [hc]
  have hdim1 : 1 ≤ Module.finrank ℝ V :=
    (hhaar1.finrank_eq (x := fun _ ↦ (0 : Fin 2)) (Function.injective_of_subsingleton _)).ge
  refine ⟨fun f ↦ existsUnique_bestApprox_of_isHaarSpace hhaar1 hdim1 f, fun h0 ↦ ?_, fun h2 ↦ ?_⟩
  · have hdim0 := h0.finrank_eq (x := Fin.elim0) (fun i ↦ i.elim0)
    omega
  · have hdim2 := h2.finrank_eq (x := id) Function.injective_id
    have hdim1' :=
      hhaar1.finrank_eq (x := fun _ ↦ (0 : Fin 2)) (Function.injective_of_subsingleton _)
    omega

end TauCeti
