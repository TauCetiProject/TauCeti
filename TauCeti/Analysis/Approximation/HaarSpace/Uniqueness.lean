/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.HaarSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Approximation.BestUniformApproximation
import TauCeti.Analysis.Normed.Module.FiniteDimension.InfDist
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Haar's theorem on uniqueness of best uniform approximation

Let `K` be a compact space and `V` a subspace of `C(K, ℝ)` of finite dimension `N`. Every
`f ∈ C(K, ℝ)` has a best uniform approximation from `V`, that is, some `v ∈ V` with
`‖f - v‖ = Metric.infDist f V`. **Haar's theorem** says when it is always unique: if `K` is
Hausdorff, every `f` has exactly one best approximation from `V` if and only if `V` is a Haar space
of dimension `N` (`TauCeti.IsHaarSpace V N`), that is, if and only if no nonzero element of `V`
vanishes at `N` distinct points.

## Main results

* `TauCeti.IsHaarSpace.existsUnique_norm_sub_eq_infDist`: best uniform approximation from a Haar
  space exists and is unique, on every compact space `K`. This applies to the polynomials of
  bounded degree on an interval, and to the trigonometric polynomials of bounded degree on the
  circle.
* `TauCeti.exists_forall_norm_sub_smul_eq_infDist_of_not_isHaarSpace`: if `V` is not a Haar space,
  some `f` has a whole segment `t • v`, `|t| ≤ 1`, of best approximations from `V`, with `v ≠ 0`.
* `TauCeti.forall_existsUnique_norm_sub_eq_infDist_iff_isHaarSpace`: Haar's theorem.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 3,
  Theorems 4.2 and 4.3, p. 72.
* E. W. Cheney, *Introduction to Approximation Theory*, McGraw–Hill, 1966, Chapter 3, §5.
-/

public section

noncomputable section

open Finset Metric Module

namespace TauCeti

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {V : Submodule ℝ C(K, ℝ)} {N : ℕ}

/-- **Uniqueness of best approximation from a Haar space.** Let `K` be a compact space and `V` a
Haar space of dimension `N` in `C(K, ℝ)`. Then every `f ∈ C(K, ℝ)` has exactly one best uniform
approximation from `V`.

The hypothesis `N ≤ finrank ℝ V` excludes the spaces `K` with fewer than `N` points, on which every
subspace is a Haar space of dimension `N`. -/
theorem IsHaarSpace.existsUnique_norm_sub_eq_infDist (hV : IsHaarSpace V N)
    (hdim : N ≤ finrank ℝ V) (f : C(K, ℝ)) :
    ∃! v : V, ‖f - (v : C(K, ℝ))‖ = infDist f (V : Set C(K, ℝ)) := by
  obtain ⟨p, hp⟩ := exists_injective_of_le_finrank hdim
  have := hV.finiteDimensional hp
  obtain ⟨v, hv, hfv⟩ := V.exists_infDist_eq_dist_of_finiteDimensional f
  rw [dist_eq_norm] at hfv
  refine ⟨⟨v, hv⟩, hfv.symm, ?_⟩
  rintro ⟨w, hw⟩ hfw
  refine Subtype.ext ?_
  dsimp only at hfw ⊢
  set E := infDist f (V : Set C(K, ℝ))
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ContinuousMap.ext fun x ↦ hK.elim x
  -- The midpoint `u` of two best approximations is a best approximation.
  set u := midpoint ℝ v w
  have hu : u ∈ V := V.convex.midpoint_mem hv hw
  have hfu : ‖f - u‖ = E := by
    refine le_antisymm ?_ ((infDist_le_dist_of_mem hu).trans_eq (dist_eq_norm f u))
    rw [← dist_eq_norm, ← mem_closedBall']
    exact (convex_closedBall f E).midpoint_mem (by rw [mem_closedBall', dist_eq_norm, hfv])
      (by rw [mem_closedBall', dist_eq_norm, hfw])
  -- Where `|f - u|` attains `E`, the values `(f - v) x`, `(f - w) x ∈ [-E, E]`, whose mean is
  -- `± E`, coincide.
  have heq (x : K) (hx : |(f - u) x| = E) : (w - v) x = 0 := by
    have h1 : |(f - v) x| ≤ E := hfv ▸ (f - v).abs_apply_le_norm x
    have h2 : |(f - w) x| ≤ E := hfw ▸ (f - w).abs_apply_le_norm x
    have h3 : (f - u) x = ((f - v) x + (f - w) x) / 2 := by
      simp only [u, midpoint_eq_smul_add, sub_apply, smul_apply, add_apply, smul_eq_mul,
        invOf_eq_inv]
      ring
    rw [h3] at hx
    simp only [sub_apply] at h1 h2 hx ⊢
    grind
  have hE0 : 0 ≤ E := infDist_nonneg
  rcases hE0.eq_or_lt with hE | hE
  · have h0 : f - u = 0 := by rw [← norm_eq_zero, hfu, hE]
    exact ContinuousMap.ext fun x ↦ sub_eq_zero.1 (heq x (by simp [h0, ← hE]))
  -- The extremal points of `f - u` carry a nontrivial relation, so there are more than `N`.
  obtain ⟨s, c, ⟨z, hz⟩, -, hsc, hsum⟩ :=
    (norm_sub_eq_infDist_iff_exists_sum_mul_eq_zero hu).1 hfu
  have hne : (f - u) z ≠ 0 := by
    rw [← abs_pos, (hsc z hz).1, hfu]
    exact hE
  have hs := hV.lt_card_of_forall_sum_mul_eq_zero hp (a := fun x ↦ c x * (f - u) x) hz
    (mul_ne_zero (hsc z hz).2.ne' hne) hsum
  exact sub_eq_zero.1 (hV.eq_zero_of_card_le hs.le (V.sub_mem hw hv)
    fun x hx ↦ heq x ((hsc x hx).1.trans hfu))

/-- If an `N`-dimensional subspace `V` of `C(K, ℝ)` is not a Haar space of dimension `N`, then at
some `N` distinct points a nonzero element of `V` vanishes and the evaluations satisfy a nontrivial
linear relation on `V`. -/
private theorem exists_relation_of_not_isHaarSpace {K : Type*} [TopologicalSpace K]
    {V : Submodule ℝ C(K, ℝ)} {N : ℕ} [FiniteDimensional ℝ V] (hdim : finrank ℝ V = N)
    (hV : ¬IsHaarSpace V N) :
    ∃ x : Fin N → K, Function.Injective x ∧
      (∃ v ∈ V, v ≠ 0 ∧ ∀ i, v (x i) = 0) ∧
      ∃ c : Fin N → ℝ, c ≠ 0 ∧ ∀ v ∈ V, ∑ i, c i * v (x i) = 0 := by
  simp only [isHaarSpace_iff_bijective, not_forall] at hV
  obtain ⟨x, hx, hbij⟩ := hV
  have hinj_iff := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := collocationMap V x) (by rw [hdim, finrank_fin_fun])
  have hinj : ¬Function.Injective (collocationMap V x) := fun h ↦ hbij ⟨h, hinj_iff.1 h⟩
  refine ⟨x, hx, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero] at hinj
    push Not at hinj
    obtain ⟨⟨v, hv⟩, hv0, hne⟩ := hinj
    exact ⟨v, hv, fun h ↦ hne (Subtype.ext h), fun i ↦ by simpa using congrFun hv0 i⟩
  · -- A functional vanishing on the proper subspace of attained values gives the relation.
    obtain ⟨φ, hφ, hle⟩ := (LinearMap.range (collocationMap V x)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.2 fun h ↦ hinj (hinj_iff.2 (LinearMap.range_eq_top.1 h)))
    have hφsum (y : Fin N → ℝ) : φ y = ∑ i, φ (Pi.single i 1) * y i := by
      simp_rw [LinearMap.pi_apply_eq_sum_univ φ y, smul_eq_mul, mul_comm, ← Pi.single_apply,
        Pi.single_comm]
    refine ⟨fun i ↦ φ (Pi.single i 1), fun h0 ↦ hφ (LinearMap.ext fun y ↦ ?_), fun v hv ↦ ?_⟩
    · rw [hφsum, LinearMap.zero_apply]
      exact sum_eq_zero fun i _ ↦ by rw [show φ (Pi.single i 1) = 0 from congrFun h0 i, zero_mul]
    · have h0 := hle (LinearMap.mem_range_self (collocationMap V x) ⟨v, hv⟩)
      rw [LinearMap.mem_ker, hφsum] at h0
      simpa only [collocationMap_apply] using h0

/-- **Failure of uniqueness.** Let `K` be a compact Hausdorff space and `V` an `N`-dimensional
subspace of `C(K, ℝ)` that is not a Haar space of dimension `N`. Then for some `f ∈ C(K, ℝ)` and
some nonzero `v ∈ V`, all the multiples `t • v` with `|t| ≤ 1` are best uniform approximations of
`f` from `V`. -/
theorem exists_forall_norm_sub_smul_eq_infDist_of_not_isHaarSpace [T2Space K]
    [FiniteDimensional ℝ V] (hdim : finrank ℝ V = N) (hV : ¬IsHaarSpace V N) :
    ∃ f : C(K, ℝ), ∃ v ∈ V, v ≠ 0 ∧
      ∀ t : ℝ, |t| ≤ 1 → ‖f - t • v‖ = infDist f (V : Set C(K, ℝ)) := by
  obtain ⟨x, hx, ⟨v₀, hv₀, hne₀, hvx₀⟩, c, hc, hrel⟩ := exists_relation_of_not_isHaarSpace hdim hV
  -- Normalize the element `v₀` of `V` vanishing at the points `x i`.
  set v := ‖v₀‖⁻¹ • v₀
  have hv : v ∈ V := V.smul_mem _ hv₀
  have hvx (i : Fin N) : v (x i) = 0 := by simp [v, hvx₀ i]
  have hv1 (z : K) : |v z| ≤ 1 :=
    (v.abs_apply_le_norm z).trans_eq (by simp [v, norm_smul, hne₀])
  -- Take `f = g (1 - |v|)`, where `|g| ≤ 1` and `g (x i)` is the sign of `c i`.
  obtain ⟨g, hg, hgx⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding
    (⟨fun i ↦ (SignType.sign (c i) : ℝ), continuous_of_discreteTopology⟩ : C(Fin N, ℝ))
    (t := Set.Icc (-1) 1)
    (fun i ↦ by rcases lt_trichotomy (c i) 0 with h | h | h <;> simp [h]) (by simp)
    (continuous_of_discreteTopology.isClosedEmbedding hx)
  replace hgx (i : Fin N) : g (x i) = SignType.sign (c i) := congrFun hgx i
  set f : C(K, ℝ) := g * (1 - |v|)
  have hf (z : K) : f z = g z * (1 - |v z|) := by simp [f, ContinuousMap.abs_apply]
  have hfx (i : Fin N) : c i * f (x i) = |c i| := by simp [hf, hvx, hgx, self_mul_sign]
  have hle (t : ℝ) (ht : |t| ≤ 1) : ‖f - t • v‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun z ↦ ?_
    rw [Real.norm_eq_abs, sub_apply, smul_apply, smul_eq_mul, hf]
    calc |g z * (1 - |v z|) - t * v z| ≤ |g z| * (1 - |v z|) + |t| * |v z| := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (hv1 z))]
      _ ≤ 1 * (1 - |v z|) + 1 * |v z| := by
          gcongr
          · exact sub_nonneg.2 (hv1 z)
          · exact abs_le.2 (hg z)
      _ = 1 := by ring
  -- No element of `V` is closer to `f` than `1`: test the difference against the relation.
  have hge : 1 ≤ infDist f (V : Set C(K, ℝ)) := by
    refine (le_infDist ⟨0, V.zero_mem⟩).2 fun w hw ↦ ?_
    have hpos : 0 < ∑ i, |c i| := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      exact sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i, mem_univ i, abs_pos.2 hi⟩
    refine le_of_mul_le_mul_left ?_ hpos
    calc (∑ i, |c i|) * 1 = ∑ i, c i * (f - w) (x i) := by
          simp only [sub_apply, mul_sub, sum_sub_distrib, hrel w hw, hfx, mul_one, sub_zero]
      _ ≤ ∑ i, |c i| * dist f w := by
          refine sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_
          rw [abs_mul, dist_eq_norm]
          gcongr
          exact (f - w).abs_apply_le_norm _
      _ = _ := (sum_mul ..).symm
  refine ⟨f, v, hv, smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hne₀)) hne₀, fun t ht ↦ ?_⟩
  exact le_antisymm ((hle t ht).trans hge)
    ((infDist_le_dist_of_mem (V.smul_mem t hv)).trans_eq (dist_eq_norm _ _))

/-- **Haar's theorem.** Let `K` be a compact Hausdorff space and `V` an `N`-dimensional subspace of
`C(K, ℝ)`. Every `f ∈ C(K, ℝ)` has exactly one best uniform approximation from `V` if and only if
`V` is a Haar space of dimension `N`. -/
theorem forall_existsUnique_norm_sub_eq_infDist_iff_isHaarSpace [T2Space K]
    [FiniteDimensional ℝ V] (hdim : finrank ℝ V = N) :
    (∀ f : C(K, ℝ), ∃! v : V, ‖f - (v : C(K, ℝ))‖ = infDist f (V : Set C(K, ℝ))) ↔
      IsHaarSpace V N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.existsUnique_norm_sub_eq_infDist hdim.ge⟩
  by_contra hV
  obtain ⟨f, v, hv, hne, hf⟩ := exists_forall_norm_sub_smul_eq_infDist_of_not_isHaarSpace hdim hV
  exact hne (congrArg Subtype.val ((h f).unique (y₁ := ⟨v, hv⟩) (y₂ := 0)
    (by simpa using hf 1 (by simp)) (by simpa using hf 0 (by simp))))

end TauCeti
