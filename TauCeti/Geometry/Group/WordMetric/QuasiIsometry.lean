/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Quasiconvex.Basic
public import TauCeti.Geometry.Group.WordMetric.Space
public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.List
import TauCeti.Analysis.Polynomial.Exp.Growth
import TauCeti.Geometry.Group.WordMetric.Coarse

/-!
# Quasi-isometries of word metrics

The word metrics of two finite generating families of one group are bi-Lipschitz equivalent, so the
identity is a quasi-isometry between them, without additive error. More generally, a homomorphism
between groups with finite generating families is a quasi-isometry of the word metrics if its kernel
is finite and its image has finite index. If the image is only quasiconvex, the homomorphism is a
quasi-isometric embedding.

Finiteness of the kernel alone is not enough. If conjugation by an element `t` raises `a` to a power
`a ^ m` with `|m| ≥ 2`, then the length of `a ^ m ^ k` grows at most linearly in `k`, so
`n ↦ a ^ n` is not a quasi-isometric embedding of `ℤ`, even when `a` has infinite order.

## Main statements

* `Group.Generators.quasiIsometryWith_toWithWordMetric_symm_trans_toWithWordMetric`: change of
  finite generating families is a quasi-isometry, with explicit constants.
* `Group.Generators.not_quasiIsometric_ofSet_univ`: for an infinite group, the family of all
  elements gives a word metric not quasi-isometric to that of a finite family.
* `Group.Generators.wordLength_le_mul_wordLength_map_add_one`: if the image of a homomorphism is
  quasiconvex and only short elements have short images, then the length of an element is bounded by
  an affine function of the length of its image.
* `Group.Generators.exists_quasiIsometricEmbeddingWith_map`: homomorphisms with finite kernel and
  quasiconvex image are quasi-isometric embeddings.
* `Group.Generators.exists_quasiIsometryWith_map`: homomorphisms with finite kernel and image of
  finite index are quasi-isometries.
* `Group.Generators.not_quasiIsometricEmbeddingWith_zpow`: if `a` is conjugate to `a ^ m` with
  `m ≠ ±1`, then `n ↦ a ^ n` is not a quasi-isometric embedding of `ℤ`.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §7.9 and Exercise 7.83.
-/

public section

open Metric

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι)

/-- **Change of generators is a quasi-isometry.** For finite generating families `P` and `Q` of a
group, the identity is a quasi-isometry from the word metric of `P` to that of `Q`, without additive
error. The multiplicative constant is the largest of `1`, the `Q`-lengths of the elements of `P` and
the `P`-lengths of the elements of `Q`. -/
@[to_additive /-- **Change of generators is a quasi-isometry.** For finite generating families `P`
and `Q` of an additive group, the identity is a quasi-isometry from the word metric of `P` to that
of `Q`, without additive error. The multiplicative constant is the largest of `1`, the `Q`-lengths
of the elements of `P` and the `P`-lengths of the elements of `Q`. -/]
theorem quasiIsometryWith_toWithWordMetric_symm_trans_toWithWordMetric [Finite ι] [Finite κ]
    (Q : Generators G κ) :
    QuasiIsometryWith
      (max (max 1 (⨆ i, Q.wordLength (P.val i) : ℕ)) (⨆ i, P.wordLength (Q.val i) : ℕ)) 0
      (P.toWithWordMetric.symm.trans Q.toWithWordMetric) := by
  have hlip := P.lipschitzWith_toWithWordMetric_symm_trans_toWithWordMetric Q
  have hanti := P.antilipschitzWith_toWithWordMetric_symm_trans_toWithWordMetric Q
  simpa only [mul_zero, add_zero, NNReal.coe_natCast] using
    (hlip.quasiIsometricEmbeddingWith hanti).quasiIsometryWith le_rfl fun y ↦
      (MulEquiv.surjective _ y).imp fun x hx ↦ (dist_eq_zero.2 hx).le

/-- The word metrics of two finite generating families of a group are quasi-isometric. -/
@[to_additive /-- The word metrics of two finite generating families of an additive group are
quasi-isometric. -/]
theorem quasiIsometric_withWordMetric [Finite ι] [Finite κ] (Q : Generators G κ) :
    Metric.QuasiIsometric P.WithWordMetric Q.WithWordMetric :=
  (P.quasiIsometryWith_toWithWordMetric_symm_trans_toWithWordMetric Q).quasiIsometric

/-- For an infinite group, the word metric of the family of all elements is not quasi-isometric to
that of a finite generating family. -/
@[to_additive /-- For an infinite additive group, the word metric of the family of all elements is
not quasi-isometric to that of a finite generating family. -/]
theorem not_quasiIsometric_ofSet_univ [Infinite G] [Finite ι] :
    ¬ Metric.QuasiIsometric (ofSet (Subgroup.closure_univ (G := G))).WithWordMetric
      P.WithWordMetric := by
  intro h
  have : BoundedSpace (ofSet (Subgroup.closure_univ (G := G))).WithWordMetric :=
    boundedSpace_iff.2 ⟨1, fun x y ↦ by
      rw [dist_eq_wordLength]
      exact_mod_cast wordLength_ofSet_univ_le_one _⟩
  exact not_finite_iff_infinite.2 ‹_›
    (P.boundedSpace_withWordMetric_iff.1 (h.boundedSpace_iff.1 this))

/-- **Lower bound for the lengths of images.** Suppose that the image of `f` is `K`-quasiconvex, and
that the elements whose images have length at most `2 * K + 1` have length at most `M`. Then
`P.wordLength g ≤ M * (Q.wordLength (f g) + 1)` for every `g`. The generating families may be
infinite. -/
@[to_additive wordLength_le_mul_wordLength_map_add_one /-- **Lower bound for the lengths of
images.** Suppose that the image of `f` is `K`-quasiconvex, and that the elements whose images have
length at most `2 * K + 1` have length at most `M`. Then
`P.wordLength g ≤ M * (Q.wordLength (f g) + 1)` for every `g`. The generating families may be
infinite. -/]
theorem wordLength_le_mul_wordLength_map_add_one (Q : Generators H κ) (f : G →* H) {K : ℝ} {M : ℕ}
    (hf : Q.IsQuasiconvex f.range K)
    (hM : ∀ g, (Q.wordLength (f g) : ℝ) ≤ 2 * K + 1 → P.wordLength g ≤ M) (g : G) :
    P.wordLength g ≤ M * (Q.wordLength (f g) + 1) := by
  -- Write `f g` as a short product of images of short elements.
  obtain ⟨l, hl, hprod, hlen⟩ := hf.exists_prod_eq (f.mem_range.2 ⟨g, rfl⟩)
  obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map f) := by
    rw [Set.range_list_map]
    exact fun x hx ↦ f.mem_range.1 (hl x hx).1
  rw [← map_list_prod] at hprod
  rw [List.length_map] at hlen
  have h₁ := P.wordLength_prod_le fun x hx ↦ hM x (hl _ (List.mem_map_of_mem hx)).2
  have h₂ : P.wordLength (l.prod⁻¹ * g) ≤ M := hM _ (by
    rw [map_mul, map_inv, hprod, inv_mul_cancel, wordLength_one, Nat.cast_zero]
    linarith [hf.nonneg])
  calc P.wordLength g = P.wordLength (l.prod * (l.prod⁻¹ * g)) := by rw [mul_inv_cancel_left]
    _ ≤ M * l.length + M := (P.wordLength_mul_le _ _).trans (add_le_add h₁ h₂)
    _ ≤ M * (Q.wordLength (f g) + 1) := by rw [mul_add_one]; gcongr

/-- **Homomorphisms with finite kernel and quasiconvex image are quasi-isometric embeddings** for
the word metrics of finite generating families. -/
@[to_additive /-- **Additive homomorphisms with finite kernel and quasiconvex image are
quasi-isometric embeddings** for the word metrics of finite generating families. -/]
theorem exists_quasiIsometricEmbeddingWith_map [Finite ι] [Finite κ] (Q : Generators H κ)
    {f : G →* H} (hker : Finite f.ker) {K : ℝ} (hf : Q.IsQuasiconvex f.range K) :
    ∃ L C, QuasiIsometricEmbeddingWith L C (Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) := by
  -- Elements with short images are short.
  obtain ⟨R, hR⟩ := ((P.isCoarseEmbedding_map_iff Q f).1 (P.isCoarseEmbedding_map Q hker)).2
    (2 * K + 1)
  have hlip := (P.lipschitzWith_map Q f
    (Finite.le_ciSup fun i ↦ Q.wordLength (f (P.val i)))).coarseLipschitzWith
  refine ⟨_, _, (hlip.weaken (le_max_left _ (⌊R⌋₊ : ℝ)) zero_le_one).quasiIsometricEmbeddingWith
    fun x y ↦ ?_⟩
  have h := P.wordLength_le_mul_wordLength_map_add_one Q f hf (fun g hg ↦ Nat.le_floor (hR g hg))
    ((P.toWithWordMetric.symm x)⁻¹ * P.toWithWordMetric.symm y)
  rw [map_mul, map_inv] at h
  simp only [Function.comp_apply, P.dist_eq_wordLength x y, Q.dist_toWithWordMetric]
  calc _ ≤ (⌊R⌋₊ : ℝ) * (Q.wordLength ((f (P.toWithWordMetric.symm x))⁻¹ *
        f (P.toWithWordMetric.symm y)) + 1) := by exact_mod_cast h
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Homomorphisms with finite kernel and image of finite index are quasi-isometries** of the word
metrics of finite generating families. -/
@[to_additive /-- **Additive homomorphisms with finite kernel and image of finite index are
quasi-isometries** of the word metrics of finite generating families. -/]
theorem exists_quasiIsometryWith_map [Finite ι] [Finite κ] (Q : Generators H κ) {f : G →* H}
    (hker : Finite f.ker) [f.range.FiniteIndex] :
    ∃ L C, QuasiIsometryWith L C (Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) := by
  obtain ⟨L, C, hemb⟩ := P.exists_quasiIsometricEmbeddingWith_map Q hker
    isQuasiconvex_of_finiteIndex
  -- Every element of `H` lies near the image.
  obtain ⟨D, hD⟩ := (P.isCoarseEquivalence_map Q hker).exists_dist_le
  exact ⟨_, _, hemb.quasiIsometryWith (dist_nonneg.trans (hD 1).choose_spec) hD⟩

/-- If `t * a * t⁻¹ = a ^ m` with `m ≠ ±1`, then `n ↦ a ^ n` is not a quasi-isometric embedding of
`ℤ` into any word metric of the group. The generating family may be infinite, and `a` may have
finite order. -/
theorem not_quasiIsometricEmbeddingWith_zpow {a t : G} {m : ℤ} (hm : m.natAbs ≠ 1)
    (h : t * a * t⁻¹ = a ^ m) (L C : ℝ) :
    ¬ QuasiIsometricEmbeddingWith L C fun n : ℤ ↦ P.toWithWordMetric (a ^ n) := by
  -- For `m = 0` the element `a` is trivial, and `m` may be replaced by `2`.
  wlog hm' : 2 ≤ m.natAbs generalizing m
  · obtain rfl : m = 0 := by omega
    obtain rfl : a = 1 := by simpa [mul_inv_eq_one] using h
    exact this (m := 2) (by decide) (by simp) le_rfl
  intro hf
  have hL : 0 < L := zero_lt_one.trans_le hf.one_le
  -- The embedding bounds `|m| ^ k` by a linear function of `k`, but `|m| ^ k` grows faster.
  obtain ⟨A, hA⟩ := exists_nat_ge (L * (2 * P.wordLength t))
  obtain ⟨B, hB⟩ := exists_nat_ge (L * (P.wordLength a + C))
  obtain ⟨k, -, hk⟩ := Nat.exists_mul_add_lt_pow_sub_one hm' A B
  have hk' : (A : ℝ) * k + B < |(m : ℝ)| ^ k := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hk.trans_le (Nat.sub_le _ _)
  have h₁ := hf.dist_le_mul 0 (m ^ k)
  have h₂ : (P.wordLength (a ^ m ^ k) : ℝ) ≤ 2 * k * P.wordLength t + P.wordLength a := by
    exact_mod_cast P.wordLength_zpow_pow_le_of_conj_eq_zpow h k
  simp only [Int.dist_eq, P.dist_toWithWordMetric, Int.cast_zero, zero_sub, abs_neg, Int.cast_pow,
    abs_pow, zpow_zero, inv_one, one_mul] at h₁
  linarith [mul_le_mul_of_nonneg_left h₂ hL.le, mul_le_mul_of_nonneg_right hA k.cast_nonneg]

end Group.Generators
