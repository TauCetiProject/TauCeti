/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
public import TauCeti.RingTheory.Norm.Units
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Complex
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Local norms at the infinite places

Let `L / K` be an extension of fields and let `w` be an infinite place of `L` lying over the
infinite place `v` of `K`. Through the extension embeddings `K_v → ℂ` and `L_w → ℂ`, the norm
`N_{L_w/K_v}` of the completed extension is one of three explicit maps.

* If `w` is unramified over `v`, then `L_w = K_v` and the norm is the inverse of the completion
  map. Read in `ℂ`, it is the identity when `w.embedding` extends `v.embedding`, and complex
  conjugation when the conjugate of `w.embedding` extends it.
* If `w` is ramified over `v`, so that `w` is complex and `v` is real, then the norm is
  `z ↦ |z|²`, and the norm group `N_{L_w/K_v}(L_wˣ)` consists of the positive elements.

At a complex place every unit is moreover an `n`-th power for every `n ≠ 0`. Hence it is a norm from
`K_w ⊗[K] L` for every nonzero finite `K`-algebra `L`, as is every positive unit at a real place.

These formulas compute the archimedean components of the norm map of ideles. The norm preserves
the normalized absolute value: at a complex place over a real place the source uses the square
of the ordinary absolute value, exactly as the norm does.

## Main results

* `NumberField.InfinitePlace.Completion.exists_algebraMap_eq_and_norm_eq`: at an unramified
  place, every element of `L_w` comes from an element of `K_v`, which is its norm.
* `NumberField.InfinitePlace.completionNormalizedAbsValue_norm`: the norm preserves normalized
  absolute values at infinite places.
* `NumberField.InfinitePlace.Completion.extensionEmbedding_norm_of_isUnramified`: at an
  unramified place, the norm is the identity in `ℂ`.
* `NumberField.InfinitePlace.Completion.extensionEmbedding_norm_of_isUnramified_conjugate`: the
  same, when the conjugate of `w.embedding` extends `v.embedding`; the norm is then complex
  conjugation.
* `NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_norm_of_isReal`: at a real
  place over a real place, the norm is the identity of `ℝ`.
* `NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_norm_of_isRamified`: at a
  complex place over a real place, the norm is `Complex.normSq`.
* `NumberField.InfinitePlace.Completion.mem_normGroup_iff_of_isRamified`: at a complex place over
  a real place, the norms are the positive elements.
* `NumberField.InfinitePlace.Completion.mem_range_powMonoidHom`: a unit of an archimedean
  completion that is positive at a real place is an `n`-th power.
* `TauCeti.mem_normGroup_completion_of_pos`: at an infinite place every unit that is positive
  when the place is real is a local norm, for every nonzero finite algebra `L/K`.
* `TauCeti.mem_normGroup_completion_of_isComplex`: at a complex place every unit is a local
  norm, for every nonzero finite algebra `L/K`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §8.
-/

public section

open NumberField NumberField.ComplexEmbedding ComplexConjugate
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace NumberField.InfinitePlace.Completion

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : InfinitePlace K}
  {w : InfinitePlace L} [w.LiesOver v]

/-- **The local norm inverts the completion map at an unramified infinite place.** If `w` is
unramified over `K`, every `y` in `L_w` is the image of an element `a` of `K_v`, and the norm
`N_{L_w/K_v}(y)` is `a`. -/
theorem exists_algebraMap_eq_and_norm_eq (h : w.IsUnramified K) (y : w.Completion) :
    ∃ a : v.Completion, algebraMap v.Completion w.Completion a = y ∧
      Algebra.norm v.Completion y = a := by
  obtain ⟨a, rfl⟩ :=
    (Module.Free.bijective_algebraMap_of_finrank_eq_one (h.finrank_eq_one v)).2 y
  exact ⟨a, rfl, by rw [Algebra.norm_algebraMap, h.finrank_eq_one v, pow_one]⟩

/-- **The local norm at an unramified infinite place.** If `w.embedding` extends `v.embedding`,
the norm `N_{L_w/K_v}` is the identity when read in `ℂ` through the extension embeddings. -/
theorem extensionEmbedding_norm_of_isUnramified (h : w.IsUnramified K)
    [ComplexEmbedding.LiesOver w.embedding v.embedding] (y : w.Completion) :
    extensionEmbedding v (Algebra.norm v.Completion y) = extensionEmbedding w y := by
  obtain ⟨a, rfl, ha⟩ := exists_algebraMap_eq_and_norm_eq (v := v) h y
  have := liesOver_extensionEmbedding w v
  rw [ha, liesOver_extensionEmbedding_apply]

/-- **The local norm at an unramified infinite place, conjugate case.** If the conjugate of
`w.embedding` extends `v.embedding`, the norm `N_{L_w/K_v}` is complex conjugation when read in
`ℂ` through the extension embeddings. -/
theorem extensionEmbedding_norm_of_isUnramified_conjugate (h : w.IsUnramified K)
    [ComplexEmbedding.LiesOver (conjugate w.embedding) v.embedding] (y : w.Completion) :
    extensionEmbedding v (Algebra.norm v.Completion y) = conj (extensionEmbedding w y) := by
  obtain ⟨a, rfl, ha⟩ := exists_algebraMap_eq_and_norm_eq (v := v) h y
  have := liesOver_conjugate_extensionEmbedding w v
  rw [ha, ← conjugate_coe_eq, liesOver_extensionEmbedding_apply]

/-- **The local norm at a real place over a real place** is the identity of `ℝ`, read through
the real extension embeddings. -/
theorem extensionEmbeddingOfIsReal_norm_of_isReal (hv : v.IsReal) (hw : w.IsReal)
    (y : w.Completion) :
    extensionEmbeddingOfIsReal hv (Algebra.norm v.Completion y) =
      extensionEmbeddingOfIsReal hw y := by
  have := LiesOver.embedding_liesOver_of_isReal w hv
  exact_mod_cast (extensionEmbeddingOfIsReal_apply hv _).trans
    ((extensionEmbedding_norm_of_isUnramified (hw.isUnramified (k := K)) y).trans
      (extensionEmbeddingOfIsReal_apply hw y).symm)

/-- **The local norm at a complex place over a real place** is `z ↦ |z|²`, read through the
extension embeddings `K_v → ℝ` and `L_w → ℂ`. -/
theorem extensionEmbeddingOfIsReal_norm_of_isRamified (h : w.IsRamified K) (hv : v.IsReal)
    (y : w.Completion) :
    extensionEmbeddingOfIsReal hv (Algebra.norm v.Completion y) =
      Complex.normSq (extensionEmbedding w y) := by
  have := LiesOver.extensionEmbedding_liesOver_of_isReal w hv
  rw [Algebra.norm_eq_of_equiv_equiv (ringEquivRealOfIsReal hv)
      (ringEquivComplexOfIsComplex h.isComplex) (by ext; simp) y,
    ← ringEquivRealOfIsReal_apply, RingEquiv.apply_symm_apply, ringEquivComplexOfIsComplex_apply,
    Algebra.norm_complex_apply]

/-- **The norm group at a complex place over a real place** consists of the positive elements:
read in `ℝ` and `ℂ`, the norm `N_{L_w/K_v}` is `z ↦ |z|²`. -/
theorem mem_normGroup_iff_of_isRamified (h : w.IsRamified K) (hv : v.IsReal)
    {x : v.Completionˣ} :
    x ∈ TauCeti.normGroup v.Completion w.Completion ↔
      0 < extensionEmbeddingOfIsReal hv (x : v.Completion) := by
  rw [TauCeti.mem_normGroup_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hy, extensionEmbeddingOfIsReal_norm_of_isRamified h hv]
    exact Complex.normSq_pos.2 ((map_ne_zero _).2 y.ne_zero)
  · -- a positive real number is `|√x|²`
    obtain ⟨z, hz⟩ := surjective_extensionEmbedding_of_isComplex h.isComplex
      (√(extensionEmbeddingOfIsReal hv (x : v.Completion)) : ℂ)
    refine TauCeti.mem_normGroup_iff.1 (TauCeti.mem_normGroup_of_norm_eq (x := z)
      ((extensionEmbeddingOfIsReal hv).injective ?_))
    rw [extensionEmbeddingOfIsReal_norm_of_isRamified h hv, hz,
      Complex.normSq_ofReal, Real.mul_self_sqrt hx.le]

end NumberField.InfinitePlace.Completion

namespace NumberField.InfinitePlace

open Completion

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The local field norm preserves the normalized absolute value, including the squared
normalization at complex places. -/
@[simp↓]
theorem completionNormalizedAbsValue_norm (v : InfinitePlace K) (w : InfinitePlace L)
    [w.LiesOver v] (x : w.Completion) :
    completionNormalizedAbsValue v (Algebra.norm v.Completion x) =
      completionNormalizedAbsValue w x := by
  by_cases hw : w.IsUnramified K
  · obtain ⟨a, rfl, ha⟩ := exists_algebraMap_eq_and_norm_eq (v := v) hw x
    rw [ha, AbsoluteValue.Completion.algebraMap_apply_of_liesOver]
    simpa only [hw.finrank_eq_one v, pow_one] using
      (completionNormalizedAbsValue_completionMap (w := w) a).symm
  · have hr : w.IsRamified K := hw
    have hv' : v.IsReal := (LiesOver.comap_eq w v) ▸ hr.isReal
    rw [completionNormalizedAbsValue_of_isReal v hv',
      completionNormalizedAbsValue_of_isComplex w hr.isComplex,
      ← (isometry_extensionEmbeddingOfIsReal hv').norm_map_of_map_zero (map_zero _),
      extensionEmbeddingOfIsReal_norm_of_isRamified hr hv',
      Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
      (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]

end NumberField.InfinitePlace

/-! ### `n`-th powers at an infinite place -/

namespace NumberField.InfinitePlace.Completion

variable {K : Type*} [Field K] {w : InfinitePlace K}

/-- **Units of an archimedean completion that are positive at a real place are `n`-th powers.**
At a real place this is the existence of real `n`-th roots of positive numbers; at a complex place
every unit is an `n`-th power. -/
theorem mem_range_powMonoidHom {n : ℕ} (hn : n ≠ 0) (y : w.Completionˣ)
    (hy : ∀ hw : w.IsReal, 0 < extensionEmbeddingOfIsReal hw y) :
    y ∈ (powMonoidHom n : w.Completionˣ →* w.Completionˣ).range := by
  by_cases hw : w.IsReal
  · let e := ringEquivRealOfIsReal hw
    have hpos : 0 < e y := by simpa [e] using hy hw
    obtain ⟨r, hr⟩ := IsRealClosed.exists_eq_pow_of_nonneg hpos.le hn
    have ht0 : e.symm r ≠ 0 :=
      (map_ne_zero e.symm).2 fun h ↦ hpos.ne' (by rw [hr, h, zero_pow hn])
    refine ⟨Units.mk0 _ ht0, Units.ext ?_⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← hr,
      RingEquiv.symm_apply_apply]
  · let e := ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e y) (Nat.pos_of_ne_zero hn)
    have hz0 : e.symm z ≠ 0 := by
      refine (map_ne_zero e.symm).2 fun h ↦ ?_
      rw [h, zero_pow hn] at hz
      exact (map_ne_zero e).2 y.ne_zero hz.symm
    refine ⟨Units.mk0 _ hz0, Units.ext ?_⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hz,
      RingEquiv.symm_apply_apply]

end NumberField.InfinitePlace.Completion

/-! ### Norms from the algebra `K_w ⊗[K] L` -/

namespace TauCeti

open NumberField.InfinitePlace
open scoped TensorProduct

variable {K : Type*} [Field K] (L : Type*) [Ring L] [Nontrivial L] [Algebra K L] [Module.Finite K L]

/-- **Positive units are local norms at an infinite place.** For a nonzero finite `L/K` and an
infinite place `w` of `K`, a unit `a` of `K_w` that is positive under `K_w ≅ ℝ` when `w` is real is
the norm of a unit of the algebra `K_w ⊗[K] L`: it is an `[L : K]`-th power, and the
`[L : K]`-th power of `b ∈ K_wˣ` is the norm of `b ⊗ 1`. At a complex place the hypothesis is
empty. -/
theorem mem_normGroup_completion_of_pos {w : InfinitePlace K} (a : w.Completionˣ)
    (ha : ∀ hw : w.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hw a) :
    a ∈ normGroup w.Completion (w.Completion ⊗[K] L) :=
  range_powMonoidHom_le_normGroup_baseChange K L w.Completion <|
    Completion.mem_range_powMonoidHom Module.finrank_pos.ne' a ha

/-- **Every unit is a local norm at a complex place.** At a complex place `w` of `K` every unit of
`K_w ≅ ℂ` is the norm of a unit of `K_w ⊗[K] L`, for `L/K` nonzero finite: it is an `[L : K]`-th
power, and the `[L : K]`-th power of `b ∈ K_wˣ` is the norm of `b ⊗ 1`. -/
theorem mem_normGroup_completion_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex)
    (a : w.Completionˣ) :
    a ∈ normGroup w.Completion (w.Completion ⊗[K] L) :=
  mem_normGroup_completion_of_pos L a fun hr ↦ (not_isReal_iff_isComplex.mpr hw hr).elim

end TauCeti
