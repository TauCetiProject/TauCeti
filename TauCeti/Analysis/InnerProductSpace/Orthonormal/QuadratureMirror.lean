/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Expansion
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Quadrature mirror filters

Let `e : ℤ → E` be an orthonormal family in an inner product space over `𝕜 = ℝ` or `ℂ`, and let
`a : ℤ → 𝕜` be a filter whose even translates `u k = ∑ₙ aₙ e (n + 2k)` are orthonormal, that is,
`∑ₙ conj aₙ aₙ₊₂ₖ = δ_{k,0}`. The *quadrature mirror filter* `n ↦ (-1)ⁿ conj a₁₋ₙ` gives a second
family `v k = ∑ₙ (-1)ⁿ conj a₁₋ₙ e (n + 2k)`. The two families together are orthonormal and have the
same closed span as `e`: the step from `e` to `u` and `v` is a change of orthonormal basis, which
halves the resolution of each channel and loses nothing.

This is the algebra behind the wavelet of an orthonormal multiresolution analysis, where `e` is
the family of translates of the scaling function on the finer level, `u` the one on the coarser
level and `v` the family of wavelets.

## Main results

* `Orthonormal.sumElim_quadratureMirror`: the two channels together are orthonormal.
* `Orthonormal.topologicalClosure_span_sumElim_quadratureMirror`: they have the closed span of `e`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, §2.6.
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {a : ℤ → 𝕜}

/-- Reflecting the index about an odd number changes the sign of `(-1) ^ n`. -/
private theorem neg_one_zpow_reflect (k n : ℤ) :
    (-1 : 𝕜) ^ (1 - 2 * k - n) = -(-1) ^ n := by
  rw [zpow_sub₀ (by simp), zpow_sub₀ (by simp), zpow_mul]
  rcases Int.even_or_odd n with hn | hn <;> simp [hn.neg_one_zpow]

/-- The mirrored filter has the correlations of `a`. -/
private theorem hasSum_mirror_mul_mirror {k l : ℤ} {s : 𝕜}
    (h : HasSum (fun n ↦ conj (a (n - 2 * k)) * a (n - 2 * l)) s) :
    HasSum (fun n : ℤ ↦ conj ((-1) ^ (n - 2 * k) * conj (a (1 - (n - 2 * k)))) *
      ((-1) ^ (n - 2 * l) * conj (a (1 - (n - 2 * l))))) s := by
  refine ((Equiv.subLeft (1 + 2 * k + 2 * l)).hasSum_iff.2 h).congr_fun fun n ↦ ?_
  have h2 (m : ℤ) : ((-1 : 𝕜) ^ (n - 2 * m)) = (-1) ^ n := by
    rw [zpow_sub₀ (by simp), zpow_mul]; simp
  have h3 : ((-1 : 𝕜) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_zpow]; simp
  simp only [Function.comp_apply, Equiv.subLeft_apply, h2, map_mul, map_zpow₀, map_neg, map_one,
    RCLike.conj_conj]
  rw [show 1 + 2 * k + 2 * l - n - 2 * k = 1 - (n - 2 * l) by ring,
    show 1 + 2 * k + 2 * l - n - 2 * l = 1 - (n - 2 * k) by ring]
  linear_combination (conj (a (1 - (n - 2 * l))) * a (1 - (n - 2 * k))) * h3

/-- The even shifts of `a` and of the mirrored filter are orthogonal: the reflection
`n ↦ 1 + 2k + 2l - n` changes the sign of the terms. -/
private theorem eq_zero_of_hasSum_mul_mirror {k l : ℤ} {s : 𝕜}
    (h : HasSum (fun n : ℤ ↦
      conj (a (n - 2 * k)) * ((-1) ^ (n - 2 * l) * conj (a (1 - (n - 2 * l))))) s) :
    s = 0 := by
  have h' := ((Equiv.subLeft (1 + 2 * k + 2 * l)).hasSum_iff.2 h).neg
  refine self_eq_neg.1 (h.unique (h'.congr_fun fun n ↦ ?_))
  simp only [Function.comp_apply, Equiv.subLeft_apply]
  rw [show 1 + 2 * k + 2 * l - n - 2 * k = 1 - (n - 2 * l) by ring,
    show 1 + 2 * k + 2 * l - n - 2 * l = 1 - 2 * (l - k) - (n - 2 * l) by ring,
    neg_one_zpow_reflect, show 1 - (1 - 2 * (l - k) - (n - 2 * l)) = n - 2 * k by ring]
  ring

/-- The entries of `a` and of the mirrored filter at the indices of the parity of `m` are, up to
sign and conjugation, all the entries of `a`, each once. -/
private theorem hasSum_sumElim_mirror {s : ℝ} (h : HasSum (fun n ↦ ‖a n‖ ^ 2) s) (m : ℤ) :
    HasSum (Sum.elim (fun k : ℤ ↦ ‖a (m - 2 * k)‖ ^ 2)
      (fun k : ℤ ↦ ‖(-1) ^ (m - 2 * k) * conj (a (1 - (m - 2 * k)))‖ ^ 2)) s := by
  have hbij : Function.Bijective
      (Sum.elim (fun k ↦ m - 2 * k) (fun k ↦ 1 - (m - 2 * k)) : ℤ ⊕ ℤ → ℤ) := by
    constructor
    · rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij <;>
        grind
    · intro n
      rcases Int.even_or_odd' (m - n) with ⟨k, hk | hk⟩
      · exact ⟨.inl k, by simp only [Sum.elim_inl]; omega⟩
      · exact ⟨.inr (m - k - 1), by simp only [Sum.elim_inr]; omega⟩
  refine ((Equiv.ofBijective _ hbij).hasSum_iff.2 h).congr_fun ?_
  rintro (k | k) <;> simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {e u v : ℤ → E}

/-- Reindexing of an expansion along the translates `e (n + 2k)` by the index of `e`. -/
private theorem hasSum_shift {k : ℤ} {b : ℤ → 𝕜} {x : E}
    (h : HasSum (fun n ↦ b n • e (n + 2 * k)) x) : HasSum (fun n ↦ b (n - 2 * k) • e n) x :=
  ((Equiv.subRight (2 * k)).hasSum_iff.2 h).congr_fun fun n ↦ by simp

/-- **Orthonormality of a two-channel filter bank.** Let `e` be an orthonormal family indexed by
`ℤ`, and let the vectors `u k = ∑ₙ aₙ e (n + 2k)` be orthonormal. Then the `u k` together with the
vectors `v k = ∑ₙ (-1)ⁿ conj a₁₋ₙ e (n + 2k)` of the quadrature mirror filter are orthonormal. -/
theorem _root_.Orthonormal.sumElim_quadratureMirror (he : Orthonormal 𝕜 e) (hu : Orthonormal 𝕜 u)
    (hau : ∀ k, HasSum (fun n ↦ a n • e (n + 2 * k)) (u k))
    (hav : ∀ k, HasSum (fun n : ℤ ↦ ((-1) ^ n * conj (a (1 - n))) • e (n + 2 * k)) (v k)) :
    Orthonormal 𝕜 (Sum.elim u v) := by
  have hau k := hasSum_shift (hau k)
  have hav k := hasSum_shift (b := fun n ↦ (-1) ^ n * conj (a (1 - n))) (hav k)
  refine orthonormal_sumElim_iff.2 ⟨hu, orthonormal_iff_ite.2 fun k l ↦ ?_, fun k l ↦ ?_⟩
  · rw [← orthonormal_iff_ite.1 hu k l]
    exact (he.hasSum_conj_mul_of_hasSum (hav k) (hav l)).unique
      (hasSum_mirror_mul_mirror (he.hasSum_conj_mul_of_hasSum (hau k) (hau l)))
  · exact eq_zero_of_hasSum_mul_mirror (he.hasSum_conj_mul_of_hasSum (hau k) (hav l))

/-- **Perfect reconstruction of a two-channel filter bank.** Let `e` be an orthonormal family
indexed by `ℤ`, and let the vectors `u k = ∑ₙ aₙ e (n + 2k)` be orthonormal. Then the `u k`
together with the vectors `v k = ∑ₙ (-1)ⁿ conj a₁₋ₙ e (n + 2k)` of the quadrature mirror filter have
the same closed span as `e`. -/
theorem _root_.Orthonormal.topologicalClosure_span_sumElim_quadratureMirror
    (he : Orthonormal 𝕜 e) (hu : Orthonormal 𝕜 u)
    (hau : ∀ k, HasSum (fun n ↦ a n • e (n + 2 * k)) (u k))
    (hav : ∀ k, HasSum (fun n : ℤ ↦ ((-1) ^ n * conj (a (1 - n))) • e (n + 2 * k)) (v k)) :
    (Submodule.span 𝕜 (Set.range (Sum.elim u v))).topologicalClosure =
      (Submodule.span 𝕜 (Set.range e)).topologicalClosure := by
  have huv := he.sumElim_quadratureMirror hu hau hav
  have ha : HasSum (fun n ↦ ‖a n‖ ^ 2) 1 := by
    have := he.hasSum_conj_mul_of_hasSum (hasSum_shift (hau 0)) (hasSum_shift (hau 0))
    simp only [RCLike.conj_mul, inner_self_eq_norm_sq_to_K, hu.norm_eq_one] at this
    norm_cast at this
    simpa using this
  apply le_antisymm <;> refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
  · have hmem {b : ℤ → 𝕜} {k : ℤ} {x : E} (h : HasSum (fun n ↦ b n • e (n + 2 * k)) x) :
        x ∈ (Submodule.span 𝕜 (Set.range e)).topologicalClosure :=
      h.mem (Submodule.isClosed_topologicalClosure _) fun n ↦
        Submodule.le_topologicalClosure _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    rintro _ ⟨k | k, rfl⟩
    exacts [hmem (hau k), hmem (hav k)]
  · rintro _ ⟨m, rfl⟩
    -- The squared coordinates of `e m` along the two families are those of `a`, each once.
    refine huv.hasSum_inner_smul_iff_mem_topologicalClosure.1
      (huv.hasSum_inner_smul_iff_hasSum_norm_sq.2 ?_)
    rw [he.norm_eq_one, one_pow]
    refine (hasSum_sumElim_mirror ha m).congr_fun ?_
    rintro (k | k)
    · rw [Sum.elim_inl, Sum.elim_inl, norm_inner_symm, he.inner_eq_of_hasSum (hasSum_shift (hau k))]
    · rw [Sum.elim_inr, Sum.elim_inr, norm_inner_symm, he.inner_eq_of_hasSum
        (hasSum_shift (b := fun n ↦ (-1) ^ n * conj (a (1 - n))) (hav k))]

end TauCeti
