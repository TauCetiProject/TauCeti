/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# Wielandt's minimax principle

Let `T` be a symmetric operator on an inner product space of finite dimension `n`, with
eigenvalues `λ₀ ≥ ⋯ ≥ λ_{n-1}`, and let `i₀ < ⋯ < i_{k-1}` be indices in `Fin n`. Wielandt's
minimax principle states that `∑ⱼ λ_{iⱼ}` is the maximum, over increasing flags `M` with
`dim Mⱼ = iⱼ + 1`, of the minimum of `∑ⱼ re ⟪T xⱼ, xⱼ⟫` over orthonormal families with
`xⱼ ∈ Mⱼ`.

The proof rests on a lemma about flags of complementary dimensions: an increasing flag `V` with
`dim Vⱼ = iⱼ + 1` and a decreasing flag `W` with `dim Wⱼ = n - iⱼ` carry orthonormal families
`vⱼ ∈ Vⱼ` and `wⱼ ∈ Wⱼ` with the same span. We prove it in a subspace form: a `k`-dimensional
subspace `U` meets `Vⱼ` in dimension at least `j + 1` and `Wⱼ` in dimension at least `k - j`
(`TauCeti.exists_submodule_finrank_inf_ge`), and orthonormal families are then chosen inside `U`,
one vector at a time (`TauCeti.exists_orthonormal_mem_span_eq`). Two orthonormal families with
the same span give the same sum `∑ ⟪T x, x⟫` (`Orthonormal.sum_inner_apply_self_eq_of_span_eq`),
which transfers the eigenvalue bounds from one family to the other.

## Main statements

* `TauCeti.exists_orthonormal_span_eq`: the flag lemma.
* `LinearMap.IsSymmetric.wielandt_minimax`: Wielandt's minimax principle. The eigenvector flag
  attains the value, and every flag carries an orthonormal family at which the sum is at most
  the value.

## References

* R. Bhatia, *Matrix Analysis*, Springer GTM 169 (1997), Thm III.3.2, p. 66, and
  Thm III.3.5, p. 67.
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace TauCeti

section Orthonormal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Flags of complementary dimensions.** If `V` is an increasing flag with
`dim V j = i j + 1` and `W` a decreasing flag with `dim W j = n - i j`, there are orthonormal
families `v j ∈ V j` and `w j ∈ W j` spanning the same subspace. -/
theorem exists_orthonormal_span_eq {n k : ℕ} (hn : finrank 𝕜 E = n) {i : Fin k → Fin n}
    (hi : StrictMono i) {V W : Fin k → Submodule 𝕜 E} (hV : Monotone V) (hW : Antitone W)
    (hVd : ∀ j, finrank 𝕜 (V j) = i j + 1) (hWd : ∀ j, finrank 𝕜 (W j) = n - i j) :
    ∃ v w : Fin k → E, Orthonormal 𝕜 v ∧ Orthonormal 𝕜 w ∧ (∀ j, v j ∈ V j) ∧
      (∀ j, w j ∈ W j) ∧ Submodule.span 𝕜 (Set.range v) = Submodule.span 𝕜 (Set.range w) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨Fin.elim0, Fin.elim0, by simp [Orthonormal], by simp [Orthonormal],
      fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩
  have : FiniteDimensional 𝕜 E :=
    Module.finite_of_finrank_pos (hn ▸ Nat.zero_lt_of_lt (i ⟨0, hk⟩).isLt)
  obtain ⟨U, _, hU, -, hUVW⟩ := exists_submodule_finrank_inf_ge hV hW fun j l hjl ↦ by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V l) (W j)
    have h2 := (V l ⊔ W j).finrank_le
    have h3 := hVd l
    have h4 := hWd j
    -- `i` is strictly increasing, so `l - j ≤ i l - i j`.
    have h5 : (Finset.Icc j l).card ≤ (Finset.Icc (i j) (i l)).card :=
      Finset.card_le_card_of_injOn i (by
        intro x hx
        simp only [Finset.coe_Icc, Set.mem_Icc] at hx ⊢
        exact ⟨hi.monotone hx.1, hi.monotone hx.2⟩) hi.injective.injOn
    have h6 := (i j).isLt
    rw [Fin.card_Icc, Fin.card_Icc] at h5
    omega
  obtain ⟨v, hv, hvV, hvU⟩ := exists_orthonormal_mem_span_eq hU hV fun j ↦ (hUVW j).1
  obtain ⟨w, hw, hwW, hwU⟩ := exists_orthonormal_mem_span_eq hU (X := W ∘ Fin.rev)
    (hW.comp Fin.rev_anti) fun j ↦ by
      have := (hUVW (Fin.rev j)).2
      simp only [Fin.val_rev, Function.comp_apply] at this ⊢
      omega
  refine ⟨v, w ∘ Fin.rev, hv, hw.comp _ Fin.rev_injective, hvV, fun j ↦ by
    simpa using hwW (Fin.rev j), ?_⟩
  rw [hvU, Fin.rev_surjective.range_comp, hwU]

end Orthonormal

end TauCeti

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Wielandt's minimax principle.** For indices `i 0 < ⋯ < i (k-1)`, the sum
`∑ⱼ λ_{i j}(T)` is the maximum over increasing flags `M` with `dim M j = i j + 1` of the minimum
of `∑ⱼ re ⟪T xⱼ, xⱼ⟫` over orthonormal `xⱼ ∈ M j`: the eigenvector flag attains it, and every
flag carries an orthonormal family at which the sum is at most it. -/
theorem wielandt_minimax {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n k : ℕ}
    (hn : finrank 𝕜 E = n) {i : Fin k → Fin n} (hi : StrictMono i) :
    (∃ M : Fin k → Submodule 𝕜 E, Monotone M ∧ (∀ j, finrank 𝕜 (M j) = i j + 1) ∧
      ∀ x : Fin k → E, Orthonormal 𝕜 x → (∀ j, x j ∈ M j) →
        ∑ j, hT.eigenvalues hn (i j) ≤ ∑ j, RCLike.re ⟪T (x j), x j⟫_𝕜) ∧
    ∀ M : Fin k → Submodule 𝕜 E, Monotone M → (∀ j, finrank 𝕜 (M j) = i j + 1) →
      ∃ x : Fin k → E, Orthonormal 𝕜 x ∧ (∀ j, x j ∈ M j) ∧
        ∑ j, RCLike.re ⟪T (x j), x j⟫_𝕜 ≤ ∑ j, hT.eigenvalues hn (i j) := by
  set b := hT.eigenvectorBasis hn
  -- The eigenvector flag `M j = span {b s | s ≤ i j}` attains the value.
  refine ⟨⟨fun j ↦ b.spanIndices ↑(Finset.Iic (i j)), fun j l hjl ↦ b.spanIndices_mono
    (Finset.coe_subset.2 (Finset.Iic_subset_Iic.2 (hi.monotone hjl))), fun j ↦ by
      rw [b.finrank_spanIndices, Fin.card_Iic], fun x hx hxM ↦
      Finset.sum_le_sum fun j _ ↦ ?_⟩, fun M hM hMd ↦ ?_⟩
  · have := hT.le_re_inner_apply_self_of_mem_spanIndices hn (c := hT.eigenvalues hn (i j))
      (fun s hs ↦ hT.eigenvalues_antitone hn (by simpa using hs)) (hxM j)
    rwa [hx.1 j, one_pow, mul_one] at this
  -- For an arbitrary flag, compare with the flag `W j = span {b s | i j ≤ s}`.
  obtain ⟨v, w, hv, hw, hvM, hwW, hvw⟩ := TauCeti.exists_orthonormal_span_eq hn hi hM
    (W := fun j ↦ b.spanIndices ↑(Finset.Ici (i j)))
    (fun j l hjl ↦ b.spanIndices_mono
      (Finset.coe_subset.2 (Finset.Ici_subset_Ici.2 (hi.monotone hjl)))) hMd
    fun j ↦ by rw [b.finrank_spanIndices, Fin.card_Ici]
  refine ⟨v, hv, hvM, ?_⟩
  have hsum := congrArg RCLike.re (hv.sum_inner_apply_self_eq_of_span_eq hw hvw T)
  simp only [map_sum] at hsum
  rw [hsum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have := hT.re_inner_apply_self_le_of_mem_spanIndices hn (c := hT.eigenvalues hn (i j))
    (fun s hs ↦ hT.eigenvalues_antitone hn (by simpa using hs)) (hwW j)
  rwa [hw.1 j, one_pow, mul_one] at this

end LinearMap.IsSymmetric
