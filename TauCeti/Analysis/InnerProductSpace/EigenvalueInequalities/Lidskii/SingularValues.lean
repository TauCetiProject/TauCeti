/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.FanDominance
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.Lidskii.Basic
import TauCeti.Analysis.InnerProductSpace.HermitianDilation.KyFan
import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Spectrum

/-!
# Lidskii's inequality for singular values

For linear maps `A B : E →ₗ[𝕜] F` between finite-dimensional inner product spaces, with singular
values `σ₀ ≥ σ₁ ≥ ⋯` (zero from the rank on), the differences `|σᵢ(A) - σᵢ(B)|` are controlled by
the Ky Fan sums of `A - B`: over any set `I` of indices,

  `∑_{i ∈ I} |σᵢ(A) - σᵢ(B)| ≤ σ₀(A - B) + ⋯ + σ_{|I|-1}(A - B)`.

So the sum of the `k` largest values of `|σᵢ(A) - σᵢ(B)|` is at most the Ky Fan `k`-sum of
`A - B`. Through Fan dominance, every unitarily invariant seminorm of a map whose singular values
are the values `|σᵢ(A) - σᵢ(B)|`, in any order, is at most its value at `A - B`. The case of one
index is Weyl's perturbation bound `LinearMap.abs_singularValues_sub_singularValues_le`.

The proof applies Lidskii's inequality for symmetric operators
(`LinearMap.IsSymmetric.sum_eigenvalues_add_sub_le_prefixSum`) to the Hermitian dilations
`[[0, A†], [A, 0]]` and `[[0, B†], [B, 0]]` on `E × F`, whose difference is the dilation of
`A - B`. With `N = dim E + dim F` and `m = min (dim E) (dim F)`, the eigenvalue of the dilation of
`A` at index `i < m` is `σᵢ(A)`, and at index `N - 1 - i` it is `-σᵢ(A)`
(`LinearMap.eigenvalues_hermitianDilation`). An index `i < m` with `σᵢ(B) ≤ σᵢ(A)` is sent to `i`,
and any other to `N - 1 - i`. These indices are distinct, and at each of them the difference of
the two eigenvalues is `|σᵢ(A) - σᵢ(B)|`. The right-hand side of Lidskii's inequality is a sum of
the largest eigenvalues of the dilation of `A - B`, which is at most a Ky Fan sum of `A - B`
(`LinearMap.prefixSum_eigenvalues_hermitianDilation_le_kyFanSum`).

## Main results

* `LinearMap.sum_abs_singularValues_sub_le_kyFanSum`: Lidskii's inequality for singular values.
* `LinearMap.kyFanSum_le_kyFanSum_sub_of_singularValues_eq`: a map whose singular values
  rearrange the values `|σᵢ(A) - σᵢ(B)|` has Ky Fan sums at most those of `A - B`.
* `TauCeti.UnitarilyInvariantSeminorm.map_le_map_sub_of_singularValues_eq`: the same comparison
  in every unitarily invariant seminorm.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Theorem III.4.4
  and Theorem IV.3.4.
* L. Mirsky, *Symmetric gauge functions and unitarily invariant norms*, Quart. J. Math. Oxford
  Ser. (2) **11** (1960), 50–59.
-/

public section

open Module Finset

namespace LinearMap

variable {𝕜 E F E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F']

/-- Indices `i < min (dim E) (dim F)` select as many eigenvalue indices of the Hermitian dilations,
at which the eigenvalues of the dilation of `A` exceed those of the dilation of `B` by
`|σᵢ(A) - σᵢ(B)|` in total. The index `i` is selected itself when `σᵢ(B) ≤ σᵢ(A)`, where both
eigenvalues are `σᵢ`, and otherwise `N - 1 - i` is, where both are `-σᵢ`. -/
private theorem exists_sum_eigenvalues_hermitianDilation_sub_eq (A B : E →ₗ[𝕜] F) {N : ℕ}
    (hN : finrank 𝕜 (WithLp 2 (E × F)) = N) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < min (finrank 𝕜 E) (finrank 𝕜 F)) :
    ∃ J : Finset (Fin N), #J = #I ∧
      ∑ j ∈ J, (A.isSymmetric_hermitianDilation.eigenvalues hN j -
        B.isSymmetric_hermitianDilation.eigenvalues hN j) =
      ∑ i ∈ I, |A.singularValues i - B.singularValues i| := by
  have hNm : N = finrank 𝕜 E + finrank 𝕜 F := by
    rw [← hN, (WithLp.linearEquiv 2 𝕜 (E × F)).finrank_eq, finrank_prod]
  have hmE := min_le_left (finrank 𝕜 E) (finrank 𝕜 F)
  have hmF := min_le_right (finrank 𝕜 E) (finrank 𝕜 F)
  let f : ℕ → ℕ := fun i ↦ if B.singularValues i ≤ A.singularValues i then i else N - 1 - i
  have hfN (i : I) : f i < N := by
    have := hI i i.property
    simp only [f]
    split_ifs <;> omega
  let e : I → Fin N := fun i ↦ ⟨f i, hfN i⟩
  have he : Function.Injective e := fun i j hij ↦ by
    have hi := hI i i.property
    have hj := hI j j.property
    have hij : f i = f j := congrArg Fin.val hij
    simp only [f] at hij
    exact Subtype.ext (by split_ifs at hij <;> omega)
  refine ⟨I.attach.map ⟨e, he⟩, by rw [card_map, card_attach], ?_⟩
  rw [sum_map, ← sum_attach I fun i ↦ |A.singularValues i - B.singularValues i|]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi := hI i i.property
  have hA := A.singularValues_of_finrank_le (i := N - 1 - i) (by omega)
  have hB := B.singularValues_of_finrank_le (i := N - 1 - i) (by omega)
  simp only [Function.Embedding.coeFn_mk, A.eigenvalues_hermitianDilation hN,
    B.eigenvalues_hermitianDilation hN, e, f]
  split_ifs with h
  · rw [hA, hB, abs_of_nonneg (sub_nonneg.2 h)]
    ring
  · rw [hA, hB, show N - 1 - (N - 1 - (i : ℕ)) = i by omega, abs_of_neg (sub_neg.2 (not_le.1 h))]
    ring

/-- **Lidskii's inequality for singular values.** For linear maps `A` and `B` and a set `I` of
indices, `∑_{i ∈ I} |σᵢ(A) - σᵢ(B)|` is at most the sum `σ₀(A - B) + ⋯ + σ_{|I|-1}(A - B)` of the
`|I|` largest singular values of `A - B`. -/
theorem sum_abs_singularValues_sub_le_kyFanSum (A B : E →ₗ[𝕜] F) (I : Finset ℕ) :
    ∑ i ∈ I, |A.singularValues i - B.singularValues i| ≤ (A - B).kyFanSum #I := by
  set m := min (finrank 𝕜 E) (finrank 𝕜 F)
  -- Only the indices below `m` contribute.
  have hsum : ∑ i ∈ I with i < m, |A.singularValues i - B.singularValues i| =
      ∑ i ∈ I, |A.singularValues i - B.singularValues i| := by
    refine sum_filter_of_ne fun i _ hi ↦ ?_
    by_contra h
    -- From the index `m` on, the singular values of `A` and `B` vanish.
    have hz (C : E →ₗ[𝕜] F) : C.singularValues i = 0 := (min_le_iff.1 (not_lt.1 h)).elim
      C.singularValues_of_finrank_le C.singularValues_of_finrank_le_right
    exact hi (by rw [hz A, hz B, sub_self, abs_zero])
  obtain ⟨N, hN⟩ : ∃ N, finrank 𝕜 (WithLp 2 (E × F)) = N := ⟨_, rfl⟩
  obtain ⟨J, hJ, hJsum⟩ := A.exists_sum_eigenvalues_hermitianDilation_sub_eq B hN
    (I.filter (· < m)) fun i hi ↦ (mem_filter.1 hi).2
  -- Lidskii's inequality for the dilations of `B` and `A - B`, whose sum is the dilation of `A`.
  have hlid := B.isSymmetric_hermitianDilation.sum_eigenvalues_add_sub_le_prefixSum
    (A - B).isSymmetric_hermitianDilation hN J
  rw [IsSymmetric.eigenvalues_congr (by rw [← hermitianDilation_add, add_sub_cancel]) _
    A.isSymmetric_hermitianDilation hN, hJsum, hsum, hJ] at hlid
  exact hlid.trans <| ((A - B).prefixSum_eigenvalues_hermitianDilation_le_kyFanSum hN _).trans <|
    (A - B).kyFanSum_mono (card_filter_le _ _)

/-- If the singular values of `C` are the values `|σᵢ(A) - σᵢ(B)|` in some order, then every
Ky Fan sum of `C` is at most the corresponding Ky Fan sum of `A - B`. -/
theorem kyFanSum_le_kyFanSum_sub_of_singularValues_eq {A B : E →ₗ[𝕜] F} {C : E' →ₗ[𝕜] F'}
    (π : Equiv.Perm ℕ)
    (hC : ∀ i, C.singularValues i = |A.singularValues (π i) - B.singularValues (π i)|) (k : ℕ) :
    C.kyFanSum k ≤ (A - B).kyFanSum k := by
  have h := A.sum_abs_singularValues_sub_le_kyFanSum B ((Finset.range k).map π.toEmbedding)
  rwa [sum_map, card_map, card_range, Equiv.coe_toEmbedding, ← sum_congr rfl fun i _ ↦ hC i,
    ← kyFanSum_def] at h

end LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Lidskii's inequality in unitarily invariant seminorms.** If the singular values of `C` are
the values `|σᵢ(A) - σᵢ(B)|` in some order, then `N C ≤ N (A - B)` for every unitarily invariant
seminorm `N`. -/
theorem map_le_map_sub_of_singularValues_eq (N : UnitarilyInvariantSeminorm 𝕜 E F)
    {A B C : E →ₗ[𝕜] F} (π : Equiv.Perm ℕ)
    (hC : ∀ i, C.singularValues i = |A.singularValues (π i) - B.singularValues (π i)|) :
    N C ≤ N (A - B) :=
  N.map_le_of_kyFanSum_le (LinearMap.kyFanSum_le_kyFanSum_sub_of_singularValues_eq π hC)

end TauCeti.UnitarilyInvariantSeminorm
