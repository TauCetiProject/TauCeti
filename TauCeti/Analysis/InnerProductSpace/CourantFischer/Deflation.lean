/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic

/-!
# The Rayleigh bound orthogonal to a top eigenvector

Let `T` be a symmetric operator on a finite-dimensional inner product space, with decreasingly
sorted eigenvalues `λ₀ ≥ λ₁ ≥ ⋯`. Every vector `x` satisfies `re ⟪T x, x⟫ ≤ λ₀ ‖x‖²`. If `x` is
orthogonal to a nonzero eigenvector `v` for `λ₀`, the bound improves to `λ₁ ‖x‖²`: either
`λ₀ = λ₁`, or `λ₀` is a simple eigenvalue, `v` spans its eigenspace, and `x` lies in the span of
the eigenvectors for `λ₁, λ₂, …`.

This is the form in which the second eigenvalue enters spectral bounds on graphs: for a regular
graph the constant vector is an eigenvector for the largest adjacency eigenvalue, and the bound
controls the adjacency quadratic form on the vectors with zero sum.

## Main results

* `LinearMap.IsSymmetric.re_inner_apply_self_le_eigenvalues_one_mul_norm_sq_of_inner_eq_zero`:
  `re ⟪T x, x⟫ ≤ λ₁ ‖x‖²` for `x` orthogonal to a nonzero eigenvector for `λ₀`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Theorem 4.2.2.
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} {n : ℕ}

/-- **The Rayleigh bound orthogonal to a top eigenvector.** If `v ≠ 0` is an eigenvector of the
symmetric operator `T` for its largest eigenvalue `λ₀`, then every `x` orthogonal to `v`
satisfies `re ⟪T x, x⟫ ≤ λ₁ ‖x‖²`, where `λ₁` is the second entry of the decreasingly sorted
eigenvalue list. -/
theorem re_inner_apply_self_le_eigenvalues_one_mul_norm_sq_of_inner_eq_zero
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (h1 : 1 < n) {v x : E} (hv₀ : v ≠ 0)
    (hv : T v = (hT.eigenvalues hn ⟨0, by omega⟩ : 𝕜) • v) (hx : ⟪v, x⟫_𝕜 = 0) :
    RCLike.re ⟪T x, x⟫_𝕜 ≤ hT.eigenvalues hn ⟨1, h1⟩ * ‖x‖ ^ 2 := by
  set μ := hT.eigenvalues hn
  set b := hT.eigenvectorBasis hn
  set i₀ : Fin n := ⟨0, by omega⟩
  rcases (hT.eigenvalues_antitone hn (Fin.mk_le_mk.2 zero_le_one) :
    μ ⟨1, h1⟩ ≤ μ i₀).eq_or_lt with h | h
  · exact (hT.re_inner_apply_self_le_eigenvalues_zero_mul_norm_sq hn (by omega) x).trans_eq
      (congrArg (· * ‖x‖ ^ 2) h.symm)
  -- Now `λ₁ < λ₀`, so every eigenvalue other than the first is below `λ₀`.
  have hμ (i : Fin n) (hi : i ∉ ({i₀} : Set (Fin n))) : μ i ≤ μ ⟨1, h1⟩ :=
    hT.eigenvalues_antitone hn (Fin.mk_le_mk.2 (Nat.one_le_iff_ne_zero.2 fun h0 ↦
      hi (Fin.ext h0)))
  -- The eigenvector `v` has no component along the eigenvectors for the other eigenvalues.
  have hvi (i : Fin n) (hi : i ∉ ({i₀} : Set (Fin n))) : b.repr v i = 0 := by
    have hsymm : ⟪T (b i), v⟫_𝕜 = ⟪b i, T v⟫_𝕜 := hT (b i) v
    rw [hT.apply_eigenvectorBasis hn i, hv, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal] at hsymm
    have hne : (μ i : 𝕜) - μ i₀ ≠ 0 :=
      sub_ne_zero.2 (RCLike.ofReal_injective.ne ((hμ i hi).trans_lt h).ne)
    rw [b.repr_apply_apply]
    exact (mul_eq_zero.1 (by rw [sub_mul, hsymm, sub_self])).resolve_left hne
  -- Hence `v` is a nonzero multiple of `b i₀`, and `x ⊥ v` forces `x ⊥ b i₀`.
  have hvmem : v ∈ b.spanIndices {i₀} := b.mem_spanIndices_iff.2 hvi
  rw [b.spanIndices_eq_span, Set.image_singleton, Submodule.mem_span_singleton] at hvmem
  obtain ⟨c, rfl⟩ := hvmem
  have hc : c ≠ 0 := by
    rintro rfl
    exact hv₀ (zero_smul 𝕜 _)
  rw [inner_smul_left, mul_eq_zero, map_eq_zero] at hx
  have hxmem : x ∈ b.spanIndices {i₀}ᶜ := b.mem_spanIndices_iff.2 fun i hi ↦ by
    rw [Set.notMem_compl_iff, Set.mem_singleton_iff] at hi
    rw [hi, b.repr_apply_apply]
    exact hx.resolve_left hc
  exact hT.re_inner_apply_self_le_of_mem_spanIndices hn hμ hxmem

end LinearMap.IsSymmetric
