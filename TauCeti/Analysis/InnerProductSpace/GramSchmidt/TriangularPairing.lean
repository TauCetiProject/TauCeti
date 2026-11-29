/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho

/-!
# Gram–Schmidt bounds from triangular pairings

A vector orthogonal to the earlier inputs pairs with a Gram–Schmidt residual exactly as it
pairs with the original input. In particular, bounded test vectors paired along the
antidiagonal give reciprocal lower bounds on the lengths of the residuals of the first
half of a frame. This applies to indefinite Hermitian frames by moving the signature
isometry to the test vector in the positive definite inner product.

The antidiagonal application is the Gram–Schmidt step in `New.besselLength_le_of_dual`
in [lsernau/grh-lean, `New/Spanning/Bessel/Basic.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Spanning/Bessel/Basic.lean
-/

public section

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

section

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Pairing with a vector orthogonal to the earlier inputs is unchanged by Gram–Schmidt. -/
theorem inner_gramSchmidt_eq_inner_of_forall_lt {f : ι → E} {i : ι} {u : E}
    (hu : ∀ j < i, inner 𝕜 u (f j) = 0) :
    inner 𝕜 u (gramSchmidt 𝕜 f i) = inner 𝕜 u (f i) := by
  have hspan : (Submodule.span 𝕜 (f '' Set.Iio i)) ⟂ Submodule.span 𝕜 {u} := by
    rw [Submodule.isOrtho_span]
    rintro _ ⟨j, hj, rfl⟩ _ rfl
    exact inner_eq_zero_symm.mp (hu j hj)
  have h (j : ι) (hj : j ∈ Finset.Iio i) : inner 𝕜 u (gramSchmidt 𝕜 f j) = 0 := by
    refine hspan ?_ u (Submodule.mem_span_singleton_self u)
    rw [← span_gramSchmidt_Iio 𝕜 f i]
    exact Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩
  have he := congrArg (inner 𝕜 u) (gramSchmidt_def'' 𝕜 f i)
  simp only [inner_add_right, inner_sum, inner_smul_right] at he
  rw [Finset.sum_eq_zero (fun j hj ↦ by rw [h j hj, mul_zero]), add_zero] at he
  exact he.symm

/-- A triangular test pairing bounds a Gram–Schmidt residual from below, while the original
input bounds it from above. The lower bound is zero for the zero test vector. -/
theorem norm_gramSchmidt_mem_Icc_of_inner_eq_zero {f : ι → E} {i : ι} {u : E}
    (hu : ∀ j < i, inner 𝕜 u (f j) = 0) :
    ‖gramSchmidt 𝕜 f i‖ ∈ Set.Icc (‖inner 𝕜 u (f i)‖ / ‖u‖) ‖f i‖ := by
  refine ⟨?_, ?_⟩
  · by_cases h : u = 0
    · simp [h]
    · rw [div_le_iff₀ (norm_pos_iff.mpr h), mul_comm,
        ← inner_gramSchmidt_eq_inner_of_forall_lt hu]
      exact norm_inner_le_norm _ _
  · by_cases h : gramSchmidt 𝕜 f i = 0
    · simp [h]
    · have hb := norm_inner_le_norm (𝕜 := 𝕜) (gramSchmidt 𝕜 f i) (f i)
      rw [inner_gramSchmidt_eq_norm_sq, norm_pow, RCLike.norm_of_nonneg (norm_nonneg _),
        sq] at hb
      exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr h)

end

end InnerProductSpace

namespace LinearIsometryEquiv

open InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For a frame whose pairings vanish for `a + b < 2 * n` and have modulus at least one for
`a + b = 2 * n`, bounds on the input vectors give two-sided bounds on the lengths of the
Gram–Schmidt residuals of the first `n + 1` vectors. The second entry of each pairing is
transported by a linear isometric equivalence. -/
theorem norm_gramSchmidt_mem_Icc_of_antidiagonal_pairing {n : ℕ} (J : E ≃ₗᵢ[𝕜] E)
    {v : ℕ → E} {L : ℝ} (hL : ∀ a ≤ 2 * n, ‖v a‖ ≤ L)
    (hzero : ∀ (a : ℕ) (b : Fin (n + 1)), a + b < 2 * n → inner 𝕜 (v a) (J (v b)) = 0)
    (hdiag : ∀ (a : ℕ) (b : Fin (n + 1)), a + b = 2 * n → 1 ≤ ‖inner 𝕜 (v a) (J (v b))‖)
    (i : Fin (n + 1)) :
    ‖gramSchmidt 𝕜 (fun j : Fin (n + 1) ↦ v j) i‖ ∈ Set.Icc L⁻¹ L := by
  let a := 2 * n - (i : ℕ)
  let u := J.symm (v a)
  have hu (j : Fin (n + 1)) : inner 𝕜 u (v j) = inner 𝕜 (v a) (J (v j)) := by
    rw [← J.inner_map_map u (v j)]
    simp only [u, J.apply_symm_apply]
  have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
  have hp : 1 ≤ ‖inner 𝕜 u (v i)‖ := by
    rw [hu]
    exact hdiag a i (by dsimp [a]; omega)
  have huL : ‖u‖ ≤ L := by simpa [u] using hL a (Nat.sub_le ..)
  have hu₀ : 0 < ‖u‖ := norm_pos_iff.mpr fun h ↦ by
    simp only [h, inner_zero_left, norm_zero] at hp
    exact zero_lt_one.not_ge hp
  obtain ⟨hlo, hhi⟩ := norm_gramSchmidt_mem_Icc_of_inner_eq_zero
    (f := fun j : Fin (n + 1) ↦ v j) (i := i) (u := u) fun j hj ↦ by
      rw [hu]
      exact hzero a j (by dsimp [a]; omega)
  refine ⟨?_, hhi.trans (hL i (by omega))⟩
  calc
    L⁻¹ ≤ ‖u‖⁻¹ := inv_anti₀ hu₀ huL
    _ ≤ ‖inner 𝕜 u (v i)‖ / ‖u‖ := by
      simpa only [one_div] using div_le_div_of_nonneg_right hp hu₀.le
    _ ≤ _ := hlo

end LinearIsometryEquiv
