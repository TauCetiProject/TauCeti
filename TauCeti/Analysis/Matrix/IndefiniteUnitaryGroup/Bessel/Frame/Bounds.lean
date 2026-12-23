/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho

/-!
# Gram–Schmidt bounds for Bessel frames

A vector orthogonal to the earlier inputs pairs with a Gram–Schmidt residual exactly as it
pairs with the original input. For a bounded frame of length `2 * n + 1`, if earlier pairings
with the antidiagonal partners vanish and the antidiagonal pairings have modulus at least one,
the first `n + 1` residuals have lengths between the reciprocal bound and the original bound.
This applies to indefinite Hermitian frames by moving the signature isometry to the test vector
in the positive definite inner product.

The antidiagonal application is the Gram–Schmidt step in `New.besselLength_le_of_dual`
in [lsernau/grh-lean, `New/Spanning/Bessel/Basic.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Spanning/Bessel/Basic.lean
-/

public section

namespace LinearIsometryEquiv

open InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For a frame whose pairings vanish for `n ≤ a` and `a + b < 2 * n`, and have modulus
at least one for `a + b = 2 * n`, bounds on the input vectors give two-sided bounds on the lengths
of the Gram–Schmidt residuals of the first `n + 1` vectors. The second entry of each pairing is
transported by a linear isometric equivalence. -/
theorem norm_gramSchmidt_mem_Icc_of_antidiagonal_pairing {n : ℕ} (J : E ≃ₗᵢ[𝕜] E)
    {v : ℕ → E} {L : ℝ} (hL : ∀ a ≤ 2 * n, ‖v a‖ ≤ L)
    (hzero : ∀ (a : ℕ) (b : Fin (n + 1)), n ≤ a → a + b < 2 * n →
      inner 𝕜 (v a) (J (v b)) = 0)
    (hdiag : ∀ (a : ℕ) (b : Fin (n + 1)), a + b = 2 * n → 1 ≤ ‖inner 𝕜 (v a) (J (v b))‖)
    (i : Fin (n + 1)) :
    ‖gramSchmidt 𝕜 (fun j : Fin (n + 1) ↦ v j) i‖ ∈ Set.Icc L⁻¹ L := by
  let a := 2 * n - (i : ℕ)
  let u := J.symm (v a)
  have hu (j : Fin (n + 1)) : inner 𝕜 u (v j) = inner 𝕜 (v a) (J (v j)) := by
    simpa only [u, LinearIsometryEquiv.symm_symm] using J.symm.inner_map_eq_flip (v a) (v j)
  have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
  have hp : 1 ≤ ‖inner 𝕜 u (v i)‖ := by
    rw [hu]
    exact hdiag a i (by dsimp [a]; omega)
  have huL : ‖u‖ ≤ L := by simpa [u] using hL a (Nat.sub_le ..)
  have hu₀ : 0 < ‖u‖ := norm_pos_iff.mpr fun h ↦ by
    simp only [h, inner_zero_left, norm_zero] at hp
    exact zero_lt_one.not_ge hp
  obtain ⟨hlo, hhi⟩ := TauCeti.norm_gramSchmidt_mem_Icc_of_inner_eq_zero
    (f := fun j : Fin (n + 1) ↦ v j) (i := i) (u := u) fun j hj ↦ by
      rw [hu]
      exact hzero a j (by dsimp [a]; omega) (by dsimp [a]; omega)
  refine ⟨?_, hhi.trans (hL i (by omega))⟩
  calc
    L⁻¹ ≤ ‖u‖⁻¹ := inv_anti₀ hu₀ huL
    _ ≤ ‖inner 𝕜 u (v i)‖ / ‖u‖ := by
      simpa only [one_div] using div_le_div_of_nonneg_right hp hu₀.le
    _ ≤ _ := hlo

end LinearIsometryEquiv
