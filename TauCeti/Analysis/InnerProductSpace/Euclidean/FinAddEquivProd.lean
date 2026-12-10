/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Inner products through `EuclideanSpace.finAddEquivProd`

`EuclideanSpace.finAddEquivProd` splits `𝕜ⁿ⁺ᵐ` into the blocks `𝕜ⁿ × 𝕜ᵐ` of its first `n` and its
last `m` coordinates. Pairing a vector `ζ` of `𝕜ⁿ⁺ᵐ` with a vector supported in one block only sees
the corresponding block of `ζ`:

`⟪ζ, (w, 0)⟫ = ⟪ζ₁, w⟫` and `⟪ζ, (0, w)⟫ = ⟪ζ₂, w⟫`, where `(ζ₁, ζ₂)` are the blocks of `ζ`

(`EuclideanSpace.inner_finAddEquivProd_symm_mk_zero`,
`EuclideanSpace.inner_finAddEquivProd_symm_zero_mk`). Read on covectors through the inner product,
these say that the restriction of a covector of `𝕜ⁿ⁺ᵐ` to either block is its block.
-/

public section

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-- Pairing `ζ ∈ 𝕜ⁿ⁺ᵐ` with a vector of the first block `𝕜ⁿ` only sees the first block of `ζ`. -/
theorem inner_finAddEquivProd_symm_mk_zero (ζ : EuclideanSpace 𝕜 (Fin (n + m)))
    (w : EuclideanSpace 𝕜 (Fin n)) :
    inner 𝕜 ζ ((finAddEquivProd (𝕜 := 𝕜) (n := n) (m := m)).symm (w, 0)) =
      inner 𝕜 (finAddEquivProd ζ).1 w := by
  simp [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_add]

/-- Pairing `ζ ∈ 𝕜ⁿ⁺ᵐ` with a vector of the second block `𝕜ᵐ` only sees the second block of
`ζ`. -/
theorem inner_finAddEquivProd_symm_zero_mk (ζ : EuclideanSpace 𝕜 (Fin (n + m)))
    (w : EuclideanSpace 𝕜 (Fin m)) :
    inner 𝕜 ζ ((finAddEquivProd (𝕜 := 𝕜) (n := n) (m := m)).symm (0, w)) =
      inner 𝕜 (finAddEquivProd ζ).2 w := by
  simp [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_add]

end EuclideanSpace
