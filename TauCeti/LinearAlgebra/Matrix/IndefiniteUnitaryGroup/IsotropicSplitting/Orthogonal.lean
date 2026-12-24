/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Lagrangian
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# The form of a splitting on its frames, and the orthogonal of `k`

Let `D` be an isotropic splitting of a matrix `A` over a core `A₀`, along `p`, with isotropic
frames `k`, `l` and core embedding `ι`, and read `A` as the form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`.
On vectors `k a`, `ι x` the form is that of the core on the `ι`-parts and zero otherwise. A vector
`y` orthogonal to the span of `k` has no component along `l`: it is `k (kCoord y) + ι (ιCoord y)`.

## Main results

* `TauCeti.IsotropicSplitting.star_ι_mulVec_dotProduct_mulVec_ι_mulVec`: `⟨ι x, ι y⟩ = ⟨x, y⟩₀`.
* `TauCeti.IsotropicSplitting.star_k_mulVec_dotProduct_mulVec_ι_mulVec`,
  `TauCeti.IsotropicSplitting.star_ι_mulVec_dotProduct_mulVec_k_mulVec`,
  `TauCeti.IsotropicSplitting.star_k_mulVec_dotProduct_mulVec_k_mulVec`: `⟨k a, ι y⟩`, `⟨ι x, k b⟩`
  and `⟨k a, k b⟩` vanish.
* `TauCeti.IsotropicSplitting.lCoord_mulVec_eq_zero_of_orthogonal`: a vector orthogonal to the span
  of `k` has coordinate `lCoord y = 0`.
* `TauCeti.IsotropicSplitting.k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_of_orthogonal`: a
  vector orthogonal to the span of `k` is `k (kCoord y) + ι (ιCoord y)`.

## Attribution

Adapted from the proofs of `New.SiegelWeil.mem_comap_iff_forall_dot_eq_zero` and
`New.SiegelWeil.exists_lagrangian_equiv_containing` in
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), where these facts are proved inline for bundled
splittings of a hermitian space; here they are stated for a splitting of a matrix over any core.
-/

public section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R] {n n₀ p : Type*} [Fintype n] [Fintype n₀]
  [Fintype p] [DecidableEq n₀] [DecidableEq p] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}
  (D : IsotropicSplitting A A₀ p)

/-- On the image of the core embedding the form of `A` is that of the core:
`⟨ι x, ι y⟩ = ⟨x, y⟩₀`. -/
theorem star_ι_mulVec_dotProduct_mulVec_ι_mulVec (x y : n₀ → R) :
    star (D.ι *ᵥ x) ⬝ᵥ A *ᵥ D.ι *ᵥ y = star x ⬝ᵥ A₀ *ᵥ y := by
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, D.gram_ιι]

/-- The span of `k` is orthogonal to the image of the core embedding: `⟨k a, ι y⟩ = 0`. -/
theorem star_k_mulVec_dotProduct_mulVec_ι_mulVec (a : p → R) (y : n₀ → R) :
    star (D.k *ᵥ a) ⬝ᵥ A *ᵥ D.ι *ᵥ y = 0 := by
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, D.gram_kι, zero_mulVec, dotProduct_zero]

/-- The image of the core embedding is orthogonal to the span of `k`: `⟨ι x, k b⟩ = 0`. -/
theorem star_ι_mulVec_dotProduct_mulVec_k_mulVec (x : n₀ → R) (b : p → R) :
    star (D.ι *ᵥ x) ⬝ᵥ A *ᵥ D.k *ᵥ b = 0 := by
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, D.gram_ιk, zero_mulVec, dotProduct_zero]

/-- The span of `k` is isotropic: `⟨k a, k b⟩ = 0`. -/
theorem star_k_mulVec_dotProduct_mulVec_k_mulVec (a b : p → R) :
    star (D.k *ᵥ a) ⬝ᵥ A *ᵥ D.k *ᵥ b = 0 := by
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, D.gram_kk, zero_mulVec, dotProduct_zero]

/-- A vector `y` orthogonal to the span of `k` (`star (k a) A y = 0` for every `a`) has coordinate
`lCoord y = 0`: the orthogonal of the span of `k` is the kernel of `kᴴ A = lCoord`
(`Matrix.orthogonalBilin_range_mulVecLin`). -/
theorem lCoord_mulVec_eq_zero_of_orthogonal {y : n → R}
    (hy : ∀ a, star (D.k *ᵥ a) ⬝ᵥ A *ᵥ y = 0) : D.lCoord *ᵥ y = 0 := by
  rw [lCoord_def, ← mulVecLin_apply, ← LinearMap.mem_ker, ← orthogonalBilin_range_mulVecLin,
    Submodule.mem_orthogonalBilin_range]
  intro a
  rw [toLinearMap₂'Aux_star_apply]
  exact hy a

/-- A vector `y` orthogonal to the span of `k` is `k (kCoord y) + ι (ιCoord y)`. -/
theorem k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_of_orthogonal {y : n → R}
    (hy : ∀ a, star (D.k *ᵥ a) ⬝ᵥ A *ᵥ y = 0) :
    D.k *ᵥ (D.kCoord *ᵥ y) + D.ι *ᵥ (D.ιCoord *ᵥ y) = y := by
  simpa [D.lCoord_mulVec_eq_zero_of_orthogonal hy] using
    D.k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_add_l_mulVec_lCoord_mulVec y

end TauCeti.IsotropicSplitting
