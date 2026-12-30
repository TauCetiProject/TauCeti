/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.EigenExpansion
public import TauCeti.Examples.Analysis.InnerProductSpace.Variational.WeightedPair.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Examples: eigenvector expansions on the weighted pair

The weighted pair `TauCeti.Examples.WeightedPair.weightedPair` is, in its diagonal form,
`V = H = ℓ²(ℕ, 𝕜)` with the inclusion `(j u)ₙ = uₙ / (n+1)` and the energy `q(u) = ‖u‖²`. Its
variational eigenvectors are `(n+1) eₙ`, with eigenvalue `(n+1)²` and image `j ((n+1) eₙ) = eₙ`,
so the standard Hilbert basis of `ℓ²` is an eigenbasis
(`TauCeti.Examples.WeightedPair.eigenvector_mem_formEigenspace`,
`TauCeti.Examples.WeightedPair.inclusion_eigenvector`).

Read through this eigenbasis, `TauCeti.CompactFormPair.mem_range_inclusion_iff_summable` says that
`x ∈ range j` exactly when `∑ (n+1)² |xₙ|² < ∞`
(`TauCeti.Examples.WeightedPair.mem_range_j_iff`). So `xₙ = 1/(n+1)`, which is in `ℓ²`, is not in
the range of `j` (`TauCeti.Examples.WeightedPair.x_notMem_range_j`), since `∑ (n+1)² / (n+1)² = ∞`.
-/

public section

noncomputable section

open RCLike
open scoped lp ENNReal InnerProductSpace

namespace TauCeti.Examples.WeightedPair

open HarmonicDiagonal

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- The vector `(n + 1) eₙ` of `ℓ²`, the weighted `eₙ`: a variational eigenvector of the
weighted pair. -/
abbrev eigenvector (n : ℕ) : L2 𝕜 := lp.single 2 n ((n : 𝕜) + 1)

/-- The image of the eigenvector `(n + 1) eₙ` under `j` is `eₙ`. -/
theorem j_eigenvector (n : ℕ) : j 𝕜 (eigenvector 𝕜 n) = e 𝕜 n := by
  rw [j_single, div_self (by exact_mod_cast n.succ_ne_zero)]

/-- The images of the eigenvectors `(n + 1) eₙ` are the vectors of the standard Hilbert basis of
`ℓ²`. -/
theorem inclusion_eigenvector (n : ℕ) :
    (weightedPair 𝕜).inclusion (eigenvector 𝕜 n) = (default : HilbertBasis ℕ 𝕜 (L2 𝕜)) n := by
  rw [weightedPair_inclusion, j_eigenvector, HilbertBasis.default_apply]

/-- **The eigenvectors of the weighted pair**: `(n + 1) eₙ` is a variational eigenvector with
eigenvalue `(n + 1)²`. -/
theorem eigenvector_mem_formEigenspace (n : ℕ) :
    eigenvector 𝕜 n ∈ (weightedPair 𝕜).formEigenspace (((n : ℝ) + 1) ^ 2) := by
  refine CompactFormPair.mem_formEigenspace.2 fun v ↦ ?_
  have hn : ((n : 𝕜) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [weightedPair_form_apply, weightedPair_inclusion, j_eigenvector, lp.inner_single_left,
    lp.inner_single_left, j_apply]
  push_cast
  simp only [map_add, map_natCast, map_one, inner_apply]
  field_simp

/-- **The range of `j` in coordinates**: `x ∈ range j` exactly when `∑ (n+1)² |xₙ|² < ∞`. -/
theorem mem_range_j_iff (x : L2 𝕜) :
    x ∈ Set.range (j 𝕜) ↔ Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖x n‖ ^ 2 := by
  have h := CompactFormPair.mem_range_inclusion_iff_summable (P := weightedPair 𝕜)
    inclusion_eigenvector eigenvector_mem_formEigenspace (x := x)
  simpa only [HilbertBasis.inner_default_apply, weightedPair_inclusion] using h

/-- **`xₙ = 1/(n + 1)` is not in the range of `j`**, since `∑ (n+1)² / (n+1)² = ∞`. -/
theorem x_notMem_range_j : (x : L2 𝕜) ∉ Set.range (j 𝕜) := by
  rw [mem_range_j_iff]
  have h1 : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖(x : L2 𝕜) n‖ ^ 2) = fun _ ↦ 1 := by
    funext n
    have hn : ‖(n : 𝕜) + 1‖ = n + 1 := by exact_mod_cast RCLike.norm_natCast (K := 𝕜) (n + 1)
    rw [x_apply, norm_div, norm_one, hn]
    field_simp
  rw [h1, summable_const_iff]
  exact one_ne_zero

end TauCeti.Examples.WeightedPair
