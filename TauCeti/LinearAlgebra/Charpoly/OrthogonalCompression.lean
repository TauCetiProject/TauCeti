/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Compression
public import Mathlib.LinearAlgebra.Charpoly.Basic
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# The characteristic polynomial and compression to an orthogonal complement

Let `T` be an endomorphism of a finite-dimensional inner product space preserving a subspace `W`.
The orthogonal complement `Wᗮ` need not be invariant, but the compression of `T` to it, that is `T`
followed by the orthogonal projection onto `Wᗮ`, is a model of the endomorphism induced by `T` on
the quotient by `W`. The characteristic polynomial of `T` is therefore the product of those of its
restriction to `W` and of its compression to `Wᗮ`. This is what an orthogonal deflation of an
eigenvalue problem rests on.

## Main results

* `LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_orthogonalCompression`: the characteristic
  polynomial of `T` is the product of those of `T` on `W` and of the compression of `T` to `Wᗮ`.
-/

public section

namespace LinearMap

/-- If `T` preserves `W`, its characteristic polynomial is the product of those of the restriction
of `T` to `W` and of the compression of `T` to the orthogonal complement of `W`. -/
theorem charpoly_eq_charpoly_restrict_mul_charpoly_orthogonalCompression {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E)
    {W : Submodule 𝕜 E} (hW : ∀ x ∈ W, T x ∈ W) :
    T.charpoly = (T.restrict hW).charpoly * (Wᗮ.orthogonalCompression T).charpoly := by
  refine charpoly_eq_mul_of_exact (i := W.subtype) (π := Wᗮ.orthogonalProjectionOnto.toLinearMap)
    W.injective_subtype (fun x ↦ ⟨x, by simp⟩) (fun x ↦ ?_) rfl (ext fun x ↦ ?_)
  · simp [Submodule.orthogonalProjectionOnto_eq_zero_iff]
  · -- `x` and its projection onto `Wᗮ` differ by a vector of `W`, which `T` sends into `W`
    have hx : x - Wᗮ.orthogonalProjectionOnto x ∈ W := by
      have h := Wᗮ.sub_starProjection_mem_orthogonal x
      rwa [Submodule.orthogonal_orthogonal, Submodule.starProjection_apply] at h
    have h0 : Wᗮ.orthogonalProjectionOnto (T (x - Wᗮ.orthogonalProjectionOnto x)) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact hW _ hx
    rw [map_sub, map_sub, sub_eq_zero] at h0
    simpa only [coe_comp, Function.comp_apply, Submodule.orthogonalCompression_apply,
      ContinuousLinearMap.coe_coe] using h0

end LinearMap
