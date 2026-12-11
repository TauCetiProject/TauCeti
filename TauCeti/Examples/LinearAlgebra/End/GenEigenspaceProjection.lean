/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.End.GenEigenspaceProjection

/-!
# Examples of joint projections onto maximal generalized eigenspaces

Let `K` be a finite field and `c d : K`. On `K × K`:

* for `T = diag(c, c + 1)` and `Q = diag(d + 1, d)` the joint `(c, d)` projection is `0`, so its
  kernel is all of `K × K`, although neither `T - c` nor `Q - d` is invertible on `K × K`. The
  single projection `1 - e_{(T - c)(Q - d)}` built from the product `(T - c)(Q - d) = 0` is the
  identity instead, so it does not cut out the joint generalized eigenspace;
* for `T = diag(c, c + 1)` and `Q = diag(d, d)` the joint projection is `diag(1, 0)`;
* for `T = c + N` with `N` a nonzero nilpotent Jordan block, the projection onto the maximal
  generalized `c`-eigenspace of `T` is the identity, although the `c`-eigenspace of `T` is only
  the line `K × 0`.
-/

open Module.End

variable {K : Type*} [Field K] [Finite K] (c d : K)

/-- `diag(c, c + 1)` and `diag(d + 1, d)`: the joint `(c, d)` projection vanishes. -/
example :
    maxGenEigenspaceProjection
        ((algebraMap K (Module.End K K) c).prodMap (algebraMap K (Module.End K K) (c + 1))) c *
      maxGenEigenspaceProjection
        ((algebraMap K (Module.End K K) (d + 1)).prodMap (algebraMap K (Module.End K K) d)) d =
      0 := by
  rw [maxGenEigenspaceProjection_prodMap, maxGenEigenspaceProjection_prodMap,
    maxGenEigenspaceProjection_algebraMap_self, maxGenEigenspaceProjection_algebraMap_self,
    maxGenEigenspaceProjection_algebraMap_of_isUnit (by simp : IsUnit (c + 1 - c)),
    maxGenEigenspaceProjection_algebraMap_of_isUnit (by simp : IsUnit (d + 1 - d)),
    LinearMap.prodMap_mul]
  simp

/-- `T - c` is not invertible on `K × K` for `T = diag(c, c + 1)`. -/
example :
    ¬IsUnit ((algebraMap K (Module.End K K) c).prodMap (algebraMap K (Module.End K K) (c + 1)) -
      algebraMap K (Module.End K (K × K)) c) := by
  intro h
  have := ((Module.End.isUnit_iff _).mp h).injective (a₁ := ((1 : K), (0 : K))) (a₂ := 0)
    (by ext <;> simp)
  simp at this

/-- `Q - d` is not invertible on `K × K` for `Q = diag(d + 1, d)`. -/
example :
    ¬IsUnit ((algebraMap K (Module.End K K) (d + 1)).prodMap (algebraMap K (Module.End K K) d) -
      algebraMap K (Module.End K (K × K)) d) := by
  intro h
  have := ((Module.End.isUnit_iff _).mp h).injective (a₁ := ((0 : K), (1 : K))) (a₂ := 0)
    (by ext <;> simp)
  simp at this

/-- `diag(c, c + 1)` and `diag(d + 1, d)`: the projection built from the single product
`(T - c)(Q - d)` is the identity, not the joint projection. -/
example :
    1 - ordinaryProjection
        (((algebraMap K (Module.End K K) c).prodMap (algebraMap K (Module.End K K) (c + 1)) -
            algebraMap K (Module.End K (K × K)) c) *
          ((algebraMap K (Module.End K K) (d + 1)).prodMap (algebraMap K (Module.End K K) d) -
            algebraMap K (Module.End K (K × K)) d)) =
      1 := by
  have h : ((algebraMap K (Module.End K K) c).prodMap (algebraMap K (Module.End K K) (c + 1)) -
        algebraMap K (Module.End K (K × K)) c) *
      ((algebraMap K (Module.End K K) (d + 1)).prodMap (algebraMap K (Module.End K K) d) -
        algebraMap K (Module.End K (K × K)) d) = 0 := by
    ext <;> simp
  rw [h, ordinaryProjection_zero, sub_zero]

/-- `diag(c, c + 1)` and `diag(d, d)`: the joint `(c, d)` projection is `diag(1, 0)`. -/
example :
    maxGenEigenspaceProjection
        ((algebraMap K (Module.End K K) c).prodMap (algebraMap K (Module.End K K) (c + 1))) c *
      maxGenEigenspaceProjection
        ((algebraMap K (Module.End K K) d).prodMap (algebraMap K (Module.End K K) d)) d =
      (1 : Module.End K K).prodMap 0 := by
  rw [maxGenEigenspaceProjection_prodMap, maxGenEigenspaceProjection_prodMap,
    maxGenEigenspaceProjection_algebraMap_self, maxGenEigenspaceProjection_algebraMap_self,
    maxGenEigenspaceProjection_algebraMap_of_isUnit (by simp : IsUnit (c + 1 - c)),
    LinearMap.prodMap_mul]
  simp

/-- A nilpotent Jordan block `N : (x, y) ↦ (y, 0)` added to `c`: the whole of `K × K` is the
maximal generalized `c`-eigenspace. -/
example :
    maxGenEigenspaceProjection
        (algebraMap K (Module.End K (K × K)) c + LinearMap.inl K K K ∘ₗ LinearMap.snd K K K) c =
      1 := by
  rw [maxGenEigenspaceProjection_eq_one_iff, add_sub_cancel_left]
  refine ⟨2, ?_⟩
  ext <;> simp [pow_two]

/-- The vector `(0, 1)` is not a `c`-eigenvector of `c + N`. -/
example :
    ((0 : K), (1 : K)) ∉ Module.End.eigenspace
      (algebraMap K (Module.End K (K × K)) c + LinearMap.inl K K K ∘ₗ LinearMap.snd K K K) c := by
  simp
