/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.Matrix.PosDef.Determinant

/-!
# Endomorphisms positive for a positive bilinear form have positive determinant

Let `W` be a module over a linearly ordered commutative ring `K` and `B` a bilinear form on `W`
with `0 < B x x` for every `x ≠ 0`, for instance a real inner product. If an endomorphism `T`
satisfies `0 < B x (T x)` for every `x ≠ 0`, then `det T > 0`
(`LinearMap.det_pos_of_forall_pos`). Neither `B` nor `T` need be symmetric. The reason is that a
square matrix `N` over `K` with `0 < x ⬝ᵥ N *ᵥ x` for every `x ≠ 0` has positive determinant
(`Matrix.det_pos_of_forall_dotProduct_mulVec_pos`); `T` is compared with the identity through the
matrices of `B` and of `B x (T y)`. When `W` has no finite basis, `det T = 1` by the convention of
`LinearMap.det`.

The typical use compares two identifications of a pair of spaces of the same dimension. If
`β : W × U → K` is bilinear and `e : W ≃ U` and `φ : W → U` are linear with `0 < β x (e x)` and
`0 < β x (φ x)` for every `x ≠ 0`, then the endomorphism `e⁻¹ ∘ φ` of `W` has positive determinant
(`LinearMap.det_pos_of_forall_pos_of_forall_pos`). When `K` is a field and `W` is
finite-dimensional, `e⁻¹ ∘ φ` is therefore an automorphism, and over `ℝ` this says that `e` and
`φ` carry each orientation of `W` to the same orientation of `U`. For instance, two isomorphisms
from the kernel of an operator onto its cokernel, each positive for a pairing of the kernel with the
cokernel, induce the same orientation of its determinant line.

## Main results

* `LinearMap.det_pos_of_forall_pos`: `0 < B x x` and `0 < B x (T x)` for `x ≠ 0` give
  `0 < det T`.
* `LinearMap.det_pos_of_forall_pos_of_forall_pos`: for two maps positive for the same pairing, the
  endomorphism comparing them has positive determinant.
-/

public section

open Matrix Module

namespace LinearMap

variable {K W U : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup W]
  [Module K W] [AddCommGroup U] [Module K U]

/-- **An endomorphism positive for a positive bilinear form has positive determinant.** If
`0 < B x x` and `0 < B x (T x)` for every `x ≠ 0`, then `0 < det T`. Neither `B` nor `T` need be
symmetric, and `W` need not have a finite basis; without one, `det T = 1` by convention. -/
theorem det_pos_of_forall_pos (B : W →ₗ[K] W →ₗ[K] K) {T : W →ₗ[K] W}
    (hB : ∀ x, x ≠ 0 → 0 < B x x) (hT : ∀ x, x ≠ 0 → 0 < B x (T x)) : 0 < T.det := by
  by_contra hneg
  -- The determinant is `1` unless `W` has a finite basis.
  obtain ⟨s, ⟨b⟩⟩ : ∃ s : Finset W, Nonempty (Basis s K W) := by
    by_contra H
    classical exact hneg (by simp [coe_det, H])
  classical
  have hpos (C : W →ₗ[K] W →ₗ[K] K) (hC : ∀ x, x ≠ 0 → 0 < C x x) :
      0 < (toMatrix₂ b b C).det := by
    refine Matrix.det_pos_of_forall_dotProduct_mulVec_pos _ fun x hx ↦ ?_
    have h := hC (b.equivFun.symm x) (b.equivFun.symm.map_ne_zero_iff.2 hx)
    rw [← dotProduct_toMatrix₂_mulVec b b] at h
    simpa only [RingHom.coe_id, Function.id_comp] using h
  have h := hpos (B.compl₂ T) (by simpa using hT)
  rw [toMatrix₂_compl₂ b b b, Matrix.det_mul, det_toMatrix] at h
  exact hneg (pos_of_mul_pos_right h (hpos B hB).le)

/-- **Two maps positive for one pairing compare with positive determinant.** For a bilinear pairing
`β` of `W` with `U`, a linear equivalence `e : W ≃ U` and a linear map `φ : W → U` with
`0 < β x (e x)` and `0 < β x (φ x)` for every `x ≠ 0`, the endomorphism `e⁻¹ ∘ φ` of `W` has
positive determinant. When `W` is finite-dimensional and `K = ℝ`, this says that `e` and `φ` carry
each orientation of `W` to the same orientation of `U`; when `W` has no finite basis, the
determinant is `1` by convention. -/
theorem det_pos_of_forall_pos_of_forall_pos (β : W →ₗ[K] U →ₗ[K] K) (e : W ≃ₗ[K] U)
    {φ : W →ₗ[K] U} (he : ∀ x, x ≠ 0 → 0 < β x (e x)) (hφ : ∀ x, x ≠ 0 → 0 < β x (φ x)) :
    0 < (e.symm.toLinearMap ∘ₗ φ).det :=
  det_pos_of_forall_pos (β.compl₂ e.toLinearMap) (fun x hx => by simpa using he x hx)
    fun x hx => by simpa using hφ x hx

end LinearMap
