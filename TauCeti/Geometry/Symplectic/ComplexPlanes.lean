/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# The square of a taming form on two complex planes

Let `ω` be a two-form on a real vector space `V` which tames an endomorphism `J` with `J² = -1`,
that is `ω(v, J v) > 0` for `v ≠ 0`. The form `ω` is positive on every complex line
`span {a, J a}`, but it need not pair two complex lines `P = span {a, J a}` and `Q = span {b, J b}`
trivially, so the sign of `ω²` on `(a, J a, b, J b)` is not visible from the Pfaffian formula

`ω²(a, J a, b, J b) =`
`  2 (ω(a, J a) ω(b, J b) - ω(a, b) ω(J a, J b) + ω(a, J b) ω(J a, b))`.

It is positive as soon as `b ∉ P`
(`ContinuousAlternatingMap.wedgePow_two_apply_pos_of_mem_span_pair`): if `b₀` is the component
of `b` in the symplectic complement of `P`, then `b₀ ≠ 0`, `b - b₀ ∈ P`, and the bracket is
`ω(a, J a) ω(b₀, J b₀)`. The statement allows any pairs `(a, a')` in `P` and `(b, b')` in `Q` on
which `ω` is positive.

This is the linear algebra behind the fact that transverse pseudoholomorphic curves in a tame
almost complex four-manifold intersect positively, and that a diffeomorphism from a product of
surfaces which carries both families of slices to positively oriented pseudoholomorphic curves
preserves the symplectic orientations.

## Main results

* `ContinuousAlternatingMap.wedgePow_two_apply_pos_of_mem_span_pair`: the square of a taming form
  is positive on two transverse complex planes, each with a positive pair of vectors.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.1 and proof of Theorem 9.4.7.
-/

public section

open Submodule

namespace ContinuousAlternatingMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {ω : V [⋀^Fin 2]→L[ℝ] ℝ} {J : V →ₗ[ℝ] V} {a a' b b' : V}

/-- **The square of a taming form is positive on transverse complex planes.** Let `ω` tame `J`,
`J² = -1`. Let `a'` lie in the complex line of `a` and `b'` in that of `b`, with `ω(a, a') > 0` and
`ω(b, b') > 0`. If `b` does not lie in the complex line of `a`, then `ω²(a, a', b, b') > 0`. -/
theorem wedgePow_two_apply_pos_of_mem_span_pair (hJ : ∀ v, J (J v) = -v)
    (hω : ∀ v, v ≠ 0 → 0 < ω ![v, J v]) (ha' : a' ∈ span ℝ {a, J a})
    (hb' : b' ∈ span ℝ {b, J b}) (hb : b ∉ span ℝ {a, J a}) (haa' : 0 < ω ![a, a'])
    (hbb' : 0 < ω ![b, b']) :
    0 < ω.wedgePow 2 ![a, a', b, b'] := by
  -- `B` is `ω` as a bilinear form.
  let B : LinearMap.BilinForm ℝ V := ω.toAlternatingMap.toMultilinearMap.toBilinMap
  have hBalt : B.IsAlt := ω.toAlternatingMap.isAlt_toBilinMap
  have hB (v w : V) : ω ![v, w] = B v w := (MultilinearMap.toBilinMap_apply _ v w).symm
  have hself (v : V) : B v v = 0 := hBalt v
  have hswap (v w : V) : B w v = -B v w := (LinearMap.IsAlt.neg hBalt v w).symm
  obtain ⟨s, t, rfl⟩ := mem_span_pair.1 ha'
  obtain ⟨s', t', rfl⟩ := mem_span_pair.1 hb'
  simp only [hB, map_add, map_smul, smul_eq_mul, hself, mul_zero, zero_add] at haa' hbb'
  have ha₀ : a ≠ 0 := by
    rintro rfl
    simp at haa'
  have hA : 0 < B a (J a) := hB a (J a) ▸ hω a ha₀
  have hD : 0 ≤ B b (J b) := by
    rcases eq_or_ne b 0 with rfl | hb₀
    · simp
    · exact (hB b (J b) ▸ hω b hb₀).le
  have ht : 0 < t := pos_of_mul_pos_left haa' hA.le
  have ht' : 0 < t' := pos_of_mul_pos_left hbb' hD
  -- `b₀` is `ω(a, J a)` times the component of `b` in the symplectic complement of `span {a, J a}`.
  let b₀ := B a (J a) • b + (B (J a) b • a - B a b • J a)
  have hb₀ : b₀ ≠ 0 := fun h ↦ hb <| by
    have h' : B a (J a) • b ∈ span ℝ {a, J a} := by
      rw [eq_neg_of_add_eq_zero_left h]
      exact neg_mem (sub_mem (smul_mem _ _ (subset_span (by simp)))
        (smul_mem _ _ (subset_span (by simp))))
    exact (smul_mem_iff _ hA.ne').1 h'
  have hpos : 0 < B b₀ (J b₀) := hB b₀ (J b₀) ▸ hω b₀ hb₀
  have hval : B b₀ (J b₀) = B a (J a) *
      (B a (J a) * B b (J b) - B a b * B (J a) (J b) + B a (J b) * B (J a) b) := by
    simp only [b₀, map_add, map_sub, map_smul, hJ, map_neg, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hself, hswap a b, hswap (J a) b,
      hswap a (J a)]
    ring
  rw [hval] at hpos
  have hpf := pos_of_mul_pos_right hpos hA.le
  rw [wedgePow_two_apply]
  simp only [hB, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hself]
  have := mul_pos (mul_pos ht ht') hpf
  nlinarith [this]

end ContinuousAlternatingMap
