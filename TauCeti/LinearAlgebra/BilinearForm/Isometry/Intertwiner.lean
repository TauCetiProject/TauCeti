/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.RingTheory.Nilpotent.PolynomialRoot

/-!
# Isometric intertwiners

Let `V` and `W` be finite-dimensional spaces over an algebraically closed field of characteristic
different from two, with nondegenerate bilinear forms `B` and `B'` that are both symmetric or both
alternating. Suppose that a family of endomorphisms of `V`, closed under taking adjoints, is
carried by a linear equivalence `V ≃ W` to a family of endomorphisms of `W`, compatibly with the
adjoints. Then the two families are also carried to each other by an isometry
(`LinearMap.BilinForm.exists_isometryEquiv_of_intertwine`).

For skew-adjoint families this says that two representations of a Lie algebra by skew-adjoint
operators that are isomorphic as representations are conjugate under the orthogonal or symplectic
group. For families of isometries it says the same for representations of a group.

The proof compares the two forms. If `u` is the given equivalence, the form `B'(u x, u y)` is
`B(A x, y)` for an invertible operator `A`, which is self-adjoint for `B` and commutes with the
family. A square root `C` of `A` that is a polynomial in `A` has the same two properties, and
`u ∘ C⁻¹` is an isometry. Both assumptions on the field are used for this square root.
-/

public section

open Module Polynomial

namespace LinearMap.BilinForm

variable {K V W : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]
  {B : LinearMap.BilinForm K V} {B' : LinearMap.BilinForm K W}

/-- **Isometric intertwiners.** Let `B` and `B'` be nondegenerate bilinear forms with
`B y x = ε * B x y` and `B' y x = ε * B' x y`, over an algebraically closed field in which
`2 ≠ 0`. If a linear equivalence `u` carries operators `X i` with adjoints `X' i` to operators
`Y i` with adjoints `Y' i`, then some isometry carries each `X i` to `Y i`. -/
theorem exists_isometryEquiv_of_intertwine (h2 : (2 : K) ≠ 0) (hB : B.Nondegenerate)
    (hB' : B'.Nondegenerate) {ε : K} (hε : ∀ x y, B y x = ε * B x y)
    (hε' : ∀ x y, B' y x = ε * B' x y) {ι : Type*} {X X' : ι → End K V} {Y Y' : ι → End K W}
    (hX : ∀ i, IsAdjointPair B B (X i) (X' i)) (hY : ∀ i, IsAdjointPair B' B' (Y i) (Y' i))
    (u : V ≃ₗ[K] W) (hu : ∀ i x, u (X i x) = Y i (u x)) (hu' : ∀ i x, u (X' i x) = Y' i (u x)) :
    ∃ g : B.IsometryEquiv B', ∀ i x, g (X i x) = Y i (g x) := by
  -- The operator comparing `B` with the pullback of `B'` along `u`.
  let A : End K V := (B'.comp u u).symmCompOfNondegenerate B hB
  have hA (x y : V) : B (A x) y = B' (u x) (u y) :=
    (B'.comp (u : V →ₗ[K] W) u).symmCompOfNondegenerate_left_apply hB y x
  have hAself : IsAdjointPair B B A A := fun x y ↦ by
    rw [hA, hε (A y) x, hA, hε']
  have hAX (i : ι) : Commute (X i) A := LinearMap.ext fun x ↦ sub_eq_zero.mp <| hB.1 _ fun y ↦ by
    rw [map_sub, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hX i (A x) y, hA,
      hA, hu, hY i, hu', sub_self]
  have hAunit : IsUnit A := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    refine fun x hx ↦ u.map_eq_zero_iff.mp <| hB'.1 _ fun w ↦ ?_
    rw [← u.apply_symm_apply w, ← hA, hx, map_zero, LinearMap.zero_apply]
  -- A square root of it which is a polynomial in it.
  obtain ⟨q, hq⟩ := (Algebra.IsIntegral.isIntegral (R := K) A).exists_aeval_pow_eq hAunit
    (n := 2) (by exact_mod_cast h2)
  let C := aeval A q
  have hCself : IsAdjointPair B B C C := hAself.aeval q
  have hCX (i : ι) : Commute (X i) C :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton K A) (hAX i)
  let c : V ≃ₗ[K] V := LinearEquiv.ofBijective C <| (Module.End.isUnit_iff C).mp <|
    (isUnit_pow_iff two_ne_zero).mp (hq ▸ hAunit)
  have hc (x : V) : C (c.symm x) = x := c.apply_symm_apply x
  refine ⟨⟨c.symm.trans u, fun x y ↦ ?_⟩, fun i x ↦ ?_⟩
  -- Both goals only unfold the application of the composite `c.symm.trans u`.
  · change B' (u (c.symm x)) (u (c.symm y)) = B x y
    rw [← hA, ← hq, pow_two, mul_apply_eq_comp, hCself, hc, hc]
  · change u (c.symm (X i x)) = Y i (u (c.symm x))
    rw [← hu]
    congr 1
    refine c.symm_apply_eq.mpr ?_
    have h := LinearMap.congr_fun (hCX i) (c.symm x)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hc] at h
    exact h

end LinearMap.BilinForm
