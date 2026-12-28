/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.BilinearMap.Gram.Nondegenerate.Basic
import TauCeti.LinearAlgebra.Multilinear.SectionalPolarization
import TauCeti.LinearAlgebra.PolynomialFamily

/-!
# Nondegenerate planes determine a curvature-type tensor

Let `B` be a bilinear form on a module over an infinite integral domain. The pairs `(u, v)` with
nonzero Gram determinant `B(u, u) B(v, v) - B(u, v) B(v, u)` are the linearly independent pairs on
whose span `B` is nondegenerate (`LinearMap.BilinForm.gramDet_pair_ne_zero_iff`). On a line through
any pair and one of these pairs the Gram determinant is a nonzero polynomial, so it is nonzero at
infinitely many points. Hence, as soon as there is a pair of nonzero Gram determinant, an identity
which is polynomial along lines and holds on these pairs holds on all pairs. For a semi-Riemannian
metric this is why the sectional curvatures of the nondegenerate planes determine the curvature
tensor.

A nondegenerate form has such a pair unless all pairs of vectors are linearly dependent
(`LinearMap.BilinForm.exists_gramDet_pair_ne_zero`).

## Main results

* `LinearMap.BilinForm.infinite_setOfPred_gramDet_pair_add_smul_ne_zero`: a line of pairs which
  contains a pair of nonzero Gram determinant contains infinitely many of them.
* `LinearMap.eq_of_apply_self_eq_of_gramDet_pair_ne_zero`: two curvature-type tensors `T₁`, `T₂`
  with `T₁(u, v, v, u) = T₂(u, v, v, u)` on the pairs of nonzero Gram determinant of a
  left-separating form are equal.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3 (sectional curvature of nondegenerate planes).
-/

public section

variable {R V N : Type*} [CommRing R] [IsDomain R] [Infinite R] [AddCommGroup V] [Module R V]
  [AddCommGroup N] [Module R N]

/-- If the pair `(u + u', v + v')` has nonzero Gram determinant, then so do infinitely many of the
pairs `(u + t u', v + t v')`, where `t` is a scalar in an infinite integral domain. -/
theorem LinearMap.BilinForm.infinite_setOfPred_gramDet_pair_add_smul_ne_zero
    {B : LinearMap.BilinForm R V} {u v u' v' : V} (h : B.gramDet ![u + u', v + v'] ≠ 0) :
    {t : R | B.gramDet ![u + t • u', v + t • v'] ≠ 0}.Infinite := by
  -- The determinant is a polynomial in `t`, which is nonzero at `t = 1`.
  let q (w z w' z' : V) : Polynomial R := .C (B w z) + .C (B w z' + B w' z) * .X +
    .C (B w' z') * .X ^ 2
  let P : Polynomial R := q u u u' u' * q v v v' v' - q u v u' v' * q v u v' u'
  have hP (t : R) : P.eval t = B.gramDet ![u + t • u', v + t • v'] := by
    simp only [P, q, BilinForm.gramDet_pair, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      LinearMap.add_apply, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hP0 : P ≠ 0 := fun h0 ↦ h <| by simpa [h0] using (hP 1).symm
  simpa only [Polynomial.IsRoot.def, hP, Set.compl_ofPred] using
    (P.finite_setOfPred_isRoot hP0).infinite_compl

/-- **Nondegenerate planes determine a curvature-type tensor.** Two quadrilinear maps antisymmetric
in their first and in their last pair of arguments and satisfying the first Bianchi identity are
equal as soon as `T₁(u, v, v, u) = T₂(u, v, v, u)` for all pairs `u, v` on which the Gram
determinant of a left-separating bilinear form `B` is nonzero. The scalars are an infinite integral
domain in which `6 ≠ 0`, and the values are torsion-free. Over a field, these pairs are the bases of
the planes on which `B` is nondegenerate. -/
theorem LinearMap.eq_of_apply_self_eq_of_gramDet_pair_ne_zero [Module.IsTorsionFree R N]
    (h6 : (6 : R) ≠ 0) {B : LinearMap.BilinForm R V} (hB : B.SeparatingLeft)
    {T₁ T₂ : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] N}
    (h₁ : ∀ x y z w, T₁ x y z w = -T₁ y x z w) (h₂ : ∀ x y z w, T₁ x y z w = -T₁ x y w z)
    (h₃ : ∀ x y z w, T₁ x y z w + T₁ y z x w + T₁ z x y w = 0)
    (h₁' : ∀ x y z w, T₂ x y z w = -T₂ y x z w) (h₂' : ∀ x y z w, T₂ x y z w = -T₂ x y w z)
    (h₃' : ∀ x y z w, T₂ x y z w + T₂ y z x w + T₂ z x y w = 0)
    (hT : ∀ u v, B.gramDet ![u, v] ≠ 0 → T₁ u v v u = T₂ u v v u) : T₁ = T₂ := by
  refine T₁.eq_of_apply_self_eq_of_linearIndependent (fun _ ↦ smul_left_injective R) h6
    h₁ h₂ h₃ h₁' h₂' h₃' fun u v huv ↦ ?_
  obtain ⟨a, b, hab⟩ := LinearMap.BilinForm.exists_gramDet_pair_ne_zero hB huv
  -- On the line from `(u, v)` to `(a, b)`, each of the tensors `T` gives a polynomial
  -- `∑ i < 5, t ^ i • c T i` with coefficients in `N`, whose constant coefficient is `T u v v u`.
  let u' := a - u
  let v' := b - v
  let c (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] N) : ℕ → N
    | 0 => T u v v u
    | 1 => T u' v v u + T u v' v u + T u v v' u + T u v v u'
    | 2 => T u' v' v u + T u' v v' u + T u' v v u' + T u v' v' u + T u v' v u' + T u v v' u'
    | 3 => T u v' v' u' + T u' v v' u' + T u' v' v u' + T u' v' v' u
    | _ => T u' v' v' u'
  have hc (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] N) (t : R) :
      ∑ i ∈ Finset.range 5, t ^ i • c T i =
        T (u + t • u') (v + t • v') (v + t • v') (u + t • u') := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply]
    module
  -- The two polynomials agree at infinitely many points, so they have the same coefficients.
  have hinf := LinearMap.BilinForm.infinite_setOfPred_gramDet_pair_add_smul_ne_zero
    (B := B) (u := u) (v := v) (u' := u') (v' := v') (by simpa [u', v'] using hab)
  let x (i : Fin 5) : R := hinf.natEmbedding _ i
  have hx : Function.Injective x :=
    Subtype.val_injective.comp ((hinf.natEmbedding _).injective.comp Fin.val_injective)
  have hx' (i : Fin 5) : B.gramDet ![u + x i • u', v + x i • v'] ≠ 0 :=
    (hinf.natEmbedding _ i).property
  refine smul_right_injective N (Matrix.det_vandermonde_ne_zero_iff.2 hx) ?_
  have h0 (T) := TauCeti.det_vandermonde_smul_eq_sum_adjugate_smul x (c T) 0
  simp only [hc] at h0
  exact (h0 T₁).trans (.trans (by simp only [hT _ _ (hx' _)]) (h0 T₂).symm)
