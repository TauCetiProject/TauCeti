/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation

/-!
# Conjugation by a base-changed point

Let `G = Spec H` be an affine group over `R`, let `g` be an `R`-point of `G`, and let `S` be a
commutative `R`-algebra. Conjugation by the extended point `AlgHom.pointsBaseChange S g` of `G_S` is
the base change of conjugation by `g`. The analogous statements for translations are in
`TauCeti.Algebra.AlgebraicGroup.BaseChange.Translation`.

An `S`-point of `G_S` is the same as a point `g` of `G` with values in `S`. A homomorphism
`f : S → S'` of `R`-algebras, for instance an automorphism of a field extension, carries conjugation
by `g` to conjugation by `f(g)`.

## Main results

* `TauCeti.HopfAlgebra.pointConjugationAlgHom_pointsBaseChange`: the coordinate map of conjugation
  by `g` over `S` is the base change of the one over `R`.
* `TauCeti.HopfAlgebra.pointConjugationAlgHom_baseChangePointsMulEquiv_map`: conjugation is
  natural in the scalar ring.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

variable {R S S' H : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']
  [CommRing H] [HopfAlgebra R H]

/-- Conjugation on `G_S` by the point corresponding to `g ∈ G(S)`, restricted to the functions on
`G`, is the conjugate by `g` of the universal point of `G`, computed in `G(S ⊗[R] H)`. -/
theorem pointConjugationAlgHom_baseChangePointsMulEquiv_one_tmul (g : WithConv (H →ₐ[R] S))
    (h : H) :
    pointConjugationAlgHom (AlgHom.baseChangePointsMulEquiv (K := S) g) (1 ⊗ₜ[R] h) =
      (AlgHom.mapValue Algebra.TensorProduct.includeLeft g *
        toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H) *
          (AlgHom.mapValue Algebra.TensorProduct.includeLeft g)⁻¹).ofConv h := by
  let e := AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := S ⊗[R] H)
  -- The three factors of the universal conjugate come from points of `G` over `S ⊗[R] H`.
  have hg : AlgHom.mapValue (H := S ⊗[R] H) (Algebra.ofId S (S ⊗[R] H))
      (AlgHom.baseChangePointsMulEquiv (K := S) g) =
        e (AlgHom.mapValue Algebra.TensorProduct.includeLeft g) := by
    apply WithConv.ext
    ext a
    simp [e, Algebra.ofId_apply]
  have hi : toConv (AlgHom.id S (S ⊗[R] H)) = e (toConv Algebra.TensorProduct.includeRight) := by
    apply WithConv.ext
    ext a
    simp [e]
  have he : e.symm (toConv
      (pointConjugationAlgHom (AlgHom.baseChangePointsMulEquiv (K := S) g))) =
        AlgHom.mapValue Algebra.TensorProduct.includeLeft g *
          toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H) *
            (AlgHom.mapValue Algebra.TensorProduct.includeLeft g)⁻¹ := by
    rw [MulEquiv.symm_apply_eq, toConv_pointConjugationAlgHom, hg, hi, ← map_inv, ← map_mul,
      ← map_mul]
  rw [← he, AlgHom.baseChangePointsMulEquiv_symm_apply, ofConv_toConv]

/-- An algebra map `φ` carries the conjugate `a * b * a⁻¹` of points to the conjugate of their
images. -/
private theorem apply_ofConv_mul_mul_inv {A B : Type*} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (a b : WithConv (H →ₐ[R] A)) (h : H) :
    φ ((a * b * a⁻¹).ofConv h) =
      (AlgHom.mapValue φ a * AlgHom.mapValue φ b * (AlgHom.mapValue φ a)⁻¹).ofConv h := by
  rw [← map_inv, ← map_mul, ← map_mul, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]

/-- **Conjugation by a base-changed point is the base change of conjugation by the point.** -/
theorem pointConjugationAlgHom_pointsBaseChange (g : WithConv (H →ₐ[R] R)) :
    pointConjugationAlgHom (AlgHom.pointsBaseChange S g) =
      Algebra.TensorProduct.map (AlgHom.id S S) (pointConjugationAlgHom g) := by
  ext h
  have hg : AlgHom.mapValue (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] H)
      (AlgHom.mapValue (Algebra.ofId R S) g) =
        AlgHom.mapValue Algebra.TensorProduct.includeRight
          (AlgHom.mapValue (Algebra.ofId R H) g) := by
    rw [AlgHom.mapValue_mapValue_ofId, AlgHom.mapValue_mapValue_ofId]
  have hi : toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H) =
      AlgHom.mapValue Algebra.TensorProduct.includeRight (toConv (AlgHom.id R H)) := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id]
  have h₁ : pointConjugationAlgHom (AlgHom.pointsBaseChange S g) (1 ⊗ₜ[R] h) =
      1 ⊗ₜ[R] pointConjugationAlgHom g h := by
    rw [AlgHom.pointsBaseChange_apply, pointConjugationAlgHom_baseChangePointsMulEquiv_one_tmul,
      hg, hi, ← apply_ofConv_mul_mul_inv, ← toConv_pointConjugationAlgHom, ofConv_toConv,
      Algebra.TensorProduct.includeRight_apply]
  simpa using h₁

/-- On pure tensors, conjugation by a base-changed point is conjugation in the second factor. -/
@[simp]
theorem pointConjugationAlgHom_pointsBaseChange_tmul (g : WithConv (H →ₐ[R] R)) (s : S) (h : H) :
    pointConjugationAlgHom (AlgHom.pointsBaseChange S g) (s ⊗ₜ[R] h) =
      s ⊗ₜ[R] pointConjugationAlgHom g h := by
  rw [pointConjugationAlgHom_pointsBaseChange, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- **Conjugation is natural in the scalar ring.** If `f : S →ₐ[R] S'` and `g ∈ G(S)`, then
`f ⊗ id` intertwines conjugation by `g` on `G_S` with conjugation by `f(g)` on `G_{S'}`. -/
theorem pointConjugationAlgHom_baseChangePointsMulEquiv_map (f : S →ₐ[R] S')
    (g : WithConv (H →ₐ[R] S)) (x : S ⊗[R] H) :
    pointConjugationAlgHom (AlgHom.baseChangePointsMulEquiv (K := S') (AlgHom.mapValue f g))
        (Algebra.TensorProduct.map f (AlgHom.id R H) x) =
      Algebra.TensorProduct.map f (AlgHom.id R H)
        (pointConjugationAlgHom (AlgHom.baseChangePointsMulEquiv (K := S) g) x) := by
  let φ : S ⊗[R] H →ₐ[R] S' ⊗[R] H := Algebra.TensorProduct.map f (AlgHom.id R H)
  have hφ (s : S) (y : S ⊗[R] H) : φ (s • y) = f s • φ y := by
    simp [φ, Algebra.smul_def]
  have hg : AlgHom.mapValue (Algebra.TensorProduct.includeLeft : S' →ₐ[R] S' ⊗[R] H)
      (AlgHom.mapValue f g) =
        AlgHom.mapValue φ (AlgHom.mapValue Algebra.TensorProduct.includeLeft g) := by
    ext a
    simp [φ]
  have hi : toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] S' ⊗[R] H) =
      AlgHom.mapValue φ (toConv Algebra.TensorProduct.includeRight) := by
    ext a
    simp [φ]
  have h₁ (h : H) : pointConjugationAlgHom
      (AlgHom.baseChangePointsMulEquiv (K := S') (AlgHom.mapValue f g)) (1 ⊗ₜ[R] h) =
        φ (pointConjugationAlgHom (AlgHom.baseChangePointsMulEquiv (K := S) g) (1 ⊗ₜ[R] h)) := by
    rw [pointConjugationAlgHom_baseChangePointsMulEquiv_one_tmul, hg, hi,
      ← apply_ofConv_mul_mul_inv, ← pointConjugationAlgHom_baseChangePointsMulEquiv_one_tmul]
  induction x using TensorProduct.inductionOn with
  | tmul s h =>
    have hs : s ⊗ₜ[R] h = s • ((1 : S) ⊗ₜ[R] h) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hφ₁ : φ (1 ⊗ₜ[R] h) = 1 ⊗ₜ[R] h := by simp [φ]
    rw [hs, hφ, hφ₁, map_smul, map_smul, h₁, hφ]
  | add x y hx hy => simp only [map_add, hx, hy]

end TauCeti.HopfAlgebra
