/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The valuation of the determinant of a semilinear map

Let `σ` be an endomorphism of a field and let `v` be a valuation with `v ∘ σ = v`. The valuation of
the `r`-fold twisted norm `x * σ x * ⋯ * σ^(r - 1) x` is then `v x ^ r`
(`MonoidHom.map_twistedNorm_eq_pow`).

Changing the basis changes the matrix `A` of a `σ`-semilinear map to `P A σ(P)⁻¹`, so `v (det A)`
depends only on the map. Let `Φ : V → V` be a `σ`-semilinear map with a basis `e` such that
`Φ ^ r (e i) = π ^ (a i) • e i`. The `r`-fold twisted norm of the matrix `A` of `Φ` is the diagonal
matrix of the `π ^ (a i)` (`LinearMap.twistedNorm_toMatrix_eq_diagonal`), so
`v (det A) ^ r = v π ^ ∑ i, a i`. For `r > 0` and `v π = exp (-1)`, this says
`v (det A) ^ r = exp (-∑ i, a i)`, which determines `v (det A)`.

## Main results

* `Valuation.map_det_toMatrix_eq`: the valuation of the determinant of a semilinear map does not
  depend on the basis, and is invariant under isomorphisms of semilinear maps.
* `Valuation.map_det_toMatrix_pow_eq_zpow_sum`: the valuation of the determinant of a semilinear
  map from an eigenbasis of an iterate.

## References

* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  Section 4.
-/

public section

open Module

namespace Valuation

/-- Let `σ` preserve the valuation `v`, let `Φ` and `Ψ` be `σ`-semilinear maps with finite bases
`e` and `f` of their source, and let `g` be a linear equivalence with `g ∘ Φ = Ψ ∘ g`. Then the
matrices of `Φ` and `Ψ` in these bases have determinants of the same valuation. For the identity
`g`, this is independence of the basis. -/
theorem map_det_toMatrix_eq {ι κ L V W Γ₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Field L] [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) {σ : L →+* L}
    (hσ : ∀ x, v (σ x) = v x) {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ] W} (e : Basis ι L V)
    (f : Basis κ L W) (g : V ≃ₗ[L] W) (hg : ∀ x, g (Φ x) = Ψ (g x)) :
    v (e.toMatrix (Φ ∘ e)).det = v (f.toMatrix (Ψ ∘ f)).det := by
  -- Index both bases by `ι`; then the matrices satisfy `P * A = B * σ(P)`.
  let ε : κ ≃ ι := (f.indexEquiv (e.map g))
  have hf : ((f.reindex ε).toMatrix (Ψ ∘ f.reindex ε)).det = (f.toMatrix (Ψ ∘ f)).det := by
    rw [← Matrix.det_submatrix_equiv_self ε.symm (f.toMatrix (Ψ ∘ f))]
    congr 1
    ext i j
    simp [Basis.toMatrix_apply]
  let P := LinearMap.toMatrix e (f.reindex ε) g.toLinearMap
  have hP : v P.det ≠ 0 := v.ne_zero_iff.2 (LinearEquiv.isUnit_det g e (f.reindex ε)).ne_zero
  have h := congrArg (fun M : Matrix ι ι L ↦ v M.det)
    ((LinearMap.forall_map_apply_eq_iff_toMatrix_mul_eq (e := e) (f := f.reindex ε)
      (Φ := Φ) (Ψ := Ψ) g.toLinearMap).1 hg)
  simp only [Matrix.det_mul, map_mul] at h
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hσ, mul_comm] at h
  rw [← hf]
  exact mul_right_cancel₀ hP h

/-- Let `σ` preserve the valuation `v`, let `π` be nonzero and let `Φ` be a `σ`-semilinear map. If
`Φ ^ r (e i) = π ^ (a i) • e i` for a basis `e`, then the determinant of the matrix of `Φ` in this
basis satisfies `v (det A) ^ r = v π ^ ∑ i, a i`. -/
theorem map_det_toMatrix_pow_eq_zpow_sum {ι L V Γ₀ : Type*} [Fintype ι] [DecidableEq ι] [Field L]
    [AddCommGroup V] [Module L V] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    {σ : L →+* L} (hσ : ∀ x, v (σ x) = v x) {Φ : V →ₛₗ[σ] V} {e : Basis ι L V} {r : ℕ} {π : L}
    (hπ : π ≠ 0) {a : ι → ℤ} (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    v (e.toMatrix (Φ ∘ e)).det ^ r = v π ^ ∑ i, a i := by
  -- The determinant commutes with the twisted norms, since `det (σ B) = σ (det B)`.
  have hdet := MonoidHom.map_twistedNorm Matrix.detMonoidHom
    (τ := (σ.mapMatrix : Matrix ι ι L →+* Matrix ι ι L).toMonoidHom) (τ' := (σ : L →* L))
    (fun B ↦ by simp [RingHom.map_det]) r (e.toMatrix (Φ ∘ e))
  rw [Matrix.coe_detMonoidHom, LinearMap.twistedNorm_toMatrix_eq_diagonal he,
    Matrix.det_diagonal] at hdet
  have hvπ : v π ≠ 0 := v.ne_zero_iff.mpr hπ
  -- The product of the powers `v π ^ a i` is the power with the summed exponent.
  have hsum (s : Finset ι) : ∏ i ∈ s, v π ^ a i = v π ^ ∑ i ∈ s, a i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ hvπ, ih]
  rw [← MonoidHom.map_twistedNorm_eq_pow v (τ := (σ : L →* L)) hσ, ← hdet, map_prod, ← hsum]
  simp only [map_zpow₀]

end Valuation
