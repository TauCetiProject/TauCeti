/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Fixed points of maps preserving a two-form

Let `f : M → M` be a smooth self-map of a manifold pulling a two-form `σ` back to itself,
`f^* σ = σ`. At a fixed point `x` of `f` the differential of `f` is an endomorphism of `T_x M`,
the fixed-point derivative `TauCeti.fixedPointDerivative`, and the invariance of `σ` says that it
is an isometry of the alternating bilinear form `σ_x`
(`TauCeti.SmoothTwoForm.isIsometry_fixedPointDerivative`). When `σ` is nondegenerate, an isometry
of `σ_x` has determinant one, so the fixed-point derivative has determinant one
(`TauCeti.SmoothTwoForm.det_fixedPointDerivative_eq_one`).

Applied to the iterate `f^[d]` at a periodic point of period `d`, which preserves `σ` as well
(`TauCeti.SmoothForm.mpullback_iterate_eq_self`), this says that the linearized return map of a
periodic orbit of a symplectomorphism has determinant one
(`TauCeti.SmoothTwoForm.det_fixedPointDerivative_iterate_eq_one`). For an area-preserving
diffeomorphism of a surface the return maps are therefore `2 × 2` matrices of determinant one
(`TauCeti.SmoothTwoForm.exists_matrix_fixedPointDerivative`), whose fixed-point indices
`sgn det (1 - P)` are governed by the trace alone.

## Main results

* `TauCeti.SmoothTwoForm.isIsometry_fixedPointDerivative`: the fixed-point derivative of a map
  preserving `σ` is an isometry of `σ_x`.
* `TauCeti.SmoothTwoForm.det_fixedPointDerivative_eq_one`: for nondegenerate `σ` it has
  determinant one.
* `TauCeti.SmoothTwoForm.det_fixedPointDerivative_iterate_eq_one`: the return map of a periodic
  orbit of a map preserving a nondegenerate `σ` has determinant one;
  `TauCeti.SmoothTwoForm.exists_hasMFDerivAt_iterate_det_eq_one` states it for the differential of
  the iterate.
* `TauCeti.SmoothTwoForm.exists_matrix_fixedPointDerivative`: on a surface, the return map read as
  a `2 × 2` matrix of determinant one, together with the determinants of `1 ± P` and `1 - P ^ n`,
  the last nonzero below a period up to which the map is nondegenerate.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 11.1.
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {f : M → M}

/-- At a fixed point `x` of a smooth map `f` with `f^* σ = σ`, the fixed-point derivative of `f`
is an isometry of the bilinear form `σ_x`. -/
theorem isIsometry_fixedPointDerivative (hf : ContMDiff I I ∞ f)
    (hσ : SmoothForm.mpullback f hf σ = σ) (x : {x // f x = x}) :
    BilinForm.IsIsometry (σ.bilinFormAt x.val) (fixedPointDerivative I f x) := by
  refine BilinForm.isIsometry_iff.2 fun v w ↦ ?_
  have hfx : σ.bilinFormAt x.val (mfderiv I I f x.val v) (mfderiv I I f x.val w) =
      SmoothBundleForm.eval₂ σ (f x.val) (mfderiv I I f x.val v) (mfderiv I I f x.val w) :=
    (SmoothForm.bilinFormAt_apply σ x.val _ _).trans
      (SmoothForm.eval₂_congr_basePoint σ x.property _ _).symm
  rw [fixedPointDerivative_apply, fixedPointDerivative_apply, hfx,
    ← SmoothForm.eval₂_mpullback f hf, hσ, SmoothForm.bilinFormAt_apply]

/-- **The fixed-point derivative of a symplectomorphism has determinant one.** At a fixed point of
a smooth map preserving a nondegenerate two-form `σ`, the fixed-point derivative has determinant
`1`. -/
theorem det_fixedPointDerivative_eq_one (hσnd : σ.IsNondegenerate) (hf : ContMDiff I I ∞ f)
    (hσ : SmoothForm.mpullback f hf σ = σ) (x : {x // f x = x}) :
    LinearMap.det (fixedPointDerivative I f x) = 1 :=
  (isIsometry_fixedPointDerivative hf hσ x).det_eq_one_of_isAlt
    (SmoothForm.isAlt_bilinFormAt σ x.val) (hσnd.nondegenerate_bilinFormAt x.val)

/-- **Return maps of a symplectomorphism have determinant one.** If a smooth map `f` preserves a
nondegenerate two-form `σ` and `x` is a periodic point of `f` of period `d`, the linearized return
map of its orbit, the fixed-point derivative of `f^[d]` at `x`, has determinant `1`. -/
theorem det_fixedPointDerivative_iterate_eq_one (hσnd : σ.IsNondegenerate)
    (hf : ContMDiff I I ∞ f) (hσ : SmoothForm.mpullback f hf σ = σ) {d : ℕ} {x : M}
    (hx : IsPeriodicPt f d x) :
    LinearMap.det (fixedPointDerivative I f^[d] ⟨x, hx.eq⟩) = 1 :=
  det_fixedPointDerivative_eq_one hσnd (hf.iterate d)
    (SmoothForm.mpullback_iterate_eq_self hf hσ d) ⟨x, hx.eq⟩

/-- **Return maps of a symplectomorphism have determinant one, as differentials.** If a smooth map
`f` preserves a nondegenerate two-form `σ` and `x` is a periodic point of `f` of period `d`, then
`f^[d]` has at `x` a differential `A : T_x M → T_x M` of determinant `1`. This is the form of
`TauCeti.SmoothTwoForm.det_fixedPointDerivative_iterate_eq_one` taken by statements about maps with
a given differential at a fixed point. -/
theorem exists_hasMFDerivAt_iterate_det_eq_one (hσnd : σ.IsNondegenerate)
    (hf : ContMDiff I I ∞ f) (hσ : SmoothForm.mpullback f hf σ = σ) {d : ℕ} {x : M}
    (hx : IsPeriodicPt f d x) :
    ∃ A : TangentSpace I x →L[ℝ] TangentSpace I x, HasMFDerivAt I I f^[d] x A ∧
      LinearMap.det (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) = 1 := by
  refine ⟨mfderiv I I f^[d] x, ((hf.iterate d).mdifferentiableAt (by simp)).hasMFDerivAt, ?_⟩
  convert det_fixedPointDerivative_iterate_eq_one hσnd hf hσ hx using 2
  -- Both sides apply `d(f^[d])_x`; the tangent spaces at `x` and at `f^[d] x` are both the model
  -- space `E`, so the remaining coercion of `A` to a linear map closes by `rfl`.
  exact LinearMap.ext fun v ↦ by rw [fixedPointDerivative_apply]; rfl

/-- The return map `D = d(f^[k])_y` of a periodic point `y` of a surface map preserving a
nondegenerate two-form, read as a matrix `P` in a basis of `E`: `P` has determinant one, and the
determinants of `1 + P`, `1 - P` and `1 - P ^ n` are those of `1 + D`, `1 - D` and
`1 - D ^ n = 1 - d(f^[k * n])_y`. In particular `det (1 - P ^ n) ≠ 0` whenever `f` is
nondegenerate up to a period `N` with `0 < k * n ≤ N`. -/
theorem exists_matrix_fixedPointDerivative (hE : Module.finrank ℝ E = 2)
    (hσnd : σ.IsNondegenerate) (hf : ContMDiff I I ∞ f) (hσ : SmoothForm.mpullback f hf σ = σ)
    {k : ℕ} {y : M} (hy : IsPeriodicPt f k y) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det = 1 ∧
      (1 + P).det = LinearMap.det (LinearMap.id + fixedPointDerivative I f^[k] ⟨y, hy.eq⟩) ∧
      (1 - P).det = LinearMap.det (LinearMap.id - fixedPointDerivative I f^[k] ⟨y, hy.eq⟩) ∧
      (∀ n, (1 - P ^ n).det = LinearMap.det (LinearMap.id -
        fixedPointDerivative I f^[k * n] ⟨y, (hy.mul_const n).eq⟩)) ∧
      ∀ N, IsNondegenerateUpToPeriod I f N → ∀ n, 0 < k * n → k * n ≤ N →
        (1 - P ^ n).det ≠ 0 := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_eq_succ hE
  -- Read the return map `D` as a matrix in a basis of `T_y M = E`. The determinant identities are
  -- proved for endomorphisms of `E` and close the goals, stated on `T_y M`, by `exact`: the two
  -- spaces are the same.
  let D : Module.End ℝ E := fixedPointDerivative I f^[k] ⟨y, hy.eq⟩
  let P := Algebra.endAlgEquivMatrix ℝ E hE D
  have hadd : (1 + P).det = LinearMap.det (LinearMap.id + D) := by
    rw [← Module.End.one_eq_id, ← Algebra.det_endAlgEquivMatrix ℝ E hE, map_add, _root_.map_one]
  have hsub : (1 - P).det = LinearMap.det (LinearMap.id - D) := by
    rw [← Module.End.one_eq_id, ← Algebra.det_endAlgEquivMatrix ℝ E hE, map_sub, _root_.map_one]
  have hpow (n : ℕ) : (1 - P ^ n).det = LinearMap.det (LinearMap.id - D ^ n) := by
    rw [← Module.End.one_eq_id, ← Algebra.det_endAlgEquivMatrix ℝ E hE, map_sub, _root_.map_one,
      map_pow]
  -- The return map of the `n`-fold cover is the `n`-th power of the return map.
  have hpow' (n : ℕ) : (1 - P ^ n).det = LinearMap.det (LinearMap.id -
      fixedPointDerivative I f^[k * n] ⟨y, (hy.mul_const n).eq⟩) := by
    rw [fixedPointDerivative_iterate_mul hy ((hf.iterate k).mdifferentiableAt (by simp)) n]
    exact hpow n
  refine ⟨P, ?_, hadd, hsub, hpow', fun N hN n hn hnN ↦ ?_⟩
  · rw [Algebra.det_endAlgEquivMatrix]
    exact det_fixedPointDerivative_iterate_eq_one hσnd hf hσ hy
  rw [hpow']
  exact hN.det_id_sub_fixedPointDerivative_iterate_ne_zero hn hnN (hy.mul_const n)

end TauCeti.SmoothTwoForm
