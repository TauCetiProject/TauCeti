/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.LinearAlgebra.Determinant.JacobianRatio

/-!
# Tangent polynomials of two maps at a point

Let `k` be a field, `W` and `Z` functors on commutative `k`-algebras, `c, u : W ⟶ Z` and
`y ∈ W(k)`. A point `v ∈ W(k ⊕ T*)` of the trivial square-zero extension by the dual of a
finite-dimensional `k`-vector space `T` gives, for each `x ∈ T`, a point `f x ∈ W(k[ε])` by
evaluating `T* → k` at `x`; if `v` lies over `y`, the `f x` are tangent vectors at `y`.
A *tangent polynomial of rank `d`* of `(c, u)` at `y` is a polynomial `P` such that for such
`T` of dimension `d`, `v` and an endomorphism `A` of `T` with `x ↦ c (f x)` injective and
`u (f x) = c (f (A x))`, `P (t) = P (0) * det (1 - t A)` for all `t ∈ k`. In other words,
`P / P (0)` is `det (1 - t (dc)⁻¹ du)` at the coincidence `y`.

## Main definitions and results

* `TauCeti.FunctorOfPoints.tangentFamily`: the tangent vectors `f x ∈ W(k[ε])`, `x ∈ T`,
  given by a point of `W(k ⊕ T*)`.
* `TauCeti.FunctorOfPoints.IsTangentPoly`: `P` is a tangent polynomial of rank `d` of `(c, u)`
  at `y`.
* `TauCeti.FunctorOfPoints.isTangentPoly_C_mul_projectiveCharpolyRev`: tangent data `(T, v, A)`
  make `C a * det (1 - X A)` a tangent polynomial, for every `a ∈ k`.
* `TauCeti.FunctorOfPoints.isTangentPoly_self`: for `u = c` (so `A = 1`), `C a * (1 - X) ^ d`.
* `TauCeti.FunctorOfPoints.IsTangentPoly.exists_eq_C_mul_charpolyRev`: over an infinite field,
  a tangent polynomial of rank `d` is `C (P 0) * det (1 - X M)` for a `d × d` matrix `M`.

## Attribution

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
`grh/src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.IsTangentPoly`):
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean
-/

public section

open CategoryTheory Function Module Polynomial

namespace TauCeti.FunctorOfPoints

universe u v

variable {k : Type u} [Field k] {W Z : CommAlgCat.{u} k ⥤ Type v}

/-- For a point `v ∈ W(k ⊕ T*)`, the point `f x ∈ W(k[ε])` obtained from `x ∈ T` along the
evaluation `T* → k` at `x`. -/
noncomputable def tangentFamily (W : CommAlgCat.{u} k ⥤ Type v) {T : Type u} [AddCommGroup T]
    [Module k T] (v : W.obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T)))) (x : T) :
    W.obj (CommAlgCat.of k (TrivSqZeroExt k k)) :=
  W.map (CommAlgCat.ofHom (TrivSqZeroExt.map (Dual.eval k T x))) v

/-- `P` is a tangent polynomial of rank `d` of the maps `c, u : W ⟶ Z` at `y ∈ W(k)`: there are
a `d`-dimensional `k`-vector space `T`, a point `v ∈ W(k ⊕ T*)` over `y`, whose tangent vectors
`f x = tangentFamily W v x` lie over `y`, and `A ∈ End T`, with `x ↦ c (f x)` injective,
`u (f x) = c (f (A x))` for all `x`, and `P (t) = P (0) * det (1 - t A)` for all `t ∈ k`. -/
def IsTangentPoly (d : ℕ) (c u : W ⟶ Z) (y : W.obj (CommAlgCat.of k k)) (P : k[X]) : Prop :=
  ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module k T) (_ : FiniteDimensional k T)
    (v : W.obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T)))) (A : Module.End k T),
    finrank k T = d ∧
    W.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (Dual k T))) v = y ∧
    Injective (c.app _ ∘ tangentFamily W v) ∧
    (∀ x, u.app _ (tangentFamily W v x) = c.app _ (tangentFamily W v (A x))) ∧
    ∀ t : k, P.eval t = P.eval 0 * (1 - t • A).det

variable {d : ℕ} {c u : W ⟶ Z} {y : W.obj (CommAlgCat.of k k)}

/-- Tangent data give tangent polynomials: if `v ∈ W(k ⊕ T*)` lies over `y`, `T` has dimension
`d`, `x ↦ c (f x)` is injective and `u (f x) = c (f (A x))`, then `C a * det (1 - X A)` is a
tangent polynomial of rank `d` of `(c, u)` at `y`. -/
theorem isTangentPoly_C_mul_projectiveCharpolyRev {T : Type u} [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] (v : W.obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (A : Module.End k T) (hd : finrank k T = d)
    (hv : W.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (Dual k T))) v = y)
    (hc : Injective (c.app _ ∘ tangentFamily W v))
    (hu : ∀ x, u.app _ (tangentFamily W v x) = c.app _ (tangentFamily W v (A x))) (a : k) :
    IsTangentPoly d c u y (C a * A.projectiveCharpolyRev) := by
  refine ⟨T, inferInstance, inferInstance, inferInstance, v, A, hd, hv, hc, hu, fun t ↦ ?_⟩
  simp [LinearMap.eval_projectiveCharpolyRev, LinearMap.projectiveDet_eq_det]

/-- For `u = c` the endomorphism is `A = 1`: if `v ∈ W(k ⊕ T*)` lies over `y`, `T` has dimension
`d` and `x ↦ c (f x)` is injective, then `C a * (1 - X) ^ d` is a tangent polynomial of rank `d`
of `(c, c)` at `y`. -/
theorem isTangentPoly_self {T : Type u} [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (v : W.obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T)))) (hd : finrank k T = d)
    (hv : W.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (Dual k T))) v = y)
    (hc : Injective (c.app _ ∘ tangentFamily W v)) (a : k) :
    IsTangentPoly d c c y (C a * (1 - X) ^ d) := by
  -- `fun _ ↦ rfl`: `(1 : Module.End k T) x` is `x` by definition.
  refine ⟨T, inferInstance, inferInstance, inferInstance, v, 1, hd, hv, hc, fun _ ↦ rfl,
    fun t ↦ ?_⟩
  have h1 : (1 : Module.End k T) - t • 1 = (1 - t) • 1 := by rw [sub_smul, one_smul]
  simp [h1, LinearMap.det_smul, hd]

/-- Over an infinite field, a tangent polynomial `P` of rank `d` is `C (P 0) * det (1 - X M)`
for a `d × d` matrix `M`, the matrix of `A` in a basis of `T`. -/
theorem IsTangentPoly.exists_eq_C_mul_charpolyRev [Infinite k] {P : k[X]}
    (hP : IsTangentPoly d c u y P) :
    ∃ M : Matrix (Fin d) (Fin d) k, P = C (P.eval 0) * M.charpolyRev := by
  obtain ⟨T, _, _, _, -, A, hd, -, -, -, hA⟩ := hP
  refine ⟨LinearMap.toMatrix (finBasisOfFinrankEq k T hd) (finBasisOfFinrankEq k T hd) A, ?_⟩
  rw [← LinearMap.projectiveCharpolyRev_eq_charpolyRev]
  exact eq_C_eval_zero_mul_projectiveCharpolyRev hA

end TauCeti.FunctorOfPoints
