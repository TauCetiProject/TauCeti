/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.TrivSqZeroExt
public import TauCeti.LinearAlgebra.Determinant.JacobianRatio

/-!
# Tangent polynomials of two maps at a point

Let `k` be a field, `W` and `Z` functors on commutative `k`-algebras, `c, u : W ⟶ Z` and
`y ∈ W(k)`. A point `v ∈ W(k ⊕ T*)` of the trivial square-zero extension by the dual of a
finite-dimensional `k`-vector space `T` gives, for each `x ∈ T`, a point `f x ∈ W(k[ε])` by
evaluating `T* → k` at `x`; if `v` lies over `y`, the `f x` are tangent vectors at `y`.
A *tangent polynomial of rank `d`* of `(c, u)` at `y` is a polynomial `P` such that for such
`T` of dimension `d`, `v` and an endomorphism `A` of `T` with `x ↦ c (f x)` injective and
`u (f x) = c (f (A x))`, `P (t) = P (0) * det (1 - t A)` for all `t ∈ k`.

## Main definitions and results

* `CategoryTheory.Functor.tangentFamily`: the tangent vectors `f x ∈ W(k[ε])`, `x ∈ T`, given by
  a point of `W(k ⊕ T*)`; `tangentFamily_fst`: they lie over the base point.
* `CategoryTheory.Functor.IsTangentPoly`: `P` is a tangent polynomial of rank `d` of `(c, u)`
  at `y`.
* `CategoryTheory.Functor.isTangentPoly_C_mul_projectiveCharpolyRev`: tangent data `(T, v, A)`
  make `C a * det (1 - X A)` a tangent polynomial, for every `a ∈ k`.
* `CategoryTheory.Functor.forgetSMul`, `CategoryTheory.Functor.isTangentPoly_forget_smul`: on
  the affine line `A ↦ A`, the maps `c = id` and `u = λ •` have the tangent polynomial
  `C a * (1 - C λ * X)` of rank `1` at `0`.
* `CategoryTheory.Functor.IsTangentPoly.exists_eq_C_mul_charpolyRev`: over an infinite field,
  a tangent polynomial of rank `d` is `C (P 0) * det (1 - X M)` for a `d × d` matrix `M`.

## Attribution

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
`grh/src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.IsTangentPoly`):
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean
-/

public section

open CategoryTheory CommAlgCat Function Module Polynomial

universe u v

namespace CategoryTheory.Functor

variable {k : Type u} [Field k] {W Z : CommAlgCat.{u} k ⥤ Type v}

/-- For a point `v ∈ W(k ⊕ T*)`, the point `f x ∈ W(k[ε])` obtained from `x ∈ T` along the
evaluation `T* → k` at `x`. -/
noncomputable def tangentFamily (W : CommAlgCat.{u} k ⥤ Type v) {T : Type u} [AddCommGroup T]
    [Module k T] (v : W.obj (sqZeroExt (.of k k) (Dual k T))) (x : T) :
    W.obj (sqZeroExt (.of k k) k) :=
  W.map (sqZeroExtMap (Dual.eval k T x)) v

/-- The tangent vectors `f x` of a point `v` over `y` lie over `y`. -/
theorem tangentFamily_fst {T : Type u} [AddCommGroup T] [Module k T]
    {v : W.obj (sqZeroExt (.of k k) (Dual k T))} {y : W.obj (.of k k)}
    (hv : W.map (sqZeroExtFst _ _) v = y) (x : T) :
    W.map (sqZeroExtFst _ _) (W.tangentFamily v x) = y := by
  rw [tangentFamily, ← ConcreteCategory.comp_apply, ← W.map_comp, sqZeroExtMap_fst, hv]

/-- `P` is a tangent polynomial of rank `d` of the maps `c, u : W ⟶ Z` at `y ∈ W(k)`: there are
a `d`-dimensional `k`-vector space `T`, a point `v ∈ W(k ⊕ T*)` over `y`, whose tangent vectors
`f x = W.tangentFamily v x` lie over `y`, and `A ∈ End T`, with `x ↦ c (f x)` injective,
`u (f x) = c (f (A x))` for all `x`, and `P (t) = P (0) * det (1 - t A)` for all `t ∈ k`. -/
def IsTangentPoly (d : ℕ) (c u : W ⟶ Z) (y : W.obj (.of k k)) (P : k[X]) : Prop :=
  ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module k T) (_ : FiniteDimensional k T)
    (v : W.obj (sqZeroExt (.of k k) (Dual k T))) (A : Module.End k T),
    finrank k T = d ∧ W.map (sqZeroExtFst _ _) v = y ∧
    Function.Injective (c.app _ ∘ W.tangentFamily v) ∧
    (∀ x, u.app _ (W.tangentFamily v x) = c.app _ (W.tangentFamily v (A x))) ∧
    ∀ t : k, P.eval t = P.eval 0 * (1 - t • A).det

variable {d : ℕ} {c u : W ⟶ Z} {y : W.obj (.of k k)}

/-- Tangent data give tangent polynomials: if `v ∈ W(k ⊕ T*)` lies over `y`, `T` has dimension
`d`, `x ↦ c (f x)` is injective and `u (f x) = c (f (A x))`, then `C a * det (1 - X A)` is a
tangent polynomial of rank `d` of `(c, u)` at `y`. -/
theorem isTangentPoly_C_mul_projectiveCharpolyRev {T : Type u} [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] (v : W.obj (sqZeroExt (.of k k) (Dual k T)))
    (A : Module.End k T) (hd : finrank k T = d) (hv : W.map (sqZeroExtFst _ _) v = y)
    (hc : Function.Injective (c.app _ ∘ W.tangentFamily v))
    (hu : ∀ x, u.app _ (W.tangentFamily v x) = c.app _ (W.tangentFamily v (A x))) (a : k) :
    IsTangentPoly d c u y (C a * A.projectiveCharpolyRev) := by
  refine ⟨T, inferInstance, inferInstance, inferInstance, v, A, hd, hv, hc, hu, fun t ↦ ?_⟩
  simp [LinearMap.eval_projectiveCharpolyRev, LinearMap.projectiveDet_eq_det]

/-- Scaling by `l` on the affine line `forget : A ↦ A`, a natural endomorphism. -/
noncomputable def forgetSMul (l : k) : forget (CommAlgCat.{u} k) ⟶ forget (CommAlgCat.{u} k) where
  app A := TypeCat.ofHom fun a : A ↦ l • a
  naturality _ _ φ := by ext a; simp

/-- **A tangent polynomial on the affine line**: for `c = id` and `u = l •` on `A ↦ A`, at the
point `0`, `C a * (1 - C l * X)` is a tangent polynomial of rank `1`, with `T = k`, `v = (0, id)`
and `A = l • 1`. -/
theorem isTangentPoly_forget_smul (l a : k) :
    IsTangentPoly 1 (𝟙 _) (forgetSMul l) (0 : k) (C a * (1 - C l * X)) := by
  refine ⟨k, inferInstance, inferInstance, inferInstance,
    (TrivSqZeroExt.inr (LinearMap.id : Dual k k) : TrivSqZeroExt k (Dual k k)), l • 1,
    finrank_self k, by simp [sqZeroExtFst], fun x y h ↦ ?_, fun x ↦ ?_, fun t ↦ ?_⟩
  · simpa [tangentFamily, sqZeroExtMap] using congrArg TrivSqZeroExt.snd h
  · ext <;> simp [tangentFamily, sqZeroExtMap, forgetSMul]
  · have h1 : (1 : Module.End k k) - t • l • 1 = (1 - t * l) • 1 := by
      ext; simp
    rw [h1, LinearMap.det_smul, map_one, finrank_self]
    simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X, mul_zero, sub_zero, mul_one, pow_one]
    ring

/-- Over an infinite field, a tangent polynomial `P` of rank `d` is `C (P 0) * det (1 - X M)`
for a `d × d` matrix `M`, the matrix of `A` in a basis of `T`. -/
theorem IsTangentPoly.exists_eq_C_mul_charpolyRev [Infinite k] {P : k[X]}
    (hP : IsTangentPoly d c u y P) :
    ∃ M : Matrix (Fin d) (Fin d) k, P = C (P.eval 0) * M.charpolyRev := by
  obtain ⟨T, _, _, _, -, A, hd, -, -, -, hA⟩ := hP
  refine ⟨LinearMap.toMatrix (finBasisOfFinrankEq k T hd) (finBasisOfFinrankEq k T hd) A, ?_⟩
  rw [← LinearMap.projectiveCharpolyRev_eq_charpolyRev]
  exact eq_C_eval_zero_mul_projectiveCharpolyRev hA

end CategoryTheory.Functor
