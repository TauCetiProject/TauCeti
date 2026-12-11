/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.Tangent.Family
public import TauCeti.LinearAlgebra.Determinant.JacobianRatio

/-!
# Tangent polynomials of two maps at a point

Let `k` be a field, `W, Z : CommAlgCat k ⥤ Type v` functors, `c, u : W ⟶ Z` and `y ∈ W(k)`. A point
`v ∈ W(k ⊕ T*)` of the trivial square-zero extension by the dual of a finite-dimensional `k`-vector
space `T` gives, for each `x ∈ T`, a point `f x ∈ W(k[ε])` by evaluating `T* → k` at `x`; if `v`
lies over `y`, the `f x` are tangent vectors at `y`. A *tangent polynomial of rank `d`* of `(c, u)`
at `y` is a polynomial `P` for which there exist `T` of dimension `d`, `v` over `y` and an
endomorphism `A` of `T` with `x ↦ c (f x)` injective, `u (f x) = c (f (A x))` and
`P (t) = P (0) * det (1 - t A)` for all `t ∈ k`; `IsTangentPoly` is stated over a field. In the
linear case this computes a Jacobian ratio: if `c : T →ₗ[k] V` is injective, `finrank k T =
finrank k V`, `P (1) ≠ 0` and `N ∘ (c A - c) = t • c A - c` for `N : End V`, then
`det N = P (t) / P (1)` (`LinearMap.det_eq_eval_div_eval_one`).

## Main definitions and results

* `TauCeti.FunctorOfPoints.IsTangentPoly`, `isTangentPoly_iff`: tangent polynomials of rank `d`.
* `isTangentPoly_C_mul_projectiveCharpolyRev`: tangent data give the tangent polynomials of `A`.
* `isTangentPoly_forgetSMul`: on the affine line, `(id, λ •)` has `C a * (1 - C λ * X)` at `0`.
* `isTangentPoly_self`: for `u = c` (so `A = 1`), `C a * (1 - X) ^ d` is a tangent polynomial.
* `IsTangentPoly.exists_eq_C_mul_charpolyRev`: over an infinite field, a tangent polynomial of
  rank `d` is `C (P 0) * det (1 - X M)` for a `d × d` matrix `M`.
* `IsTangentPoly.natDegree_le`: over an infinite field, it has degree at most `d`.
* `eq_zero_of_app_tangentFamily_eq`: if `P (1) ≠ 0`, the only tangent vector `f x` with
  `c (f x) = u (f x)` is `f 0`.

## Attribution

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
`grh/src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.IsTangentPoly`):
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean
-/

public section

open CategoryTheory CommAlgCat Function Module Polynomial

universe u v

namespace TauCeti.FunctorOfPoints

variable {k : Type u} [Field k] {W Z : CommAlgCat.{u} k ⥤ Type v}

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

/-- Unfolding `IsTangentPoly` into its tangent data. -/
theorem isTangentPoly_iff {P : k[X]} : IsTangentPoly d c u y P ↔
    ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module k T) (_ : FiniteDimensional k T)
      (v : W.obj (sqZeroExt (.of k k) (Dual k T))) (A : Module.End k T),
      finrank k T = d ∧ W.map (sqZeroExtFst _ _) v = y ∧
      Function.Injective (c.app _ ∘ W.tangentFamily v) ∧
      (∀ x, u.app _ (W.tangentFamily v x) = c.app _ (W.tangentFamily v (A x))) ∧
      ∀ t : k, P.eval t = P.eval 0 * (1 - t • A).det :=
  Iff.rfl

/-- Tangent data give tangent polynomials: if `v ∈ W(k ⊕ T*)` lies over `y`, `T` has dimension
`d`, `x ↦ c (f x)` is injective and `u (f x) = c (f (A x))`, then `C a * det (1 - X A)` is a
tangent polynomial of rank `d` of `(c, u)` at `y`. -/
theorem isTangentPoly_C_mul_projectiveCharpolyRev {T : Type u} [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] (v : W.obj (sqZeroExt (.of k k) (Dual k T)))
    (A : Module.End k T) (hd : finrank k T = d) (hv : W.map (sqZeroExtFst _ _) v = y)
    (hc : Function.Injective (c.app _ ∘ W.tangentFamily v))
    (hu : ∀ x, u.app _ (W.tangentFamily v x) = c.app _ (W.tangentFamily v (A x))) (a : k) :
    IsTangentPoly d c u y (C a * A.projectiveCharpolyRev) :=
  ⟨T, _, _, ‹_›, v, A, hd, hv, hc, hu, fun t ↦ by
    simp [LinearMap.eval_projectiveCharpolyRev, LinearMap.projectiveDet_eq_det]⟩

/-- **A tangent polynomial on the affine line**: for `c = id` and `u = l •` on `A ↦ A`, at the
point `0`, `C a * (1 - C l * X)` is a tangent polynomial of rank `1`. -/
theorem isTangentPoly_forgetSMul (l a : k) :
    IsTangentPoly 1 (𝟙 _) (forgetSMul l) (0 : k) (C a * (1 - C l * X)) := by
  -- the witnesses are `T = k`, `v = (0, id) ∈ k ⊕ k*` and `A = l • id`
  let v : TrivSqZeroExt k (Dual k k) := TrivSqZeroExt.inr LinearMap.id
  have hf (x : k) : (forget _).tangentFamily v x = (TrivSqZeroExt.inr x : TrivSqZeroExt k k) := by
    simp [Functor.tangentFamily_def, sqZeroExtMap, v]
  have h := isTangentPoly_C_mul_projectiveCharpolyRev (c := 𝟙 _) (u := forgetSMul l)
    (y := (0 : k)) v (l • LinearMap.id) (finrank_self k) (by simp [sqZeroExtFst, v])
    (fun x y h ↦ TrivSqZeroExt.inr_injective (R := k) (by simpa [hf] using h))
    (fun x ↦ by simp [hf, smul_smul]) a
  rwa [LinearMap.projectiveCharpolyRev_smul_id, finrank_self, pow_one] at h

/-- For `u = c` the endomorphism is `A = 1`: if `v ∈ W(k ⊕ T*)` lies over `y`, `T` has dimension
`d` and `x ↦ c (f x)` is injective, then `C a * (1 - X) ^ d` is a tangent polynomial of rank `d`
of `(c, c)` at `y`. -/
theorem isTangentPoly_self {T : Type u} [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (v : W.obj (sqZeroExt (.of k k) (Dual k T))) (hd : finrank k T = d)
    (hv : W.map (sqZeroExtFst _ _) v = y) (hc : Function.Injective (c.app _ ∘ W.tangentFamily v))
    (a : k) : IsTangentPoly d c c y (C a * (1 - X) ^ d) := by
  have h := isTangentPoly_C_mul_projectiveCharpolyRev (u := c) v ((1 : k) • LinearMap.id) hd hv hc
    (fun x ↦ by simp) a
  rwa [LinearMap.projectiveCharpolyRev_smul_id, hd, C_1, one_mul] at h

/-- Over an infinite field, a tangent polynomial `P` of rank `d` is `C (P 0) * det (1 - X M)`
for a `d × d` matrix `M`, the matrix of `A` in a basis of `T`. -/
theorem IsTangentPoly.exists_eq_C_mul_charpolyRev [Infinite k] {P : k[X]}
    (hP : IsTangentPoly d c u y P) :
    ∃ M : Matrix (Fin d) (Fin d) k, P = C (P.eval 0) * M.charpolyRev := by
  obtain ⟨T, _, _, _, -, A, hd, -, -, -, hA⟩ := isTangentPoly_iff.1 hP
  exact ⟨_, (eq_C_eval_zero_mul_projectiveCharpolyRev hA).trans <| congrArg (C _ * ·) <|
    LinearMap.projectiveCharpolyRev_eq_charpolyRev (finBasisOfFinrankEq k T hd) A⟩

/-- Over an infinite field, a tangent polynomial of rank `d` has degree at most `d`. -/
theorem IsTangentPoly.natDegree_le [Infinite k] {P : k[X]} (hP : IsTangentPoly d c u y P) :
    P.natDegree ≤ d := by
  obtain ⟨T, _, _, _, -, A, rfl, -, -, -, hA⟩ := isTangentPoly_iff.1 hP
  rw [eq_C_eval_zero_mul_projectiveCharpolyRev hA]
  exact (natDegree_C_mul_le _ _).trans (LinearMap.natDegree_projectiveCharpolyRev_le_finrank A)

/-- **Coincident tangent vectors are trivial.** For tangent data `(T, v, A)` with
`P (t) = P (0) * det (1 - t A)` for all `t` and `P (1) ≠ 0`, a tangent vector `f x` with
`c (f x) = u (f x)` has `x = 0`: then `x = A x`, and `1 - A` is invertible. -/
theorem eq_zero_of_app_tangentFamily_eq {T : Type u} [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] {v : W.obj (sqZeroExt (.of k k) (Dual k T))} {A : Module.End k T}
    {P : k[X]} (hc : Function.Injective (c.app _ ∘ W.tangentFamily v))
    (hu : ∀ x, u.app _ (W.tangentFamily v x) = c.app _ (W.tangentFamily v (A x)))
    (hP : ∀ t : k, P.eval t = P.eval 0 * (1 - t • A).det) (hP1 : P.eval 1 ≠ 0) {x : T}
    (hx : c.app _ (W.tangentFamily v x) = u.app _ (W.tangentFamily v x)) : x = 0 := by
  have hA : (1 - A).det ≠ 0 := fun h ↦ hP1 (by rw [hP 1, one_smul, h, mul_zero])
  have hxA : x = A x := hc (hx.trans (hu x))
  refine ((1 - A).equivOfDetNeZero hA).injective (?_ : (1 - A) x = (1 - A) 0)
  rw [map_zero, LinearMap.sub_apply, one_apply_eq_self, ← hxA, sub_self]

end TauCeti.FunctorOfPoints
