/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic

/-!
# Limits of tuples along a cocharacter and orbit closures

Let `G` be an affine group over an infinite field `k`, with coordinate Hopf algebra `H`, and let
`x = (x i)` be a finite family of points of `G(k)`. Let `λ` be a cocharacter of `G` such that each
`x i` lies in the dynamic parabolic `P(λ)`. Then the family of the limits
`lim_{t → 0} λ(t) * x i * λ(t)⁻¹` lies in the closure of the orbit of `x` under simultaneous
conjugation by `G(k)`.

The regular functions on the power `G ^ ι` are the elements of the tensor power of `H`. The
statement about the closure says that a regular function which vanishes on the orbit of `x`
vanishes at the limit. So a regular function which is constant on the orbit, for example an
invariant function, has the same value at `x` and at the limit. If the orbit of `x` is closed,
then the limit is conjugate to `x`.

## Main definitions

* `TauCeti.evalTuple`: the value of a regular function on `G ^ ι` at a family of points.

## Main results

* `TauCeti.Cocharacter.evalTuple_limit_eq_zero`: the limit lies in the closure of the orbit.
* `TauCeti.Cocharacter.evalTuple_limit_eq`: a function which is constant on the orbit does not
  separate `x` from the limit.
* `TauCeti.Cocharacter.exists_limit_eq_conj`: if the orbit is closed, then the limit lies in it.

## References

* R. W. Richardson, *Conjugacy classes of n-tuples in Lie algebras and algebraic groups*, Duke Math.
  J. 57 (1988), 1-35.
* [G. Böckle, M. Harris, C. Khare, J. Thorne, *`Ĝ`-local systems on smooth projective curves are
  potentially automorphic*, §3.1](https://arxiv.org/abs/1609.03491)
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.3.2](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv TauCeti.Cocharacter
open scoped TensorProduct

namespace TauCeti

variable {k H ι : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Fintype ι]

section Eval

variable {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The value of a regular function on `G ^ ι` at a family of `A`-valued points of `G`. -/
noncomputable def evalTuple (x : ι → WithConv (H →ₐ[k] A)) : (⨂[k] _ : ι, H) →ₐ[k] A :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k ι A).compLinearMap fun i ↦ (x i).ofConv.toLinearMap)
    (by simp) (by simp [Finset.prod_mul_distrib])

@[simp]
theorem evalTuple_tprod (x : ι → WithConv (H →ₐ[k] A)) (h : ι → H) :
    evalTuple x (PiTensorProduct.tprod k h) = ∏ i, (x i).ofConv (h i) := by
  simp [evalTuple, PiTensorProduct.liftAlgHom]

theorem evalTuple_mapValue (φ : A →ₐ[k] B) (x : ι → WithConv (H →ₐ[k] A)) :
    evalTuple (fun i ↦ AlgHom.mapValue φ (x i)) = φ.comp (evalTuple x) := by
  classical
  refine AlgHom.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun h ↦ ?_))
  simp [map_prod]

end Eval

namespace Cocharacter

variable {l : H →ₐc[k] LaurentPolynomial k} {x : ι → WithConv (H →ₐ[k] k)}
  (hx : ∀ i, x i ∈ parabolic k l)

private theorem evalTuple_extend_eval (f : ⨂[k] _ : ι, H) (u : kˣ) :
    (evalTuple (fun i ↦ extend k l ⟨x i, hx i⟩) f).eval (u : k) =
      evalTuple (fun i ↦ pointsHom k l u * x i * (pointsHom k l u)⁻¹) f := by
  have h (i : ι) : AlgHom.mapValue (Polynomial.aeval (u : k)) (extend k l ⟨x i, hx i⟩) =
      pointsHom k l u * x i * (pointsHom k l u)⁻¹ := by
    let e : LaurentPolynomial k →ₐ[k] k := laurentEval (R := k) u
    have he : e.comp Polynomial.toLaurentAlg = Polynomial.aeval (u : k) := by
      ext
      simp [e]
    have hu : Units.map e.toMonoidHom (LaurentPolynomial.genericUnit k) = u := by
      ext
      simp [e]
    have hc : e.comp (IsScalarTower.toAlgHom k k (LaurentPolynomial k)) = AlgHom.id k k :=
      Subsingleton.elim _ _
    have h1 : AlgHom.mapValue e (conjugate k l (x i)) =
        pointsHom k l u * x i * (pointsHom k l u)⁻¹ := by
      rw [mapValue_conjugate, hu, hc]
      simp
    rw [← h1, ← ofPolyPoint_extend ⟨x i, hx i⟩, ← he, AlgHom.mapValue_comp, MonoidHom.comp_apply,
      ofPolyPoint_apply, AlgHom.mapValue_apply Polynomial.toLaurentAlg]
    rfl
  rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, ← evalTuple_mapValue]
  simp only [h]

variable [Infinite k]

/-- **The limit lies in the closure of the orbit.** A regular function on `G ^ ι` which vanishes on
the orbit of `x` under simultaneous conjugation vanishes at the limit of `x` along `λ`. -/
theorem evalTuple_limit_eq_zero (f : ⨂[k] _ : ι, H)
    (hf : ∀ g : WithConv (H →ₐ[k] k), evalTuple (fun i ↦ g * x i * g⁻¹) f = 0) :
    evalTuple (fun i ↦ limit k l ⟨x i, hx i⟩) f = 0 := by
  have h0 : evalTuple (fun i ↦ extend k l ⟨x i, hx i⟩) f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono (fun a ha ↦ ?_)
      (Set.finite_singleton (0 : k)).infinite_compl)
    have h1 := evalTuple_extend_eval hx f (Units.mk0 a ha)
    rw [hf] at h1
    exact h1
  have h2 (i : ι) : limit k l ⟨x i, hx i⟩ =
      AlgHom.mapValue (Polynomial.aeval (0 : k)) (extend k l ⟨x i, hx i⟩) := by
    rw [limit_apply, evalZeroPoint_apply, AlgHom.mapValue_apply]
    rfl
  simp only [h2]
  rw [evalTuple_mapValue, AlgHom.comp_apply, h0, map_zero]

/-- A regular function on `G ^ ι` which is constant on the orbit of `x` under simultaneous
conjugation has the same value at `x` and at the limit of `x` along `λ`. -/
theorem evalTuple_limit_eq (f : ⨂[k] _ : ι, H)
    (hf : ∀ g : WithConv (H →ₐ[k] k), evalTuple (fun i ↦ g * x i * g⁻¹) f = evalTuple x f) :
    evalTuple (fun i ↦ limit k l ⟨x i, hx i⟩) f = evalTuple x f := by
  have h := evalTuple_limit_eq_zero hx (f - algebraMap k _ (evalTuple x f)) fun g ↦ by
    rw [map_sub, hf g, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rwa [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h

/-- If the orbit of `x` under simultaneous conjugation is closed, then the limit of `x` along `λ` is
conjugate to `x`. Closed means that the orbit is the set of zeros of a set `S` of regular functions
on `G ^ ι`. -/
theorem exists_limit_eq_conj (S : Set (⨂[k] _ : ι, H))
    (hS : ∀ y : ι → WithConv (H →ₐ[k] k),
      (∀ f ∈ S, evalTuple y f = 0) ↔ ∃ g : WithConv (H →ₐ[k] k), ∀ i, y i = g * x i * g⁻¹) :
    ∃ g : WithConv (H →ₐ[k] k), ∀ i, limit k l ⟨x i, hx i⟩ = g * x i * g⁻¹ :=
  (hS _).mp fun f hf ↦ evalTuple_limit_eq_zero hx f fun g ↦
    (hS _).mpr ⟨g, fun _ ↦ rfl⟩ f hf

end Cocharacter

end TauCeti
