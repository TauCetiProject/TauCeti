/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Tower
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.RingTheory.PiTensorProduct.Map

/-!
# Limits of tuples along a cocharacter and orbit closures

Let `k` be an integral domain with infinitely many units, for example an infinite field. Let `G` be
an affine group over `k`, with coordinate Hopf algebra `H`, and let `x = (x i)` be a finite family
of points of `G(k)`. Let `λ` be a cocharacter of `G` such that each `x i` lies in the dynamic
parabolic `P(λ)`. Then the family of the limits `lim_{t → 0} λ(t) * x i * λ(t)⁻¹` lies in the
closure of the set of the conjugates `λ(u) * x * λ(u)⁻¹` for units `u`. So it lies in the closure of
the orbit of `x` under simultaneous conjugation by each subgroup of `G(k)` that contains the points
`λ(u)`, for example `G(k)` itself or the points of the identity component.

The regular functions on the power `G ^ ι` are the elements of the tensor power of `H`. The value of
such a function at `x` is its image under `PiTensorProduct.productMap fun i ↦ (x i).ofConv`. The
statement about the closure says that a regular function which vanishes at the conjugates by `λ(u)`
vanishes at the limit. So a regular function which is constant on these conjugates, for example an
invariant function, has the same value at `x` and at the limit. If the orbit of `x` under a subgroup
as above is closed, then the limit is conjugate to `x` by an element of this subgroup.

## Main results

* `TauCeti.Cocharacter.productMap_limit_eq_zero`: the limit lies in the closure of the set of
  conjugates by `λ(u)`.
* `TauCeti.Cocharacter.productMap_limit_eq`: a function which is constant on these conjugates does
  not separate `x` from the limit.
* `TauCeti.Cocharacter.tupleEval_limit`: for a commutative `H`, a function that is invariant under
  simultaneous conjugation has the same value at `x` and at the limit.
* `TauCeti.Cocharacter.exists_limit_eq_conj`: if the orbit under a subgroup that contains each
  `λ(u)` is closed, then the limit lies in it.

## References

* R. W. Richardson, *Conjugacy classes of n-tuples in Lie algebras and algebraic groups*, Duke Math.
  J. 57 (1988), 1-35.
* [G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, §3.1](https://arxiv.org/abs/1609.03491)
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.3.2](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv TauCeti.Cocharacter
open scoped TensorProduct

namespace TauCeti

variable {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Fintype ι]

namespace Cocharacter

variable {l : H →ₐc[k] LaurentPolynomial k} {x : ι → WithConv (H →ₐ[k] k)}
  (hx : ∀ i, x i ∈ parabolic k l)

private theorem eval_productMap_extend (f : ⨂[k] _ : ι, H) (u : kˣ) :
    (PiTensorProduct.productMap (fun i ↦ (extend k l ⟨x i, hx i⟩).ofConv) f).eval (u : k) =
      PiTensorProduct.productMap
        (fun i ↦ (pointsHom k l u * x i * (pointsHom k l u)⁻¹).ofConv) f := by
  have h (i : ι) : toConv ((Polynomial.aeval (u : k)).comp (extend k l ⟨x i, hx i⟩).ofConv) =
      pointsHom k l u * x i * (pointsHom k l u)⁻¹ := by
    simpa only [AlgHom.restrictScalars_self] using toConv_aeval_unit_comp_extend ⟨x i, hx i⟩ u
  rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, PiTensorProduct.comp_productMap]
  simp only [← h, ofConv_toConv]

/-- A function on `G ^ ι` that is invariant under simultaneous conjugation has the same value at `x`
and at the limit of `x` along `λ`. The base `k` is an arbitrary commutative ring, because the
invariance holds at the generic point of `λ`. -/
theorem tupleEval_limit {H : Type*} [CommRing H] [HopfAlgebra k H] [DecidableEq ι]
    {l : H →ₐc[k] LaurentPolynomial k} {x : ι → WithConv (H →ₐ[k] k)}
    (hx : ∀ i, x i ∈ parabolic k l) {f : ⨂[k] _ : ι, H}
    (hf : f ∈ HopfAlgebra.tupleInvariants k H ι) :
    HopfAlgebra.tupleEval (fun i ↦ limit k l ⟨x i, hx i⟩) f = HopfAlgebra.tupleEval x f := by
  -- The value along the extension of the conjugates to the affine line is constant.
  have h : HopfAlgebra.tupleEval (fun i ↦ extend k l ⟨x i, hx i⟩) f =
      algebraMap k (Polynomial k) (HopfAlgebra.tupleEval x f) := by
    have hinj : Function.Injective
        (Polynomial.toLaurentAlg.restrictScalars k : Polynomial k →ₐ[k] LaurentPolynomial k) :=
      Polynomial.toLaurent_injective
    have he (i : ι) : AlgHom.mapValue (Polynomial.toLaurentAlg.restrictScalars k)
        (extend k l ⟨x i, hx i⟩) =
          genericPoint k l * constPoint k (x i) * (genericPoint k l)⁻¹ := by
      rw [AlgHom.mapValue_apply, ← ofPolyPoint_apply, ofPolyPoint_extend, conjugate_apply]
    apply hinj
    simp only [HopfAlgebra.map_tupleEval, he, HopfAlgebra.tupleEval_conj hf, AlgHom.commutes]
    simp only [constPoint_apply, ← AlgHom.mapValue_apply, ← HopfAlgebra.map_tupleEval,
      IsScalarTower.toAlgHom_apply]
  simp only [limit_apply, evalZeroPoint_def, ← HopfAlgebra.map_tupleEval, h, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]

variable [IsDomain k] [Infinite kˣ]

/-- **The limit lies in the closure of the conjugates along `λ`.** A regular function on `G ^ ι`
which vanishes at `λ(u) * x * λ(u)⁻¹` for each unit `u` vanishes at the limit of `x` along `λ`. In
particular this holds if the function vanishes on the orbit of `x` under simultaneous conjugation by
a subgroup that contains each `λ(u)`. -/
theorem productMap_limit_eq_zero (f : ⨂[k] _ : ι, H)
    (hf : ∀ u : kˣ, PiTensorProduct.productMap
      (fun i ↦ (pointsHom k l u * x i * (pointsHom k l u)⁻¹).ofConv) f = 0) :
    PiTensorProduct.productMap (fun i ↦ (limit k l ⟨x i, hx i⟩).ofConv) f = 0 := by
  have h0 : PiTensorProduct.productMap (fun i ↦ (extend k l ⟨x i, hx i⟩).ofConv) f = 0 := by
    exact Polynomial.eq_zero_of_infinite_isRoot _
      (Set.infinite_of_injective_forall_mem (Units.val_injective (α := k)) fun u ↦
        (eval_productMap_extend hx f u).trans (hf u))
  have h2 (i : ι) : (limit k l ⟨x i, hx i⟩).ofConv =
      (Polynomial.aeval (0 : k)).comp (extend k l ⟨x i, hx i⟩).ofConv := by
    rw [limit_apply, evalZeroPoint_apply, ofConv_toConv, AlgHom.restrictScalars_self]
  simp only [h2]
  rw [← PiTensorProduct.comp_productMap, AlgHom.comp_apply, h0, map_zero]

/-- A regular function on `G ^ ι` which has the same value at `x` and at `λ(u) * x * λ(u)⁻¹` for
each unit `u` has the same value at `x` and at the limit of `x` along `λ`. -/
theorem productMap_limit_eq (f : ⨂[k] _ : ι, H)
    (hf : ∀ u : kˣ, PiTensorProduct.productMap
      (fun i ↦ (pointsHom k l u * x i * (pointsHom k l u)⁻¹).ofConv) f =
        PiTensorProduct.productMap (fun i ↦ (x i).ofConv) f) :
    PiTensorProduct.productMap (fun i ↦ (limit k l ⟨x i, hx i⟩).ofConv) f =
      PiTensorProduct.productMap (fun i ↦ (x i).ofConv) f := by
  have h := productMap_limit_eq_zero hx
      (f - algebraMap k _ (PiTensorProduct.productMap (fun i ↦ (x i).ofConv) f)) fun u ↦ by
    rw [map_sub, hf u, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rwa [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h

/-- Let `K` be a subgroup of `G(k)` that contains each `λ(u)`. If the orbit of `x` under
simultaneous conjugation by `K` is closed, then the limit of `x` along `λ` is conjugate to `x` by an
element of `K`. Closed means that the orbit is the set of zeros of a set `S` of regular functions
on `G ^ ι`. -/
theorem exists_limit_eq_conj {K : Subgroup (WithConv (H →ₐ[k] k))}
    (hK : ∀ u : kˣ, pointsHom k l u ∈ K) (S : Set (⨂[k] _ : ι, H))
    (hS : ∀ y : ι → WithConv (H →ₐ[k] k),
      (∀ f ∈ S, PiTensorProduct.productMap (fun i ↦ (y i).ofConv) f = 0) ↔
        ∃ g ∈ K, ∀ i, y i = g * x i * g⁻¹) :
    ∃ g ∈ K, ∀ i, limit k l ⟨x i, hx i⟩ = g * x i * g⁻¹ :=
  (hS _).mp fun f hf ↦ productMap_limit_eq_zero hx f fun u ↦
    (hS _).mpr ⟨pointsHom k l u, hK u, fun _ ↦ rfl⟩ f hf

end Cocharacter

end TauCeti
