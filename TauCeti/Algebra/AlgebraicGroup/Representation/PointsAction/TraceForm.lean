/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.RepresentationTheory.Semisimple.TraceForm
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Complete reducibility of a comodule and the trace form

Let `G` be an affine group over a field `k`, and let `M` be a finite-dimensional comodule with
coefficient matrix `Y`. This file gives a criterion for the complete reducibility of `M` through
finitely many identities between functions on `G`: there are rational points `g₁, …, gᵣ` and
functions `c₁, …, cᵣ` with `Y = ∑ₗ cₗ Y(gₗ)`, and the Gram matrix `(tr(Y(gₗ) Y(gₘ)))` is invertible.
In this form the criterion can be moved between base fields. By the first condition, a subspace
stable under the points `gₗ` is a subcomodule; the second makes the trace pairing nondegenerate on
the span of the values `Y(g)`, so the points act semisimply.

Over an algebraically closed field of characteristic zero, and for `G` of finite type, the criterion
is also necessary.

## Main results

* `TauCeti.Comodule.toMatrix_basePointsRepresentation`: the matrix of the action of a point.
* `TauCeti.Comodule.isCompletelyReducible_of_det_trace_ne_zero`: the trace criterion.
* `TauCeti.Comodule.IsCompletelyReducible.exists_det_trace_ne_zero`: its converse in characteristic
  zero.
-/

public section

open Module WithConv
open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w

section Matrix

variable {R : Type u} {H : Type v} {M : Type w} {ι : Type*} [CommSemiring R] [Semiring H]
  [HopfAlgebra R H] [AddCommMonoid M] [Module R M] [Comodule R H M] [Fintype ι]
  (b : Basis ι R M)

/-- The matrix of the action of a base-valued point is the value of the coefficient matrix at that
point. -/
@[simp]
theorem toMatrix_basePointsRepresentation [DecidableEq ι] (g : WithConv (H →ₐ[R] R)) :
    LinearMap.toMatrix b b (basePointsRepresentation (H := H) M g) =
      (coefficientMatrix (C := H) b).map g.ofConv := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, coefficientMatrix_apply, apply_matrixCoefficient,
    Basis.coord_apply]

/-- The trace pairing of the actions of two base-valued points, in terms of the coefficient
matrix. -/
theorem trace_basePointsRepresentation_mul (g h : WithConv (H →ₐ[R] R)) :
    LinearMap.trace R M (basePointsRepresentation (H := H) M g *
        basePointsRepresentation (H := H) M h) =
      ((coefficientMatrix (C := H) b).map g.ofConv *
        (coefficientMatrix (C := H) b).map h.ofConv).trace := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R b, LinearMap.toMatrix_mul,
    toMatrix_basePointsRepresentation, toMatrix_basePointsRepresentation]

end Matrix

variable {k : Type u} {H : Type v} {M : Type w} {ι : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M]

/-- If the coefficient matrix `Y` is a combination `∑ₗ cₗ Y(gₗ)` of its values at points `gₗ`, then
the coaction is `m ↦ ∑ₗ gₗ m ⊗ cₗ`. -/
private theorem coact_eq_sum_basePointsRepresentation [Finite ι] (b : Basis ι k M)
    {κ : Type*} [Fintype κ] {g : κ → H →ₐ[k] k} {c : κ → H}
    (hc : ∀ i j, ∑ l, g l (coefficientMatrix (C := H) b i j) • c l =
      coefficientMatrix (C := H) b i j) (m : M) :
    coact (R := k) (C := H) m =
      ∑ l, basePointsRepresentation (H := H) M (toConv (g l)) m ⊗ₜ[k] c l := by
  classical
  have := Fintype.ofFinite ι
  have h : coact (R := k) (C := H) (M := M) = ∑ l, (TensorProduct.mk k M H).flip (c l) ∘ₗ
      basePointsRepresentation (H := H) M (toConv (g l)) := b.ext fun j ↦ by
    have hv (l : κ) : basePointsRepresentation (H := H) M (toConv (g l)) (b j) =
        ∑ i, g l (coefficientMatrix (C := H) b i j) • b i := by
      rw [← b.sum_repr (basePointsRepresentation (H := H) M (toConv (g l)) (b j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← LinearMap.toMatrix_apply, toMatrix_basePointsRepresentation, Matrix.map_apply,
        ofConv_toConv]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, hv, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
    rw [coact_basis_eq_sum_coefficientMatrix, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← TensorProduct.tmul_sum, hc]
  simpa using LinearMap.congr_fun h m

/-- **A trace criterion for complete reducibility.** Let `Y` be the coefficient matrix of a comodule
of an affine group over a field. Suppose that `Y` is a combination `∑ₗ cₗ Y(gₗ)` of its values at
finitely many rational points `gₗ`, with functions `cₗ` on the group as coefficients, and that the
Gram matrix of the traces `tr(Y(gₗ) Y(gₘ))` is invertible. Then the comodule is completely
reducible. This holds in every characteristic. -/
theorem isCompletelyReducible_of_det_trace_ne_zero [Fintype ι] (b : Basis ι k M) {κ : Type*}
    [Fintype κ] [DecidableEq κ] (g : κ → H →ₐ[k] k) (c : κ → H)
    (hc : ∀ i j, ∑ l, g l (coefficientMatrix (C := H) b i j) • c l =
      coefficientMatrix (C := H) b i j)
    (hdet : (Matrix.of fun l m ↦ ((coefficientMatrix (C := H) b).map (g l) *
      (coefficientMatrix (C := H) b).map (g m)).trace).det ≠ 0) :
    IsCompletelyReducible k H M := by
  classical
  let ρ : Representation k (WithConv (H →ₐ[k] k)) M := basePointsRepresentation (H := H) M
  let v (l : κ) : End k M := ρ (toConv (g l))
  have hρ (x : WithConv (H →ₐ[k] k)) : ρ x = ∑ l, x.ofConv (c l) • v l := by
    refine (LinearMap.toMatrix b b).injective ?_
    ext i j
    rw [toMatrix_basePointsRepresentation, Matrix.map_apply, ← hc i j]
    simp [v, ρ, Matrix.sum_apply, mul_comm]
  -- The operators `v l` span the image of the points, so the points act semisimply.
  have hspan : Submodule.span k (Set.range v) = Submodule.span k (Set.range ρ) := by
    refine le_antisymm (Submodule.span_mono (Set.range_subset_iff.mpr fun l ↦ ⟨_, rfl⟩))
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x ↦ ?_))
    rw [hρ x]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hss : ρ.IsSemisimpleRepresentation := by
    refine ρ.isSemisimpleRepresentation_of_det_trace_mul_ne_zero hspan ?_
    simpa only [v, ρ, trace_basePointsRepresentation_mul b, ofConv_toConv] using hdet
  -- A subspace stable under the points is a subcomodule, by the formula for the coaction.
  refine .of_exists_isCompl fun W ↦ ?_
  obtain ⟨Q, hQ⟩ := hss.exists_isCompl
    ⟨W.toSubmodule, fun x _ hm ↦ basePointsRepresentation_mem W x hm⟩
  refine ⟨Subcomodule.ofSubmodule Q.toSubmodule fun m hm ↦ ?_,
    Subrepresentation.isCompl_toSubmodule.2 hQ⟩
  rw [coact_eq_sum_basePointsRepresentation b hc]
  exact Submodule.sum_mem _ fun l _ ↦
    ⟨⟨_, Q.apply_mem_toSubmodule (toConv (g l)) hm⟩ ⊗ₜ c l, by simp [ρ]⟩

/-- Every linear functional of the operators of the points is a regular function of the points. -/
private theorem exists_forall_apply_eq_basePointsRepresentation [Finite ι] (b : Basis ι k M)
    (φ : End k M →ₗ[k] k) :
    ∃ c : H, ∀ x : WithConv (H →ₐ[k] k),
      x.ofConv c = φ (basePointsRepresentation (H := H) M x) := by
  classical
  have := Fintype.ofFinite ι
  let Y := coefficientMatrix (C := H) b
  refine ⟨∑ i, ∑ j, φ ((LinearMap.toMatrix b b).symm (Matrix.single i j 1)) • Y i j, fun x ↦ ?_⟩
  have : basePointsRepresentation (H := H) M x = ∑ i, ∑ j, x.ofConv (Y i j) •
      (LinearMap.toMatrix b b).symm (Matrix.single i j 1) := by
    refine (LinearMap.toMatrix b b).injective ?_
    rw [toMatrix_basePointsRepresentation, Matrix.matrix_eq_sum_single (Matrix.map _ _)]
    simp [Y, Matrix.smul_single]
  rw [this]
  simp [mul_comm]

/-- **The trace criterion for complete reducibility is necessary in characteristic zero.** The
coefficient matrix `Y` of a completely reducible comodule of an affine group of finite type over an
algebraically closed field of characteristic zero is a combination of its values at finitely
many points `gₗ`, with functions on the group as coefficients, such that the Gram matrix of the
traces `tr(Y(gₗ) Y(gₘ))` is invertible. -/
theorem IsCompletelyReducible.exists_det_trace_ne_zero [CharZero k] [IsAlgClosed k]
    [Algebra.FiniteType k H] [Fintype ι] (b : Basis ι k M)
    (h : IsCompletelyReducible k H M) :
    ∃ (r : ℕ) (g : Fin r → H →ₐ[k] k) (c : Fin r → H),
      (∀ i j, ∑ l, g l (coefficientMatrix (C := H) b i j) • c l =
        coefficientMatrix (C := H) b i j) ∧
      (Matrix.of fun l m ↦ ((coefficientMatrix (C := H) b).map (g l) *
        (coefficientMatrix (C := H) b).map (g m)).trace).det ≠ 0 := by
  classical
  have : IsReduced H := HopfAlgebra.isReduced_of_charZero k H
  let ρ : Representation k (WithConv (H →ₐ[k] k)) M := basePointsRepresentation (H := H) M
  have : Module.Finite k M := .of_basis b
  have : ρ.IsSemisimpleRepresentation := h.isSemisimpleRepresentation_basePointsRepresentation
  -- Choose points whose operators form a basis of the span of all of them.
  obtain ⟨v, hv, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range ρ)
  choose g hg using hv
  let f := Fintype.linearCombination k v
  obtain ⟨p, hp⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hli))
  have hfp {x : End k M} (hx : x ∈ Submodule.span k (Set.range ρ)) : f (p x) = x := by
    rw [← hspan, ← Fintype.range_linearCombination] at hx
    obtain ⟨a, rfl⟩ := hx
    exact congrArg f (LinearMap.congr_fun hp a)
  -- The coordinates of the operator of a point are regular functions of the point.
  choose c hc using fun l ↦
    exists_forall_apply_eq_basePointsRepresentation (H := H) b (LinearMap.proj l ∘ₗ p)
  refine ⟨_, fun l ↦ (g l).ofConv, c, fun i j ↦ ?_, ?_⟩
  · refine eq_of_forall_algHom_apply_eq (k := k) (K := k) fun x ↦ ?_
    have h := congrArg (fun y ↦ LinearMap.toMatrix b b y i j)
      (hfp (Submodule.subset_span ⟨toConv x, rfl⟩))
    simp only [f, Fintype.linearCombination_apply, ← hg] at h
    rw [toMatrix_basePointsRepresentation] at h
    have hc' (l) : p (ρ (toConv x)) l = x (c l) := (hc l (toConv x)).symm
    have h' : ∑ l, x (c l) * (g l).ofConv (coefficientMatrix (C := H) b i j) =
        x (coefficientMatrix (C := H) b i j) := by
      simpa [Matrix.sum_apply, ρ, ← hc'] using h
    rw [map_sum]
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans h'
    simp [mul_comm]
  · convert ρ.det_trace_mul_ne_zero hli hspan using 5 with l m
    rw [← hg, ← hg, trace_basePointsRepresentation_mul b]

end TauCeti.Comodule
