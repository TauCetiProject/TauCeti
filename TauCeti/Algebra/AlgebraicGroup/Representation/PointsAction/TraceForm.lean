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
import TauCeti.RepresentationTheory.Semisimple.TraceForm
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Complete reducibility of a comodule and the trace form

Let `G` be a reduced affine group of finite type over an algebraically closed field `k`, and let `M`
be a finite-dimensional comodule with coefficient matrix `Y`. The values `Y(g)` at the points of `G`
span an algebra of matrices, and `M` is completely reducible as soon as the trace pairing on this
algebra is nondegenerate; in characteristic zero the converse holds.

This file states the criterion through finitely many identities between functions on `G`: there are
points `g₁, …, gᵣ` and functions `c₁, …, cᵣ` with `Y = ∑ₗ cₗ Y(gₗ)`, and the Gram matrix
`(tr(Y(gₗ) Y(gₘ)))` is invertible. In this form the criterion can be moved between base fields.

## Main results

* `TauCeti.Comodule.toMatrix_basePointsRepresentation`: the matrix of the action of a point.
* `TauCeti.Comodule.IsCompletelyReducible.of_isSemisimpleRepresentation`: complete reducibility from
  semisimplicity of the action of the points.
* `TauCeti.Comodule.isCompletelyReducible_of_det_trace_ne_zero`: the trace criterion.
* `TauCeti.Comodule.IsCompletelyReducible.exists_det_trace_ne_zero`: its converse in characteristic
  zero.
-/

public section

open Module WithConv

namespace TauCeti.Comodule

universe u v w

variable {k : Type u} {H : Type v} {M : Type w} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M] {n : ℕ} (b : Basis (Fin n) k M)

/-- The matrix of the action of a base-valued point is the value of the coefficient matrix at that
point. -/
theorem toMatrix_basePointsRepresentation (g : WithConv (H →ₐ[k] k)) :
    LinearMap.toMatrix b b (basePointsRepresentation (H := H) M g) =
      (coefficientMatrix (C := H) b).map g.ofConv := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, coefficientMatrix_apply, apply_matrixCoefficient,
    Basis.coord_apply]

/-- The trace pairing of the actions of two base-valued points, in terms of the coefficient
matrix. -/
theorem trace_basePointsRepresentation_mul (g h : WithConv (H →ₐ[k] k)) :
    LinearMap.trace k M (basePointsRepresentation (H := H) M g *
        basePointsRepresentation (H := H) M h) =
      ((coefficientMatrix (C := H) b).map g.ofConv *
        (coefficientMatrix (C := H) b).map h.ofConv).trace := by
  rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.toMatrix_mul,
    toMatrix_basePointsRepresentation, toMatrix_basePointsRepresentation]

variable [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]

/-- Over an algebraically closed field, a comodule of a reduced affine group of finite type is
completely reducible as soon as its base-valued points act semisimply. -/
theorem IsCompletelyReducible.of_isSemisimpleRepresentation
    (h : Representation.IsSemisimpleRepresentation (basePointsRepresentation (R := k) (H := H) M)) :
    IsCompletelyReducible k H M := by
  refine .of_exists_isCompl fun W ↦ ?_
  obtain ⟨Q, hQ⟩ := h.exists_isCompl
    ⟨W.toSubmodule, fun g _ hm ↦ basePointsRepresentation_mem W g hm⟩
  refine ⟨Subcomodule.ofBasePointsStable Q.toSubmodule
    fun g _ hm ↦ Q.apply_mem_toSubmodule g hm, ?_⟩
  rw [Subcomodule.ofBasePointsStable_toSubmodule]
  exact Subrepresentation.isCompl_toSubmodule.2 hQ

/-- **A trace criterion for complete reducibility.** Let `Y` be the coefficient matrix of a comodule
of a reduced affine group of finite type over an algebraically closed field. Suppose that `Y` is a
combination `∑ₗ cₗ Y(gₗ)` of its values at finitely many points `gₗ`, with functions `cₗ` on the
group as coefficients, and that the Gram matrix of the traces `tr(Y(gₗ) Y(gₘ))` is invertible. Then
the comodule is completely reducible. This holds in every characteristic. -/
theorem isCompletelyReducible_of_det_trace_ne_zero {r : ℕ} (g : Fin r → H →ₐ[k] k) (c : Fin r → H)
    (hc : ∀ i j, ∑ l, g l (coefficientMatrix (C := H) b i j) • c l =
      coefficientMatrix (C := H) b i j)
    (hdet : (Matrix.of fun l m ↦ ((coefficientMatrix (C := H) b).map (g l) *
      (coefficientMatrix (C := H) b).map (g m)).trace).det ≠ 0) :
    IsCompletelyReducible k H M := by
  let ρ : Representation k (WithConv (H →ₐ[k] k)) M := basePointsRepresentation (H := H) M
  let v (l : Fin r) : End k M := ρ (toConv (g l))
  have hρ (x : WithConv (H →ₐ[k] k)) : ρ x = ∑ l, x.ofConv (c l) • v l := by
    refine (LinearMap.toMatrix b b).injective ?_
    ext i j
    rw [toMatrix_basePointsRepresentation, Matrix.map_apply, ← hc i j]
    simp [v, ρ, toMatrix_basePointsRepresentation, Matrix.sum_apply, mul_comm]
  refine .of_isSemisimpleRepresentation
    (Representation.isSemisimpleRepresentation_of_nondegenerate ρ fun f hf h ↦ ?_)
  -- The operators `v l` span the image of the points, so `f` is a combination of them.
  have hle : Submodule.span k (Set.range ρ) ≤ Submodule.span k (Set.range v) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [hρ y]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hle hf)
  suffices a = 0 by simp [this]
  refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun m ↦ ?_)
  have h := h (toConv (g m))
  rw [Finset.sum_mul, map_sum] at h
  rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← h]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_mul_assoc, map_smul, trace_basePointsRepresentation_mul b, Matrix.of_apply, smul_eq_mul]

omit [Algebra.FiniteType k H] [IsReduced H] [IsAlgClosed k] in
include b in
/-- Every linear functional of the operators of the points is a regular function of the points. -/
private theorem exists_forall_apply_eq_basePointsRepresentation (φ : End k M →ₗ[k] k) :
    ∃ c : H, ∀ x : WithConv (H →ₐ[k] k),
      x.ofConv c = φ (basePointsRepresentation (H := H) M x) := by
  let Y := coefficientMatrix (C := H) b
  refine ⟨∑ i, ∑ j, φ ((LinearMap.toMatrix b b).symm (Matrix.single i j 1)) • Y i j, fun x ↦ ?_⟩
  have : basePointsRepresentation (H := H) M x = ∑ i, ∑ j, x.ofConv (Y i j) •
      (LinearMap.toMatrix b b).symm (Matrix.single i j 1) := by
    refine (LinearMap.toMatrix b b).injective ?_
    rw [toMatrix_basePointsRepresentation, Matrix.matrix_eq_sum_single (Matrix.map _ _)]
    simp [Y, Matrix.smul_single]
  rw [this]
  simp [mul_comm]

omit [IsAlgClosed k] in
/-- The trace form of a semisimple representation is nondegenerate on the span of its operators in
characteristic zero, so its Gram matrix on a basis of the span is invertible. -/
private theorem det_trace_mul_ne_zero {G V : Type*} [Group G] [AddCommGroup V] [Module k V]
    [Module.Finite k V] [CharZero k] (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation]
    {r : ℕ} {v : Fin r → End k V} (hli : LinearIndependent k v)
    (hspan : Submodule.span k (Set.range v) = Submodule.span k (Set.range ρ)) :
    (Matrix.of fun l m ↦ LinearMap.trace k V (v l * v m)).det ≠ 0 := by
  intro hdet
  obtain ⟨a, ha, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hfa : ∑ l, a l • v l ∈ Submodule.span k (Set.range v) :=
    Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  -- The combination pairs to zero with a spanning set of operators, hence with all of them.
  have h0' {y : End k V} (hy : y ∈ Submodule.span k (Set.range v)) :
      LinearMap.trace k V ((∑ l, a l • v l) * y) = 0 := by
    refine LinearMap.eqOn_span (f := LinearMap.trace k V ∘ₗ LinearMap.mulLeft k _) (g := 0) ?_ hy
    rintro _ ⟨m, rfl⟩
    have h := congrFun h0 m
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply] at h
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply, ← h, Finset.sum_mul,
      map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_mul_assoc, map_smul, Matrix.of_apply, smul_eq_mul]
  exact ha (funext (Fintype.linearIndependent_iff.mp hli a
    (ρ.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero (hspan.le hfa) fun x ↦
      h0' (hspan.ge (Submodule.subset_span ⟨x, rfl⟩)))))

/-- **The trace criterion for complete reducibility is necessary in characteristic zero.** The
coefficient matrix `Y` of a completely reducible comodule is a combination of its values at finitely
many points `gₗ`, with functions on the group as coefficients, such that the Gram matrix of the
traces `tr(Y(gₗ) Y(gₘ))` is invertible. -/
theorem IsCompletelyReducible.exists_det_trace_ne_zero [CharZero k]
    (h : IsCompletelyReducible k H M) :
    ∃ (r : ℕ) (g : Fin r → H →ₐ[k] k) (c : Fin r → H),
      (∀ i j, ∑ l, g l (coefficientMatrix (C := H) b i j) • c l =
        coefficientMatrix (C := H) b i j) ∧
      (Matrix.of fun l m ↦ ((coefficientMatrix (C := H) b).map (g l) *
        (coefficientMatrix (C := H) b).map (g m)).trace).det ≠ 0 := by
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
      simpa [Matrix.sum_apply, ρ, toMatrix_basePointsRepresentation, ← hc'] using h
    rw [map_sum]
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans h'
    simp [mul_comm]
  · convert det_trace_mul_ne_zero ρ hli hspan using 5 with l m
    rw [← hg, ← hg, trace_basePointsRepresentation_mul b]

end TauCeti.Comodule
