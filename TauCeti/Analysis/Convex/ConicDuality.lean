/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Conic duality

Let `E` and `F` be real Hilbert spaces, `K` a convex cone in `E`, `A : E →L[ℝ] F`, `b : F` and
`c : E`. The *conic program* with these data and its *dual program* are

* `⨅ ⟪c, x⟫` over the `x ∈ K` with `A x = b`;
* `⨆ ⟪b, y⟫` over the `y : F` with `c - Aᵀ y ∈ K*`,

where `Aᵀ` is the Hilbert adjoint and `K* = ProperCone.innerDual K` is the dual cone. Both values
are taken in `EReal`, so that an infeasible primal program has the value `⊤` and an infeasible dual
program has the value `⊥`.

The value of the dual program is at most the value of the primal program, without any hypothesis.
The two values agree, and the optimum of one program is attained, when the other program has a
strictly feasible point (*Slater's condition*):

* if some `x` in the interior of `K` has `A x = b`, and `F` is finite-dimensional, the values agree,
  and the dual program attains its value unless this value is `⊥`. It is enough that `x` is in the
  relative interior of `K`, and `K` need not be closed;
* if `K` is closed and some `y` has `c - Aᵀ y` in the interior of `K*`, the values agree, and the
  primal program attains its value unless this value is `⊤`. Here `E` and `F` may have infinite
  dimension.

For `F = ℝᵏ`, the constraint `A x = b` is a finite family of scalar constraints `⟪a k, x⟫ = b k`,
and `Aᵀ y = ∑ k, y k • a k`. Both theorems are also stated in this form.

Both theorems come from one purely algebraic statement about a convex cone `K` in a real vector
space, a linear map `A` and a linear form `φ`: if `x₀ ∈ K` is an order unit of `K`, every lower
bound of `φ` on `{x ∈ K | A x = A x₀}` is bounded by `y (A x₀)` for some linear form `y` with
`y ∘ A ≤ φ` on `K`.

## Main results

* `PointedCone.exists_linearMap_comp_le_of_forall_le`: the algebraic form of conic duality, for a
  program with linear equality constraints.
* `PointedCone.exists_linearMap_comp_eq_of_forall_le`: the algebraic form for a program
  with the constraint that `c - B y` lies in a convex cone.
* `PointedCone.exists_smul_sub_mem_of_mem_intrinsicInterior`: a relative interior point of a convex
  cone is an order unit of the cone.
* `TauCeti.conic_weak_duality`: weak duality.
* `TauCeti.conic_duality_of_mem_intrinsicInterior`, `TauCeti.conic_duality`: strong duality with
  dual attainment under Slater's condition for the primal program, in the relative interior and in
  the interior of the cone.
* `TauCeti.conic_duality_of_sub_adjoint_mem_interior`: strong duality with primal attainment under
  Slater's condition for the dual program.
* `TauCeti.conic_duality_forall_inner_eq_of_mem_intrinsicInterior`,
  `TauCeti.conic_duality_forall_inner_eq_of_mem_interior_innerDual`: the two strong duality theorems
  for finitely many scalar constraints `⟪a k, x⟫ = b k`.

## References

* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed., CMS Books
  in Mathematics, Springer, 2006, Corollary 5.3.6, p. 110.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §5.9,
  p. 265, and Example 5.12, p. 266.
-/

public section

open Set Filter
open scoped RealInnerProductSpace Topology

namespace PointedCone

section Algebraic

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- If `v` is a lower bound of the linear form `φ` on the points `x` of the cone `K` with
`A x = A x₀`, where `x₀ ∈ K`, then `t * v` is a lower bound of `φ` on the points `x ∈ K` with
`A x = t • A x₀`, for every `t ≥ 0`. -/
private lemma mul_le_apply_of_map_eq_smul (K : PointedCone ℝ E) (A : E →ₗ[ℝ] F) (φ : E →ₗ[ℝ] ℝ)
    {x₀ : E} (hx₀ : x₀ ∈ K) {v : ℝ} (hv : ∀ x ∈ K, A x = A x₀ → v ≤ φ x) {x : E} (hx : x ∈ K)
    {t : ℝ} (ht : 0 ≤ t) (hxt : A x = t • A x₀) : t * v ≤ φ x := by
  rcases ht.eq_or_lt with rfl | ht
  · -- Here `x` is a recession direction of the feasible set: the points `x₀ + s • x` are feasible.
    rw [zero_smul] at hxt
    rw [zero_mul]
    by_contra! hneg
    obtain ⟨n, hn⟩ := exists_nat_gt ((φ x₀ - v) / -φ x)
    rw [div_lt_iff₀ (neg_pos.2 hneg)] at hn
    have := hv (x₀ + (n : ℝ) • x) (K.add_mem hx₀ (K.smul_mem n.cast_nonneg hx)) (by simp [hxt])
    rw [map_add, map_smul, smul_eq_mul] at this
    linarith
  · have := hv (t⁻¹ • x) (K.smul_mem (inv_nonneg.2 ht.le) hx)
      (by rw [map_smul, hxt, inv_smul_smul₀ ht.ne'])
    rwa [map_smul, smul_eq_mul, le_inv_mul_iff₀ ht] at this

/-- **Conic duality in algebraic form.** Let `K` be a convex cone in a real vector space and let
`x₀ ∈ K` be an order unit of `K`: every `x ∈ K` satisfies `t • x₀ - x ∈ K` for some `t`. If `v` is a
lower bound of the linear form `φ` on the points `x ∈ K` with `A x = A x₀`, then some linear form
`y` satisfies `y (A x) ≤ φ x` for all `x ∈ K`, and `v ≤ y (A x₀)`. -/
theorem exists_linearMap_comp_le_of_forall_le (K : PointedCone ℝ E) (A : E →ₗ[ℝ] F)
    (φ : E →ₗ[ℝ] ℝ) {x₀ : E} (hx₀ : x₀ ∈ K) (hunit : ∀ x ∈ K, ∃ t : ℝ, t • x₀ - x ∈ K) {v : ℝ}
    (hv : ∀ x ∈ K, A x = A x₀ → v ≤ φ x) :
    ∃ y : F →ₗ[ℝ] ℝ, (∀ x ∈ K, y (A x) ≤ φ x) ∧ v ≤ y (A x₀) := by
  -- In `span K × ℝ`, the form `ψ (x, t) = φ x - t v` is nonnegative at the points of the cone
  -- `K × [0, ∞)` with `A x = t • A x₀`.
  let V := Submodule.span ℝ (K : Set E)
  let C : PointedCone ℝ (V × ℝ) :=
    K.comap (V.subtype ∘ₗ .fst ℝ V ℝ) ⊓ (nonneg ℝ ℝ).comap (.snd ℝ V ℝ)
  have hC (p : V × ℝ) : p ∈ C ↔ (p.1 : E) ∈ K ∧ 0 ≤ p.2 := by simp [C]
  let L : V × ℝ →ₗ[ℝ] F := (A ∘ₗ V.subtype).coprod (-LinearMap.toSpanSingleton ℝ F (A x₀))
  have hL (p : V × ℝ) : L p = A p.1 - p.2 • A x₀ := by simp [L, sub_eq_add_neg]
  let ψ : V × ℝ →ₗ[ℝ] ℝ := (φ ∘ₗ V.subtype).coprod (-LinearMap.toSpanSingleton ℝ ℝ v)
  have hψ (p : V × ℝ) : ψ p = φ p.1 - p.2 * v := by simp [ψ, sub_eq_add_neg]
  have hnonneg (p : V × ℝ) (hp : L p = 0) (hpC : p ∈ C) : 0 ≤ ψ p := by
    rw [hψ, sub_nonneg]
    exact K.mul_le_apply_of_map_eq_smul A φ hx₀ hv ((hC p).1 hpC).1 ((hC p).1 hpC).2
      (sub_eq_zero.1 ((hL p).symm.trans hp))
  -- The point `(t • x₀, t)` with `t` large makes the M. Riesz extension theorem applicable.
  have hdense (p : V × ℝ) : ∃ q : LinearMap.ker L, (q : V × ℝ) + p ∈ C := by
    obtain ⟨⟨x, hx⟩, s⟩ := p
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 (mem_span_iff_mem_neg_sup.1 hx)
    obtain ⟨t, ht⟩ := hunit (-x₁) hx₁
    have hx₀V : x₀ ∈ V := Submodule.subset_span hx₀
    refine ⟨⟨(max t (-s) • ⟨x₀, hx₀V⟩, max t (-s)), by simp [hL]⟩, (hC _).2 ⟨?_, ?_⟩⟩
    · have := K.add_mem (K.add_mem ht (K.smul_mem (sub_nonneg.2 (le_max_left t (-s))) hx₀)) hx₂
      convert! this using 1
      simp only [Prod.mk_add_mk, Submodule.coe_add, Submodule.coe_smul]
      module
    · simpa [add_comm] using neg_le_iff_add_nonneg.1 (le_max_right t (-s))
  obtain ⟨g, hg, hgC⟩ := riesz_extension C ⟨LinearMap.ker L, ψ.domRestrict _⟩
    (fun p hp ↦ hnonneg p p.property hp) hdense
  -- The extension `g` agrees with `ψ` on `ker L`, so `ψ - g` factors through `L`.
  have hmem : ψ - g ∈ LinearMap.range L.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun p hp ↦ sub_eq_zero.2 (hg ⟨p, hp⟩).symm
  obtain ⟨y, hy⟩ := hmem
  have hy (p : V × ℝ) : y (A p.1) - p.2 * y (A x₀) = φ p.1 - p.2 * v - g p := by
    simpa [hL, hψ] using LinearMap.congr_fun hy p
  refine ⟨y, fun x hx ↦ ?_, ?_⟩
  · have h₁ := hy (⟨x, Submodule.subset_span hx⟩, 0)
    have h₂ := hgC (⟨x, Submodule.subset_span hx⟩, 0) ((hC _).2 ⟨hx, le_rfl⟩)
    simp only [zero_mul, sub_zero] at h₁
    linarith
  · have h₁ := hy (0, 1)
    have h₂ := hgC (0, 1) ((hC _).2 ⟨K.zero_mem, zero_le_one⟩)
    simp only [ZeroMemClass.coe_zero, map_zero, one_mul] at h₁
    linarith

/-- **Conic duality in algebraic form, for a cone constraint.** Let `K` be a convex cone in a real
vector space `E`, let `B : F →ₗ[ℝ] E` and `c : E`, and let `y₀` be such that `c - B y₀` is an order
unit of `K`: it lies in `K`, and every `x ∈ K` satisfies `t • (c - B y₀) - x ∈ K` for some `t`.
If `v` is an upper bound of the linear form `ψ` on the points `y` with `c - B y ∈ K`, then
`ψ = w ∘ B` for some linear form `w` which is nonnegative on `K` and satisfies `w c ≤ v`. -/
theorem exists_linearMap_comp_eq_of_forall_le (K : PointedCone ℝ E) (B : F →ₗ[ℝ] E)
    (ψ : F →ₗ[ℝ] ℝ) {c : E} {y₀ : F} (hy₀ : c - B y₀ ∈ K)
    (hunit : ∀ x ∈ K, ∃ t : ℝ, t • (c - B y₀) - x ∈ K) {v : ℝ}
    (hv : ∀ y, c - B y ∈ K → ψ y ≤ v) :
    ∃ w : E →ₗ[ℝ] ℝ, (∀ x ∈ K, 0 ≤ w x) ∧ w ∘ₗ B = ψ ∧ w c ≤ v := by
  -- With a slack variable, the program is to minimize `-ψ y` over `B y + x = c`, `x ∈ K`.
  obtain ⟨w, hw, hwc⟩ := (K.comap (.snd ℝ F E)).exists_linearMap_comp_le_of_forall_le
    (B.coprod .id) (-ψ ∘ₗ .fst ℝ F E) (x₀ := (y₀, c - B y₀)) (by simpa using hy₀)
    (fun p hp ↦ (hunit p.2 hp).imp fun t ht ↦ by simpa using ht) (v := -v) fun p hp hpc ↦ by
      have : c - B p.1 = p.2 := by
        rw [sub_eq_iff_eq_add']
        simpa using hpc.symm
      simpa using hv p.1 (this ▸ hp)
  have hw (y : F) {x : E} (hx : x ∈ K) : w (B y) + w x ≤ -ψ y := by simpa using hw (y, x) hx
  refine ⟨-w, fun x hx ↦ by simpa using hw 0 hx, LinearMap.ext fun y ↦ ?_, ?_⟩
  · have h₁ := hw y K.zero_mem
    have h₂ := hw (-y) K.zero_mem
    simp only [map_neg, map_zero, add_zero, LinearMap.comp_apply, LinearMap.neg_apply] at h₁ h₂ ⊢
    linarith
  · simpa [neg_le] using hwc

end Algebraic

/-- A point `x₀` of the relative interior of a convex cone `K` is an order unit of `K`: every
`x ∈ K` satisfies `t • x₀ - x ∈ K` for some `t`. -/
theorem exists_smul_sub_mem_of_mem_intrinsicInterior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {K : PointedCone ℝ E} {x₀ : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ (K : Set E)) {x : E} (hx : x ∈ K) :
    ∃ t : ℝ, t • x₀ - x ∈ K := by
  obtain ⟨z, hz, a, r, ha, hr, -, rfl⟩ :=
    TauCeti.exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hx₀
      (subset_affineSpan ℝ (K : Set E) hx)
  refine ⟨a⁻¹, ?_⟩
  rw [smul_add, inv_smul_smul₀ ha.ne', add_sub_cancel_left]
  exact K.smul_mem (inv_nonneg.2 ha.le) (K.smul_mem hr.le hz)

end PointedCone

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Weak duality for conic programs.** For every set `s`, the supremum of `⟪b, y⟫` over the `y`
with `c - Aᵀ y` in the dual cone of `s` is at most the infimum of `⟪c, x⟫` over the `x ∈ s` with
`A x = b`. -/
theorem conic_weak_duality [CompleteSpace F] (s : Set E) (A : E →L[ℝ] F) (b : F) (c : E) :
    (⨆ y ∈ {y | c - ContinuousLinearMap.adjoint A y ∈ ProperCone.innerDual s}, (⟪b, y⟫ : EReal)) ≤
      ⨅ x ∈ {x | A x = b ∧ x ∈ s}, (⟪c, x⟫ : EReal) := by
  refine iSup₂_le fun y hy ↦ le_iInf₂ fun x ⟨hxb, hxs⟩ ↦ EReal.coe_le_coe_iff.2 ?_
  have := ProperCone.mem_innerDual.1 hy hxs
  rwa [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, hxb, sub_nonneg,
    real_inner_comm c] at this

/-- **Conic duality with a relative interior point.** Let `K` be a convex cone in a real Hilbert
space, not necessarily closed, and let `A` be a continuous linear map to a finite-dimensional inner
product space. If some `x` in the relative interior of `K` satisfies `A x = b`, then the infimum of
`⟪c, x⟫` over the `x ∈ K` with `A x = b` equals the supremum of `⟪b, y⟫` over the `y` with
`c - Aᵀ y` in the dual cone of `K`, and this supremum is attained unless it is `⊥`, that is, unless
there is no such `y`. -/
theorem conic_duality_of_mem_intrinsicInterior [FiniteDimensional ℝ F] (K : PointedCone ℝ E)
    (A : E →L[ℝ] F) (b : F) (c : E)
    (hslater : ∃ x ∈ intrinsicInterior ℝ (K : Set E), A x = b) :
    (⨅ x ∈ {x | A x = b ∧ x ∈ K}, (⟪c, x⟫ : EReal)) =
        (⨆ y ∈ {y | c - ContinuousLinearMap.adjoint A y ∈ ProperCone.innerDual (K : Set E)},
          (⟪b, y⟫ : EReal)) ∧
      ((⨅ x ∈ {x | A x = b ∧ x ∈ K}, (⟪c, x⟫ : EReal)) ≠ ⊥ →
        ∃ y, c - ContinuousLinearMap.adjoint A y ∈ ProperCone.innerDual (K : Set E) ∧
          (⟪b, y⟫ : EReal) = ⨅ x ∈ {x | A x = b ∧ x ∈ K}, (⟪c, x⟫ : EReal)) := by
  have hweak := conic_weak_duality (K : Set E) A b c
  simp only [SetLike.mem_coe] at hweak
  obtain ⟨x₀, hx₀, rfl⟩ := hslater
  have hx₀K : x₀ ∈ K := intrinsicInterior_subset hx₀
  generalize hp : (⨅ x ∈ {x | A x = A x₀ ∧ x ∈ K}, (⟪c, x⟫ : EReal)) = p at hweak ⊢
  have hle {x : E} (hx : x ∈ K) (hxb : A x = A x₀) : p ≤ ⟪c, x⟫ := hp ▸ iInf₂_le x ⟨hxb, hx⟩
  have hattain (hbot : p ≠ ⊥) :
      ∃ y, c - ContinuousLinearMap.adjoint A y ∈ ProperCone.innerDual (K : Set E) ∧
        (⟪A x₀, y⟫ : EReal) = p := by
    lift p to ℝ using ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (hle hx₀K rfl), hbot⟩ with v
    obtain ⟨y, hy, hvy⟩ := K.exists_linearMap_comp_le_of_forall_le A.toLinearMap
      (innerₗ E c) hx₀K (fun x ↦ PointedCone.exists_smul_sub_mem_of_mem_intrinsicInterior hx₀)
      fun x hx hxb ↦ EReal.coe_le_coe_iff.1 (hle hx hxb)
    -- Represent the linear form `y` by a vector of `F`.
    let z := (InnerProductSpace.toDual ℝ F).symm (LinearMap.toContinuousLinearMap y)
    have hz (u : F) : ⟪u, z⟫ = y u := by simp [z, real_inner_comm z u]
    have hzK : c - ContinuousLinearMap.adjoint A z ∈ ProperCone.innerDual (K : Set E) :=
      ProperCone.mem_innerDual.2 fun x hx ↦ by
        rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, hz, sub_nonneg,
          real_inner_comm]
        exact hy x hx
    exact ⟨z, hzK, ((le_iSup₂_of_le z hzK le_rfl).trans hweak).antisymm
      (EReal.coe_le_coe_iff.2 (hvy.trans_eq (hz _).symm))⟩
  refine ⟨?_, hattain⟩
  by_cases hbot : p = ⊥
  · exact (hbot ▸ bot_le).antisymm hweak
  · obtain ⟨y, hy, hyp⟩ := hattain hbot
    exact (hyp.ge.trans (le_iSup₂_of_le y hy le_rfl)).antisymm hweak

/-- **Conic duality.** Let `K` be a closed convex cone in a real Hilbert space and `A` a continuous
linear map to a finite-dimensional inner product space. If some `x` in the interior of `K`
satisfies `A x = b`, and the infimum of `⟪c, x⟫` over the `x ∈ K` with `A x = b` is not `⊥`, then
this infimum equals the supremum of `⟪b, y⟫` over the `y` with `c - Aᵀ y` in the dual cone of `K`,
and the supremum is attained. -/
theorem conic_duality [FiniteDimensional ℝ F] (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c : E)
    (hslater : ∃ x ∈ interior (K : Set E), A x = b)
    (hfin : (⨅ x ∈ {x | A x = b ∧ x ∈ K}, (⟪c, x⟫ : EReal)) ≠ ⊥) :
    (⨅ x ∈ {x | A x = b ∧ x ∈ K}, (⟪c, x⟫ : EReal)) =
        (⨆ y ∈ {y | c - ContinuousLinearMap.adjoint A y ∈ ProperCone.innerDual (K : Set E)},
          (⟪b, y⟫ : EReal)) ∧
      ∃ y, c - ContinuousLinearMap.adjoint A y ∈ ProperCone.innerDual (K : Set E) ∧
        (⟪b, y⟫ : EReal) = ⨅ x ∈ {x | A x = b ∧ x ∈ K}, (⟪c, x⟫ : EReal) := by
  have h := conic_duality_of_mem_intrinsicInterior (K : PointedCone ℝ E) A b c
    (hslater.imp fun x hx ↦ ⟨interior_subset_intrinsicInterior hx.1, hx.2⟩)
  exact ⟨h.1, h.2 hfin⟩

/-- **Conic duality with a strictly feasible dual point.** Let `K` be a closed convex cone in a real
Hilbert space and `A` a continuous linear map between real Hilbert spaces. If some `y` has
`c - Aᵀ y` in the interior of the dual cone of `K`, then the infimum of `⟪c, x⟫` over the `x ∈ K`
with `A x = b` equals the supremum of `⟪b, y⟫` over the `y` with `c - Aᵀ y` in the dual cone of `K`,
and this infimum is attained unless it is `⊤`, that is, unless there is no such `x`. -/
theorem conic_duality_of_sub_adjoint_mem_interior [CompleteSpace F] (K : ProperCone ℝ E)
    (A : E →L[ℝ] F) (b : F) (c : E)
    (hslater : ∃ y, c - ContinuousLinearMap.adjoint A y ∈
      interior (ProperCone.innerDual (K : Set E) : Set E)) :
    (⨅ x ∈ {x | A x = b ∧ x ∈ K}, (⟪c, x⟫ : EReal)) =
        (⨆ y ∈ {y | c - ContinuousLinearMap.adjoint A y ∈ ProperCone.innerDual (K : Set E)},
          (⟪b, y⟫ : EReal)) ∧
      ((⨆ y ∈ {y | c - ContinuousLinearMap.adjoint A y ∈ ProperCone.innerDual (K : Set E)},
          (⟪b, y⟫ : EReal)) ≠ ⊤ →
        ∃ x ∈ K, A x = b ∧
          (⟪c, x⟫ : EReal) = ⨅ x ∈ {x | A x = b ∧ x ∈ K}, (⟪c, x⟫ : EReal)) := by
  have hweak := conic_weak_duality (K : Set E) A b c
  simp only [SetLike.mem_coe] at hweak
  obtain ⟨y₀, hy₀⟩ := hslater
  have hy₀K := interior_subset hy₀
  generalize hd : (⨆ y ∈ {y | c - ContinuousLinearMap.adjoint A y ∈
    ProperCone.innerDual (K : Set E)}, (⟪b, y⟫ : EReal)) = d at hweak ⊢
  have hle {y : F} (hy : c - ContinuousLinearMap.adjoint A y ∈ ProperCone.innerDual (K : Set E)) :
      (⟪b, y⟫ : EReal) ≤ d := hd ▸ le_iSup₂_of_le y hy le_rfl
  have hattain (htop : d ≠ ⊤) : ∃ x ∈ K, A x = b ∧ (⟪c, x⟫ : EReal) ≤ d := by
    lift d to ℝ using ⟨htop, ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hle hy₀K)⟩ with v
    obtain ⟨w, hw, hwA, hwc⟩ :=
      (ProperCone.innerDual (K : Set E) : PointedCone ℝ E).exists_linearMap_comp_eq_of_forall_le
        (ContinuousLinearMap.adjoint A).toLinearMap (innerₗ F b) hy₀K
        (fun x ↦ PointedCone.exists_smul_sub_mem_of_mem_intrinsicInterior
          (interior_subset_intrinsicInterior hy₀))
        fun y hy ↦ EReal.coe_le_coe_iff.1 (hle hy)
    -- The linear form `w` is bounded below near `c - Aᵀ y₀`, hence continuous.
    have hwcont : Continuous w := by
      have hbdd : ∃ x₀ ∈ univ, (𝓝 x₀).IsBoundedUnder (· ≥ ·) w :=
        ⟨_, mem_univ _, 0, eventually_map.2 <|
          mem_of_superset (mem_interior_iff_mem_nhds.1 hy₀) hw⟩
      exact continuousOn_univ.1 <|
        (((w.concaveOn convex_univ).continuousOn_tfae isOpen_univ univ_nonempty).out 4 2).1 hbdd
    let x := (InnerProductSpace.toDual ℝ E).symm ⟨w, hwcont⟩
    have hx (u : E) : ⟪x, u⟫ = w u := by simp [x]
    refine ⟨x, ?_, ext_inner_right ℝ fun y ↦ ?_, ?_⟩
    · rw [← ProperCone.innerDual_innerDual K, ProperCone.mem_innerDual]
      exact fun u hu ↦ by rw [real_inner_comm, hx]; exact hw u hu
    · rw [← ContinuousLinearMap.adjoint_inner_right, hx]
      exact LinearMap.congr_fun hwA y
    · rw [real_inner_comm, hx]
      exact EReal.coe_le_coe_iff.2 hwc
  by_cases htop : d = ⊤
  · exact ⟨(htop ▸ le_top).antisymm hweak, fun h ↦ absurd htop h⟩
  · obtain ⟨x, hxK, hxb, hxd⟩ := hattain htop
    have hinf : (⨅ x ∈ {x | A x = b ∧ x ∈ K}, (⟪c, x⟫ : EReal)) ≤ ⟪c, x⟫ := iInf₂_le x ⟨hxb, hxK⟩
    exact ⟨(hinf.trans hxd).antisymm hweak, fun _ ↦ ⟨x, hxK, hxb, (hxd.trans hweak).antisymm hinf⟩⟩

/-! ### Finitely many scalar constraints -/

section Finite

variable {κ : Type*}

/-- The linear map `x ↦ (⟪a k, x⟫)ₖ` into `ℝᵏ`. -/
private noncomputable def innerPi (a : κ → E) : E →L[ℝ] EuclideanSpace ℝ κ :=
  (EuclideanSpace.equiv κ ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun k ↦ innerSL ℝ (a k)

omit [CompleteSpace E] in
private lemma innerPi_apply (a : κ → E) (x : E) (k : κ) : innerPi a x k = ⟪a k, x⟫ := by
  simp [innerPi]

omit [CompleteSpace E] in
private lemma innerPi_eq_toLp_iff {a : κ → E} {x : E} {b : κ → ℝ} :
    innerPi a x = WithLp.toLp 2 b ↔ ∀ k, ⟪a k, x⟫ = b k := by
  simp [PiLp.ext_iff, innerPi_apply]

variable [Fintype κ]

private lemma adjoint_innerPi (a : κ → E) (y : EuclideanSpace ℝ κ) :
    ContinuousLinearMap.adjoint (innerPi a) y = ∑ k, y k • a k := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, sum_inner, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [innerPi_apply, real_inner_smul_left, mul_comm]

/-- The value of the dual program of a conic program with constraint map `innerPi a`. -/
private lemma iSup_adjoint_innerPi (K : ProperCone ℝ E) (a : κ → E) (b : κ → ℝ) (c : E) :
    (⨆ y ∈ {y | c - ContinuousLinearMap.adjoint (innerPi a) y ∈ K},
        (⟪WithLp.toLp 2 b, y⟫ : EReal)) =
      ⨆ y ∈ {y : κ → ℝ | c - ∑ k, y k • a k ∈ K}, ((b ⬝ᵥ y : ℝ) : EReal) := by
  rw [← (WithLp.equiv 2 (κ → ℝ)).symm.iSup_comp]
  simp [adjoint_innerPi, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- **Conic duality for finitely many scalar constraints, with a relative interior point.** Let `K`
be a convex cone in a real Hilbert space, not necessarily closed. If some `x` in the relative
interior of `K` satisfies `⟪a k, x⟫ = b k` for all `k`, then the infimum of `⟪c, x⟫` over the
`x ∈ K` satisfying these constraints equals the supremum of `b ⬝ᵥ y` over the `y` with
`c - ∑ k, y k • a k` in the dual cone of `K`, and this supremum is attained unless it is `⊥`, that
is, unless there is no such `y`. -/
theorem conic_duality_forall_inner_eq_of_mem_intrinsicInterior (K : PointedCone ℝ E) (a : κ → E)
    (b : κ → ℝ) (c : E) (hslater : ∃ x ∈ intrinsicInterior ℝ (K : Set E), ∀ k, ⟪a k, x⟫ = b k) :
    (⨅ x ∈ {x | (∀ k, ⟪a k, x⟫ = b k) ∧ x ∈ K}, (⟪c, x⟫ : EReal)) =
        (⨆ y ∈ {y : κ → ℝ | c - ∑ k, y k • a k ∈ ProperCone.innerDual (K : Set E)},
          ((b ⬝ᵥ y : ℝ) : EReal)) ∧
      ((⨅ x ∈ {x | (∀ k, ⟪a k, x⟫ = b k) ∧ x ∈ K}, (⟪c, x⟫ : EReal)) ≠ ⊥ →
        ∃ y : κ → ℝ, c - ∑ k, y k • a k ∈ ProperCone.innerDual (K : Set E) ∧
          ((b ⬝ᵥ y : ℝ) : EReal) =
            ⨅ x ∈ {x | (∀ k, ⟪a k, x⟫ = b k) ∧ x ∈ K}, (⟪c, x⟫ : EReal)) := by
  have h := conic_duality_of_mem_intrinsicInterior K (innerPi a) (WithLp.toLp 2 b) c
    (by simpa only [innerPi_eq_toLp_iff] using hslater)
  rw [iSup_adjoint_innerPi] at h
  simp only [innerPi_eq_toLp_iff, adjoint_innerPi] at h
  refine ⟨h.1, fun hbot ↦ ?_⟩
  obtain ⟨y, hy, hyv⟩ := h.2 hbot
  refine ⟨y.ofLp, hy, ?_⟩
  rw [← hyv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- **Conic duality for finitely many scalar constraints, with a strictly feasible dual point.** Let
`K` be a closed convex cone in a real Hilbert space. If some `y` has `c - ∑ k, y k • a k` in the
interior of the dual cone of `K`, then the infimum of `⟪c, x⟫` over the `x ∈ K` with
`⟪a k, x⟫ = b k` for all `k` equals the supremum of `b ⬝ᵥ y` over the `y` with
`c - ∑ k, y k • a k` in the dual cone of `K`, and this infimum is attained unless it is `⊤`, that
is, unless there is no such `x`. -/
theorem conic_duality_forall_inner_eq_of_mem_interior_innerDual (K : ProperCone ℝ E) (a : κ → E)
    (b : κ → ℝ) (c : E)
    (hslater : ∃ y : κ → ℝ,
      c - ∑ k, y k • a k ∈ interior (ProperCone.innerDual (K : Set E) : Set E)) :
    (⨅ x ∈ {x | (∀ k, ⟪a k, x⟫ = b k) ∧ x ∈ K}, (⟪c, x⟫ : EReal)) =
        (⨆ y ∈ {y : κ → ℝ | c - ∑ k, y k • a k ∈ ProperCone.innerDual (K : Set E)},
          ((b ⬝ᵥ y : ℝ) : EReal)) ∧
      ((⨆ y ∈ {y : κ → ℝ | c - ∑ k, y k • a k ∈ ProperCone.innerDual (K : Set E)},
          ((b ⬝ᵥ y : ℝ) : EReal)) ≠ ⊤ →
        ∃ x ∈ K, (∀ k, ⟪a k, x⟫ = b k) ∧
          (⟪c, x⟫ : EReal) = ⨅ x ∈ {x | (∀ k, ⟪a k, x⟫ = b k) ∧ x ∈ K}, (⟪c, x⟫ : EReal)) := by
  obtain ⟨y₀, hy₀⟩ := hslater
  have h := conic_duality_of_sub_adjoint_mem_interior K (innerPi a) (WithLp.toLp 2 b) c
    ⟨WithLp.toLp 2 y₀, by simpa only [adjoint_innerPi] using hy₀⟩
  rw [iSup_adjoint_innerPi] at h
  simpa only [innerPi_eq_toLp_iff] using h

end Finite

end TauCeti
