/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Analysis.ODE.Gronwall.Uniqueness
import TauCeti.Analysis.PDE.Parabolic.Galerkin.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The spatially semidiscrete parabolic problem

Let `V` be a real normed space (the trial space), `H` a real inner product space (the pivot
space), `ι : V →L[ℝ] H` and `a : V →L[ℝ] V →L[ℝ] ℝ` a bounded bilinear form. For the abstract
parabolic problem `u' + A u = f` with `A` the operator of `a`, the **spatially semidiscrete
Galerkin approximation** on a finite-dimensional trial space `S ⊆ V` is a function
`uh : ℝ → V` with values in `S` such that

`⟪ι uh'(t), ι χ⟫ + a(uh(t), χ) = ⟪f(t), ι χ⟫` for every `χ ∈ S` and `t ≥ 0`,

the time derivative being taken within `[0, ∞)`. For the heat equation, `V = H¹₀(Ω)`, `H = L²(Ω)`
and `a` is the Dirichlet form, and this is the semidiscrete finite element method.

This file defines the predicate `TauCeti.IsSemidiscreteSolution` and proves that, when `ι` is
injective on a finite-dimensional `S`, the semidiscrete problem with forcing continuous on
`[0, ∞)` has, for every initial value in `S`, a solution, unique on `[0, ∞)`. Neither symmetry
nor positivity of `a` is needed. The semidiscrete solution is the object whose distance to the
exact solution the error analysis of the Galerkin method bounds.

## Main declarations

* `TauCeti.IsSemidiscreteSolution ι a S f uh`: `uh` solves the semidiscrete problem on `[0, ∞)`.
* `TauCeti.IsSemidiscreteSolution.derivWithin_mem`: the time derivative of a semidiscrete solution
  stays in a closed trial space, so it may be used as a test function.
* `TauCeti.IsSemidiscreteSolution.zero`, `neg`, `add`, `sub`, `const_smul`: the problem is
  linear.
* `TauCeti.IsSemidiscreteSolution.eqOn`: two solutions with the same forcing and the same initial
  value agree on `[0, ∞)`; no continuity of the forcing is needed.
* `TauCeti.exists_isSemidiscreteSolution`: existence for forcing continuous on `[0, ∞)`.
* `TauCeti.existsUnique_isSemidiscreteSolution`: existence and uniqueness together.

Existence restricts `TauCeti.PDE.existsUnique_galerkinSolution` to `[0, ∞)`, after extending the
forcing by its value at `0`. Uniqueness reduces to the homogeneous problem, which on `S` is a
linear equation `u' = B u` by `TauCeti.PDE.exists_forall_inner_add_eq_iff` (`B = -G⁻¹ D`, with
`G` the Gram operator of `ι` on `S` and `D` the restriction of `a`), and concludes with the linear
uniqueness theorem `Convex.eqOn_of_hasDerivWithinAt_clm_apply`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  (1.21), p. 7.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {S : Submodule ℝ V} {f g : ℝ → H} {u w : ℝ → V}

/-- `uh` solves the spatially semidiscrete problem on the trial space `S` with forcing `f`:
for every `t ≥ 0`, `uh t ∈ S`, `uh` is differentiable within `[0, ∞)` at `t`, and
`⟪ι uh'(t), ι χ⟫ + a(uh(t), χ) = ⟪f(t), ι χ⟫` for every `χ ∈ S`, where `uh'(t)` is the
derivative of `uh` within `[0, ∞)`. -/
structure IsSemidiscreteSolution (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (S : Submodule ℝ V)
    (f : ℝ → H) (uh : ℝ → V) : Prop where
  /-- The semidiscrete solution takes values in the trial space. -/
  mem : ∀ t, 0 ≤ t → uh t ∈ S
  /-- The semidiscrete solution is differentiable within `[0, ∞)`. -/
  differentiableWithinAt : ∀ t, 0 ≤ t → DifferentiableWithinAt ℝ uh (Ici 0) t
  /-- The semidiscrete equation, tested against the trial space. -/
  inner_derivWithin_add : ∀ t, 0 ≤ t → ∀ χ ∈ S,
    ⟪ι (derivWithin uh (Ici 0) t), ι χ⟫_ℝ + a (uh t) χ = ⟪f t, ι χ⟫_ℝ

namespace IsSemidiscreteSolution

/-- The time derivative of a semidiscrete solution lies in the trial space when the trial space
is closed, for instance finite-dimensional. -/
theorem derivWithin_mem (h : IsSemidiscreteSolution ι a S f u) (hS : IsClosed (S : Set V))
    (t : ℝ) : derivWithin u (Ici 0) t ∈ S := by
  have hspan : (Submodule.span ℝ (u '' Ici 0) : Set V) ⊆ S :=
    Submodule.span_le.2 (image_subset_iff.2 h.mem)
  exact closure_minimal hspan hS <| range_derivWithin_subset_closure_span_image u
    (by simp) (mem_range_self t)

/-- The zero function solves the semidiscrete problem with zero forcing. -/
theorem zero : IsSemidiscreteSolution ι a S 0 0 where
  mem _ _ := S.zero_mem
  differentiableWithinAt _ _ := differentiableWithinAt_const 0
  inner_derivWithin_add _ _ _ _ := by simp

/-- The sum of two semidiscrete solutions solves the problem with the sum of the forcings. -/
theorem add (hu : IsSemidiscreteSolution ι a S f u) (hw : IsSemidiscreteSolution ι a S g w) :
    IsSemidiscreteSolution ι a S (f + g) (u + w) where
  mem t ht := S.add_mem (hu.mem t ht) (hw.mem t ht)
  differentiableWithinAt t ht :=
    (hu.differentiableWithinAt t ht).add (hw.differentiableWithinAt t ht)
  inner_derivWithin_add t ht χ hχ := by
    rw [derivWithin_add (hu.differentiableWithinAt t ht) (hw.differentiableWithinAt t ht)]
    simp only [Pi.add_apply, map_add, add_apply, inner_add_left,
      ← hu.inner_derivWithin_add t ht χ hχ, ← hw.inner_derivWithin_add t ht χ hχ]
    ring

/-- The negation of a semidiscrete solution solves the problem with the negated forcing. -/
theorem neg (h : IsSemidiscreteSolution ι a S f u) : IsSemidiscreteSolution ι a S (-f) (-u) where
  mem t ht := S.neg_mem (h.mem t ht)
  differentiableWithinAt t ht := (h.differentiableWithinAt t ht).neg
  inner_derivWithin_add t ht χ hχ := by
    rw [derivWithin.neg]
    simp only [Pi.neg_apply, map_neg, neg_apply, inner_neg_left,
      ← h.inner_derivWithin_add t ht χ hχ]
    ring

/-- The difference of two semidiscrete solutions solves the problem with the difference of the
forcings. -/
theorem sub (hu : IsSemidiscreteSolution ι a S f u) (hw : IsSemidiscreteSolution ι a S g w) :
    IsSemidiscreteSolution ι a S (f - g) (u - w) where
  mem t ht := S.sub_mem (hu.mem t ht) (hw.mem t ht)
  differentiableWithinAt t ht :=
    (hu.differentiableWithinAt t ht).sub (hw.differentiableWithinAt t ht)
  inner_derivWithin_add t ht χ hχ := by
    rw [derivWithin_sub (hu.differentiableWithinAt t ht) (hw.differentiableWithinAt t ht)]
    simp only [Pi.sub_apply, map_sub, sub_apply, inner_sub_left,
      ← hu.inner_derivWithin_add t ht χ hχ, ← hw.inner_derivWithin_add t ht χ hχ]
    ring

/-- A scalar multiple of a semidiscrete solution solves the problem with the same multiple of the
forcing. -/
theorem const_smul (h : IsSemidiscreteSolution ι a S f u) (c : ℝ) :
    IsSemidiscreteSolution ι a S (c • f) (c • u) where
  mem t ht := S.smul_mem c (h.mem t ht)
  differentiableWithinAt t ht := (h.differentiableWithinAt t ht).const_smul c
  inner_derivWithin_add t ht χ hχ := by
    rw [derivWithin_const_smul c (h.differentiableWithinAt t ht)]
    simp only [Pi.smul_apply, map_smul, smul_apply, inner_smul_left,
      ← h.inner_derivWithin_add t ht χ hχ, smul_eq_mul, RCLike.conj_to_real]
    ring

/-- A semidiscrete solution of the homogeneous problem that vanishes at `0` vanishes on
`[0, ∞)`, when `ι` is injective on the finite-dimensional trial space. -/
theorem eqOn_zero [FiniteDimensional ℝ S] (hι : ∀ χ ∈ S, ι χ = 0 → χ = 0)
    (h : IsSemidiscreteSolution ι a S 0 u) (h0 : u 0 = 0) : EqOn u 0 (Ici 0) := by
  have hj : Function.Injective (ι.comp S.subtypeL) :=
    (injective_iff_map_eq_zero _).2 fun χ hχ ↦ Subtype.ext (hι χ χ.property hχ)
  -- On `S` the homogeneous equation reads `u' = B u`; extend `B` to `V` by a projection `P`.
  obtain ⟨B, _, hB⟩ := PDE.exists_forall_inner_add_eq_iff ι a S.subtypeL hj
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  let L : V →L[ℝ] V := S.subtypeL ∘L B ∘L P
  have hL (t : ℝ) (ht : t ∈ Ici 0) : HasDerivWithinAt u (L (u t)) (Ici 0) t := by
    have hm := h.derivWithin_mem S.isClosed_of_finiteDimensional t
    have hd := (hB 0 ⟨u t, h.mem t ht⟩ ⟨_, hm⟩).1 fun χ ↦ by
      simpa using h.inner_derivWithin_add t ht χ χ.property
    have hd' : derivWithin u (Ici 0) t = L (u t) := by
      simpa [L, hP ⟨u t, h.mem t ht⟩] using congrArg Subtype.val hd
    exact hd' ▸ (h.differentiableWithinAt t ht).hasDerivWithinAt
  exact (convex_Ici 0).eqOn_of_hasDerivWithinAt_clm_apply (A := fun _ ↦ L) continuousOn_const hL
    (fun t _ ↦ by simpa using hasDerivWithinAt_zero (F := V) t (Ici 0)) self_mem_Ici h0

/-- **Uniqueness of the semidiscrete solution.** When `ι` is injective on the finite-dimensional
trial space, two semidiscrete solutions with the same forcing and the same initial value agree
on `[0, ∞)`. -/
theorem eqOn [FiniteDimensional ℝ S] (hι : ∀ χ ∈ S, ι χ = 0 → χ = 0)
    (hu : IsSemidiscreteSolution ι a S f u) (hw : IsSemidiscreteSolution ι a S f w)
    (h0 : u 0 = w 0) : EqOn u w (Ici 0) := fun _ ht ↦
  sub_eq_zero.1 <| (sub_self f ▸ hu.sub hw).eqOn_zero hι (sub_eq_zero.2 h0) ht

end IsSemidiscreteSolution

/-- **Existence of the semidiscrete solution.** When `ι` is injective on the finite-dimensional
trial space `S` and the forcing is continuous on `[0, ∞)`, the semidiscrete problem has a
solution with any initial value in `S`. -/
theorem exists_isSemidiscreteSolution [FiniteDimensional ℝ S] (a : V →L[ℝ] V →L[ℝ] ℝ)
    (hι : ∀ χ ∈ S, ι χ = 0 → χ = 0) (hf : ContinuousOn f (Ici 0)) {x : V} (hx : x ∈ S) :
    ∃ uh, uh 0 = x ∧ IsSemidiscreteSolution ι a S f uh := by
  have hj : Function.Injective (ι.comp S.subtypeL) :=
    (injective_iff_map_eq_zero _).2 fun χ hχ ↦ Subtype.ext (hι χ χ.property hχ)
  -- Extend the forcing to all times by its value at `0`, then solve the Galerkin system on `S`.
  have hg : Continuous fun t ↦ ι.gelfandDual (f (max t 0)) :=
    ι.gelfandDual.continuous.comp
      (hf.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0)
  obtain ⟨c, ⟨hc0, hc1, hc⟩, -⟩ :=
    PDE.existsUnique_galerkinSolution ι a S.subtypeL hj hg ⟨x, hx⟩ 0
  have hd (t : ℝ) : HasDerivAt (fun s ↦ (c s : V)) ((deriv c t : S) : V) t :=
    S.subtypeL.hasFDerivAt.comp_hasDerivAt t (hc1.differentiable one_ne_zero t).hasDerivAt
  refine ⟨fun t ↦ c t, by simp [hc0], ⟨fun t _ ↦ (c t).property,
    fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt, fun t ht χ hχ ↦ ?_⟩⟩
  rw [(hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  simpa [max_eq_left ht] using hc t ⟨χ, hχ⟩

/-- **Existence and uniqueness of the semidiscrete solution.** When `ι` is injective on the
finite-dimensional trial space `S` and the forcing is continuous on `[0, ∞)`, the semidiscrete
problem has, for every initial value `x ∈ S`, a solution with `uh 0 = x`, and every other
solution with the same initial value agrees with it on `[0, ∞)`. -/
theorem existsUnique_isSemidiscreteSolution [FiniteDimensional ℝ S] (a : V →L[ℝ] V →L[ℝ] ℝ)
    (hι : ∀ χ ∈ S, ι χ = 0 → χ = 0) (hf : ContinuousOn f (Ici 0)) {x : V} (hx : x ∈ S) :
    ∃ uh, uh 0 = x ∧ IsSemidiscreteSolution ι a S f uh ∧
      ∀ w, w 0 = x → IsSemidiscreteSolution ι a S f w → EqOn w uh (Ici 0) := by
  obtain ⟨uh, huh0, huh⟩ := exists_isSemidiscreteSolution a hι hf hx
  exact ⟨uh, huh0, huh, fun w hw0 hw ↦ hw.eqOn hι huh (hw0.trans huh0.symm)⟩

end TauCeti
