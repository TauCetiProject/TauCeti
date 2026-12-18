/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Convex.Subdifferential.Sum.InnerProduct

/-!
# The Karush–Kuhn–Tucker conditions

Let `E` and `F` be real Hilbert spaces, `f : E → ℝ` an objective, `g : ι → E → ℝ` finitely many
inequality constraints and `A x = b` a continuous linear equality constraint, with feasible set
`{x | (∀ i, g i x ≤ 0) ∧ A x = b}`. The *Karush–Kuhn–Tucker conditions* at a point `xs` are primal
feasibility (`xs` lies in the feasible set), multipliers `l i ≥ 0` and `y : F` with complementary
slackness `l i * g i xs = 0`, and subgradients `u ∈ ∂f(xs)`, `v i ∈ ∂gᵢ(xs)` (the subdifferential
`TauCeti.subdifferential` for the inner product pairing) such that
`u + ∑ i, l i • v i + Aᵀ y = 0`, where `Aᵀ` is the Hilbert adjoint.

**Sufficiency.** The theorem `ContinuousLinearMap.isMinOn_of_kkt` assumes these conditions with
primal feasibility weakened to the equality constraint `A xs = b`, and concludes
`IsMinOn f {x | (∀ i, g i x ≤ 0) ∧ A x = b} xs`, that is, `f xs ≤ f x` for every feasible `x`.
`IsMinOn` does not include membership of `xs` in the set: without `g i xs ≤ 0` the point `xs` may
be infeasible, and the conclusion is only this comparison of objective values. When also
`g i xs ≤ 0` for all `i`, so that all the KKT conditions hold, `xs` is a minimizer of `f` on the
feasible set. No constraint qualification and no convexity hypothesis is needed: the subgradient
inequalities themselves carry the argument, and complementary slackness controls the terms with
`l i ≠ 0`.

**Necessity.** Conversely, when `E` is finite-dimensional, `f` and the `g i` are convex and
Slater's condition holds (some `x` has `A x = b` and `g i x < 0` for all `i`), every feasible
minimizer satisfies the KKT conditions (`ContinuousLinearMap.exists_kkt_of_slater`). The
multipliers come from the theorem of the alternative
`Convex.exists_nonneg_weights_of_forall_exists_nonneg`, applied in `Option ι → ℝ` to the vectors
dominating the objective increase and the constraint values at points of the affine fiber
`{x | A x = b}`; Slater's point makes the objective weight positive
(`TauCeti.exists_lagrange_multipliers_of_slater`). Then `xs` minimizes the Lagrangian
`f + ∑ i, l i * g i` on the fiber, so some `-(Aᵀ y)` is a subgradient of the Lagrangian
(`ContinuousLinearMap.exists_neg_adjoint_mem_subdifferential_of_isMinOn`: the subgradients of the
indicator of the fiber are orthogonal to `ker A`, hence lie in `(ker A)ᗮ = range Aᵀ`), and the
sum rule for convex functions on a finite-dimensional space splits it into subgradients of `f`
and of the `l i * g i`.

## Main statements

* `ContinuousLinearMap.isMinOn_of_kkt` — **sufficiency of the Karush–Kuhn–Tucker conditions**:
  `f xs ≤ f x` for every feasible `x`.
* `TauCeti.exists_lagrange_multipliers_of_slater` — **Lagrange multipliers under Slater's
  condition**: for convex `f`, `g i` on a set `C` with a strictly feasible point, a minimizer of
  `f` on `{x ∈ C | ∀ i, g i x ≤ 0}` minimizes `f + ∑ i, l i * g i` on `C` for some `l i ≥ 0`
  with `l i * g i xs = 0`.
* `ContinuousLinearMap.exists_neg_adjoint_mem_subdifferential_of_isMinOn` — **optimality on an
  affine fiber**: a minimizer `xs` of a convex `L` on `{x | A x = A xs}` has `-(Aᵀ y) ∈ ∂L(xs)`.
* `ContinuousLinearMap.exists_kkt_of_slater` — **necessity of the Karush–Kuhn–Tucker conditions
  under Slater's condition**, on a finite-dimensional space.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms I*,
  Grundlehren 305, Springer 1993, Chapter VII, Theorem 2.2.5, p. 310 (for convex data).
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed.,
  Springer, 2006, Theorem 3.2.8, p. 44.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §5.5.3,
  pp. 243–244 (for differentiable data).

The argument for sufficiency follows `CKMA.HasConvexKKTMultipliers.isMinOn`, and the argument for
necessity follows `CKMA.exists_convexKKTMultipliers`, in `CKMA/Analysis/Convex/Duality/KKT.lean`
of B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>), which are stated for the
evaluation pairing with values in `Fin m → ℝ`; here they are restated for the inner product
pairing, a general equality constraint `A : E →L[ℝ] F` and the Hilbert adjoint.
-/

public section

open Set
open scoped InnerProductSpace RealInnerProductSpace Pointwise

namespace TauCeti

/-- **Lagrange multipliers under Slater's condition.** Let `f` and `g i` (finitely many) be real
functions convex on a set `C` of a real vector space, and let some point of `C` satisfy
`g i x < 0` for every `i`. If `xs ∈ C` satisfies `g i xs ≤ 0` and minimizes `f` on
`{x | x ∈ C ∧ ∀ i, g i x ≤ 0}`, then there are multipliers `l i ≥ 0` with complementary slackness
`l i * g i xs = 0` such that `xs` minimizes the Lagrangian `f + ∑ i, l i * g i` on all of `C`. -/
theorem exists_lagrange_multipliers_of_slater {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {C : Set E} {f : E → ℝ} {g : ι → E → ℝ} (hf : ConvexOn ℝ C f)
    (hg : ∀ i, ConvexOn ℝ C (g i)) (hslater : ∃ x ∈ C, ∀ i, g i x < 0) {xs : E} (hxs : xs ∈ C)
    (hxsg : ∀ i, g i xs ≤ 0) (hmin : IsMinOn f {x | x ∈ C ∧ ∀ i, g i x ≤ 0} xs) :
    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∀ i, l i * g i xs = 0) ∧
      ∀ x ∈ C, f xs ≤ f x + ∑ i, l i * g i x := by
  -- the vectors dominating the objective increase (`none`) and the constraint values (`some i`)
  -- at a point of `C` form a convex set with no vector of negative coordinates
  set S : Set (Option ι → ℝ) :=
    {p | ∃ z ∈ C, f z - f xs ≤ p none ∧ ∀ i, g i z ≤ p (some i)}
  have hS : Convex ℝ S := by
    rintro p ⟨z, hz, hzf, hzg⟩ q ⟨w, hw, hwf, hwg⟩ a d ha hd had
    refine ⟨a • z + d • w, hf.1 hz hw ha hd had, ?_, fun i => ?_⟩
    · have h := hf.2 hz hw ha hd had
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h ⊢
      linarith [mul_le_mul_of_nonneg_left hzf ha, mul_le_mul_of_nonneg_left hwf hd,
        (by rw [← add_mul, had, one_mul] : a * f xs + d * f xs = f xs)]
    · have h := (hg i).2 hz hw ha hd had
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h ⊢
      linarith [mul_le_mul_of_nonneg_left (hzg i) ha, mul_le_mul_of_nonneg_left (hwg i) hd]
  have hP (z : E) (hz : z ∈ C) : (fun j => j.elim (f z - f xs) fun i => g i z) ∈ S :=
    ⟨z, hz, le_rfl, fun _ => le_rfl⟩
  have hN (p : Option ι → ℝ) (hp : p ∈ S) : ∃ j, 0 ≤ p j := by
    obtain ⟨z, hz, hzf, hzg⟩ := hp
    by_contra! h
    have := isMinOn_iff.1 hmin z ⟨hz, fun i => (hzg i).trans (h (some i)).le⟩
    linarith [h none]
  obtain ⟨w, hw, hσ, hwS⟩ := hS.exists_nonneg_weights_of_forall_exists_nonneg ⟨_, hP xs hxs⟩ hN
  have hmem (z : E) (hz : z ∈ C) : 0 ≤ w none * (f z - f xs) + ∑ i, w (some i) * g i z := by
    simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some] using hwS _ (hP z hz)
  -- Slater's point forces a positive weight on the objective
  obtain ⟨x₀, hx₀, hx₀g⟩ := hslater
  have hwn : 0 < w none := by
    refine (hw none).lt_of_ne fun h0 => ?_
    rw [Fintype.sum_option, ← h0, zero_add] at hσ
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := fun i => w (some i)) (by simpa using hσ)
    have hlt : ∑ i, w (some i) * g i x₀ < ∑ _i : ι, (0 : ℝ) :=
      Finset.sum_lt_sum (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw _) (hx₀g j).le)
        ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (hx₀g i)⟩
    have := hmem x₀ hx₀
    rw [← h0, zero_mul, zero_add] at this
    simp only [Finset.sum_const_zero] at hlt
    linarith
  -- normalize the objective weight to `1`
  have hlag (z : E) (hz : z ∈ C) : f xs ≤ f z + ∑ i, w (some i) / w none * g i z := by
    have h := div_nonneg (hmem z hz) hwn.le
    rw [add_div, mul_div_cancel_left₀ _ hwn.ne', Finset.sum_div] at h
    simp only [div_mul_eq_mul_div] at h ⊢
    linarith
  have hle : ∀ i ∈ Finset.univ, w (some i) / w none * g i xs ≤ 0 := fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hw _) hwn.le) (hxsg i)
  have hcs := (Finset.sum_eq_zero_iff_of_nonpos hle).1
    (le_antisymm (Finset.sum_nonpos hle) (by linarith [hlag xs hxs]))
  exact ⟨fun i => w (some i) / w none, fun i => div_nonneg (hw _) hwn.le,
    fun i => hcs i (Finset.mem_univ i), hlag⟩

end TauCeti

namespace ContinuousLinearMap

open TauCeti InnerProductSpace

section Sufficiency

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Sufficiency of the Karush–Kuhn–Tucker conditions.** Let `xs` satisfy the equality
constraint `A xs = b`, and let `l i ≥ 0` and `y` be multipliers with complementary slackness
`l i * g i xs = 0` and subgradients `u ∈ ∂f(xs)`, `v i ∈ ∂gᵢ(xs)` for the inner product pairing
with `u + ∑ i, l i • v i + Aᵀ y = 0`. Then `f xs ≤ f x` for every `x` in the feasible set
`{x | (∀ i, g i x ≤ 0) ∧ A x = b}`. The point `xs` itself need not satisfy `g i xs ≤ 0`; when it
does, all the KKT conditions hold and `xs` is a minimizer of `f` on the feasible set. No convexity
of `f` or `g i` and no constraint qualification is assumed. -/
theorem isMinOn_of_kkt {ι : Type*} [Fintype ι] {f : E → ℝ} {g : ι → E → ℝ}
    (A : E →L[ℝ] F) (b : F) {xs : E} (hxs : A xs = b) (l : ι → ℝ) (y : F)
    (hl : ∀ i, 0 ≤ l i) (hcs : ∀ i, l i * g i xs = 0) (u : E)
    (hu : u ∈ subdifferential (innerₗ E) (fun x => (f x : EReal)) xs) (v : ι → E)
    (hv : ∀ i, v i ∈ subdifferential (innerₗ E) (fun x => (g i x : EReal)) xs)
    (hsum : u + ∑ i, l i • v i + ContinuousLinearMap.adjoint A y = 0) :
    IsMinOn f {x | (∀ i, g i x ≤ 0) ∧ A x = b} xs := by
  refine isMinOn_iff.2 fun x ⟨hgx, hAx⟩ => ?_
  have hfx := (mem_subdifferential_coe_iff _ f).1 hu x
  simp only [innerₗ_apply_apply] at hfx
  -- Each weighted constraint term `l i * ⟪x - xs, v i⟫` is at most `l i * g i x ≤ 0`.
  have hterm (i : ι) : l i * ⟪x - xs, v i⟫ ≤ 0 := by
    have hgi := (mem_subdifferential_coe_iff _ (g i)).1 (hv i) x
    simp only [innerₗ_apply_apply] at hgi
    nlinarith [mul_le_mul_of_nonneg_left hgi (hl i), mul_nonpos_of_nonneg_of_nonpos (hl i) (hgx i),
      hcs i]
  -- Pairing the stationarity condition with `x - xs`: the adjoint term vanishes on `ker A`.
  have hstat : ⟪x - xs, u⟫ + ∑ i, l i * ⟪x - xs, v i⟫ = 0 := by
    have h := congrArg (fun w => ⟪x - xs, w⟫) hsum
    simpa only [inner_add_right, inner_sum, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, map_sub, hAx, hxs, sub_self, inner_zero_left,
      inner_zero_right, add_zero] using h
  have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hterm i
  linarith

end Sufficiency

section Necessity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Optimality on an affine fiber.** On a finite-dimensional real inner product space, if `xs`
minimizes a real function `L`, convex on `E`, on the fiber `{x | A x = A xs}` of a continuous
linear map `A` through `xs`, then `-(Aᵀ y)` is a subgradient of `L` at `xs` for the inner product
pairing for some `y : F`, where `Aᵀ` is the Hilbert adjoint. -/
theorem exists_neg_adjoint_mem_subdifferential_of_isMinOn (A : E →L[ℝ] F) {L : E → ℝ}
    (hL : ConvexOn ℝ univ L) {xs : E} (hmin : IsMinOn L {x | A x = A xs} xs) :
    ∃ y : F, -adjoint A y ∈ subdifferential (innerₗ E) (fun x => (L x : EReal)) xs := by
  classical
  set C : Set E := {x | A x = A xs}
  have hxsC : xs ∈ C := by rw [Set.mem_ofPred_eq]
  -- `xs` minimizes `L` plus the indicator `I` of `C`, so `0` is a subgradient there
  set I : E → EReal := fun z => if z ∈ C then ((0 : ℝ) : EReal) else ⊤
  have hIxs : I xs = 0 := by simp only [I, hxsC, ↓reduceIte, EReal.coe_zero]
  have h0 : (0 : E) ∈ subdifferential (innerₗ E) (I + fun z => (L z : EReal)) xs := by
    refine (mem_subdifferential_iff _).2 ⟨?_, ?_, fun z => ?_⟩
    all_goals simp only [Pi.add_apply, hIxs, zero_add, map_zero, EReal.coe_zero, add_zero]
    · exact EReal.coe_ne_bot _
    · exact EReal.coe_ne_top _
    by_cases hz : z ∈ C
    · simp only [I, hz, ↓reduceIte, EReal.coe_zero, zero_add]
      exact EReal.coe_le_coe_iff.2 (isMinOn_iff.1 hmin z hz)
    · simp only [I, hz, ↓reduceIte, EReal.top_add_coe, le_top]
  -- the fiber `C = A ⁻¹' {A xs}` is convex
  have hC : Convex ℝ C := (convex_singleton (A xs)).linear_preimage A.toLinearMap
  rw [subdifferential_innerₗ_add_of_continuousAt
    (convexOn_iff_convex_epigraph_ite.1 (convexOn_const 0 hC)) hL.convex_epigraph_coe
    (x₀ := xs) (by simp only [hIxs, ne_eq, EReal.zero_ne_top, not_false_eq_true])
    (EReal.coe_ne_top _) hL.continuous_coe_ereal.continuousAt xs] at h0
  obtain ⟨n, hn, w, hw, hnw⟩ := h0
  -- the subgradient `n` of the indicator is orthogonal to `ker A`, so it lies in `range Aᵀ`
  have hle (e : E) (he : A e = 0) : ⟪e, n⟫ ≤ 0 := by
    have hxe : xs + e ∈ C := by rw [Set.mem_ofPred_eq, map_add, he, add_zero]
    have h := add_le_of_mem_subdifferential _ hn (xs + e)
    rw [hIxs, zero_add] at h
    simp only [I, hxe, ↓reduceIte, add_sub_cancel_left, innerₗ_apply_apply,
      EReal.coe_zero] at h
    exact EReal.coe_le_coe_iff.1 h
  have hker : n ∈ (A : E →ₗ[ℝ] F).kerᗮ := (Submodule.mem_orthogonal' _ _).2 fun d hd =>
    le_antisymm (by rw [real_inner_comm]; exact hle d hd)
      (by simpa [real_inner_comm] using hle (-d) (by simpa using hd))
  rw [A.orthogonal_ker, (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]
    at hker
  obtain ⟨y, hy⟩ := hker
  refine ⟨y, ?_⟩
  rwa [eq_neg_of_add_eq_zero_right hnw, ← hy, ContinuousLinearMap.coe_coe] at hw

/-- **Necessity of the Karush–Kuhn–Tucker conditions under Slater's condition.** Let `E` be a
finite-dimensional real inner product space, `f` and `g i` real functions convex on `E`, and
`A x = b` a continuous linear equality constraint. If some point `x` satisfies `A x = b` and
`g i x < 0` for every `i`, then every minimizer `xs` of `f` on the feasible set
`{x | (∀ i, g i x ≤ 0) ∧ A x = b}` carries multipliers `l i ≥ 0` and `y : F` with complementary
slackness `l i * g i xs = 0` and subgradients `u ∈ ∂f(xs)`, `v i ∈ ∂gᵢ(xs)` for the inner product
pairing with `u + ∑ i, l i • v i + Aᵀ y = 0`, where `Aᵀ` is the Hilbert adjoint. -/
theorem exists_kkt_of_slater {ι : Type*} [Fintype ι] {f : E → ℝ} {g : ι → E → ℝ}
    (A : E →L[ℝ] F) (b : F) (hf : ConvexOn ℝ univ f) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hslater : ∃ x, (∀ i, g i x < 0) ∧ A x = b) {xs : E}
    (hmin : IsMinOn f {x | (∀ i, g i x ≤ 0) ∧ A x = b} xs)
    (hxs : xs ∈ {x | (∀ i, g i x ≤ 0) ∧ A x = b}) :
    ∃ l : ι → ℝ, ∃ y : F, (∀ i, 0 ≤ l i) ∧ (∀ i, l i * g i xs = 0) ∧
      ∃ u ∈ subdifferential (innerₗ E) (fun x => (f x : EReal)) xs, ∃ v : ι → E,
        (∀ i, v i ∈ subdifferential (innerₗ E) (fun x => (g i x : EReal)) xs) ∧
        u + ∑ i, l i • v i + ContinuousLinearMap.adjoint A y = 0 := by
  obtain ⟨hxsg, hxsA⟩ := hxs
  subst hxsA
  -- the fiber `{x | A x = A xs}` is convex
  have hC : Convex ℝ {x | A x = A xs} := (convex_singleton (A xs)).linear_preimage A.toLinearMap
  obtain ⟨x₀, hx₀g, hx₀A⟩ := hslater
  obtain ⟨l, hl, hcs, hlag⟩ := exists_lagrange_multipliers_of_slater
    (hf.subset (subset_univ _) hC) (fun i => (hg i).subset (subset_univ _) hC) ⟨x₀, hx₀A, hx₀g⟩
    rfl hxsg (isMinOn_iff.2 fun x hx => isMinOn_iff.1 hmin x ⟨hx.2, hx.1⟩)
  -- `xs` minimizes the Lagrangian `f + ∑ i, l i * g i` on the fiber
  have hgl : ∀ i ∈ Finset.univ, ConvexOn ℝ univ fun z => l i * g i z :=
    fun i _ => by simpa only [smul_eq_mul] using (hg i).smul (hl i)
  have hsum : ConvexOn ℝ univ fun z => ∑ i, l i * g i z := convexOn_sum convex_univ hgl
  have hL : ConvexOn ℝ univ fun z => f z + ∑ i, l i * g i z := by
    simpa only [Pi.add_def] using hf.add hsum
  have hcs0 : ∑ i, l i * g i xs = 0 := Finset.sum_eq_zero fun i _ => hcs i
  obtain ⟨y, hy⟩ := A.exists_neg_adjoint_mem_subdifferential_of_isMinOn hL
    (isMinOn_iff.2 fun z hz => by rw [hcs0, add_zero]; exact hlag z hz)
  -- split the subgradient of the Lagrangian
  have h := subdifferential_innerₗ_add_of_continuousAt (f := fun z => (f z : EReal))
    (g := fun z => ((∑ i, l i * g i z : ℝ) : EReal)) hf.convex_epigraph_coe
    hsum.convex_epigraph_coe (x₀ := xs) (EReal.coe_ne_top _) (EReal.coe_ne_top _)
    hsum.continuous_coe_ereal.continuousAt xs
  simp only [Pi.add_def, ← EReal.coe_add] at h
  rw [h, subdifferential_innerₗ_coe_finsetSum _ hgl] at hy
  simp only [subdifferential_innerₗ_coe_const_mul (hl _) (hg _)] at hy
  obtain ⟨u, hu, w, hw, huw⟩ := hy
  obtain ⟨w', hw', rfl⟩ := (Set.mem_fintype_sum _ _).1 hw
  choose v hv hvv using fun i => Set.mem_smul_set.1 (hw' i)
  refine ⟨l, y, hl, hcs, u, hu, v, hv, ?_⟩
  beta_reduce at huw
  simp only [hvv, huw, neg_add_cancel]

end Necessity

end ContinuousLinearMap
