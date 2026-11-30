/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Holder.Beurling
public import TauCeti.Analysis.Holder.Localization
public import TauCeti.Analysis.Holder.Product
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# The Beltrami equation with small `C^{k,α}` coefficient

Let `k : ℕ`, `0 < α < 1`, and let `μ` be a bounded `C^{k,α}` function on `ℂ` vanishing off the
closed disc `closedBall c r`. This file solves the Beltrami equation `\bar∂ψ = μ ∂ψ` when the
`C^{k,α}` norm of `μ` is small, with a solution `ψ` of class `C^{k+1,α}` on the disc that is
`C^{k+1}`-close to the identity there.

The solution is `ψ = z + T h`, where `T` is the Cauchy transform and the source `h` is the fixed
point of `h = μ (1 + B h)`, with `B = ∂ T` the Beurling operator. The contraction runs on the Banach
space of `C^{k,α}` data supported in the disc (`TauCeti.isClosed_supportedCkHolderSubmodule`).
The Beurling operator `TauCeti.beurlingCkCLM` takes such data to the `C^{k,α}` fields of `B h`
on a larger disc. Multiplying by a fixed smooth cutoff turns them into an element of the global
space `CkHolderSpace k α ℂ ℂ`, and multiplying by `μ` with `ContinuousLinearMap.compCkHolder₂`
gives the linear part `h ↦ μ χ B h` of the fixed-point map, whose operator norm is a fixed multiple
of `‖μ‖`. The Neumann series (`ContinuousLinearMap.exists_add_apply_eq_of_norm_lt_one`) then gives
the source. The cutoff and the linear part are private to this file: they depend on a cutoff
chosen for this proof.

## Main results

* `TauCeti.exists_ckHolder_conjWirtingerDeriv_eq_mul_wirtingerDeriv`: for `‖μ‖` below a threshold
  depending only on `k`, `α`, `c` and `r`, there is a supported source `h` with `‖h‖ ≤ 2 ‖μ‖`
  such that `ψ = z + T h` is globally `C^{k+1}`, solves `\bar∂ψ = μ ∂ψ` on `ℂ`, has derivatives of
  `T h` through order `k + 1` bounded by `C ‖μ‖` on the disc, has `D^{k+1} ψ` `α`-Hölder with
  constant `C ‖μ‖` there, and has an invertible strict derivative at every point of the disc.
* `TauCeti.exists_pos_lipschitzOnWith_ckHolder_beltrami_source`: on a fixed small ball of supported
  coefficients, the sources and the chart corrections depend Lipschitz continuously on the
  coefficient, including the derivative and top-order Hölder bounds for differences on the
  closed disc.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, 2nd ed., AMS University Lecture Series
  **38**, 2006, Chapter V.
* I. N. Vekua, *Generalized Analytic Functions*, Pergamon, 1962, Chapters I–II.
-/

public noncomputable section

open Complex Metric Set
open scoped NNReal ContDiff BoundedContinuousFunction

namespace TauCeti

/-- Shortcut instance for bounded continuous fields of `n`-multilinear maps on `ℂ`, as in
`TauCeti.beurlingCkCLM`. It is local, and no public statement mentions it. -/
private local instance instNormedAddCommGroupBoundedContinuousFunction {X : Type*}
    [TopologicalSpace X] (n : ℕ) : NormedAddCommGroup (X →ᵇ (ℂ [×n]→L[ℝ] ℂ)) :=
  inferInstance

/-- Shortcut instance for bounded continuous fields of `n`-multilinear maps on `ℂ`. It is local
for the same reason. -/
private local instance instNormedSpaceBoundedContinuousFunction {X : Type*} [TopologicalSpace X]
    (n : ℕ) : NormedSpace ℝ (X →ᵇ (ℂ [×n]→L[ℝ] ℂ)) :=
  inferInstance

namespace Beltrami

variable {k : ℕ} {α : ℝ≥0} {c : ℂ} {r : ℝ}

/-- The fixed cutoff: a smooth bump equal to one on `closedBall c (r + 1)` and vanishing off
`ball c (r + 2)`. -/
private def bump (c : ℂ) (hr : 0 ≤ r) : ContDiffBump c :=
  ⟨r + 1, r + 2, by linarith, by linarith⟩

private theorem exists_bound_bump (c : ℂ) (hr : 0 ≤ r) (n : ℕ) :
    ∃ N : ℝ≥0, ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (bump c hr) x‖ ≤ N := by
  obtain ⟨C, hC0, hC⟩ :=
    (bump c hr).hasCompactSupport.exists_bound_iteratedFDeriv (bump c hr).contDiff n
  exact ⟨⟨C, hC0⟩, hC⟩

/-- A common bound for the derivatives of the cutoff through order `n`. -/
private def bumpBound (c : ℂ) (hr : 0 ≤ r) (n : ℕ) : ℝ≥0 :=
  (exists_bound_bump c hr n).choose

private theorem norm_iteratedFDeriv_bump_le (hr : 0 ≤ r) {n i : ℕ} (hi : i ≤ n) (x : ℂ) :
    ‖iteratedFDeriv ℝ i (bump c hr) x‖ ≤ bumpBound c hr n :=
  (exists_bound_bump c hr n).choose_spec i hi x

private theorem tsupport_bump_subset (hr : 0 ≤ r) :
    tsupport (bump c hr) ⊆ ball c (r + 3) := by
  rw [ContDiffBump.tsupport_eq]
  exact closedBall_subset_ball (by simp only [bump]; linarith)

private theorem r3_nonneg (hr : 0 ≤ r) : 0 ≤ r + 3 := by linarith

variable (hα : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r)

private theorem norm_iteratedFDeriv_beurling_le
    (h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) {i : ℕ} (hi : i ≤ k)
    {x : ℂ} (hx : x ∈ closedBall c (r + 3)) :
    ‖iteratedFDeriv ℝ i
        (fun w ↦ wirtingerDeriv (cauchyTransform (h : CkHolderSpace k α ℂ ℂ)) w 1) x‖ ≤
      ‖beurlingCkCLM k hα hα1 hr (r3_nonneg hr) h‖ := by
  rw [← beurlingCkCLM_apply_fst k hα hα1 hr (r3_nonneg hr) h ⟨i, by omega⟩ ⟨x, hx⟩]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
    ((norm_le_pi_norm _ _).trans (norm_fst_le _))

private theorem holderOnWith_iteratedFDeriv_beurling
    (h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) :
    HolderOnWith ‖beurlingCkCLM k hα hα1 hr (r3_nonneg hr) h‖₊ α
      (iteratedFDeriv ℝ k
        (fun w ↦ wirtingerDeriv (cauchyTransform (h : CkHolderSpace k α ℂ ℂ)) w 1))
      (closedBall c (r + 3)) :=
  (HolderSpace.holderOnWith_of_apply_eq _
    (beurlingCkCLM_apply_snd k hα hα1 hr (r3_nonneg hr) h)).mono_const (by
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
      exact norm_snd_le _)

/-- The cut-off Beurling transform of a supported source, as an element of the global space. -/
private def cutoffBeurling
    (h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) :
    CkHolderSpace k α ℂ ℂ :=
  CkHolderSpace.cutoff
    (f := fun w ↦ wirtingerDeriv (cauchyTransform (h : CkHolderSpace k α ℂ ℂ)) w 1)
    (M := ‖beurlingCkCLM k hα hα1 hr (r3_nonneg hr) h‖₊)
    (H := ‖beurlingCkCLM k hα hα1 hr (r3_nonneg hr) h‖₊)
    (N := bumpBound c hr (k + 1))
    ((hasCompactSupport_of_mem_supportedCkHolderSubmodule (isCompact_closedBall c r)
        h.property).contDiff_wirtingerDeriv_cauchyTransform_of_holderWith hα hα1
      (h : CkHolderSpace k α ℂ ℂ).contDiff
      (h : CkHolderSpace k α ℂ ℂ).memHolder_iteratedFDeriv.holderWith).contDiffOn
    (bump c hr).contDiff isOpen_ball (convex_ball c (r + 3)) (tsupport_bump_subset hr) hα1.le
    (fun _ hi _ hx ↦ norm_iteratedFDeriv_beurling_le hα hα1 hr h hi (ball_subset_closedBall hx))
    (fun _ hi x ↦ norm_iteratedFDeriv_bump_le hr hi x)
    ((holderOnWith_iteratedFDeriv_beurling hα hα1 hr h).mono ball_subset_closedBall)

private theorem cutoffBeurling_apply
    (h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) (x : ℂ) :
    cutoffBeurling hα hα1 hr h x =
      bump c hr x • wirtingerDeriv (cauchyTransform (h : CkHolderSpace k α ℂ ℂ)) x 1 :=
  CkHolderSpace.cutoff_apply _ _ _ _ _ _ _ _ _ x

private theorem norm_cutoffBeurling_le
    (h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) :
    ‖cutoffBeurling hα hα1 hr h‖ ≤
      (2 : ℝ) ^ k * bumpBound c hr (k + 1) * (k + 8) *
        ‖beurlingCkCLM (F := ℂ) (c := c) k hα hα1 hr (r3_nonneg hr)‖ * ‖h‖ := by
  refine (CkHolderSpace.norm_cutoff_le _ _ _ _ _ _ _ _ _).trans ?_
  simp only [coe_nnNorm]
  have hb := (beurlingCkCLM (F := ℂ) (c := c) k hα hα1 hr (r3_nonneg hr)).le_opNorm h
  calc
    _ = (2 : ℝ) ^ k * bumpBound c hr (k + 1) * (k + 8) *
        ‖beurlingCkCLM (F := ℂ) (c := c) k hα hα1 hr (r3_nonneg hr) h‖ := by ring
    _ ≤ _ := by
      rw [mul_assoc _ _ ‖h‖]
      gcongr

private theorem cutoffBeurling_apply_of_mem
    (f : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) {x : ℂ}
    (hx : x ∈ closedBall c (r + 3)) :
    cutoffBeurling hα hα1 hr f x =
      bump c hr x • (beurlingCkCLM k hα hα1 hr (r3_nonneg hr) f).1 0 ⟨x, hx⟩ 0 := by
  rw [cutoffBeurling_apply]
  exact congrArg _ (beurlingCkCLM_apply_fst_zero k hα hα1 hr (r3_nonneg hr) f ⟨x, hx⟩ 0).symm

private theorem cutoffBeurling_apply_of_notMem
    (f : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) {x : ℂ}
    (hx : x ∉ closedBall c (r + 3)) : cutoffBeurling hα hα1 hr f x = 0 := by
  rw [cutoffBeurling_apply, (bump c hr).zero_of_le_dist (by
    simp only [bump, mem_closedBall, not_le] at hx ⊢
    linarith), zero_smul]

/-- **The cut-off Beurling operator on supported `C^{k,α}` data.** For `0 < α < 1` and `0 ≤ r`,
it sends `C^{k,α}` data `h` supported in `closedBall c r` to `χ B h ∈ C^{k,α}(ℂ)`, where
`B h = ∂ (T h)` is the Beurling transform and `χ` is a fixed smooth cutoff, equal to one on
`closedBall c (r + 1)` and vanishing off `ball c (r + 2)`. It is real linear and bounded. -/
private def cutoffBeurlingCkCLM (k : ℕ) (hα : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r) :
    supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r) →L[ℝ]
      CkHolderSpace k α ℂ ℂ :=
  LinearMap.mkContinuous
    { toFun := cutoffBeurling hα hα1 hr
      map_add' := fun f g ↦ CkHolderSpace.ext fun x ↦ by
        by_cases hx : x ∈ closedBall c (r + 3)
        · simp only [cutoffBeurling_apply_of_mem hα hα1 hr _ hx, map_add, Prod.fst_add,
            Pi.add_apply, CkHolderSpace.coe_add, add_apply, ← smul_add]
        · simp [cutoffBeurling_apply_of_notMem hα hα1 hr _ hx]
      map_smul' := fun a f ↦ CkHolderSpace.ext fun x ↦ by
        by_cases hx : x ∈ closedBall c (r + 3)
        · simp only [cutoffBeurling_apply_of_mem hα hα1 hr _ hx, map_smul, Prod.smul_fst,
            Pi.smul_apply, CkHolderSpace.coe_smul, RingHom.id_apply, smul_apply, smul_comm a]
        · simp [cutoffBeurling_apply_of_notMem hα hα1 hr _ hx] }
    ((2 : ℝ) ^ k * bumpBound c hr (k + 1) * (k + 8) *
      ‖beurlingCkCLM (F := ℂ) (c := c) k hα hα1 hr (r3_nonneg hr)‖)
    (norm_cutoffBeurling_le hα hα1 hr)

private theorem cutoffBeurlingCkCLM_apply'
    (h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) :
    cutoffBeurlingCkCLM k hα hα1 hr h = cutoffBeurling hα hα1 hr h :=
  LinearMap.mkContinuous_apply _ _ _ h

/-- On `closedBall c (r + 1)` the cut-off Beurling operator is the Beurling transform. -/
private theorem cutoffBeurlingCkCLM_apply_of_mem
    (h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) {z : ℂ}
    (hz : z ∈ closedBall c (r + 1)) :
    cutoffBeurlingCkCLM k hα hα1 hr h z =
      wirtingerDeriv (cauchyTransform (h : CkHolderSpace k α ℂ ℂ)) z 1 := by
  rw [cutoffBeurlingCkCLM_apply', cutoffBeurling_apply, (bump c hr).one_of_mem_closedBall hz,
    one_smul]

/-- On `ball c (r + 1)` every derivative of the cut-off Beurling operator is that of the
Beurling transform. -/
private theorem iteratedFDeriv_cutoffBeurlingCkCLM_of_mem
    (h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) {z : ℂ}
    (hz : z ∈ ball c (r + 1)) (j : ℕ) :
    iteratedFDeriv ℝ j (cutoffBeurlingCkCLM k hα hα1 hr h) z =
      iteratedFDeriv ℝ j
        (fun w ↦ wirtingerDeriv (cauchyTransform (h : CkHolderSpace k α ℂ ℂ)) w 1) z := by
  rw [cutoffBeurlingCkCLM_apply']
  exact CkHolderSpace.iteratedFDeriv_cutoff_eq _ _ _ _ _ _ _ _ _
    ((bump c hr).eventuallyEq_one_of_mem_ball hz) j

/-- The cut-off Beurling operator vanishes off `ball c (r + 2)`. -/
private theorem cutoffBeurlingCkCLM_apply_eq_zero
    (h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) {z : ℂ}
    (hz : r + 2 ≤ dist z c) : cutoffBeurlingCkCLM k hα hα1 hr h z = 0 := by
  rw [cutoffBeurlingCkCLM_apply', cutoffBeurling_apply, (bump c hr).zero_of_le_dist hz, zero_smul]

/-- **The linear part of the Beltrami fixed-point map on `C^{k,α}` data.** For a coefficient
`μ` in the supported space, it is `h ↦ μ χ B h`, the product of `μ` with the cut-off Beurling
operator `TauCeti.Beltrami.cutoffBeurlingCkCLM`. It stays in the space of data supported in
`closedBall c r` because `μ` vanishes off that disc. -/
private def beltramiCkOperator (k : ℕ) (hα : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r)
    (μ : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) :
    supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r) →L[ℝ]
      supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r) :=
  (((ContinuousLinearMap.mul ℝ ℂ).compCkHolder₂ hα1.le (μ : CkHolderSpace k α ℂ ℂ)).comp
    (cutoffBeurlingCkCLM k hα hα1 hr)).codRestrict _ fun h ↦ by
      rw [mem_supportedCkHolderSubmodule_iff]
      intro x hx
      simp [mem_supportedCkHolderSubmodule_iff.mp μ.property x hx]

/-- The Beltrami operator is pointwise `μ ∂ (T h)`: on `closedBall c r` the cutoff is one, and
off it `μ` vanishes. -/
private theorem beltramiCkOperator_apply
    (μ h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) (z : ℂ) :
    (beltramiCkOperator k hα hα1 hr μ h : CkHolderSpace k α ℂ ℂ) z =
      (μ : CkHolderSpace k α ℂ ℂ) z *
        wirtingerDeriv (cauchyTransform (h : CkHolderSpace k α ℂ ℂ)) z 1 := by
  have hμh : (beltramiCkOperator k hα hα1 hr μ h : CkHolderSpace k α ℂ ℂ) z =
      (μ : CkHolderSpace k α ℂ ℂ) z * cutoffBeurlingCkCLM k hα hα1 hr h z := by
    simp [beltramiCkOperator]
  by_cases hz : z ∈ closedBall c r
  · rw [hμh, cutoffBeurlingCkCLM_apply_of_mem hα hα1 hr h
      (closedBall_subset_closedBall (by linarith) hz)]
  · rw [hμh, mem_supportedCkHolderSubmodule_iff.mp μ.property z hz, zero_mul, zero_mul]

/-- The operator norm of the Beltrami operator is at most a fixed multiple of `‖μ‖`. -/
private theorem norm_beltramiCkOperator_le
    (μ : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) :
    ‖beltramiCkOperator k hα hα1 hr μ‖ ≤
      (k + 7) * 2 ^ k * ‖cutoffBeurlingCkCLM (c := c) k hα hα1 hr‖ * ‖μ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [← Submodule.norm_coe, beltramiCkOperator, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply]
  refine ((ContinuousLinearMap.mul ℝ ℂ).norm_compCkHolder₂_apply_le hα1.le _ _).trans ?_
  have hm : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le _ _
  have hb := (cutoffBeurlingCkCLM (c := c) k hα hα1 hr).le_opNorm h
  rw [Submodule.norm_coe]
  calc
    _ ≤ (k + 7) * 2 ^ k * 1 * ‖μ‖ * (‖cutoffBeurlingCkCLM (c := c) k hα hα1 hr‖ * ‖h‖) := by
      gcongr
    _ = _ := by ring

/-- The operator depends real-linearly on the coefficient, in the subtraction form. -/
private theorem beltramiCkOperator_sub
    (μ ν : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) :
    beltramiCkOperator k hα hα1 hr (μ - ν) =
      beltramiCkOperator k hα hα1 hr μ - beltramiCkOperator k hα hα1 hr ν := by
  apply ContinuousLinearMap.ext
  intro h
  apply Subtype.ext
  apply CkHolderSpace.ext
  intro z
  simp only [sub_apply, Submodule.coe_sub, CkHolderSpace.coe_sub,
    Pi.sub_apply, beltramiCkOperator_apply, sub_mul]

end Beltrami

variable {k : ℕ} {α : ℝ≥0} {c : ℂ} {r : ℝ}

/-- The source of the Beltrami solution: a supported `h` with `‖h‖ ≤ 2 ‖μ‖` and
`h = μ (1 + ∂ (T h))` on `ℂ`, when the Beltrami operator of `μ` has norm at most `1 / 4`. -/
private theorem exists_source (hα : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r)
    (μ : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r))
    (hA : ‖Beltrami.beltramiCkOperator k hα hα1 hr μ‖ ≤ 4⁻¹) :
    ∃ h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r), ‖h‖ ≤ 2 * ‖μ‖ ∧
      μ + Beltrami.beltramiCkOperator k hα hα1 hr μ h = h ∧
      ∀ z, (h : CkHolderSpace k α ℂ ℂ) z = (μ : CkHolderSpace k α ℂ ℂ) z *
        (1 + wirtingerDeriv (cauchyTransform (h : CkHolderSpace k α ℂ ℂ)) z 1) := by
  obtain ⟨h, hfix, hh⟩ :=
    ContinuousLinearMap.exists_add_apply_eq_of_norm_lt_one μ (hA.trans_lt (by norm_num))
  refine ⟨h, hh.trans ?_, hfix, fun z ↦ ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg μ]
  have := congrArg (fun g : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r) ↦
    (g : CkHolderSpace k α ℂ ℂ) z) hfix
  simp only [Submodule.coe_add, CkHolderSpace.coe_add, Pi.add_apply,
    Beltrami.beltramiCkOperator_apply hα hα1 hr] at this
  rw [← this]
  ring

/-- Subtract the affine fixed-point equations and absorb the contraction term. -/
private theorem norm_sub_beltrami_sources_le (hα : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r)
    {μ ν hμ hν : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)}
    (hM : ‖Beltrami.beltramiCkOperator k hα hα1 hr μ‖ ≤ 4⁻¹)
    (hN : (k + 7) * 2 ^ k * ‖Beltrami.cutoffBeurlingCkCLM (c := c) k hα hα1 hr‖ * ‖ν‖ ≤ 4⁻¹)
    (hνnorm : ‖hν‖ ≤ 2 * ‖ν‖)
    (hμfix : μ + Beltrami.beltramiCkOperator k hα hα1 hr μ hμ = hμ)
    (hνfix : ν + Beltrami.beltramiCkOperator k hα hα1 hr ν hν = hν) :
    ‖hμ - hν‖ ≤ 2 * ‖μ - ν‖ := by
  let A := Beltrami.beltramiCkOperator (c := c) k hα hα1 hr
  let K : ℝ := (k + 7) * 2 ^ k * ‖Beltrami.cutoffBeurlingCkCLM (c := c) k hα hα1 hr‖
  have hsub : hμ - hν = (μ - ν) + A μ (hμ - hν) + A (μ - ν) hν := by
    calc
      _ = (μ + A μ hμ) - (ν + A ν hν) := (congrArg₂ (· - ·) hμfix hνfix).symm
      _ = _ := by
        rw [show A (μ - ν) = A μ - A ν from Beltrami.beltramiCkOperator_sub hα hα1 hr μ ν,
          (A μ).map_sub, sub_apply]
        abel
  have hAμ : ‖A μ (hμ - hν)‖ ≤ 4⁻¹ * ‖hμ - hν‖ :=
    ((A μ).le_opNorm _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hAν : ‖A (μ - ν) hν‖ ≤ (1 / 2) * ‖μ - ν‖ := by
    calc
      _ ≤ ‖A (μ - ν)‖ * ‖hν‖ := (A (μ - ν)).le_opNorm _
      _ ≤ (K * ‖μ - ν‖) * (2 * ‖ν‖) := by
        gcongr
        exact Beltrami.norm_beltramiCkOperator_le hα hα1 hr (μ - ν)
      _ = (2 * (K * ‖ν‖)) * ‖μ - ν‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have hKν : K * ‖ν‖ ≤ 4⁻¹ := hN
        linarith only [hKν]) (norm_nonneg _)
  have h := (norm_add_le ((μ - ν) + A μ (hμ - hν)) (A (μ - ν) hν)).trans
    (add_le_add (norm_add_le (μ - ν) (A μ (hμ - hν))) le_rfl)
  rw [← hsub] at h
  linarith

/-- Regularity of `T h` for a supported `C^{k,α}` source: it is globally `C^{k+1}` with
`\bar∂ T h = h`, and on the disc its derivatives through order `k + 1` and the Hölder constant of
its derivative of order `k + 1` are bounded by the norm of `TauCeti.cauchyTransformCkCLM h`. -/
private theorem cauchyTransform_regularity (hα : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r)
    (h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) :
    let T := cauchyTransform (h : CkHolderSpace k α ℂ ℂ)
    let D := cauchyTransformCkCLM (F := ℂ) (c := c) k hα hα1 hr hr
    ContDiff ℝ (k + 1 : ℕ) T ∧ (∀ z, conjWirtingerDeriv T z 1 = (h : CkHolderSpace k α ℂ ℂ) z) ∧
      (∀ i ≤ k + 1, ∀ z ∈ closedBall c r, ‖iteratedFDeriv ℝ i T z‖ ≤ ‖D h‖) ∧
      HolderOnWith ‖D h‖₊ α (iteratedFDeriv ℝ (k + 1) T) (closedBall c r) := by
  intro T D
  have hhs := support_subset_of_mem_supportedCkHolderSubmodule h.property
  refine ⟨contDiff_cauchyTransform_of_mem_supportedCkHolderSubmodule hα hα1
      (isCompact_closedBall c r) h.property, fun z ↦ ?_, fun i hi z hz ↦ ?_, ?_⟩
  · -- `\bar∂ T h = h`, by the one-derivative Hölder gain on a disc containing `z`.
    obtain ⟨C₀, hC₀⟩ := exists_contDiffOn_holderOnWith_fderiv_pi_inv_smul_integral_sub_inv_smul
      (F := ℂ) hα hα1 c hr (dist_nonneg (x := z) (y := c))
    dsimp only [T]
    rw [funext (cauchyTransform_apply _)]
    exact (hC₀ (M := ‖(h : CkHolderSpace k α ℂ ℂ)‖₊) hhs
      ((h : CkHolderSpace k α ℂ ℂ).holderWith hα1.le)
      (fun x ↦ (h : CkHolderSpace k α ℂ ℂ).norm_apply_le x)).2.2.2 z
      (mem_ball.mpr (lt_add_one _))
  · rw [← cauchyTransformCkCLM_apply_fst k hα hα1 hr hr h ⟨i, by omega⟩ ⟨z, hz⟩]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
      ((norm_le_pi_norm _ _).trans (norm_fst_le _))
  · refine (HolderSpace.holderOnWith_of_apply_eq _
      (cauchyTransformCkCLM_apply_snd k hα hα1 hr hr h)).mono_const ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    exact norm_snd_le _

/-- A source with small Cauchy differential gives an injective Beltrami solution on the fixed
closed disc, with invertible strict derivative there. -/
private theorem beltrami_chart_of_source (hα : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r)
    {μ h : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)}
    (hpt : ∀ z, (h : CkHolderSpace k α ℂ ℂ) z = (μ : CkHolderSpace k α ℂ ℂ) z *
      (1 + wirtingerDeriv (cauchyTransform (h : CkHolderSpace k α ℂ ℂ)) z 1))
    {C : ℝ≥0} (hbound : ‖cauchyTransformCkCLM (F := ℂ) (c := c) k hα hα1 hr hr h‖ ≤ C)
    (hsmall : ‖cauchyTransformCkCLM (F := ℂ) (c := c) k hα hα1 hr hr h‖ ≤ 1 / 2) :
    let ψ := fun z ↦ z + cauchyTransform (h : CkHolderSpace k α ℂ ℂ) z
    ContDiff ℝ (k + 1 : ℕ) ψ ∧
      (∀ z, conjWirtingerDeriv ψ z 1 = (h : CkHolderSpace k α ℂ ℂ) z) ∧
      (∀ z, conjWirtingerDeriv ψ z 1 =
        (μ : CkHolderSpace k α ℂ ℂ) z * wirtingerDeriv ψ z 1) ∧
      (∀ i ≤ k + 1, ∀ z ∈ closedBall c r,
        ‖iteratedFDeriv ℝ i (cauchyTransform (h : CkHolderSpace k α ℂ ℂ)) z‖ ≤ C) ∧
      (∀ z ∈ closedBall c r, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ C) ∧
      HolderOnWith C α (iteratedFDeriv ℝ (k + 1) ψ) (closedBall c r) ∧
      InjOn ψ (closedBall c r) ∧
      ∀ z ∈ closedBall c r, ∃ L : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt ψ (L : ℂ →L[ℝ] ℂ) z := by
  intro ψ
  let T := cauchyTransform (h : CkHolderSpace k α ℂ ℂ)
  obtain ⟨hT, hTbar, hTi, hTH⟩ := cauchyTransform_regularity hα hα1 hr h
  have hTd (z : ℂ) : DifferentiableAt ℝ T z := (hT.differentiable (by simp)).differentiableAt
  have hfd (z : ℂ) (hz : z ∈ closedBall c r) : ‖fderiv ℝ T z‖ ≤ 1 / 2 := by
    simpa only [norm_iteratedFDeriv_one] using (hTi 1 (by omega) z hz).trans hsmall
  have hψbar (z : ℂ) : conjWirtingerDeriv ψ z 1 = (h : CkHolderSpace k α ℂ ℂ) z := by
    rw [conjWirtingerDeriv_id_add, hTbar z]
  refine ⟨contDiff_id.add hT, hψbar, fun z ↦ ?_, fun i hi z hz ↦ (hTi i hi z hz).trans hbound,
    fun z hz ↦ ?_, ?_, ?_, fun z hz ↦ ?_⟩
  · rw [hψbar z, wirtingerDeriv_id_add (hTd z), add_apply, ContinuousLinearMap.id_apply]
    exact hpt z
  · rw [fderiv_fun_add differentiableAt_fun_id (hTd z), fderiv_fun_id, add_sub_cancel_left]
    simpa only [norm_iteratedFDeriv_one] using (hTi 1 (by omega) z hz).trans hbound
  · refine ((ContinuousLinearMap.id ℝ ℂ).holderOnWith_iteratedFDeriv_succ_add_left_iff
      (fun _ _ ↦ Filter.Eventually.of_forall hTd)).2 hTH |>.mono_const ?_
    exact NNReal.coe_le_coe.mp hbound
  · intro z hz w hw hzw
    have hEq : z - w = T w - T z := by
      have heq : z + T z = w + T w := by simpa only [ψ, T] using hzw
      linear_combination heq
    have hLip := (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hTd z) hfd hz hw
    rw [← hEq, norm_sub_rev w z] at hLip
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z - w)]))
  · exact (hT.contDiffAt.hasStrictFDerivAt_fderiv (by simp)).exists_continuousLinearEquiv_id_add
      ((hfd z hz).trans_lt (by norm_num))

private theorem cauchyTransform_sub_regularity (hα : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r)
    (h g : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) :
    let Δ := cauchyTransform (h : CkHolderSpace k α ℂ ℂ) -
      cauchyTransform (g : CkHolderSpace k α ℂ ℂ)
    let D := cauchyTransformCkCLM (F := ℂ) (c := c) k hα hα1 hr hr
    (∀ i ≤ k + 1, ∀ z ∈ closedBall c r, ‖iteratedFDeriv ℝ i Δ z‖ ≤ ‖D (h - g)‖) ∧
      HolderOnWith ‖D (h - g)‖₊ α (iteratedFDeriv ℝ (k + 1) Δ) (closedBall c r) := by
  obtain ⟨-, -, hjet, hholder⟩ := cauchyTransform_regularity hα hα1 hr (h - g)
  have hcont (v : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) :
      Continuous (v : CkHolderSpace k α ℂ ℂ) := (v : CkHolderSpace k α ℂ ℂ).contDiff.continuous
  have hcpt (v : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)) :
      HasCompactSupport (v : CkHolderSpace k α ℂ ℂ) :=
    hasCompactSupport_of_mem_supportedCkHolderSubmodule (isCompact_closedBall _ _) v.property
  simp only [Submodule.coe_sub, CkHolderSpace.coe_sub,
    cauchyTransform_sub (hcont h) (hcpt h) (hcont g) (hcpt g)] at hjet hholder
  exact ⟨hjet, hholder⟩

private theorem exists_beltrami_sources_of_nonneg
    (k : ℕ) (hα : 0 < α) (hα1 : α < 1) (c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    let S := supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)
    ∃ δ > 0, ∃ C : ℝ≥0, ∃ h : S → S, LipschitzOnWith 2 h (ball 0 δ) ∧
      (∀ μ ∈ ball (0 : S) δ, ‖h μ‖ ≤ 2 * ‖μ‖ ∧
        let ψ := fun z ↦ z + cauchyTransform (h μ : CkHolderSpace k α ℂ ℂ) z
        ContDiff ℝ (k + 1 : ℕ) ψ ∧
          (∀ z, conjWirtingerDeriv ψ z 1 = (h μ : CkHolderSpace k α ℂ ℂ) z) ∧
          (∀ z, conjWirtingerDeriv ψ z 1 =
            (μ : CkHolderSpace k α ℂ ℂ) z * wirtingerDeriv ψ z 1) ∧
          (∀ i ≤ k + 1, ∀ z ∈ closedBall c r,
            ‖iteratedFDeriv ℝ i (cauchyTransform (h μ : CkHolderSpace k α ℂ ℂ)) z‖ ≤
              C * ‖μ‖) ∧
          (∀ z ∈ closedBall c r, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ C * ‖μ‖) ∧
          HolderOnWith (C * ‖μ‖₊) α (iteratedFDeriv ℝ (k + 1) ψ) (closedBall c r) ∧
          InjOn ψ (closedBall c r) ∧
          ∀ z ∈ closedBall c r, ∃ L : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt ψ (L : ℂ →L[ℝ] ℂ) z) ∧
      ∀ μ ∈ ball (0 : S) δ, ∀ ν ∈ ball (0 : S) δ,
        let Δ := cauchyTransform (h μ : CkHolderSpace k α ℂ ℂ) -
          cauchyTransform (h ν : CkHolderSpace k α ℂ ℂ)
        (∀ i ≤ k + 1, ∀ z ∈ closedBall c r,
          ‖iteratedFDeriv ℝ i Δ z‖ ≤ (C : ℝ) * ‖μ - ν‖) ∧
        HolderOnWith (C * ‖μ - ν‖₊) α (iteratedFDeriv ℝ (k + 1) Δ) (closedBall c r) := by
  intro S
  let K : ℝ := (k + 7) * 2 ^ k * ‖Beltrami.cutoffBeurlingCkCLM (c := c) k hα hα1 hr‖
  let D := cauchyTransformCkCLM (F := ℂ) (c := c) k hα hα1 hr hr
  let δ := (4 * (K + ‖D‖ + 1))⁻¹
  have hK : 0 ≤ K := by positivity
  have hsmall (μ : S) (hμ : μ ∈ ball 0 δ) :
      K * ‖μ‖ ≤ 4⁻¹ ∧ 2 * ‖D‖ * ‖μ‖ ≤ 1 / 2 := by
    have hμδ : ‖μ‖ < (4 * (K + ‖D‖ + 1))⁻¹ := mem_ball_zero_iff.1 hμ
    have hh : 4 * (K + ‖D‖ + 1) * ‖μ‖ < 1 := by
      rwa [← lt_inv_mul_iff₀ (by positivity), mul_one]
    have h1 := mul_nonneg hK (norm_nonneg μ)
    have h2 := mul_nonneg D.opNorm_nonneg (norm_nonneg μ)
    exact ⟨by nlinarith [norm_nonneg μ], by nlinarith [norm_nonneg μ]⟩
  have hop (μ : S) (hμ : μ ∈ ball 0 δ) :
      ‖Beltrami.beltramiCkOperator k hα hα1 hr μ‖ ≤ 4⁻¹ :=
    (Beltrami.norm_beltramiCkOperator_le hα hα1 hr μ).trans (hsmall μ hμ).1
  choose! h hh hfix hpt using fun μ (hμ : μ ∈ ball (0 : S) δ) ↦
    exists_source hα hα1 hr μ (hop μ hμ)
  have hdiff {μ ν : S} (hμ : μ ∈ ball 0 δ) (hν : ν ∈ ball 0 δ) :
      ‖h μ - h ν‖ ≤ 2 * ‖μ - ν‖ :=
    norm_sub_beltrami_sources_le hα hα1 hr (hop μ hμ) (hsmall ν hν).1
      (hh ν hν) (hfix μ hμ) (hfix ν hν)
  refine ⟨δ, by positivity, 2 * ‖D‖₊, h, LipschitzOnWith.of_dist_le_mul ?_, ?_, ?_⟩
  · intro μ hμ ν hν
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using hdiff hμ hν
  · intro μ hμ
    have hbound : ‖D (h μ)‖ ≤ 2 * ‖D‖ * ‖μ‖ := by
      calc
        ‖D (h μ)‖ ≤ ‖D‖ * ‖h μ‖ := D.le_opNorm _
        _ ≤ ‖D‖ * (2 * ‖μ‖) := mul_le_mul_of_nonneg_left (hh μ hμ) D.opNorm_nonneg
        _ = _ := by ring
    have hbound' : ‖D (h μ)‖ ≤ (2 * ‖D‖₊ * ‖μ‖₊ : ℝ≥0) := by exact_mod_cast hbound
    exact ⟨hh μ hμ, beltrami_chart_of_source hα hα1 hr (hpt μ hμ)
      hbound' (hbound.trans (hsmall μ hμ).2)⟩
  · intro μ hμ ν hν Δ
    obtain ⟨hjet, hholder⟩ := cauchyTransform_sub_regularity hα hα1 hr (h μ) (h ν)
    have hbound : ‖D (h μ - h ν)‖ ≤ 2 * ‖D‖ * ‖μ - ν‖ := by
      calc
        _ ≤ ‖D‖ * ‖h μ - h ν‖ := D.le_opNorm _
        _ ≤ ‖D‖ * (2 * ‖μ - ν‖) := mul_le_mul_of_nonneg_left (hdiff hμ hν) D.opNorm_nonneg
        _ = _ := by ring
    refine ⟨fun i hi z hz ↦ (hjet i hi z hz).trans ?_, hholder.mono_const ?_⟩
    · push_cast
      exact hbound
    · rw [← NNReal.coe_le_coe]
      push_cast
      exact hbound

/-- **Lipschitz dependence for the Beltrami contraction.** On a small ball of `C^{k,α}`
coefficients supported in a fixed closed disc, the sources have Lipschitz constant `2`.
On that disc the Cauchy corrections have uniform derivative and top-order Hölder bounds
through order `k + 1`, both individually and for differences. The solutions
`ψ = id + T h` are injective and have invertible strict derivatives there. -/
theorem exists_pos_lipschitzOnWith_ckHolder_beltrami_source
    (k : ℕ) (hα : 0 < α) (hα1 : α < 1) (c : ℂ) (r : ℝ) :
    let S := supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r)
    ∃ δ > 0, ∃ C : ℝ≥0, ∃ h : S → S, LipschitzOnWith 2 h (ball 0 δ) ∧
      (∀ μ ∈ ball (0 : S) δ, ‖h μ‖ ≤ 2 * ‖μ‖ ∧
        let ψ := fun z ↦ z + cauchyTransform (h μ : CkHolderSpace k α ℂ ℂ) z
        ContDiff ℝ (k + 1 : ℕ) ψ ∧
          (∀ z, conjWirtingerDeriv ψ z 1 = (h μ : CkHolderSpace k α ℂ ℂ) z) ∧
          (∀ z, conjWirtingerDeriv ψ z 1 =
            (μ : CkHolderSpace k α ℂ ℂ) z * wirtingerDeriv ψ z 1) ∧
          (∀ i ≤ k + 1, ∀ z ∈ closedBall c r,
            ‖iteratedFDeriv ℝ i (cauchyTransform (h μ : CkHolderSpace k α ℂ ℂ)) z‖ ≤
              C * ‖μ‖) ∧
          (∀ z ∈ closedBall c r, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ C * ‖μ‖) ∧
          HolderOnWith (C * ‖μ‖₊) α (iteratedFDeriv ℝ (k + 1) ψ) (closedBall c r) ∧
          InjOn ψ (closedBall c r) ∧
          ∀ z ∈ closedBall c r, ∃ L : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt ψ (L : ℂ →L[ℝ] ℂ) z) ∧
      ∀ μ ∈ ball (0 : S) δ, ∀ ν ∈ ball (0 : S) δ,
        let Δ := cauchyTransform (h μ : CkHolderSpace k α ℂ ℂ) -
          cauchyTransform (h ν : CkHolderSpace k α ℂ ℂ)
        (∀ i ≤ k + 1, ∀ z ∈ closedBall c r,
          ‖iteratedFDeriv ℝ i Δ z‖ ≤ (C : ℝ) * ‖μ - ν‖) ∧
        HolderOnWith (C * ‖μ - ν‖₊) α (iteratedFDeriv ℝ (k + 1) Δ) (closedBall c r) := by
  intro S
  by_cases hr : 0 ≤ r
  · exact exists_beltrami_sources_of_nonneg k hα hα1 c r hr
  have hdisc : closedBall c r = ∅ := closedBall_eq_empty.mpr (lt_of_not_ge hr)
  have hψ : (fun z : ℂ ↦ z + cauchyTransform ((0 : S) : CkHolderSpace k α ℂ ℂ) z) = id := by
    change (fun z ↦ z + cauchyTransform ((0 : S) : CkHolderSpace k α ℂ ℂ) z) = fun z ↦ z
    simp [CkHolderSpace.coe_zero, cauchyTransform_zero]
  refine ⟨1, zero_lt_one, 0, fun _ ↦ 0, ?_, ?_, ?_⟩
  · exact ((LipschitzWith.const (0 : S)).weaken (by norm_num)).lipschitzOnWith
  · intro μ _
    have hμ (z : ℂ) : (μ : CkHolderSpace k α ℂ ℂ) z = 0 :=
      mem_supportedCkHolderSubmodule_iff.mp μ.property z (by simp [hdisc])
    refine ⟨by simp, ?_⟩
    dsimp only
    rw [hψ]
    refine ⟨contDiff_id, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [CkHolderSpace.coe_zero]
    · simp [hμ]
    · simp [hdisc]
    · simp [hdisc]
    · exact HolderOnWith.of_dist_le (by simp [hdisc])
    · exact fun _ _ _ _ heq ↦ heq
    · simp [hdisc]
  · intro μ _ ν _
    exact ⟨by simp [hdisc], HolderOnWith.of_dist_le (by simp [hdisc])⟩

/-- **The Beltrami equation with small `C^{k,α}` coefficient.** Let `k : ℕ` and `0 < α < 1`.
There are `δ > 0` and `C` such that every bounded `C^{k,α}` function `μ` vanishing off
`closedBall c r` with `‖μ‖ < δ` admits a source `h`, `C^{k,α}` and vanishing off the disc with
`‖h‖ ≤ 2 ‖μ‖`, for which `ψ(w) = w + T h(w)`, with `T` the Cauchy transform,

* is globally `C^{k+1}`, with `\bar∂ψ = h`;
* solves the Beltrami equation `\bar∂ψ = μ ∂ψ` on `ℂ`;
* differs from the identity by `T h`, whose derivatives of orders through `k + 1` are bounded by
  `C ‖μ‖` on the disc; in particular its real derivative is within `C ‖μ‖` of the identity there;
* has `α`-Hölder derivative of order `k + 1` on the disc, with constant `C ‖μ‖`;
* has an invertible strict derivative at every point of the disc.

The case `k = 0`, stated on the bounded Hölder space `HolderSpace α ℂ ℂ`, is
`TauCeti.exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv`. -/
theorem exists_ckHolder_conjWirtingerDeriv_eq_mul_wirtingerDeriv (k : ℕ) (hα : 0 < α)
    (hα1 : α < 1) (c : ℂ) (r : ℝ) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ μ ∈ supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r),
      ‖μ‖ < δ →
      ∃ h ∈ supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r), ‖h‖ ≤ 2 * ‖μ‖ ∧
        let ψ : ℂ → ℂ := fun w ↦ w + cauchyTransform h w
        ContDiff ℝ (k + 1 : ℕ) ψ ∧
        (∀ z, conjWirtingerDeriv ψ z 1 = h z) ∧
        (∀ z, conjWirtingerDeriv ψ z 1 = μ z * wirtingerDeriv ψ z 1) ∧
        (∀ i ≤ k + 1, ∀ z ∈ closedBall c r,
          ‖iteratedFDeriv ℝ i (cauchyTransform h) z‖ ≤ C * ‖μ‖) ∧
        (∀ z ∈ closedBall c r, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ C * ‖μ‖) ∧
        HolderOnWith (C * ‖μ‖₊) α (iteratedFDeriv ℝ (k + 1) ψ) (closedBall c r) ∧
        ∀ z ∈ closedBall c r, ∃ L : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt ψ (L : ℂ →L[ℝ] ℂ) z := by
  obtain ⟨δ, hδ, C, h, -, hsingle, -⟩ :=
    exists_pos_lipschitzOnWith_ckHolder_beltrami_source k hα hα1 c r
  refine ⟨δ, hδ, C, fun μ hμ hsmall ↦ ?_⟩
  let ν : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) k α (closedBall c r) := ⟨μ, hμ⟩
  have hν : ν ∈ ball 0 δ := mem_ball_zero_iff.mpr hsmall
  obtain ⟨hn, hs, hb, heq, hjet, hd, hH, -, hstrict⟩ := hsingle ν hν
  refine ⟨h ν, (h ν).property, hn, hs, hb, heq, hjet, hd, hH, hstrict⟩

end TauCeti
