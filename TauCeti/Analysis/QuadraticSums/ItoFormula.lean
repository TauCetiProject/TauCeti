/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Analysis.Normed.Operator.BilinFormSpace
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Polynomial
import TauCeti.Analysis.Calculus.Taylor.UniformOnCompact
import TauCeti.MeasureTheory.VectorMeasure.CadlagWeights
import TauCeti.Topology.Order.Cadlag.PartitionSum
import TauCeti.Topology.Order.Cadlag.StoppedSum

/-!
# Itô's formula along a càdlàg path

Let `f` be a càdlàg path with values in a normed space, and let `a = u k 0 ≤ ⋯ ≤ u k (N k) = t`, for
`k` in an index type with a filter `l`, be finite grids which become fine along `l`. Write
`Δᵢ = f (u k (i + 1)) - f (u k i)` for the increments of `f`, and `f(s-)` for its left values. For a
map `φ` of class `C²` this file computes the limit of the left-endpoint sums `∑ i, Dφ(f (uᵢ)) Δᵢ`,
when the path has a quadratic variation along the grids.

Summing the second-order Taylor expansion of `φ` over the cells gives

  `φ (f t) - φ (f a) =
    ∑ i, Dφ(f (uᵢ)) Δᵢ + 1/2 ∑ i, D²φ(f (uᵢ)) (Δᵢ, Δᵢ) + ∑ i, r (f (uᵢ), f (uᵢ₊₁))`

where `r` is the Taylor remainder. If the sums of squared increments stay bounded, then the last sum
converges to the sum over the jumps `∑ s ∈ (a, t], r (f(s-), f s)`. Hence the first-order sums
converge if and only if the second-order ones do. If the quadratic sums of `f` stopped at each
`s ∈ (a, t]` converge to `ν (a, s]` for a measure `ν`, then the second-order sums converge to the
integral of `D²φ(f(s-))` against `ν`.

No probability is involved: the limit of the first-order sums is a pathwise integral of `Dφ(f(s-))`
against `f`, which exists although `f` may have infinite variation. For a semimartingale, whose
quadratic sums converge almost surely along suitable grids, it is the stochastic integral, and the
identity is Itô's formula.

## Main results

* `IsCadlag.summable_norm_taylorRemainder_fderiv`: the Taylor remainders over the jumps are
  absolutely summable.
* `IsCadlag.tendsto_sum_fderiv_add_fderiv_fderiv`: the sum of the first-order and second-order terms
  converges as soon as the sums of squared increments stay bounded.
* `IsCadlag.tendsto_sum_fderiv_iff`: the first-order sums converge if and only if the second-order
  sums do.
* `IsCadlag.tendsto_sum_smul_deriv`: Itô's formula along a real path, with a quadratic variation
  given by a positive measure.
* `IsCadlag.tendsto_sum_fderiv`: Itô's formula along a path in a normed space, with a tensor
  quadratic variation given by a vector measure with values in the dual of the space of continuous
  bilinear forms.

## Conventions

The grids become fine, and the left value `f(s-)` is the limit of `f` along `atTop` on `Set.Iio s`,
as in `TauCeti.Topology.Order.Cadlag.PartitionSum`. The time set may have gaps. On `ℕ`, `f(s-)` is
`f (s - 1)` and the formulas are telescoping identities. The jump term contains the whole Taylor
remainder, and correspondingly the second-order integral is against the whole quadratic variation,
including its atoms.

## References

* H. Föllmer, *Calcul d'Itô sans probabilités*, Séminaire de Probabilités XV, Lecture Notes in
  Mathematics 850, Springer, 1981, pp. 143–150.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §27.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace IsCadlag

variable {X E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {a t : X} {φ : E → G}

/-- **Absolute summability of the Taylor remainders over the jumps.** Let `f` be càdlàg with left
values `f'`, and let `φ` be of class `C²`. If the squares of the jumps of `f` on `(a, t]` are
summable, then the second-order Taylor remainders of `φ` between `f' s` and `f s` are absolutely
summable. -/
theorem summable_norm_taylorRemainder_fderiv [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] {f f' : X → E} (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a t, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) (hφ : ContDiff ℝ 2 φ)
    (hsq : Summable fun s : Ioc a t ↦ ‖f s - f' s‖ ^ 2) :
    Summable fun s : Ioc a t ↦ ‖φ (f s) - φ (f' s) - fderiv ℝ φ (f' s) (f s - f' s) -
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ φ) (f' s) (f s - f' s) (f s - f' s)‖ := by
  refine hf.summable_norm_of_forall_norm_le_mul_sq (r := fun p ↦ φ p.2 - φ p.1 -
    fderiv ℝ φ p.1 (p.2 - p.1) - (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ φ) p.1 (p.2 - p.1) (p.2 - p.1))
    hf' (fun K hK ↦ ?_) hsq
  obtain ⟨δ, hδ, h⟩ := hφ.exists_norm_taylor_remainder_le hK one_pos
  exact ⟨δ, hδ, 1, fun x hx y _ hxy ↦ h x hx y hxy.le⟩

variable [ConditionallyCompleteLinearOrderBot X] [TopologicalSpace X] [OrderTopology X]
  {κ : Type*} {l : Filter κ} {u : κ → ℕ → X} {N : κ → ℕ}

omit [TopologicalSpace X] [OrderTopology X] in
/-- In a sum over the cells of a grid of `[a, t]`, the cells which begin at `t` are reduced to a
point and can be left out. -/
private theorem sum_filter_lt_eq_sum {M : Type*} [AddCommMonoid M] {g : X → X → M} (hg : g t t = 0)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ Icc a t) (k : κ) :
    ∑ i ∈ Finset.range (N k) with u k i < t, g (u k i) (u k (i + 1)) =
      ∑ i ∈ Finset.range (N k), g (u k i) (u k (i + 1)) := by
  refine Finset.sum_filter_of_ne fun i hi hne ↦ ?_
  have hiN := Finset.mem_range.1 hi
  refine (huJ k i hiN.le).2.lt_of_ne fun h ↦ hne ?_
  have h' : u k (i + 1) = t := (huJ k _ hiN).2.antisymm
    (h.symm.trans_le (hu k (mem_Iic.2 hiN.le) (mem_Iic.2 hiN) i.le_succ))
  rw [h, h', hg]

/-- **Taylor expansion along partitions.** Let `f` be a càdlàg path with left values `f'`, and let
`φ` be of class `C²`. Along grids from `a` to `t` which become fine and on which the sums of the
squared increments of `f` stay bounded, the sums of the first-order and second-order Taylor terms of
`φ` over the increments of `f` converge to `φ (f t) - φ (f a)` minus the sum over the jumps of the
Taylor remainders. The series over the jumps converges absolutely, by
`IsRightContinuous.summable_norm_sub_sq_of_eventually_sum_le` and
`IsCadlag.summable_norm_taylorRemainder_fderiv`. -/
theorem tendsto_sum_fderiv_add_fderiv_fderiv [CompleteSpace G] {f f' : X → E} (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a t, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) (hφ : ContDiff ℝ 2 φ)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = a) (huN : ∀ k, u k (N k) = t)
    (hfine : ∀ s ∈ Icc a t, ∀ U ∈ 𝓝[Icc a t ∩ Ici s] s,
      ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (N k), ‖f (u k (i + 1)) - f (u k i)‖ ^ 2 ≤ C) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      (fderiv ℝ φ (f (u k i)) (f (u k (i + 1)) - f (u k i)) +
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ φ) (f (u k i)) (f (u k (i + 1)) - f (u k i))
          (f (u k (i + 1)) - f (u k i)))) l
      (𝓝 (φ (f t) - φ (f a) - ∑' s : Ioc a t, (φ (f s) - φ (f' s) -
        fderiv ℝ φ (f' s) (f s - f' s) -
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ φ) (f' s) (f s - f' s) (f s - f' s)))) := by
  have huJ (k : κ) (i : ℕ) (hi : i ≤ N k) : u k i ∈ Icc a t := by
    simpa only [hu0, huN] using ((hu k).mono Icc_subset_Iic_self).mapsTo_Icc ⟨i.zero_le, hi⟩
  have hrem := hf.tendsto_sum_range_of_forall_norm_le_mul_sq hf'
    hφ.continuous_taylorRemainder_fderiv (fun K hK ε hε ↦ ?_) hu huJ hfine hC
  · refine (tendsto_const_nhds (x := φ (f t) - φ (f a)) |>.sub hrem).congr fun k ↦ ?_
    rw [← huN k, ← hu0 k, ← Finset.sum_range_sub (fun i ↦ φ (f (u k i))),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by abel
  · obtain ⟨δ, hδ, h⟩ := hφ.exists_norm_taylor_remainder_le hK hε
    exact ⟨δ, hδ, fun x hx y _ hxy ↦ h x hx y hxy.le⟩

/-- **First-order and second-order sums along partitions.** In the setting of
`IsCadlag.tendsto_sum_fderiv_add_fderiv_fderiv`, the second-order sums
`∑ i, D²φ(f (uᵢ)) (Δᵢ, Δᵢ)` converge to `I` if and only if the first-order sums `∑ i, Dφ(f (uᵢ)) Δᵢ`
converge to `φ (f t) - φ (f a) - I / 2` minus the sum over the jumps of the Taylor remainders. -/
theorem tendsto_sum_fderiv_iff [CompleteSpace G] {f f' : X → E} (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a t, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) (hφ : ContDiff ℝ 2 φ)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = a) (huN : ∀ k, u k (N k) = t)
    (hfine : ∀ s ∈ Icc a t, ∀ U ∈ 𝓝[Icc a t ∩ Ici s] s,
      ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (N k), ‖f (u k (i + 1)) - f (u k i)‖ ^ 2 ≤ C) {I : G} :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      fderiv ℝ φ (f (u k i)) (f (u k (i + 1)) - f (u k i))) l
      (𝓝 (φ (f t) - φ (f a) - (2⁻¹ : ℝ) • I - ∑' s : Ioc a t, (φ (f s) - φ (f' s) -
        fderiv ℝ φ (f' s) (f s - f' s) -
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ φ) (f' s) (f s - f' s) (f s - f' s)))) ↔
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      fderiv ℝ (fderiv ℝ φ) (f (u k i)) (f (u k (i + 1)) - f (u k i))
        (f (u k (i + 1)) - f (u k i))) l (𝓝 I) := by
  have h := hf.tendsto_sum_fderiv_add_fderiv_fderiv hf' hφ hu hu0 huN hfine hC
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum] at h
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · refine (((h.sub h₁).const_smul (2 : ℝ)).congr fun k ↦ ?_).trans_eq (congrArg 𝓝 ?_)
    · rw [add_sub_cancel_left, smul_inv_smul₀ two_ne_zero]
    · rw [sub_sub_sub_cancel_right, sub_sub_cancel, smul_inv_smul₀ two_ne_zero]
  · refine ((h.sub (h₂.const_smul (2⁻¹ : ℝ))).congr fun k ↦ add_sub_cancel_right _ _).trans_eq
      (congrArg 𝓝 (sub_right_comm _ _ _))

omit [NormedSpace ℝ E] in
/-- Let `ψ` be continuous with `ψ 0 = 0`. If the sums of `ψ` over the increments of a càdlàg path
stopped at `s` converge, then the sums over the cells which begin before `s` converge to the same
limit. -/
private theorem tendsto_sum_filter_lt {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] {f : X → E} (hf : IsCadlag f) {ψ : E → H} (hψ : Continuous ψ)
    (hψ0 : ψ 0 = 0) (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ Icc a t)
    (hfine : ∀ s ∈ Icc a t, ∀ U ∈ 𝓝[Icc a t ∩ Ici s] s,
      ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) {s : X} (hs : s ∈ Ioc a t) {L : H}
    (hL : Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      ψ (f (min (u k (i + 1)) s) - f (min (u k i) s))) l (𝓝 L)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k) with u k i < t ∧ u k i < s,
      ψ (f (u k (i + 1)) - f (u k i))) l (𝓝 L) := by
  obtain ⟨f', hf', -⟩ := hf.exists_forall_tendsto_coe_Iio_atTop
  have h := ((continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous s)).mono
    inter_subset_right).tendsto_sum_min_sub_sum_filter_lt (hf' s)
    (ψ := fun p : E × E ↦ ψ (p.2 - p.1)) (by fun_prop) (by simpa using hψ0)
    (left_mem_Icc.2 (hs.1.le.trans hs.2)) ⟨Ioc_subset_Icc_self hs, hs.1⟩ hu huJ hfine
  have h' := hL.sub h
  simp only [sub_sub_cancel, sub_zero] at h'
  refine h'.congr fun k ↦ Finset.sum_congr (Finset.filter_congr fun i _ ↦ ?_) fun _ _ ↦ rfl
  exact ⟨fun h ↦ ⟨h.trans_le hs.2, h⟩, And.right⟩

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Itô's formula along a real càdlàg path.** Let `f` be a real càdlàg path with left values
`f'`, and let the grids `u k` from `a` to `t` become fine. Suppose that `f` has a quadratic
variation along these grids, given by a measure `ν` finite on `(a, t]`: for every `s ∈ (a, t]`,
the sums of the squared increments of `f` stopped at `s` converge to `ν (a, s]`. Then for `φ` of
class `C²`, the left-endpoint sums `∑ i, (f (uᵢ₊₁) - f (uᵢ)) • φ' (f (uᵢ))` converge, and their
limit is given by Itô's formula. -/
theorem tendsto_sum_smul_deriv [CompleteSpace G] {f f' : X → ℝ} {φ : ℝ → G} (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a t, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) (hφ : ContDiff ℝ 2 φ)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = a) (huN : ∀ k, u k (N k) = t)
    (hfine : ∀ s ∈ Icc a t, ∀ U ∈ 𝓝[Icc a t ∩ Ici s] s,
      ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) {ν : Measure X} (hν : ν (Ioc a t) ≠ ⊤)
    (hquad : ∀ s ∈ Ioc a t, Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      (f (min (u k (i + 1)) s) - f (min (u k i) s)) ^ 2) l (𝓝 (ν.real (Ioc a s)))) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      (f (u k (i + 1)) - f (u k i)) • deriv φ (f (u k i))) l
      (𝓝 (φ (f t) - φ (f a) - (2⁻¹ : ℝ) • ∫ s in Ioc a t, iteratedDeriv 2 φ (f' s) ∂ν -
        ∑' s : Ioc a t, (φ (f s) - φ (f' s) - (f s - f' s) • deriv φ (f' s) -
          (2⁻¹ : ℝ) • (f s - f' s) ^ 2 • iteratedDeriv 2 φ (f' s)))) := by
  have huJ (k : κ) (i : ℕ) (hi : i ≤ N k) : u k i ∈ Icc a t := by
    simpa only [hu0, huN] using ((hu k).mono Icc_subset_Iic_self).mapsTo_Icc ⟨i.zero_le, hi⟩
  -- The squared increments are bounded, since they converge at the time `t`.
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ k in l,
      ∑ i ∈ Finset.range (N k), ‖f (u k (i + 1)) - f (u k i)‖ ^ 2 ≤ C := by
    simp only [Real.norm_eq_abs, sq_abs]
    rcases le_or_gt t a with hat | hat
    · refine ⟨0, .of_forall fun k ↦ (Finset.sum_eq_zero fun i hi ↦ ?_).le⟩
      have h₁ := huJ k i (Finset.mem_range.1 hi).le
      have h₂ := huJ k (i + 1) (Finset.mem_range.1 hi)
      rw [(h₂.2.trans (hat.trans h₁.1)).antisymm (h₁.2.trans (hat.trans h₂.1)), sub_self, sq,
        zero_mul]
    · refine ⟨ν.real (Ioc a t) + 1, ?_⟩
      filter_upwards [(hquad t (right_mem_Ioc.2 hat)).eventually_le_const (lt_add_one _)] with k hk
      refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans_le hk
      rw [min_eq_left (huJ k i (Finset.mem_range.1 hi).le).2,
        min_eq_left (huJ k (i + 1) (Finset.mem_range.1 hi)).2]
  have hφ₂ := hφ.continuous_iteratedDeriv' 2
  have h := (hf.continuous_comp hφ₂).tendsto_sum_smul_setIntegral
    (fun s hs ↦ (hφ₂.tendsto _).comp (hf' s hs)) hν
    (I := fun k ↦ {i ∈ Finset.range (N k) | u k i < t}) (p := u)
    (m := fun k i ↦ (f (u k (i + 1)) - f (u k i)) ^ 2)
    (.of_forall fun k i hi ↦ ⟨(huJ k i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1).le).1,
      (Finset.mem_filter.1 hi).2⟩) (.of_forall fun _ _ _ ↦ sq_nonneg _) fun s hs ↦ by
        simpa only [Finset.filter_filter] using hf.tendsto_sum_filter_lt (ψ := (· ^ 2))
          (by fun_prop) (by simp) hu huJ hfine hs (hquad s hs)
  have h₂ := (hf.tendsto_sum_fderiv_iff hf' hφ hu hu0 huN hfine hC).2 (h.congr fun k ↦ ?_)
  · simp only [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, ← sq] at h₂
    simpa only [fderiv_eq_smul_deriv] using h₂
  · simp only [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, ← sq]
    exact sum_filter_lt_eq_sum
      (g := fun x y ↦ (f y - f x) ^ 2 • iteratedDeriv 2 φ (f x)) (by simp) hu huJ k

open TauCeti.BilinFormSpace₂ in
/-- **Itô's formula along a càdlàg path in a normed space.** Let `f` be a càdlàg path with left
values `f'`, and let the grids `u k` from `a` to `t` become fine, with bounded sums of squared
increments of `f`. Suppose that `f` has a tensor quadratic variation along these grids, given by a
vector measure `μ` of finite variation on `(a, t]` with values in the dual of the space of
continuous bilinear forms: for every `s ∈ (a, t]` and every form `β`, the sums of `β (Δ, Δ)` over
the increments `Δ` of `f` stopped at `s` converge to `μ (a, s] β`. Then for `φ` of class `C²`, the
left-endpoint sums `∑ i, Dφ(f (uᵢ)) (f (uᵢ₊₁) - f (uᵢ))` converge, and their limit is given by
Itô's formula, in which the second derivative is integrated against `μ`. -/
theorem tendsto_sum_fderiv {f f' : X → E} {φ : E → ℝ} (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a t, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) (hφ : ContDiff ℝ 2 φ)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = a) (huN : ∀ k, u k (N k) = t)
    (hfine : ∀ s ∈ Icc a t, ∀ U ∈ 𝓝[Icc a t ∩ Ici s] s,
      ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (N k), ‖f (u k (i + 1)) - f (u k i)‖ ^ 2 ≤ C)
    {μ : VectorMeasure X (TauCeti.BilinFormSpace E →L[ℝ] ℝ)}
    (hμ : μ.variation (V := TauCeti.BilinFormSpace E →L[ℝ] ℝ) (Ioc a t) ≠ ⊤)
    (hquad : ∀ s ∈ Ioc a t, ∀ β : TauCeti.BilinFormSpace E,
      Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
        evalL (f (min (u k (i + 1)) s) - f (min (u k i) s))
          (f (min (u k (i + 1)) s) - f (min (u k i) s)) β) l (𝓝 (μ (Ioc a s) β))) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      fderiv ℝ φ (f (u k i)) (f (u k (i + 1)) - f (u k i))) l
      (𝓝 (φ (f t) - φ (f a) - (2⁻¹ : ℝ) • (∫ᵛ s in Ioc a t,
          of E E (fderiv ℝ (fderiv ℝ φ) (f' s)) ∂[ContinuousLinearMap.apply ℝ ℝ; μ]) -
        ∑' s : Ioc a t, (φ (f s) - φ (f' s) - fderiv ℝ φ (f' s) (f s - f' s) -
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ φ) (f' s) (f s - f' s) (f s - f' s)))) := by
  have huJ (k : κ) (i : ℕ) (hi : i ≤ N k) : u k i ∈ Icc a t := by
    simpa only [hu0, huN] using ((hu k).mono Icc_subset_Iic_self).mapsTo_Icc ⟨i.zero_le, hi⟩
  have hφ₂ : Continuous fun x ↦ of E E (fderiv ℝ (fderiv ℝ φ) x) :=
    (of E E).continuous.comp
      ((hφ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)
  have h := (hf.continuous_comp hφ₂).tendsto_sum_apply_setIntegral
    (B := ContinuousLinearMap.apply ℝ ℝ) (fun s hs ↦ (hφ₂.tendsto _).comp (hf' s hs)) hμ
    (l := l) (I := fun k ↦ {i ∈ Finset.range (N k) | u k i < t}) (p := u)
    (m := fun k i ↦ evalL (f (u k (i + 1)) - f (u k i)) (f (u k (i + 1)) - f (u k i)))
    (.of_forall fun k i hi ↦ ⟨(huJ k i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1).le).1,
      (Finset.mem_filter.1 hi).2⟩) (fun s hs r _ ↦ ?_) (C := C) ?_
  · refine (hf.tendsto_sum_fderiv_iff hf' hφ hu hu0 huN hfine hC).2 (h.congr fun k ↦ ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, evalL_apply,
      LinearIsometryEquiv.symm_apply_apply]
    exact sum_filter_lt_eq_sum
      (g := fun x y ↦ fderiv ℝ (fderiv ℝ φ) (f x) (f y - f x) (f y - f x)) (by simp) hu huJ k
  · simpa only [Finset.filter_filter, Function.comp_apply, ContinuousLinearMap.apply_apply] using
      hf.tendsto_sum_filter_lt (ψ := fun v ↦ evalL v v (of E E (fderiv ℝ (fderiv ℝ φ) (f r))))
        (by simp only [evalL_apply]; fun_prop) (by simp) hu huJ hfine hs (hquad s hs _)
  · filter_upwards [hC] with k hk
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ norm_nonneg _).trans ?_
    simpa only [norm_evalL_apply_apply, ← sq] using hk

end IsCadlag
