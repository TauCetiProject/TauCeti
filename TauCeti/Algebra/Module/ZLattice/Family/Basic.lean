/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Covering.Quotient

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.Rank
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.LowerBound
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Covering.Quotient

/-!
# Continuous families of full lattices

Let `Λ` be a finite free `ℤ`-module, `E` a finite-dimensional real normed space and `Y` a
topological space. A *period family* is a map `P : Y → (Λ →ₗ[ℤ] E)` such that each period
`y ↦ P y l` is continuous and each `P y` is injective with discrete, full range: that is,
`LinearMap.range (P y)` is a full lattice of `E` in the sense of `IsZLattice ℝ`. A
holomorphic family of complex tori `E ⧸ LinearMap.range (P y)` is described by such data.

Pointwise discreteness says that each lattice `LinearMap.range (P y)` has nonzero vectors of norm
bounded below. This file proves the bound is locally uniform in `y`: on every compact `K ⊆ Y` there
is one `c > 0` with `c ≤ ‖P y l‖` for all `y ∈ K` and all `l ≠ 0`
(`TauCeti.exists_pos_le_norm_period_of_isCompact`). This, and the same bound on a neighbourhood of
each parameter (`TauCeti.exists_pos_eventually_le_norm_period`), need the lattices to be discrete
and finitely generated, but neither full rank nor a finite-dimensional `E`. For full lattices, after
choosing a `ℤ`-basis `b` of `Λ` there is a uniform bound for the inverses of the real linear
isomorphisms `x ↦ ∑ i, x i • P y (b i)`
(`TauCeti.exists_pos_mul_norm_le_norm_sum_smul_period_of_isCompact`). The proof is compactness of
`K` times the unit sphere of `ι → ℝ`, on which the norm of this combination is continuous and
positive, a `ℤ`-basis of a full lattice being an `ℝ`-basis of `E` (`Module.Basis.ofZLatticeBasis`).

Consequently only finitely many `l` have `‖P y l‖ ≤ R` for some `y ∈ K`
(`TauCeti.finite_setOf_exists_norm_period_le`). This is exactly what makes the period
translation action `l +ᵥ (y, v) = (y, v + P y l)` of `Λ` on `Y × E`
(`TauCeti.periodAddAction`) properly discontinuous, whose orbit space is the total space of the
family of tori. The action is free and acts by homeomorphisms. The first projection descends to
the projection of the family of tori to its parameter space
(`TauCeti.torusFamilyProjection`), a continuous open surjection. The orbit map
`Y × E → (Y × E)/Λ` is a covering map, so by uniqueness of lifts a continuous family of periods
over a preconnected space is a single period (`TauCeti.exists_eq_period_of_mem_range`).

The `ℤ`-basis of the full lattice `LinearMap.range (P y)` given by the periods of a `ℤ`-basis `b`
of `Λ` is packaged as the real basis `TauCeti.periodBasis P b hinj y` of `E`. The global
trivialization of the family built from it is in
`TauCeti.Algebra.Module.ZLattice.Family.HomeomorphProd`.

## Main definitions

* `TauCeti.periodBasis`: the periods at `y` of a `ℤ`-basis of `Λ`, as a real basis of `E`.
* `TauCeti.periodAddAction`: the period translation action of `Λ` on `Y × E`.
* `TauCeti.torusFamilyProjection`: the projection `(Y × E)/Λ → Y` descended from `Prod.fst`.

## Main results

* `TauCeti.exists_pos_mul_norm_le_norm_sum_smul_period_of_isCompact`: on a compact set of
  parameters, the real linear maps `x ↦ ∑ i, x i • P y (b i)` are uniformly bounded below.
* `TauCeti.exists_pos_le_norm_period_of_isCompact`: uniform separation of nonzero periods on a
  compact set of parameters.
* `TauCeti.exists_pos_eventually_le_norm_period`: uniform separation of nonzero periods near each
  parameter.
* `TauCeti.finite_setOf_exists_norm_period_le`: on a compact set of parameters, only finitely
  many periods have norm at most `R`.
* `TauCeti.properlyDiscontinuousVAdd_periodAddAction`, `TauCeti.isCancelVAdd_periodAddAction`,
  `TauCeti.continuousConstVAdd_periodAddAction`: the period translation action on `Y × E` is
  properly discontinuous, free, and continuous.
* `TauCeti.isAddQuotientCoveringMap_torusFamily_mk`: the orbit map `Y × E → (Y × E)/Λ` is a
  covering map, the quotient map of the period translation action.
* `TauCeti.mem_orbit_periodAddAction_iff`: two points lie in one orbit exactly when they have the
  same parameter `y` and differ by a period at `y`.
* `TauCeti.exists_eq_period_of_mem_range`: a continuous family of periods over a preconnected
  space is a single period, by uniqueness of lifts through the orbit map.
* `TauCeti.continuous_torusFamilyProjection`, `TauCeti.isOpenMap_torusFamilyProjection`: the
  projection of the family of tori is continuous and open.
* `TauCeti.secondCountableTopology_torusFamily`: the total space is second countable over a
  second-countable base.

## References

* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 8 (families of
  complex tori given by period matrices).
* Tau Ceti PR [#20968](https://github.com/TauCetiProject/TauCeti/pull/20968) (closed, unmerged)
  proved that the orbit map is a covering map along the lines of
  `TauCeti.isAddQuotientCoveringMap_torusFamily_mk`.
-/

public section

open Module Set Metric Function Topology
open scoped NNReal

namespace TauCeti

variable {Y : Type*} [TopologicalSpace Y] {Λ : Type*} [AddCommGroup Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Y → Λ →ₗ[ℤ] E)

section Separation

variable [FiniteDimensional ℝ E] [∀ y, DiscreteTopology (LinearMap.range (P y))]
  [∀ y, IsZLattice ℝ (LinearMap.range (P y))] {K : Set Y}

/-- The **period basis** at `y`: the periods `P y (b i)` of a `ℤ`-basis `b` of `Λ`, viewed as a
real basis of `E`. They form a `ℤ`-basis of the full lattice `LinearMap.range (P y)`, hence a real
basis of `E`. Its inverse coordinate map `x ↦ ∑ i, x i • P y (b i)` is the real linear
isomorphism `ℝ^ι ≃ E` carrying the standard lattice `ℤ^ι` onto the periods at `y`. -/
noncomputable def periodBasis {ι : Type*} (b : Basis ι ℤ Λ)
    (hinj : ∀ y, Injective (P y)) (y : Y) : Basis ι ℝ E :=
  (b.map (LinearEquiv.ofInjective (P y) (hinj y))).ofZLatticeBasis ℝ (LinearMap.range (P y))

omit [TopologicalSpace Y] in
/-- The `i`-th vector of the period basis at `y` is the period `P y (b i)`. -/
@[simp] theorem periodBasis_apply {ι : Type*} (b : Basis ι ℤ Λ)
    (hinj : ∀ y, Injective (P y)) (y : Y) (i : ι) : periodBasis P b hinj y i = P y (b i) := by
  simp [periodBasis]

omit [TopologicalSpace Y] in
/-- The period basis at `y` spans the lattice of periods at `y` over `ℤ`. -/
theorem span_range_periodBasis {ι : Type*} (b : Basis ι ℤ Λ)
    (hinj : ∀ y, Injective (P y)) (y : Y) :
    Submodule.span ℤ (range (periodBasis P b hinj y)) = LinearMap.range (P y) :=
  Basis.ofZLatticeBasis_span ..

omit [TopologicalSpace Y] in
/-- The coordinates of a period `P y l` in the period basis at `y` are the integer coordinates of
`l` in `b`. -/
@[simp] theorem periodBasis_repr_period {ι : Type*} (b : Basis ι ℤ Λ)
    (hinj : ∀ y, Injective (P y)) (y : Y) (l : Λ) (i : ι) :
    (periodBasis P b hinj y).repr (P y l) i = b.repr l i := by
  have h := Basis.ofZLatticeBasis_repr_apply ℝ (LinearMap.range (P y))
    (b.map (LinearEquiv.ofInjective (P y) (hinj y))) (LinearEquiv.ofInjective (P y) (hinj y) l) i
  rwa [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h

omit [TopologicalSpace Y] in
/-- The coordinate vector of a period `P y l` in the period basis at `y` is the integer coordinate
vector of `l` in `b`. -/
theorem periodBasis_equivFun_period {ι : Type*} [Finite ι] (b : Basis ι ℤ Λ)
    (hinj : ∀ y, Injective (P y)) (y : Y) (l : Λ) :
    (periodBasis P b hinj y).equivFun (P y l) = fun i ↦ (b.repr l i : ℝ) :=
  funext fun i ↦ by simp

omit [FiniteDimensional ℝ E] in
/-- **Uniform bound for inverse period maps.** For a basis `b` of `Λ`, the real linear maps
`x ↦ ∑ i, x i • P y (b i)` are bounded below by one constant `c > 0` as `y` ranges over a
compact set: `c * ‖x‖ ≤ ‖∑ i, x i • P y (b i)‖`. -/
theorem exists_pos_mul_norm_le_norm_sum_smul_period_of_isCompact {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ Λ) (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))
    (hK : IsCompact K) :
    ∃ c > 0, ∀ y ∈ K, ∀ x : ι → ℝ, c * ‖x‖ ≤ ‖∑ i, x i • P y (b i)‖ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, -⟩
  · exact ⟨1, one_pos, fun y hy ↦ absurd hy (Set.notMem_empty y)⟩
  have : Module.Finite ℤ Λ := .of_basis b
  have := ZLattice.finiteDimensional_of_isZLattice (K := ℝ) (LinearMap.range (P y₀))
  set f : Y × (ι → ℝ) → E := fun p ↦ ∑ i, p.2 i • P p.1 (b i) with hf_def
  have hf : Continuous f := continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_snd).smul ((hcont (b i)).comp continuous_fst)
  -- On `K × sphere 0 1` the combination does not vanish: the periods of a `ℤ`-basis of `Λ` form
  -- the real basis `periodBasis P b hinj y` of `E`.
  have hpos : ∀ p ∈ K ×ˢ sphere (0 : ι → ℝ) 1, 0 < ‖f p‖ := by
    rintro ⟨y, x⟩ ⟨-, hx⟩
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have hli : LinearIndependent ℝ fun i ↦ P y (b i) := by
      rw [← funext (periodBasis_apply P b hinj y)]
      exact (periodBasis P b hinj y).linearIndependent
    have hx0 : x = 0 := funext (Fintype.linearIndependent_iff.1 hli x h0)
    simp [hx0] at hx
  obtain ⟨c, hc, hcK⟩ :=
    (hK.prod (isCompact_sphere 0 1)).exists_forall_le' hf.norm.continuousOn hpos
  refine ⟨c, hc, fun y hy x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  -- Rescale `x` to the unit sphere and use homogeneity of the combination.
  have h := hcK (y, ‖x‖⁻¹ • x) ⟨hy, by simp [norm_smul, hxn.ne']⟩
  simp only [hf_def, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, norm_smul,
    norm_inv, norm_norm] at h
  rwa [le_inv_mul_iff₀ hxn, mul_comm] at h

omit [FiniteDimensional ℝ E] in
/-- **Uniform bound for lattice coordinates.** For a basis `b` of `Λ`, on a compact set of
parameters the coordinates of `l` are bounded by a fixed multiple of the norm of its period:
`c * ‖b.equivFun l‖ ≤ ‖P y l‖`. -/
theorem exists_pos_mul_norm_equivFun_le_norm_period_of_isCompact {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ Λ) (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))
    (hK : IsCompact K) :
    ∃ c > 0, ∀ y ∈ K, ∀ l, c * ‖b.equivFun l‖ ≤ ‖P y l‖ := by
  obtain ⟨c, hc, h⟩ := exists_pos_mul_norm_le_norm_sum_smul_period_of_isCompact P b hcont hinj hK
  refine ⟨c, hc, fun y hy l ↦ ?_⟩
  have hl : P y l = ∑ i, ((b.equivFun l i : ℤ) : ℝ) • P y (b i) := by
    conv_lhs => rw [← b.sum_equivFun l]
    simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  have hn := pi_norm_intCast (α := ℝ) (b.equivFun l)
  have := h y hy fun i ↦ (b.equivFun l i : ℝ)
  rwa [hn, ← hl] at this

/-- On a compact set `K` of parameters, only finitely many `l` have a period `P y l` of norm at
most `R` at some point `y ∈ K`. -/
theorem finite_setOf_exists_norm_period_le (hcont : ∀ l, Continuous fun y ↦ P y l)
    (hinj : ∀ y, Injective (P y)) (hK : IsCompact K) (R : ℝ) :
    {l : Λ | ∃ y ∈ K, ‖P y l‖ ≤ R}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, -⟩
  · simp
  have e := (LinearEquiv.ofInjective (P y₀) (hinj y₀)).symm
  have : Module.Free ℤ Λ := .of_equiv e
  have : Module.Finite ℤ Λ := .equiv e
  let b := Free.chooseBasis ℤ Λ
  obtain ⟨c, hc, h⟩ :=
    exists_pos_mul_norm_equivFun_le_norm_period_of_isCompact P b hcont hinj hK
  have hball :=
    (isCompact_closedBall (0 : Free.ChooseBasisIndex ℤ Λ → ℤ) (R / c)).finite_of_discrete
  refine (hball.preimage b.equivFun.injective.injOn).subset ?_
  rintro l ⟨y, hy, hl⟩
  rw [mem_preimage, mem_closedBall_zero_iff, le_div_iff₀' hc]
  exact (h y hy l).trans hl

end Separation

/-- **Uniform period separation near a point.** If the periods are continuous at `y₀`, and the
period map at `y₀` is injective with discrete finitely generated range, then `y₀` has a
neighbourhood on which a single `c > 0` bounds below the norm of every nonzero period. The range
need not have full rank, and `E` may be infinite-dimensional; if `E` is finite-dimensional, every
discrete range is finitely generated. -/
theorem exists_pos_eventually_le_norm_period {y₀ : Y} [DiscreteTopology (LinearMap.range (P y₀))]
    [Module.Finite ℤ (LinearMap.range (P y₀))] (hcont : ∀ l, ContinuousAt (fun y ↦ P y l) y₀)
    (hinj : Injective (P y₀)) : ∃ c > 0, ∀ᶠ y in 𝓝 y₀, ∀ l ≠ 0, c ≤ ‖P y l‖ := by
  -- A finitely generated subgroup of the torsion-free group `E` is free.
  have : Module.IsTorsionFree ℤ E := .trans_faithfulSMul ℤ ℝ E
  have e := (LinearEquiv.ofInjective (P y₀) hinj).symm
  have : Module.Free ℤ Λ := .of_equiv e
  have : Module.Finite ℤ Λ := .equiv e
  let b := Free.chooseBasis ℤ Λ
  -- The periods of the basis `b` at `y₀` are independent over `ℝ`, since their integer span is
  -- discrete, so the coordinates of `l` are bounded by a multiple of the norm of its period.
  have hli : LinearIndependent ℝ (P y₀ ∘ b) := by
    rw [linearIndependent_iff_card_eq_finrank_span,
      setFinrank_real_eq_setFinrank_int_of_subset_discreteTopology (LinearMap.range (P y₀))
        (range_comp_subset_range b (P y₀))]
    exact linearIndependent_iff_card_eq_finrank_span.1
      (b.linearIndependent.map' (P y₀) (LinearMap.ker_eq_bot.2 hinj))
  obtain ⟨K, -, hanti⟩ := (Fintype.linearCombination ℝ (P y₀ ∘ b)).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hli.fintypeLinearCombination_injective)
  -- The real extension of the period map in the coordinates of `b` depends continuously on `y`, so
  -- it stays bounded below near `y₀`.
  let T (y : Y) : (Free.ChooseBasisIndex ℤ Λ → ℝ) →L[ℝ] E :=
    (ContinuousLinearEquiv.piRing (𝕜 := ℝ) _).symm (P y ∘ b)
  have hT (y : Y) (t : Free.ChooseBasisIndex ℤ Λ → ℝ) : T y t = ∑ i, t i • P y (b i) :=
    ContinuousLinearEquiv.piRing_symm_apply (P y ∘ b) t
  have hTc : ContinuousAt T y₀ := (ContinuousLinearEquiv.continuous _).continuousAt.comp
    (continuousAt_pi.2 fun i ↦ hcont (b i))
  have hanti₀ : AntilipschitzWith K (T y₀) := by
    convert hanti using 1
    exact funext fun t ↦ (hT y₀ t).trans (Fintype.linearCombination_apply ..).symm
  refine ⟨((K + 1 : ℝ≥0) : ℝ)⁻¹, by positivity, ?_⟩
  filter_upwards [hTc.eventually (hanti₀.eventually_nhds_continuousLinearMap (lt_add_one K))]
    with y hy l hl
  have h := ZeroHomClass.bound_of_antilipschitz _ hy fun i ↦ (b.equivFun l i : ℝ)
  rw [pi_norm_intCast, hT] at h
  simp only [Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_sum, b.sum_equivFun] at h
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact (one_le_pi_norm_iff_ne_zero.2 (b.equivFun.map_ne_zero_iff.2 hl)).trans h

/-- **Uniform period separation on compact sets.** If on a compact set `K` of parameters the periods
are continuous, and each period map is injective with discrete finitely generated range, then there
is a single `c > 0` bounding below the norm of every nonzero period at every point of `K`. Nothing
is asked of the periods outside `K`, and the lattices need not have full rank. -/
theorem exists_pos_le_norm_period_of_isCompact {K : Set Y}
    [∀ y : K, DiscreteTopology (LinearMap.range (P y))]
    [∀ y : K, Module.Finite ℤ (LinearMap.range (P y))]
    (hcont : ∀ l, ContinuousOn (fun y ↦ P y l) K) (hinj : ∀ y ∈ K, Injective (P y))
    (hK : IsCompact K) : ∃ c > 0, ∀ y ∈ K, ∀ l ≠ 0, c ≤ ‖P y l‖ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  obtain ⟨c, h⟩ := hK.exists_forall_of_forall_exists_eventually (r := (· ≥ ·))
    (p := fun (c : Ioi (0 : ℝ)) y ↦ ∀ l ≠ 0, (c : ℝ) ≤ ‖P y l‖)
    (fun _ _ hab _ hy l hl ↦ (Subtype.coe_le_coe.2 hab).trans (hy l hl)) fun y hy ↦ by
      obtain ⟨c, hc, h⟩ := exists_pos_eventually_le_norm_period (fun z : K ↦ P z)
        (y₀ := ⟨y, hy⟩) (fun l ↦ (hcont l).domRestrict.continuousAt) (hinj y hy)
      exact ⟨⟨c, hc⟩, (eventually_nhds_subtype_iff K ⟨y, hy⟩ _).1 h⟩
  exact ⟨c, c.property, h⟩

/-! ### The period translation action -/

section Action

variable {Y : Type*} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E]
  (P : Y → Λ →ₗ[ℤ] E)

/-- The translation action of `Λ` on `Y × E` by periods, `l +ᵥ (y, v) = (y, v + P y l)`. Its
orbit space is the total space of the family of tori `E ⧸ LinearMap.range (P y)` over `Y`. -/
@[instance_reducible]
def periodAddAction : AddAction Λ (Y × E) where
  vadd l p := (p.1, p.2 + P p.1 l)
  zero_vadd p := by
    -- Unfold the action field to expose the concrete translation.
    change (p.1, p.2 + P p.1 0) = p
    simp
  add_vadd l l' p := by
    -- Unfold the action field to expose the concrete translation.
    change (p.1, p.2 + P p.1 (l + l')) = (p.1, p.2 + P p.1 l' + P p.1 l)
    rw [map_add, add_comm (P p.1 l), add_assoc]

/-- The period translation action fixes the parameter and translates by the period. -/
@[simp] theorem periodAddAction_vadd (l : Λ) (p : Y × E) :
    letI := periodAddAction P
    l +ᵥ p = (p.1, p.2 + P p.1 l) := (rfl)

/-- Two points of `Y × E` lie in one period orbit exactly when they have the same parameter `y`
and their difference is a period at `y`. -/
theorem mem_orbit_periodAddAction_iff {p q : Y × E} :
    letI := periodAddAction P
    q ∈ AddAction.orbit Λ p ↔ q.1 = p.1 ∧ q.2 - p.2 ∈ LinearMap.range (P p.1) := by
  let _ := periodAddAction P
  simp only [AddAction.mem_orbit_iff, periodAddAction_vadd, Prod.ext_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨l, h, hl⟩
    exact ⟨h.symm, l, by rw [← hl, add_sub_cancel_left]⟩
  · rintro ⟨h, l, hl⟩
    exact ⟨l, h.symm, by rw [hl, add_sub_cancel]⟩

/-- The period translation action is free when each period map is injective. -/
theorem isCancelVAdd_periodAddAction (hinj : ∀ y, Injective (P y)) :
    letI := periodAddAction P
    IsCancelVAdd Λ (Y × E) := by
  let _ := periodAddAction P
  refine isCancelVAdd_iff_eq_zero_of_vadd_eq.2 fun l p h ↦ hinj p.1 ?_
  simpa using congrArg Prod.snd h

/-- Each period translation is continuous when the periods depend continuously on the
parameter. -/
theorem continuousConstVAdd_periodAddAction [TopologicalSpace Y] [TopologicalSpace E]
    [ContinuousAdd E] (hcont : ∀ l, Continuous fun y ↦ P y l) :
    letI := periodAddAction P
    ContinuousConstVAdd Λ (Y × E) := by
  let _ := periodAddAction P
  refine ⟨fun l ↦ ?_⟩
  simp only [periodAddAction_vadd]
  exact continuous_fst.prodMk (continuous_snd.add ((hcont l).comp continuous_fst))

/-- The projection `(Y × E)/Λ → Y` of the family of tori to its parameter space, descended from
`Prod.fst` along the period translation action. -/
def torusFamilyProjection :
    letI := periodAddAction P
    AddAction.orbitRel.Quotient Λ (Y × E) → Y :=
  letI := periodAddAction P
  Quotient.lift Prod.fst fun _ _ h ↦ ((mem_orbit_periodAddAction_iff P).1 h).1

/-- The projection of the family of tori sends the class of `(y, v)` to `y`. -/
@[simp] theorem torusFamilyProjection_mk (p : Y × E) :
    letI := periodAddAction P
    torusFamilyProjection P (Quotient.mk _ p) = p.1 := (rfl)

/-- The projection of the family of tori is surjective: the class of `(y, 0)` lies over `y`. -/
theorem torusFamilyProjection_surjective : Surjective (torusFamilyProjection P) :=
  fun y ↦ ⟨Quotient.mk _ (y, 0), rfl⟩

/-- The projection of the family of tori is continuous. -/
theorem continuous_torusFamilyProjection [TopologicalSpace Y] [TopologicalSpace E] :
    Continuous (torusFamilyProjection P) :=
  let _ := periodAddAction P
  continuous_fst.quotient_lift _

/-- The projection of the family of tori is open, since it is descended from the open map
`Prod.fst` along the quotient map. -/
theorem isOpenMap_torusFamilyProjection [TopologicalSpace Y] [TopologicalSpace E] :
    IsOpenMap (torusFamilyProjection P) :=
  let _ := periodAddAction P
  IsOpenMap.of_comp continuous_quot_mk Quotient.mk_surjective isOpenMap_fst

/-- **A family of tori over a second-countable base is second countable.** If the periods depend
continuously on the parameter, the orbit space `(Y × E)/Λ` of the period translation action is
second countable whenever `Y` and `E` are, since its orbit map is open. No lattice hypothesis on
the periods is needed. -/
theorem secondCountableTopology_torusFamily [TopologicalSpace Y] [SecondCountableTopology Y]
    [TopologicalSpace E] [ContinuousAdd E] [SecondCountableTopology E]
    (hcont : ∀ l, Continuous fun y ↦ P y l) :
    letI := periodAddAction P
    SecondCountableTopology (AddAction.orbitRel.Quotient Λ (Y × E)) :=
  letI := periodAddAction P
  haveI := continuousConstVAdd_periodAddAction P hcont
  ContinuousConstVAdd.secondCountableTopology

end Action

/-- **Orbit-local finiteness.** The period translation action of a continuous family of full
lattices is properly discontinuous. -/
theorem properlyDiscontinuousVAdd_periodAddAction [FiniteDimensional ℝ E]
    [∀ y, DiscreteTopology (LinearMap.range (P y))] [∀ y, IsZLattice ℝ (LinearMap.range (P y))]
    (hcont : ∀ l, Continuous fun y ↦ P y l)
    (hinj : ∀ y, Injective (P y)) :
    letI := periodAddAction P
    ProperlyDiscontinuousVAdd Λ (Y × E) := by
  let _ := periodAddAction P
  refine ⟨fun {K₁ K₂} hK₁ hK₂ ↦ ?_⟩
  obtain ⟨R₁, hR₁⟩ := (hK₁.image continuous_snd).isBounded.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := (hK₂.image continuous_snd).isBounded.exists_norm_le
  refine (finite_setOf_exists_norm_period_le P hcont hinj (hK₁.image continuous_fst)
    (R₁ + R₂)).subset ?_
  rintro l ⟨_, ⟨p, hp, rfl⟩, hq⟩
  refine ⟨p.1, mem_image_of_mem _ hp, ?_⟩
  have h₁ : ‖p.2‖ ≤ R₁ := hR₁ _ (mem_image_of_mem _ hp)
  have h₂ : ‖p.2 + P p.1 l‖ ≤ R₂ := by
    simpa using hR₂ _ (mem_image_of_mem Prod.snd hq)
  calc ‖P p.1 l‖ = ‖(p.2 + P p.1 l) - p.2‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖p.2 + P p.1 l‖ + ‖p.2‖ := norm_sub_le _ _
    _ ≤ R₁ + R₂ := by linarith

/-- **The orbit map is a covering map.** For a continuous family of discrete finitely generated
lattices, not necessarily of full rank, over any topological space `Y`, the orbit map
`Y × E → (Y × E)/Λ` of the period translation action is a covering map, and `(Y × E)/Λ` is its
quotient by the free action of `Λ`. -/
theorem isAddQuotientCoveringMap_torusFamily_mk [∀ y, DiscreteTopology (LinearMap.range (P y))]
    [∀ y, Module.Finite ℤ (LinearMap.range (P y))]
    (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y)) :
    letI := periodAddAction P
    IsAddQuotientCoveringMap (Quotient.mk (AddAction.orbitRel Λ (Y × E))) Λ := by
  let _ := periodAddAction P
  have := continuousConstVAdd_periodAddAction P hcont
  refine isAddQuotientCoveringMap_quotientMk_of_vadd_disjoint fun p ↦ ?_
  obtain ⟨c, hc, h⟩ := exists_pos_eventually_le_norm_period P
    (fun l ↦ (hcont l).continuousAt) (hinj p.1)
  refine ⟨_, prod_mem_nhds h (ball_mem_nhds p.2 (half_pos hc)), ?_⟩
  rintro l ⟨_, ⟨q, hq, rfl⟩, hq'⟩
  by_contra hl
  simp only [periodAddAction_vadd] at hq'
  -- Both `q.2` and its translate lie in the ball of radius `c / 2`, so they are `c`-close.
  have h₂ := mem_ball.1 (ball_half_subset p.2 (mem_ball_comm.1 hq.2) hq'.2)
  rw [dist_self_add_left] at h₂
  exact h₂.not_ge (hq.1 l hl)

/-- **A continuous family of periods is a single period.** Let `P` be a continuous
family of discrete finitely generated lattices, not necessarily of full rank, over a topological
space `Y`. Over a preconnected space `Z`, let `f : Z → Y` and `S : Z → E` be continuous with `S z` a
period at `f z` for every `z`. Then there is one `l : Λ` with `S z = P (f z) l` for every `z`. -/
theorem exists_eq_period_of_mem_range [∀ y, DiscreteTopology (LinearMap.range (P y))]
    [∀ y, Module.Finite ℤ (LinearMap.range (P y))]
    (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y)) {Z : Type*}
    [TopologicalSpace Z] [PreconnectedSpace Z] {f : Z → Y} (hf : Continuous f) {S : Z → E}
    (hS : Continuous S) (hmem : ∀ z, S z ∈ LinearMap.range (P (f z))) :
    ∃ l : Λ, ∀ z, S z = P (f z) l := by
  let _ := periodAddAction P
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · exact ⟨0, fun z ↦ isEmptyElim z⟩
  obtain ⟨l, hl⟩ := hmem z₀
  refine ⟨l, fun z ↦ congrArg Prod.snd <| congrFun ((isAddQuotientCoveringMap_torusFamily_mk P
    hcont hinj).isCoveringMap.eq_of_comp_eq (hf.prodMk hS) (hf.prodMk ((hcont l).comp hf))
    (funext fun z ↦ ?_) z₀ (by simp [hl])) z⟩
  -- Both maps lift `z ↦ [f z, 0]`, since `S z` and `P (f z) l` are periods at `f z`.
  refine Quotient.sound ((mem_orbit_periodAddAction_iff P).2 ⟨rfl, ?_⟩)
  exact sub_mem (hmem z) (LinearMap.mem_range_self _ l)

end TauCeti
