/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import Mathlib.Topology.Metrizable.Uniformity
public import TauCeti.Analysis.Complex.VerticalStrip.InvariantSymbol
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# The Fréchet space of rapid spectral symbols

The rapid symbols on `ι → ℂ` (`TauCeti.rapidSymbols ι`) are the entire functions `μ` all of whose
vertical strip seminorms

  `p_{M,r}(μ) = sup_{‖Re z‖ ≤ M} ‖μ z‖ (1 + ‖z‖) ^ r`

are finite. This file equips them with the locally convex topology of these seminorms, making them
a Fréchet space: the topology is Hausdorff, it is already given by the countably many seminorms
with natural width `M` and natural exponent `r`, so it is metrizable, and it is complete. A
sequence converges when it converges uniformly on every vertical strip with every polynomial
weight. On the complexified Cartan dual of a real
reductive group these are the rapid symbols of Beuzart-Plessis, Liu, Zhang and Zhu for the
trivial real-form involution, with the topology in which they study the Schwartz multipliers
built from them.

The submodule `TauCeti.rapidSymbols ι` of functions on `ι → ℂ` already inherits the topology of
pointwise convergence as a subtype, so the Fréchet space is the separate type
`TauCeti.RapidSymbol ι` of functions bundled with their membership.

Evaluation at a point is continuous (`TauCeti.RapidSymbol.evalCLM`), and so is pullback along
the complexification of an injective real-linear map (`TauCeti.RapidSymbol.compMulVecCLM`), with
the explicit estimate `p_{M,r}(μ ∘ A) ≤ K ^ |r| p_{‖A‖ M, r}(μ)`. In particular each element of a
group `W` of invertible real matrices, such as a Weyl group, acts by a continuous linear map
(`TauCeti.RapidSymbol.compGLCLM`), and the `W`-invariant rapid symbols, the common fixed points of
this action, form a closed subspace `TauCeti.RapidSymbol.invariants W`, itself complete.

## Main definitions

* `TauCeti.RapidSymbol ι`: the rapid symbols on `ι → ℂ`, with their Fréchet topology.
* `TauCeti.RapidSymbol.seminorm M r`: the vertical strip seminorm `p_{M,r}`.
* `TauCeti.RapidSymbol.seminormFamily ι`: the seminorms `p_{M,r}` with `M r : ℕ`, which define
  the topology.
* `TauCeti.RapidSymbol.evalCLM z`: evaluation at `z`, as a continuous linear functional.
* `TauCeti.RapidSymbol.compMulVecCLM A hA`: pullback along the complexification of an injective
  real matrix `A`, as a continuous linear map.
* `TauCeti.RapidSymbol.compGLCLM w`: the action of an invertible real matrix `w` by pullback.
* `TauCeti.RapidSymbol.invariants W`: the closed subspace of `W`-invariant rapid symbols.

## Main results

* `TauCeti.RapidSymbol.withSeminorms`: the topology is that of the seminorms `p_{M,r}`,
  `M r : ℕ`.
* `TauCeti.RapidSymbol.tendsto_nhds`: convergence means convergence in every seminorm `p_{M,r}`
  with real `M` and `r`.
* `TauCeti.RapidSymbol.instT1Space`, `TauCeti.RapidSymbol.instMetrizableSpace`,
  `TauCeti.RapidSymbol.instCompleteSpace`: the rapid symbols form a Fréchet space.
* `TauCeti.RapidSymbol.exists_seminorm_compMulVecCLM_le`: the seminorm estimate for pullback.
* `TauCeti.RapidSymbol.compMulVecCLM_one`, `TauCeti.RapidSymbol.compMulVecCLM_mul`,
  `TauCeti.RapidSymbol.compGLCLM_one`, `TauCeti.RapidSymbol.compGLCLM_mul`: pullback is
  functorial, so `GL ι ℝ` acts on the right.
* `TauCeti.RapidSymbol.mem_invariants_iff_compGLCLM`: invariant rapid symbols are the fixed
  points of the action.
* `TauCeti.RapidSymbol.isClosed_invariants`: invariant rapid symbols form a closed subspace.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.2, Definition 2.8
  and Remark 2.9, and §2.4.
-/

public section

noncomputable section

open Filter Topology

open scoped ENNReal Matrix

namespace TauCeti

/-- The **rapid symbols** on `ι → ℂ` as a Fréchet space: the entire functions all of whose
vertical strip seminorms `p_{M,r}` are finite, that is, the elements of `TauCeti.rapidSymbols ι`,
with the topology of these seminorms (`TauCeti.RapidSymbol.withSeminorms`). -/
structure RapidSymbol (ι : Type*) [Fintype ι] where
  /-- The underlying function. Use the coercion instead. -/
  protected toFun : (ι → ℂ) → ℂ
  protected mem_rapidSymbols' : toFun ∈ rapidSymbols ι

namespace RapidSymbol

variable {ι : Type*} [Fintype ι]

instance instFunLike : FunLike (RapidSymbol ι) (ι → ℂ) ℂ where
  coe μ := μ.toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[simp]
theorem toFun_eq_coe (μ : RapidSymbol ι) : μ.toFun = ⇑μ :=
  rfl

@[simp]
theorem coe_mk (f : (ι → ℂ) → ℂ) (hf : f ∈ rapidSymbols ι) : ⇑(⟨f, hf⟩ : RapidSymbol ι) = f :=
  rfl

@[ext]
theorem ext {μ ν : RapidSymbol ι} (h : ∀ z, μ z = ν z) : μ = ν :=
  DFunLike.ext _ _ h

/-- The underlying function of an element is a rapid symbol. -/
theorem coe_mem_rapidSymbols (μ : RapidSymbol ι) : ⇑μ ∈ rapidSymbols ι :=
  μ.mem_rapidSymbols'

/-- A rapid symbol is entire. -/
protected theorem differentiable (μ : RapidSymbol ι) : Differentiable ℂ μ :=
  differentiable_of_mem_rapidSymbols μ.coe_mem_rapidSymbols

/-- Every vertical strip seminorm of a rapid symbol is finite. -/
theorem eVerticalStripSeminorm_ne_top (μ : RapidSymbol ι) (M r : ℝ) :
    eVerticalStripSeminorm M r μ ≠ ∞ :=
  (mem_rapidSymbols_iff.1 μ.coe_mem_rapidSymbols).2 M r

/-! ### The vector space structure -/

instance instZero : Zero (RapidSymbol ι) where
  zero := ⟨0, zero_mem _⟩

instance : IsZeroApply (RapidSymbol ι) where

@[no_expose] instance instAdd : Add (RapidSymbol ι) where
  add μ ν := ⟨μ + ν, add_mem μ.coe_mem_rapidSymbols ν.coe_mem_rapidSymbols⟩

instance : IsAddApply (RapidSymbol ι) where

@[no_expose] instance instSMul : SMul ℂ (RapidSymbol ι) where
  smul c μ := ⟨c • ⇑μ, Submodule.smul_mem _ c μ.coe_mem_rapidSymbols⟩

instance : IsSMulApply ℂ (RapidSymbol ι) where

@[no_expose] instance instNeg : Neg (RapidSymbol ι) where
  neg μ := ⟨-⇑μ, neg_mem μ.coe_mem_rapidSymbols⟩

instance : IsNegApply (RapidSymbol ι) where

@[no_expose] instance instSub : Sub (RapidSymbol ι) where
  sub μ ν := ⟨μ - ν, sub_mem μ.coe_mem_rapidSymbols ν.coe_mem_rapidSymbols⟩

instance : IsSubApply (RapidSymbol ι) where

@[no_expose] instance instNSMul : SMul ℕ (RapidSymbol ι) where
  smul n μ := ⟨n • ⇑μ, nsmul_mem μ.coe_mem_rapidSymbols n⟩

instance : IsSMulApply ℕ (RapidSymbol ι) where

@[no_expose] instance instZSMul : SMul ℤ (RapidSymbol ι) where
  smul n μ := ⟨n • ⇑μ, zsmul_mem μ.coe_mem_rapidSymbols n⟩

instance : IsSMulApply ℤ (RapidSymbol ι) where

instance instAddCommGroup : AddCommGroup (RapidSymbol ι) :=
  fast_instance% FunLike.addCommGroup

instance instModule : Module ℂ (RapidSymbol ι) :=
  fast_instance% FunLike.module

/-! ### The seminorms -/

/-- The vertical strip seminorm `p_{M,r}(μ) = sup_{‖Re z‖ ≤ M} ‖μ z‖ (1 + ‖z‖) ^ r` on rapid
symbols, for a width `M` and a real exponent `r`: the real value of the extended seminorm
`TauCeti.eVerticalStripSeminorm M r`, which is finite on rapid symbols. -/
protected def seminorm (M r : ℝ) : Seminorm ℂ (RapidSymbol ι) :=
  Seminorm.of (fun μ ↦ (eVerticalStripSeminorm M r μ).toReal)
    (fun μ ν ↦ by
      rw [FunLike.coe_add, ← ENNReal.toReal_add (μ.eVerticalStripSeminorm_ne_top M r)
        (ν.eVerticalStripSeminorm_ne_top M r)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨μ.eVerticalStripSeminorm_ne_top M r,
        ν.eVerticalStripSeminorm_ne_top M r⟩) (eVerticalStripSeminorm_add_le M r μ ν))
    (fun c μ ↦ by
      have h : ⇑(c • μ) = fun z ↦ c * μ z := funext fun z ↦ smul_apply μ c z
      rw [h, eVerticalStripSeminorm_const_mul, ENNReal.toReal_mul, toReal_eNorm])

theorem seminorm_apply (M r : ℝ) (μ : RapidSymbol ι) :
    RapidSymbol.seminorm M r μ = (eVerticalStripSeminorm M r μ).toReal :=
  (rfl)

/-- On rapid symbols the extended seminorm is the real seminorm. -/
theorem ofReal_seminorm (M r : ℝ) (μ : RapidSymbol ι) :
    ENNReal.ofReal (RapidSymbol.seminorm M r μ) = eVerticalStripSeminorm M r μ := by
  rw [seminorm_apply, ENNReal.ofReal_toReal (μ.eVerticalStripSeminorm_ne_top M r)]

/-- The seminorm `p_{M,r}(μ)` bounds `‖μ z‖ (1 + ‖z‖) ^ r` on the strip `‖Re z‖ ≤ M`. -/
theorem norm_mul_rpow_le_seminorm (μ : RapidSymbol ι) {M : ℝ} (r : ℝ) {z : ι → ℂ}
    (hz : ‖fun i ↦ (z i).re‖ ≤ M) :
    ‖μ z‖ * (1 + ‖z‖) ^ r ≤ RapidSymbol.seminorm M r μ :=
  norm_mul_rpow_le_toReal_eVerticalStripSeminorm (μ.eVerticalStripSeminorm_ne_top M r) hz

/-- The value of a rapid symbol at `z` is bounded by the seminorm `p_{M,0}` of any strip
containing `z`. -/
theorem norm_apply_le_seminorm (μ : RapidSymbol ι) {M : ℝ} {z : ι → ℂ}
    (hz : ‖fun i ↦ (z i).re‖ ≤ M) : ‖μ z‖ ≤ RapidSymbol.seminorm M 0 μ := by
  simpa using μ.norm_mul_rpow_le_seminorm 0 hz

/-- For `C ≥ 0`, `p_{M,r}(μ) ≤ C` means `‖μ z‖ (1 + ‖z‖) ^ r ≤ C` on the strip `‖Re z‖ ≤ M`. -/
theorem seminorm_le_iff {M r C : ℝ} (hC : 0 ≤ C) {μ : RapidSymbol ι} :
    RapidSymbol.seminorm M r μ ≤ C ↔
      ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → ‖μ z‖ * (1 + ‖z‖) ^ r ≤ C := by
  rw [← eVerticalStripSeminorm_le_ofReal_iff hC, ← ofReal_seminorm,
    ENNReal.ofReal_le_ofReal_iff hC]

/-- The seminorm `p_{M,r}` increases with the width `M` and the exponent `r`. -/
theorem seminorm_mono {M M' r r' : ℝ} (hM : M ≤ M') (hr : r ≤ r') (μ : RapidSymbol ι) :
    RapidSymbol.seminorm M r μ ≤ RapidSymbol.seminorm M' r' μ :=
  ENNReal.toReal_mono (μ.eVerticalStripSeminorm_ne_top M' r') (eVerticalStripSeminorm_mono hM hr)

variable (ι) in
/-- The seminorms `p_{M,r}` with natural width `M` and natural exponent `r`. They define the
topology of the rapid symbols, and dominate every `p_{M,r}` with real `M` and `r`
(`TauCeti.RapidSymbol.seminorm_le_seminormFamily`). -/
def seminormFamily : SeminormFamily ℂ (RapidSymbol ι) (ℕ × ℕ) :=
  fun n ↦ RapidSymbol.seminorm n.1 n.2

@[simp]
theorem seminormFamily_apply (n : ℕ × ℕ) :
    seminormFamily ι n = RapidSymbol.seminorm n.1 n.2 :=
  (rfl)

/-- Every seminorm `p_{M,r}` is dominated by `p_{⌈M⌉₊,⌈r⌉₊}`, a member of the defining family. -/
theorem seminorm_le_seminormFamily (M r : ℝ) (μ : RapidSymbol ι) :
    RapidSymbol.seminorm M r μ ≤ seminormFamily ι (⌈M⌉₊, ⌈r⌉₊) μ :=
  seminorm_mono (Nat.le_ceil M) (Nat.le_ceil r) μ

/-! ### The topology -/

section Topology

/-- The topology of the rapid symbols: the locally convex topology of the seminorms `p_{M,r}`
with `M r : ℕ`. -/
instance instTopologicalSpace : TopologicalSpace (RapidSymbol ι) :=
  (seminormFamily ι).moduleFilterBasis.topology'

/-- The topology of the rapid symbols is induced by the seminorms `p_{M,r}` with `M r : ℕ`. -/
theorem withSeminorms : WithSeminorms (seminormFamily ι) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (RapidSymbol ι) :=
  (seminormFamily ι).addGroupFilterBasis.isTopologicalAddGroup

instance instContinuousSMul : ContinuousSMul ℂ (RapidSymbol ι) :=
  withSeminorms.continuousSMul

instance instUniformSpace : UniformSpace (RapidSymbol ι) :=
  fast_instance% (seminormFamily ι).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (RapidSymbol ι) :=
  (seminormFamily ι).addGroupFilterBasis.isUniformAddGroup

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (RapidSymbol ι) :=
  withSeminorms.toLocallyConvexSpace

/-- Every seminorm `p_{M,r}`, with real width and exponent, is continuous. -/
theorem continuous_seminorm (M r : ℝ) : Continuous (RapidSymbol.seminorm (ι := ι) M r) :=
  Seminorm.continuous_of_le (withSeminorms.continuous_seminorm _)
    (seminorm_le_seminormFamily M r)

/-- Convergence of rapid symbols is convergence in every seminorm `p_{M,r}`, that is, uniform
convergence on every vertical strip with every polynomial weight. -/
theorem tendsto_nhds {α : Type*} {l : Filter α} {u : α → RapidSymbol ι} {μ : RapidSymbol ι} :
    Tendsto u l (𝓝 μ) ↔
      ∀ M r : ℝ, Tendsto (fun a ↦ RapidSymbol.seminorm M r (u a - μ)) l (𝓝 0) := by
  refine ⟨fun h M r ↦ ?_, fun h ↦ withSeminorms.tendsto_nhds_iff_tendsto_zero.2 fun n ↦ h n.1 n.2⟩
  simpa only [Function.comp_def, map_zero] using
    ((continuous_seminorm M r).tendsto 0).comp (tendsto_sub_nhds_zero_iff.2 h)

/-- The rapid symbols form a T1, hence Hausdorff, space: the seminorms `p_{M,0}` separate
points. -/
instance instT1Space : T1Space (RapidSymbol ι) := by
  refine withSeminorms.T1_of_separating fun μ hμ ↦ ?_
  obtain ⟨z, hz⟩ : ∃ z, μ z ≠ 0 := by
    by_contra! h
    exact hμ (ext h)
  refine ⟨(⌈‖fun i ↦ (z i).re‖⌉₊, 0), (lt_of_lt_of_le (norm_pos_iff.2 hz) ?_).ne'⟩
  simpa using μ.norm_apply_le_seminorm (Nat.le_ceil _)

instance instFirstCountableTopology : FirstCountableTopology (RapidSymbol ι) :=
  withSeminorms.firstCountableTopology

/-- The rapid symbols form a metrizable space; with completeness
(`TauCeti.RapidSymbol.instCompleteSpace`), a Fréchet space. -/
instance instMetrizableSpace : TopologicalSpace.MetrizableSpace (RapidSymbol ι) :=
  have : (uniformity (RapidSymbol ι)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  UniformSpace.metrizableSpace

end Topology

/-! ### Completeness

A sequence that is Cauchy for every seminorm converges pointwise, and uniformly on every vertical
strip with every polynomial weight, by lower semicontinuity of the seminorms
(`TauCeti.eVerticalStripSeminorm_le_of_tendsto`). Uniform limits of entire functions on the open
strips are holomorphic there, so the limit is entire, and it is a rapid symbol. -/

section Complete

variable {u : ℕ → RapidSymbol ι}

/-- A Cauchy sequence is Cauchy for every seminorm `p_{M,r}`, with real width and exponent. -/
private theorem exists_seminorm_sub_lt (hu : CauchySeq u) (M r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, RapidSymbol.seminorm M r (u m - u n) < ε := by
  obtain ⟨N, hN⟩ := withSeminorms.cauchySeq_iff.1 hu (⌈M⌉₊, ⌈r⌉₊) ε hε
  exact ⟨N, fun m hm n hn ↦ (seminorm_le_seminormFamily M r _).trans_lt (hN m hm n hn)⟩

/-- The pointwise limit of a sequence of rapid symbols. -/
private def limitFun (u : ℕ → RapidSymbol ι) (z : ι → ℂ) : ℂ :=
  limUnder atTop fun n ↦ u n z

private theorem tendsto_limitFun (hu : CauchySeq u) (z : ι → ℂ) :
    Tendsto (fun n ↦ u n z) atTop (𝓝 (limitFun u z)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 ?_))
  intro ε hε
  obtain ⟨N, hN⟩ := exists_seminorm_sub_lt hu ‖fun i ↦ (z i).re‖ 0 hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm, ← sub_apply]
  exact ((u m - u n).norm_apply_le_seminorm le_rfl).trans_lt (hN m hm n hn)

/-- The sequence converges to its pointwise limit in every extended seminorm `p_{M,r}`. -/
private theorem eventually_eVerticalStripSeminorm_le (hu : CauchySeq u) (M r : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, eVerticalStripSeminorm M r (limitFun u - ⇑(u n)) ≤ ENNReal.ofReal ε := by
  obtain ⟨N, hN⟩ := exists_seminorm_sub_lt hu M r hε
  refine eventually_atTop.2 ⟨N, fun n hn ↦ eVerticalStripSeminorm_le_of_tendsto
    (μ := fun m ↦ ⇑(u m - u n)) (fun z ↦ ?_) (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)⟩
  · simpa using (tendsto_limitFun hu z).sub_const (u n z)
  · rw [← ofReal_seminorm]
    exact ENNReal.ofReal_le_ofReal (hN m hm n hn).le

private theorem differentiable_limitFun (hu : CauchySeq u) : Differentiable ℂ (limitFun u) := by
  intro x
  -- On the open strip `‖Re z‖ < M` around `x`, the convergence is uniform.
  set M := ‖fun i ↦ (x i).re‖ + 1
  have hU : IsOpen {z : ι → ℂ | ‖fun i ↦ (z i).re‖ < M} :=
    isOpen_lt (continuous_pi fun i ↦ Complex.continuous_re.comp (continuous_apply i)).norm
      continuous_const
  have hT : TendstoUniformlyOn (fun n ↦ ⇑(u n)) (limitFun u) atTop
      {z | ‖fun i ↦ (z i).re‖ < M} := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [eventually_eVerticalStripSeminorm_le hu M 0 (half_pos hε)] with n hn z hz
    have h := (eVerticalStripSeminorm_le_ofReal_iff (half_pos hε).le).1 hn z (le_of_lt hz)
    rw [Real.rpow_zero, mul_one, Pi.sub_apply] at h
    rw [dist_eq_norm]
    linarith
  exact ((hT.differentiableOn (Eventually.of_forall fun n ↦ (u n).differentiable.differentiableOn)
    hU).differentiableAt (hU.mem_nhds (by simp only [Set.mem_ofPred_eq, M, lt_add_one])))

private theorem limitFun_mem_rapidSymbols (hu : CauchySeq u) : limitFun u ∈ rapidSymbols ι := by
  refine mem_rapidSymbols_iff.2 ⟨differentiable_limitFun hu, fun M r ↦ ?_⟩
  obtain ⟨n, hn⟩ := (eventually_eVerticalStripSeminorm_le hu M r one_pos).exists
  have h := eVerticalStripSeminorm_add_le M r (limitFun u - ⇑(u n)) (u n)
  rw [sub_add_cancel] at h
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn, (u n).eVerticalStripSeminorm_ne_top M r⟩) h

/-- The limit of a Cauchy sequence of rapid symbols. -/
private def limit (hu : CauchySeq u) : RapidSymbol ι :=
  ⟨limitFun u, limitFun_mem_rapidSymbols hu⟩

private theorem tendsto_limit (hu : CauchySeq u) : Tendsto u atTop (𝓝 (limit hu)) := by
  refine tendsto_nhds.2 fun M r ↦ Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_eVerticalStripSeminorm_le hu M r (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have h : ENNReal.ofReal (RapidSymbol.seminorm M r (u n - limit hu)) ≤
      ENNReal.ofReal (ε / 2) := by
    rw [ofReal_seminorm, ← eVerticalStripSeminorm_neg]
    simpa [limit] using hN n hn
  rw [ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at h
  rw [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
  linarith

/-- The rapid symbols form a complete space, hence a Fréchet space. -/
instance instCompleteSpace : CompleteSpace (RapidSymbol ι) := by
  have : (uniformity (RapidSymbol ι)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ⟨limit hu, tendsto_limit hu⟩

end Complete

/-! ### Continuous linear maps -/

/-- Evaluation at a point `z`, a continuous linear functional on the rapid symbols. -/
def evalCLM (z : ι → ℂ) : RapidSymbol ι →L[ℂ] ℂ where
  toLinearMap := FunLike.evalLinearMap ℂ (RapidSymbol ι) z
  cont := WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms (ι := ι))
    (FunLike.evalLinearMap ℂ (RapidSymbol ι) z)
    ⟨{(⌈‖fun i ↦ (z i).re‖⌉₊, 0)}, 1, fun μ ↦ by
      simpa using (μ.norm_apply_le_seminorm le_rfl).trans (seminorm_le_seminormFamily _ 0 μ)⟩

@[simp]
theorem evalCLM_apply (z : ι → ℂ) (μ : RapidSymbol ι) : evalCLM z μ = μ z :=
  (rfl)

section Pullback

variable {κ : Type*} [Fintype κ]

/-- Pullback along the complexification `z ↦ A *ᵥ z` of an injective real matrix `A`, as a linear
map; `TauCeti.RapidSymbol.compMulVecCLM` adds continuity. -/
private def compMulVecLM (A : Matrix κ ι ℝ) (hA : Function.Injective A.mulVec) :
    RapidSymbol κ →ₗ[ℂ] RapidSymbol ι where
  toFun μ := ⟨fun z ↦ μ (A.map (↑) *ᵥ z), comp_mulVec_mem_rapidSymbols μ.coe_mem_rapidSymbols hA⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

open scoped Matrix.Norms.Operator in
/-- The pullback estimate `p_{M,r}(μ ∘ A) ≤ K ^ |r| p_{‖A‖ M, r}(μ)` in the real seminorms, from
`TauCeti.exists_eVerticalStripSeminorm_comp_mulVec_le`. -/
private theorem exists_seminorm_compMulVecLM_le {A : Matrix κ ι ℝ}
    (hA : Function.Injective A.mulVec) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M r : ℝ) (μ : RapidSymbol κ),
      RapidSymbol.seminorm M r (compMulVecLM A hA μ) ≤
        K ^ |r| * RapidSymbol.seminorm (‖A‖ * M) r μ := by
  obtain ⟨K, hK, hKμ⟩ := exists_eVerticalStripSeminorm_comp_mulVec_le hA
  refine ⟨K, hK, fun M r μ ↦ ?_⟩
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (μ.eVerticalStripSeminorm_ne_top _ _)) (hKμ M r μ)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), seminorm_apply]

/-- Pullback along the complexification `z ↦ A *ᵥ z` of a real matrix `A` whose linear map
`(ι → ℝ) → (κ → ℝ)` is injective, `μ ↦ μ ∘ A`, as a continuous linear map between rapid
symbols. For an invertible `A`, such as an element of a Weyl group, it is the action of `A` on
rapid symbols (`TauCeti.RapidSymbol.compGLCLM`). -/
def compMulVecCLM (A : Matrix κ ι ℝ) (hA : Function.Injective A.mulVec) :
    RapidSymbol κ →L[ℂ] RapidSymbol ι where
  toLinearMap := compMulVecLM A hA
  cont := by
    obtain ⟨K, hK, hKμ⟩ := exists_seminorm_compMulVecLM_le hA
    refine WithSeminorms.continuous_of_isBounded (withSeminorms (ι := κ))
      (withSeminorms (ι := ι)) (compMulVecLM A hA) fun n ↦ ?_
    let := Matrix.linftyOpNormedAddCommGroup (m := κ) (n := ι) (α := ℝ)
    refine ⟨{(⌈‖A‖ * n.1⌉₊, n.2)}, ⟨K ^ n.2, by positivity⟩, fun μ ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, seminormFamily_apply]
    refine (hKμ n.1 n.2 μ).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (seminorm_mono (Nat.le_ceil _) le_rfl μ) (by positivity)

@[simp]
theorem compMulVecCLM_apply (A : Matrix κ ι ℝ) (hA : Function.Injective A.mulVec)
    (μ : RapidSymbol κ) (z : ι → ℂ) : compMulVecCLM A hA μ z = μ (A.map (↑) *ᵥ z) :=
  (rfl)

open scoped Matrix.Norms.Operator in
/-- **The pullback estimate.** For a real matrix `A` whose linear map is injective there is a
constant `K ≥ 0` such that `p_{M,r}(μ ∘ A) ≤ K ^ |r| p_{‖A‖ M, r}(μ)` for every width `M`, real
exponent `r` and rapid symbol `μ`, where `‖A‖` is the `L∞` operator norm. -/
theorem exists_seminorm_compMulVecCLM_le {A : Matrix κ ι ℝ} (hA : Function.Injective A.mulVec) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M r : ℝ) (μ : RapidSymbol κ),
      RapidSymbol.seminorm M r (compMulVecCLM A hA μ) ≤
        K ^ |r| * RapidSymbol.seminorm (‖A‖ * M) r μ :=
  exists_seminorm_compMulVecLM_le hA

/-- Pullback along the identity matrix is the identity. -/
@[simp]
theorem compMulVecCLM_one [DecidableEq ι] (h : Function.Injective (1 : Matrix ι ι ℝ).mulVec) :
    compMulVecCLM (1 : Matrix ι ι ℝ) h = ContinuousLinearMap.id ℂ (RapidSymbol ι) := by
  ext μ z
  simp

/-- Pullback along a product `B * A` is pullback along `B` followed by pullback along `A`. -/
theorem compMulVecCLM_mul {κ' : Type*} [Fintype κ'] {B : Matrix κ' κ ℝ} {A : Matrix κ ι ℝ}
    (hB : Function.Injective B.mulVec) (hA : Function.Injective A.mulVec)
    (hBA : Function.Injective (B * A).mulVec) :
    compMulVecCLM (B * A) hBA = (compMulVecCLM A hA).comp (compMulVecCLM B hB) := by
  ext μ z
  simp

end Pullback

/-! ### Invariant rapid symbols -/

section Invariants

variable [DecidableEq ι]

/-- The action of an invertible real matrix `w` on rapid symbols, `μ ↦ μ ∘ w` through the
complexification of `w`: the pullback `TauCeti.RapidSymbol.compMulVecCLM`, whose injectivity
hypothesis holds for invertible matrices. -/
def compGLCLM (w : GL ι ℝ) : RapidSymbol ι →L[ℂ] RapidSymbol ι :=
  compMulVecCLM (w : Matrix ι ι ℝ) (Matrix.mulVec_injective_iff_isUnit.2 w.isUnit)

@[simp]
theorem compGLCLM_apply (w : GL ι ℝ) (μ : RapidSymbol ι) (z : ι → ℂ) :
    compGLCLM w μ z = μ ((w : Matrix ι ι ℝ).map (↑) *ᵥ z) :=
  (rfl)

@[simp]
theorem compGLCLM_one : compGLCLM (1 : GL ι ℝ) = ContinuousLinearMap.id ℂ (RapidSymbol ι) := by
  ext μ z
  simp

/-- The action is a right action: acting by `v * w` is acting by `v`, then by `w`. -/
theorem compGLCLM_mul (v w : GL ι ℝ) :
    compGLCLM (v * w) = (compGLCLM w).comp (compGLCLM v) := by
  ext μ z
  simp

/-- The rapid symbols invariant under a group `W` of invertible real matrices acting through their
complexifications, `μ (w *ᵥ z) = μ z` for `w ∈ W`; for a Weyl group, the Weyl-invariant rapid
symbols. They form a closed subspace (`TauCeti.RapidSymbol.isClosed_invariants`). -/
def invariants (W : Subgroup (GL ι ℝ)) : Submodule ℂ (RapidSymbol ι) :=
  (Subalgebra.toSubmodule (invariantFunctions W)).comap (FunLike.coeLinearMap ℂ (RapidSymbol ι))

theorem mem_invariants_iff {W : Subgroup (GL ι ℝ)} {μ : RapidSymbol ι} :
    μ ∈ invariants W ↔ ⇑μ ∈ invariantFunctions W :=
  Iff.rfl

/-- The invariant rapid symbols are the common fixed points of the actions
`TauCeti.RapidSymbol.compGLCLM w` of the elements `w ∈ W`. -/
theorem mem_invariants_iff_compGLCLM {W : Subgroup (GL ι ℝ)} {μ : RapidSymbol ι} :
    μ ∈ invariants W ↔ ∀ w ∈ W, compGLCLM w μ = μ := by
  simp [mem_invariants_iff, mem_invariantFunctions_iff, RapidSymbol.ext_iff]

/-- The invariant rapid symbols form a closed subspace: they are the common fixed points of the
continuous linear maps `TauCeti.RapidSymbol.compGLCLM w`, `w ∈ W`. -/
theorem isClosed_invariants (W : Subgroup (GL ι ℝ)) :
    IsClosed (invariants W : Set (RapidSymbol ι)) := by
  have h : (invariants W : Set (RapidSymbol ι)) = ⋂ w ∈ W, {μ | compGLCLM w μ = μ} := by
    ext μ
    simp [mem_invariants_iff_compGLCLM]
  rw [h]
  exact isClosed_biInter fun w _ ↦ isClosed_eq (compGLCLM w).continuous continuous_id

/-- The invariant rapid symbols form a complete space, hence a Fréchet space. -/
instance (W : Subgroup (GL ι ℝ)) : CompleteSpace (invariants W) :=
  (isClosed_invariants W).completeSpace_coe

end Invariants

end RapidSymbol

end TauCeti
