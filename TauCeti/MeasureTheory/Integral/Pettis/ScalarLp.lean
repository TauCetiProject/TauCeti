/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.L1Space.WeaklyIntegrable
public import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Pettis integrals of scalarly `Lᵖ` functions against `L^q` multipliers

Let `X` be a Banach space over `𝕜 = ℝ` or `ℂ`, let `1 < p ≤ ∞` and let `q < ∞` be its conjugate
exponent. If `f : S → X` is almost everywhere strongly measurable and every scalar test
`s ↦ x' (f s)`, `x' ∈ X*`, lies in `Lᵖ(μ)`, then for every scalar `φ ∈ L^q(μ)` the function
`φ • f` has a Pettis integral: there is a unique `x ∈ X` with

`x' x = ∫ s, φ s * x' (f s) ∂μ` for every `x' ∈ X*`.

The function `φ • f` need not be Bochner integrable, since `f` itself need not be in `Lᵖ(μ; X)`.
The vector `x` depends linearly and boundedly on `φ`, and this file bundles it as the continuous
linear operator `TauCeti.pettisIntegralCLM f hf hfp hq : Lp 𝕜 q μ →L[𝕜] X`. Its norm is at most
the norm of the scalar-evaluation operator `T_f = TauCeti.scalarEvalLp`, `x' ↦ [x' ∘ f]`.

For every scalar `φ ∈ L^q(μ)`, the function `φ • f` is Pettis integrable. Its scalar tests are
integrable by Hölder's inequality, so it is weakly integrable
(`TauCeti.weaklyIntegrable_smul_of_memLp`). Applied to `𝟙_A φ ∈ L^q(μ)` for a measurable set `A`,
the operator represents the integral of `φ • f` over `A` by a vector of `X`
(`TauCeti.exists_forall_strongDual_apply_eq_setIntegral_smul`). Applied to the indicator of a
measurable set of finite measure, it represents the integral of `f` itself over that set
(`TauCeti.exists_forall_strongDual_apply_eq_setIntegral`).

The hypothesis `q < ∞` cannot be dropped: for `p = 1` the unit vectors `n ↦ eₙ` of `c₀`, on `ℕ`
with counting measure, have integrable scalar tests, but the functional `x' ↦ ∑ₙ x' eₙ` given by
`φ = 1 ∈ L^∞` is the sequence `(1, 1, …)`, which does not lie in `c₀`.

## Main declarations

* `TauCeti.pettisIntegralCLM`: the operator `φ ↦ (P)∫ φ • f` from `L^q(μ)` to `X`.
* `TauCeti.strongDual_apply_pettisIntegralCLM`: its scalar pairing
  `x' (pettisIntegralCLM f hf hfp hq φ) = ∫ s, φ s * x' (f s) ∂μ`.
* `TauCeti.pettisIntegralCLM_apply_eq_iff`: this pairing characterizes its values.
* `TauCeti.norm_pettisIntegralCLM_le`: its norm is at most that of `TauCeti.scalarEvalLp`.
* `TauCeti.pettisIntegralCLM_congr_ae`, `TauCeti.pettisIntegralCLM_add`,
  `TauCeti.pettisIntegralCLM_smul`, `TauCeti.pettisIntegralCLM_zero`: it is invariant under
  almost-everywhere equality and linear in the function.
* `ContinuousLinearMap.pettisIntegralCLM_comp_comm`: bounded operators commute with it.
* `TauCeti.pettisIntegralCLM_apply_eq_integral`: it agrees with the Bochner integral of `φ • f`
  whenever the latter is integrable.
* `TauCeti.weaklyIntegrable_smul_of_memLp`: `φ • f` is weakly integrable for `φ ∈ L^q(μ)`.
* `TauCeti.exists_forall_strongDual_apply_eq_setIntegral_smul`: the integrals of `φ • f` over
  measurable sets are represented by vectors of `X`, for `φ ∈ L^q(μ)`. With the previous item,
  `φ • f` is Pettis integrable.
* `TauCeti.exists_forall_strongDual_apply_eq_setIntegral`: the integrals of `f` over measurable
  sets of finite measure are represented by vectors of `X`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Theorem 1.2.37 and Corollary 1.2.38.
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ENNReal

namespace TauCeti

variable {S 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {mS : MeasurableSpace S} {μ : Measure S} {p q : ℝ≥0∞}

section Operator

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- The functional `x' ↦ ∫ φ * x' ∘ f` on `X*`, as an element of the bidual depending continuously
on `φ ∈ L^q(μ)`: the pairing of `φ` with the scalar-evaluation operator of `f`. -/
private def dunfordLpCLM (f : S → X) (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) :
    Lp 𝕜 q μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
  ContinuousLinearMap.precomp 𝕜 (scalarEvalLp f (.id 𝕜 _) hfp) ∘L
    (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ q p

private theorem dunfordLpCLM_apply_eq_lpPairing (f : S → X)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (φ : Lp 𝕜 q μ)
    (x' : StrongDual 𝕜 X) :
    dunfordLpCLM f hfp φ x' =
      (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ q p φ (scalarEvalLp f (.id 𝕜 _) hfp x') := by
  simp only [dunfordLpCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.precomp_apply]

private theorem dunfordLpCLM_apply (f : S → X)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (φ : Lp 𝕜 q μ)
    (x' : StrongDual 𝕜 X) : dunfordLpCLM f hfp φ x' = ∫ s, φ s * x' (f s) ∂μ := by
  rw [dunfordLpCLM_apply_eq_lpPairing, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scalarEvalLp (ι := .id 𝕜 _) (hf := hfp) x'] with s hs
  rw [ContinuousLinearMap.mul_apply', hs, ContinuousLinearMap.id_apply]

/-- The functional of the indicator of a set lies in the image of `X` when `f` is essentially
bounded on the set: it is the evaluation at the Bochner integral of `f` over the set. -/
private theorem dunfordLpCLM_indicatorConstLp_one_mem_of_bounded [CompleteSpace X] {f : S → X}
    (hf : AEStronglyMeasurable f μ) (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    {A : Set S} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) {M : ℝ}
    (hM : ∀ᵐ s ∂μ.restrict A, ‖f s‖ ≤ M) :
    dunfordLpCLM f hfp (indicatorConstLp q hA hμA (1 : 𝕜)) ∈
      range (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hfA : IntegrableOn f A μ := Measure.integrableOn_of_bounded hμA hf hM
  refine ⟨∫ s in A, f s ∂μ, ContinuousLinearMap.ext fun x' ↦ ?_⟩
  simp_rw [NormedSpace.dual_def, dunfordLpCLM_apply,
    ← smul_eq_mul (a := indicatorConstLp _ _ _ _ _), integral_indicatorConstLp_one_smul,
    x'.integral_comp_comm hfA]

/-- The functional of the indicator of a set of finite measure lies in the image of `X`. -/
private theorem dunfordLpCLM_indicatorConstLp_one_mem [CompleteSpace X] {f : S → X}
    (hf : AEStronglyMeasurable f μ) (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    (hq : q ≠ ∞) {A : Set S} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    dunfordLpCLM f hfp (indicatorConstLp q hA hμA (1 : 𝕜)) ∈
      range (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  set g := hf.mk f
  -- The truncations `A ∩ {‖g‖ ≤ n}` of `A`, on which `f` is essentially bounded by `n`, increase
  -- to `A`, so their indicators converge to that of `A` in `L^q`.
  set B : ℕ → Set S := fun n ↦ A ∩ {s | ‖g s‖ ≤ n}
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    hA.inter (measurableSet_le hf.stronglyMeasurable_mk.norm.measurable measurable_const)
  have hmono : Monotone B := fun m n hmn ↦ inter_subset_inter_right _ fun s (hs : ‖g s‖ ≤ m) ↦
    (hs.trans (Nat.cast_le.2 hmn) : ‖g s‖ ≤ n)
  have hUnion : ⋃ n, B n = A := by
    refine Subset.antisymm (iUnion_subset fun n ↦ inter_subset_left) fun s hs ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖g s‖
    exact mem_iUnion.2 ⟨n, hs, hn⟩
  have hlim :=
    tendsto_indicatorConstLp_of_monotone (hu := hA) (hμu := hμA) hq hBm hmono hUnion (1 : 𝕜)
  refine (inclusionInDoubleDualLi 𝕜 (E := X)).isometry.isUniformInducing.isComplete_range.isClosed
    |>.mem_of_tendsto ((dunfordLpCLM f hfp).continuous.tendsto _ |>.comp hlim)
      (Eventually.of_forall fun n ↦ ?_)
  refine dunfordLpCLM_indicatorConstLp_one_mem_of_bounded hf hfp (hBm n) _ (M := n) ?_
  filter_upwards [ae_restrict_mem (hBm n), ae_restrict_of_ae hf.ae_eq_mk] with s hs hfs
  rw [hfs]
  exact hs.2

/-- The functional of every `φ ∈ L^q(μ)` lies in the image of `X`. -/
private theorem dunfordLpCLM_mem [CompleteSpace X] {f : S → X} (hf : AEStronglyMeasurable f μ)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (hq : q ≠ ∞) (φ : Lp 𝕜 q μ) :
    dunfordLpCLM f hfp φ ∈ range (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  refine Lp.induction hq
    (fun φ ↦ dunfordLpCLM f hfp φ ∈ range (NormedSpace.inclusionInDoubleDual 𝕜 X)) ?_ ?_ ?_ φ
  · intro c A hA hμA
    obtain ⟨x, hx⟩ := dunfordLpCLM_indicatorConstLp_one_mem hf hfp hq hA hμA.ne
    refine ⟨c • x, ?_⟩
    rw [Lp.simpleFunc.coe_indicatorConst, indicatorConstLp_eq_smul_one, map_smul, map_smul, hx]
  · rintro u v _ _ _ ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
  · exact (inclusionInDoubleDualLi 𝕜 (E := X)).isometry.isUniformInducing.isComplete_range.isClosed
      |>.preimage (dunfordLpCLM f hfp).continuous

/-- Hölder's inequality for the bidual functional of `φ`: its norm is at most `‖T_f‖ ‖φ‖_q`. -/
private theorem norm_dunfordLpCLM_apply_le (f : S → X)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (φ : Lp 𝕜 q μ) :
    ‖dunfordLpCLM f hfp φ‖ ≤ ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) hfp‖ * ‖φ‖ := by
  set T := scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) hfp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x' ↦ ?_
  rw [dunfordLpCLM_apply_eq_lpPairing]
  calc _ ≤ ‖ContinuousLinearMap.mul 𝕜 𝕜‖ * ‖φ‖ * ‖T x'‖ :=
        (ContinuousLinearMap.mul 𝕜 𝕜).norm_lpPairing_apply_apply_le φ (T x')
    _ ≤ 1 * ‖φ‖ * (‖T‖ * ‖x'‖) := by
      gcongr
      exacts [ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜, T.le_opNorm x']
    _ = ‖T‖ * ‖φ‖ * ‖x'‖ := by ring

/-- The Pettis integral `φ ↦ (P)∫ φ • f` as a linear map: the bidual functional of `φ`, pulled back
along the canonical embedding of `X` into its bidual. -/
private def pettisIntegralₗ [CompleteSpace X] (f : S → X) (hf : AEStronglyMeasurable f μ)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (hq : q ≠ ∞) :
    Lp 𝕜 q μ →ₗ[𝕜] X :=
  LinearMap.codRestrictOfInjective (dunfordLpCLM f hfp).toLinearMap
    (NormedSpace.inclusionInDoubleDual 𝕜 X).toLinearMap
    (inclusionInDoubleDualLi 𝕜).injective fun φ ↦
      LinearMap.mem_range.2 (dunfordLpCLM_mem hf hfp hq φ)

private theorem inclusionInDoubleDual_pettisIntegralₗ [CompleteSpace X] {f : S → X}
    (hf : AEStronglyMeasurable f μ) (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    (hq : q ≠ ∞) (φ : Lp 𝕜 q μ) :
    NormedSpace.inclusionInDoubleDual 𝕜 X (pettisIntegralₗ f hf hfp hq φ) =
      dunfordLpCLM f hfp φ :=
  LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ φ

/-- The Pettis integral `φ ↦ (P)∫ φ • f` as a bounded operator from `L^q(μ)` to `X`, for an almost
everywhere strongly measurable `f` all of whose scalar tests `x' ∘ f` lie in `Lᵖ(μ)`, where `p` and
`q < ∞` are conjugate exponents. Its value at `φ` is the unique `x ∈ X` with
`x' x = ∫ s, φ s * x' (f s) ∂μ` for every `x' ∈ X*`
(`TauCeti.strongDual_apply_pettisIntegralCLM`, `TauCeti.pettisIntegralCLM_apply_eq_iff`). -/
def pettisIntegralCLM [CompleteSpace X] (f : S → X) (hf : AEStronglyMeasurable f μ)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (hq : q ≠ ∞) :
    Lp 𝕜 q μ →L[𝕜] X :=
  (pettisIntegralₗ f hf hfp hq).mkContinuous ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) hfp‖
    fun φ ↦ NormedSpace.norm_le_dual_bound 𝕜 _ (by positivity) fun x' ↦ by
      rw [← NormedSpace.dual_def 𝕜 X, inclusionInDoubleDual_pettisIntegralₗ]
      exact ((dunfordLpCLM f hfp φ).le_opNorm x').trans
        (mul_le_mul_of_nonneg_right (norm_dunfordLpCLM_apply_le f hfp φ) (norm_nonneg x'))

variable [CompleteSpace X] {f : S → X} {hf : AEStronglyMeasurable f μ}
  {hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ} {hq : q ≠ ∞}

/-- The scalar pairing of the Pettis integral `(P)∫ φ • f`: its value at `x' ∈ X*` is
`∫ s, φ s * x' (f s) ∂μ`. -/
@[simp]
theorem strongDual_apply_pettisIntegralCLM (φ : Lp 𝕜 q μ) (x' : StrongDual 𝕜 X) :
    x' (pettisIntegralCLM f hf hfp hq φ) = ∫ s, φ s * x' (f s) ∂μ := by
  rw [← dunfordLpCLM_apply f hfp φ x', pettisIntegralCLM, LinearMap.mkContinuous_apply,
    ← inclusionInDoubleDual_pettisIntegralₗ hf hfp hq, NormedSpace.dual_def]

/-- The Pettis integral `(P)∫ φ • f` is the unique vector whose scalar pairings are the integrals
`∫ s, φ s * x' (f s) ∂μ`. -/
theorem pettisIntegralCLM_apply_eq_iff (φ : Lp 𝕜 q μ) (x : X) :
    pettisIntegralCLM f hf hfp hq φ = x ↔
      ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, φ s * x' (f s) ∂μ := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)]
  refine forall_congr' fun x' ↦ ?_
  rw [strongDual_apply_pettisIntegralCLM, eq_comm]

/-- The Pettis integral operator has norm at most the norm of the scalar-evaluation operator
`x' ↦ [x' ∘ f]` from `X*` to `Lᵖ(μ)`. -/
theorem norm_pettisIntegralCLM_le :
    ‖pettisIntegralCLM f hf hfp hq‖ ≤ ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) hfp‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

section Integrand

variable {g : S → X} {hg : AEStronglyMeasurable g μ}
  {hgp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (g s)) p μ}

/-- The Pettis integral operator only depends on the function up to almost-everywhere
equality. -/
theorem pettisIntegralCLM_congr_ae (hfg : f =ᵐ[μ] g) :
    pettisIntegralCLM f hf hfp hq = pettisIntegralCLM g hg hgp hq :=
  ContinuousLinearMap.ext fun φ ↦ (pettisIntegralCLM_apply_eq_iff φ _).2 fun x' ↦ by
    rw [strongDual_apply_pettisIntegralCLM]
    refine integral_congr_ae ?_
    filter_upwards [hfg] with s hs
    rw [hs]

/-- The Pettis integral operator is additive in the function. -/
theorem pettisIntegralCLM_add (hfg : AEStronglyMeasurable (f + g) μ)
    (hfgp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' ((f + g) s)) p μ) :
    pettisIntegralCLM (f + g) hfg hfgp hq =
      pettisIntegralCLM f hf hfp hq + pettisIntegralCLM g hg hgp hq :=
  ContinuousLinearMap.ext fun φ ↦ (pettisIntegralCLM_apply_eq_iff φ _).2 fun x' ↦ by
    have hφf : Integrable (fun s ↦ φ s * x' (f s)) μ := (Lp.memLp φ).integrable_mul (hfp x')
    have hφg : Integrable (fun s ↦ φ s * x' (g s)) μ := (Lp.memLp φ).integrable_mul (hgp x')
    rw [add_apply, map_add, strongDual_apply_pettisIntegralCLM,
      strongDual_apply_pettisIntegralCLM, ← integral_add hφf hφg]
    simp [mul_add]

/-- The Pettis integral operator is homogeneous in the function. -/
theorem pettisIntegralCLM_smul (c : 𝕜) (hcf : AEStronglyMeasurable (c • f) μ)
    (hcfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' ((c • f) s)) p μ) :
    pettisIntegralCLM (c • f) hcf hcfp hq = c • pettisIntegralCLM f hf hfp hq :=
  ContinuousLinearMap.ext fun φ ↦ (pettisIntegralCLM_apply_eq_iff φ _).2 fun x' ↦ by
    rw [smul_apply, map_smul, strongDual_apply_pettisIntegralCLM, smul_eq_mul,
      ← integral_const_mul]
    simp [mul_left_comm]

/-- The Pettis integral operator of the zero function vanishes. -/
@[simp]
theorem pettisIntegralCLM_zero (h0 : AEStronglyMeasurable (0 : S → X) μ)
    (h0p : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' ((0 : S → X) s)) p μ) :
    pettisIntegralCLM (0 : S → X) h0 h0p hq = 0 :=
  ContinuousLinearMap.ext fun φ ↦ (pettisIntegralCLM_apply_eq_iff φ _).2 fun x' ↦ by simp

end Integrand

/-- A bounded operator `T : X → Y` commutes with the Pettis integral: `(P)∫ φ • (T ∘ f)` is
`T ((P)∫ φ • f)`. -/
theorem _root_.ContinuousLinearMap.pettisIntegralCLM_comp_comm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y) (φ : Lp 𝕜 q μ) :
    pettisIntegralCLM (fun s ↦ T (f s)) (T.continuous.comp_aestronglyMeasurable hf)
        (fun y' ↦ hfp (y'.comp T)) hq φ =
      T (pettisIntegralCLM f hf hfp hq φ) := by
  refine (pettisIntegralCLM_apply_eq_iff φ _).2 fun y' ↦ ?_
  rw [← ContinuousLinearMap.comp_apply, strongDual_apply_pettisIntegralCLM]
  simp

/-- When `φ • f` is Bochner integrable, its Pettis integral is its Bochner integral. -/
theorem pettisIntegralCLM_apply_eq_integral [NormedSpace ℝ X] (φ : Lp 𝕜 q μ)
    (hφf : Integrable (fun s ↦ φ s • f s) μ) :
    pettisIntegralCLM f hf hfp hq φ = ∫ s, φ s • f s ∂μ := by
  refine (pettisIntegralCLM_apply_eq_iff φ _).2 fun x' ↦ ?_
  rw [← x'.integral_comp_comm hφf]
  simp

end Operator

variable {f : S → X}

/-- If every scalar test `x' ∘ f` lies in `Lᵖ(μ)` and `φ ∈ L^q(μ)` for the conjugate exponent `q`,
then `φ • f` is weakly integrable, by Hölder's inequality. This is the weak-integrability half of
Pettis integrability of `φ • f`; the representation half is
`TauCeti.exists_forall_strongDual_apply_eq_setIntegral_smul`. -/
theorem weaklyIntegrable_smul_of_memLp [p.HolderConjugate q]
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) {φ : S → 𝕜} (hφ : MemLp φ q μ) :
    WeaklyIntegrable 𝕜 (fun s ↦ φ s • f s) μ :=
  weaklyIntegrable_iff.2 fun x' ↦ by
    simp only [map_smul, smul_eq_mul]
    exact hφ.integrable_mul (hfp x')

variable [CompleteSpace X]

/-- **Pettis integrability against `L^q` multipliers.** Let `f` be almost everywhere strongly
measurable with every scalar test `x' ∘ f` in `Lᵖ(μ)`, for some `1 < p ≤ ∞`, and let `φ ∈ L^q(μ)`
for the conjugate exponent `q`. Then the integral of `φ • f` over every measurable set `A` is
represented by a vector of `X`: some `x ∈ X` satisfies `x' x = ∫ s in A, x' (φ s • f s) ∂μ` for
every `x' ∈ X*`. Together with the weak integrability of `φ • f`
(`TauCeti.weaklyIntegrable_smul_of_memLp`), this says that `φ • f` is Pettis integrable. -/
theorem exists_forall_strongDual_apply_eq_setIntegral_smul [p.HolderConjugate q] (hp : 1 < p)
    (hf : AEStronglyMeasurable f μ) (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    {φ : S → 𝕜} (hφ : MemLp φ q μ) {A : Set S} (hA : MeasurableSet A) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (φ s • f s) ∂μ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  refine ⟨pettisIntegralCLM f hf hfp hq ((hφ.indicator hA.nullMeasurableSet).toLp _), fun x' ↦ ?_⟩
  rw [strongDual_apply_pettisIntegralCLM, ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [(hφ.indicator hA.nullMeasurableSet).coeFn_toLp] with s hs
  rw [hs]
  by_cases hsA : s ∈ A <;> simp [hsA]

/-- If `f` is almost everywhere strongly measurable and all of its scalar tests lie in `Lᵖ(μ)` for
some `1 < p ≤ ∞`, then the integral of `f` over every measurable set `A` of finite measure is
represented by a vector of `X`: some `x ∈ X` satisfies `x' x = ∫ s in A, x' (f s) ∂μ` for every
`x' ∈ X*`. -/
theorem exists_forall_strongDual_apply_eq_setIntegral (hp : 1 < p) (hf : AEStronglyMeasurable f μ)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) {A : Set S}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  refine ⟨pettisIntegralCLM f hf hfp (ENNReal.conjExponent_ne_top hp)
    (indicatorConstLp p.conjExponent hA hμA 1), fun x' ↦ ?_⟩
  rw [strongDual_apply_pettisIntegralCLM]
  simp_rw [← smul_eq_mul (a := indicatorConstLp _ _ _ _ _), integral_indicatorConstLp_one_smul]

end TauCeti
