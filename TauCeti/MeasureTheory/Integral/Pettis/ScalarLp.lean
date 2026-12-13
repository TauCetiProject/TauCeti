/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
public import TauCeti.MeasureTheory.Integral.Pettis.DunfordLp
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Pettis integrals of scalarly `Lᵖ` functions against `L^q` multipliers

Let `X` be a Banach space over `𝕜 = ℝ` or `ℂ`, let `1 < p ≤ ∞` and let `q < ∞` be its conjugate
exponent. If `f : S → X` is almost everywhere strongly measurable and every scalar test
`s ↦ x' (f s)`, `x' ∈ X*`, lies in `Lᵖ(μ)`, then for every scalar `φ ∈ L^q(μ)` the function
`φ • f` is Pettis integrable: for every measurable set `A` its integral over `A` is represented
by a vector of `X`. In particular its Pettis integral over the whole space is the unique `x ∈ X`
with

`x' x = ∫ s, φ s * x' (f s) ∂μ` for every `x' ∈ X*`.

The function `φ • f` need not be Bochner integrable. The vector `x` depends linearly and
boundedly on `φ`, and this file bundles it as the continuous linear operator
`TauCeti.pettisLpCLM f hf hfp hq : Lp 𝕜 q μ →L[𝕜] X`. Its norm is at most the norm of the
scalar-evaluation operator `T_f = TauCeti.scalarEvalLp`, `x' ↦ [x' ∘ f]`.

For every scalar `φ ∈ L^q(μ)`, the function `φ • f` is Pettis integrable
(`TauCeti.pettisIntegrable_smul_of_weak_memLp`). Its scalar tests are integrable by Hölder's
inequality, so it is weakly integrable (`TauCeti.weaklyIntegrable_smul_of_memLp`), and the value
of the operator at `𝟙_A φ ∈ L^q(μ)` represents the integral of `φ • f` over a measurable set `A`.
On a finite measure space the constant `1` lies in `L^q(μ)`, so `f` itself is Pettis integrable
(`TauCeti.pettisIntegrable_of_weak_memLp`).

The hypothesis `q < ∞` cannot be dropped: for `p = 1` the unit vectors `n ↦ eₙ` of `c₀`, on `ℕ`
with counting measure, have integrable scalar tests, but the functional `x' ↦ ∑ₙ x' eₙ` given by
`φ = 1 ∈ L^∞` is the sequence `(1, 1, …)`, which does not lie in `c₀`.

## Main declarations

* `TauCeti.pettisLpCLM`: the operator `φ ↦ (P)∫ φ • f` from `L^q(μ)` to `X`.
* `TauCeti.inclusionInDoubleDual_pettisLpCLM`: its canonical image in the bidual is
  `TauCeti.dunfordLpCLM f hfp φ`.
* `TauCeti.strongDual_apply_pettisLpCLM`: its scalar pairing
  `x' (pettisLpCLM f hf hfp hq φ) = ∫ s, φ s * x' (f s) ∂μ`.
* `TauCeti.pettisLpCLM_apply_eq_iff`: this pairing characterizes its values.
* `TauCeti.strongDual_apply_pettisLpCLM_toLp`: the same pairing at the class of a function `φ`.
* `TauCeti.strongDual_apply_pettisLpCLM_indicatorConstLp`: the scalar pairings of its value at the
  indicator of a set `A` of finite measure are the set integrals `∫ s in A, x' (f s) ∂μ`.
* `TauCeti.strongDual_apply_pettisLpCLM_toLp_indicator`: the scalar pairings of its value at the
  class of `𝟙_A φ`, for `φ ∈ L^q(μ|_A)`, are the set integrals `∫ s in A, x' (φ s • f s) ∂μ`.
* `TauCeti.norm_pettisLpCLM_apply`, `TauCeti.norm_pettisLpCLM_le`: its values have the norms of the
  corresponding bidual functionals, and its norm is at most that of `TauCeti.scalarEvalLp`.
* `TauCeti.pettisLpCLM_congr_ae`, `TauCeti.pettisLpCLM_add`,
  `TauCeti.pettisLpCLM_smul`, `TauCeti.pettisLpCLM_zero`: it is invariant under
  almost-everywhere equality and linear in the function.
* `ContinuousLinearMap.pettisLpCLM_comp_comm`: bounded operators commute with it.
* `TauCeti.pettisLpCLM_apply_eq_integral`: it agrees with the Bochner integral of `φ • f`
  whenever the latter is integrable.
* `TauCeti.pettisIntegrable_smul_of_weak_memLp`: `φ • f` is Pettis integrable for `φ ∈ L^q(μ)`.
* `TauCeti.pettisIntegrable_of_weak_memLp`: on a finite measure space, `f` is Pettis integrable.
* `TauCeti.pettisLpCLM_toLp`, `TauCeti.pettisLpCLM_toLp_indicator`,
  `TauCeti.pettisLpCLM_indicatorConstLp`: its values at the class of `φ`, at the class of `𝟙_A φ`
  and at the indicator of `A` are the Pettis integrals `pettisIntegral 𝕜 μ (φ • f)`,
  `pettisIntegral 𝕜 (μ.restrict A) (φ • f)` and `pettisIntegral 𝕜 (μ.restrict A) f`.

## References

The construction is adapted from the earlier formalization in
[Tau Ceti PR #52818](https://github.com/TauCetiProject/TauCeti/pull/52818), itself based on
PRs #50107 and #51730.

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
  rw [NormedSpace.dual_def, dunfordLpCLM_apply, ← x'.integral_comp_comm hfA]
  simpa only [smul_eq_mul] using
    (integral_indicatorConstLp_one_smul (𝕜 := 𝕜) (p := q)
      (f := fun s ↦ x' (f s)) hA hμA).symm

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
  -- the canonical image of the Banach space `X` is complete, hence closed in the bidual
  have hR : IsClosed (range (inclusionInDoubleDual 𝕜 X)) :=
    (inclusionInDoubleDualLi 𝕜 (E := X)).isometry.isUniformInducing.isComplete_range.isClosed
  refine hR.mem_of_tendsto
    ((dunfordLpCLM f hfp).continuous.tendsto _ |>.comp hlim) (Eventually.of_forall fun n ↦ ?_)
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
  · exact ((inclusionInDoubleDualLi 𝕜 (E := X)).isometry.isUniformInducing.isComplete_range
      |>.isClosed).preimage (dunfordLpCLM f hfp).continuous

/-- The Pettis integral `φ ↦ (P)∫ φ • f` as a bounded operator from `L^q(μ)` to `X`, for an almost
everywhere strongly measurable `f` all of whose scalar tests `x' ∘ f` lie in `Lᵖ(μ)`, where `p` and
`q < ∞` are conjugate exponents. Its value at `φ` is the unique `x ∈ X` with
`x' x = ∫ s, φ s * x' (f s) ∂μ` for every `x' ∈ X*`
(`TauCeti.strongDual_apply_pettisLpCLM`, `TauCeti.pettisLpCLM_apply_eq_iff`). -/
def pettisLpCLM [CompleteSpace X] (f : S → X) (hf : AEStronglyMeasurable f μ)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (hq : q ≠ ∞) :
    Lp 𝕜 q μ →L[𝕜] X :=
  (dunfordLpCLM f hfp).liftDoubleDual (dunfordLpCLM_mem hf hfp hq)

variable [CompleteSpace X] {f : S → X} {hf : AEStronglyMeasurable f μ}
  {hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ} {hq : q ≠ ∞}

/-- The canonical image of the Pettis integral `(P)∫ φ • f` in the bidual is the functional
`x' ↦ ∫ φ * x' ∘ f`. -/
@[simp]
theorem inclusionInDoubleDual_pettisLpCLM (φ : Lp 𝕜 q μ) :
    inclusionInDoubleDual 𝕜 X (pettisLpCLM f hf hfp hq φ) = dunfordLpCLM f hfp φ := by
  rw [pettisLpCLM]
  exact ContinuousLinearMap.inclusionInDoubleDual_liftDoubleDual _ _ φ

/-- The scalar pairing of the Pettis integral `(P)∫ φ • f`: its value at `x' ∈ X*` is
`∫ s, φ s * x' (f s) ∂μ`. -/
@[simp]
theorem strongDual_apply_pettisLpCLM (φ : Lp 𝕜 q μ) (x' : StrongDual 𝕜 X) :
    x' (pettisLpCLM f hf hfp hq φ) = ∫ s, φ s * x' (f s) ∂μ := by
  rw [pettisLpCLM]
  exact strongDual_apply_liftDoubleDual_dunfordLpCLM φ x'

/-- The Pettis integral `(P)∫ φ • f` is the unique vector whose scalar pairings are the integrals
`∫ s, φ s * x' (f s) ∂μ`. -/
theorem pettisLpCLM_apply_eq_iff (φ : Lp 𝕜 q μ) (x : X) :
    pettisLpCLM f hf hfp hq φ = x ↔
      ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, φ s * x' (f s) ∂μ := by
  rw [pettisLpCLM]
  exact liftDoubleDual_dunfordLpCLM_apply_eq_iff φ x

/-- The scalar pairing of the Pettis integral `(P)∫ φ • f` at the class of a function
`φ ∈ L^q(μ)`, computed with `φ` itself. -/
theorem strongDual_apply_pettisLpCLM_toLp {φ : S → 𝕜} (hφ : MemLp φ q μ) (x' : StrongDual 𝕜 X) :
    x' (pettisLpCLM f hf hfp hq (hφ.toLp φ)) = ∫ s, φ s * x' (f s) ∂μ := by
  rw [← dual_def 𝕜 X, inclusionInDoubleDual_pettisLpCLM, dunfordLpCLM_toLp]

/-- The scalar pairings of the value of the Pettis integration operator at the class of `𝟙_A φ`,
for a null-measurable set `A` and `φ ∈ L^q(μ|_A)`, are the set integrals
`∫ s in A, x' (φ s • f s) ∂μ`. -/
theorem strongDual_apply_pettisLpCLM_toLp_indicator {φ : S → 𝕜} {A : Set S}
    (hA : NullMeasurableSet A μ) (hφ : MemLp φ q (μ.restrict A)) (x' : StrongDual 𝕜 X) :
    x' (pettisLpCLM f hf hfp hq (((memLp_indicator_iff_restrict hA).2 hφ).toLp _)) =
      ∫ s in A, x' (φ s • f s) ∂μ := by
  rw [pettisLpCLM]
  exact strongDual_apply_liftDoubleDual_dunfordLpCLM_toLp_indicator hA hφ x'

/-- The scalar pairings of the value of the Pettis integration operator at the indicator of a
measurable set `A` of finite measure are the set integrals `∫ s in A, x' (f s) ∂μ`. -/
theorem strongDual_apply_pettisLpCLM_indicatorConstLp {A : Set S} (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) (x' : StrongDual 𝕜 X) :
    x' (pettisLpCLM f hf hfp hq (indicatorConstLp q hA hμA 1)) = ∫ s in A, x' (f s) ∂μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA
  exact (strongDual_apply_pettisLpCLM_toLp_indicator hA.nullMeasurableSet (memLp_const (1 : 𝕜))
    x').trans (by simp)

/-- The Pettis integral `(P)∫ φ • f` has the norm of the functional `x' ↦ ∫ φ * x' ∘ f`, since the
canonical embedding of `X` into its bidual is isometric. -/
theorem norm_pettisLpCLM_apply (φ : Lp 𝕜 q μ) :
    ‖pettisLpCLM f hf hfp hq φ‖ = ‖dunfordLpCLM f hfp φ‖ := by
  rw [pettisLpCLM]
  exact ContinuousLinearMap.norm_liftDoubleDual_apply _ _ φ

/-- The Pettis integral operator has norm at most the norm of the scalar-evaluation operator
`x' ↦ [x' ∘ f]` from `X*` to `Lᵖ(μ)`. -/
theorem norm_pettisLpCLM_le :
    ‖pettisLpCLM f hf hfp hq‖ ≤ ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) hfp‖ := by
  rw [pettisLpCLM]
  exact norm_liftDoubleDual_dunfordLpCLM_le

section Integrand

variable {g : S → X}

/-- The Pettis integral operator only depends on the function up to almost-everywhere
equality. -/
theorem pettisLpCLM_congr_ae (hfg : f =ᵐ[μ] g) :
    pettisLpCLM f hf hfp hq =
      pettisLpCLM g (hf.congr hfg) (fun x' ↦ (hfp x').ae_eq (hfg.mono fun _ hs ↦ by rw [hs]))
        hq :=
  ContinuousLinearMap.ext fun φ ↦ (pettisLpCLM_apply_eq_iff φ _).2 fun x' ↦ by
    rw [strongDual_apply_pettisLpCLM]
    refine integral_congr_ae ?_
    filter_upwards [hfg] with s hs
    rw [hs]

/-- The Pettis integral operator is additive in the function. -/
theorem pettisLpCLM_add (hg : AEStronglyMeasurable g μ)
    (hgp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (g s)) p μ) :
    pettisLpCLM (p := p) (f + g) (hf.add hg)
        (fun x' ↦ by simp only [Pi.add_apply, map_add]; exact (hfp x').add (hgp x')) hq =
      pettisLpCLM f hf hfp hq + pettisLpCLM g hg hgp hq :=
  ContinuousLinearMap.ext fun φ ↦ (pettisLpCLM_apply_eq_iff φ _).2 fun x' ↦ by
    have hφf : Integrable (fun s ↦ φ s * x' (f s)) μ := (Lp.memLp φ).integrable_mul (hfp x')
    have hφg : Integrable (fun s ↦ φ s * x' (g s)) μ := (Lp.memLp φ).integrable_mul (hgp x')
    rw [add_apply, map_add, strongDual_apply_pettisLpCLM,
      strongDual_apply_pettisLpCLM, ← integral_add hφf hφg]
    simp [mul_add]

/-- The Pettis integral operator is homogeneous in the function. -/
theorem pettisLpCLM_smul (c : 𝕜) :
    pettisLpCLM (p := p) (c • f) (hf.const_smul c)
        (fun x' ↦ by simp only [Pi.smul_apply, map_smul]; exact (hfp x').const_smul c) hq =
      c • pettisLpCLM f hf hfp hq :=
  ContinuousLinearMap.ext fun φ ↦ (pettisLpCLM_apply_eq_iff φ _).2 fun x' ↦ by
    rw [smul_apply, map_smul, strongDual_apply_pettisLpCLM, smul_eq_mul,
      ← integral_const_mul]
    simp [mul_left_comm]

/-- The Pettis integral operator of the zero function vanishes. -/
@[simp]
theorem pettisLpCLM_zero :
    pettisLpCLM (𝕜 := 𝕜) (μ := μ) (p := p) (0 : S → X) aestronglyMeasurable_zero
        (fun x' ↦ by simp only [Pi.zero_apply, map_zero]; exact MemLp.zero') hq = 0 :=
  ContinuousLinearMap.ext fun φ ↦ (pettisLpCLM_apply_eq_iff φ _).2 fun x' ↦ by simp

end Integrand

end Operator

variable {f : S → X} [CompleteSpace X]

/-- **Pettis integrability against `L^q` multipliers.** Let `f` be almost everywhere strongly
measurable with every scalar test `x' ∘ f` in `Lᵖ(μ)`, for some `1 < p ≤ ∞`, and let `φ ∈ L^q(μ)`
for the conjugate exponent `q`. Then `φ • f` is Pettis integrable. The measure is arbitrary, and
`φ • f` need not be Bochner integrable. -/
theorem pettisIntegrable_smul_of_weak_memLp [p.HolderConjugate q] (hp : 1 < p)
    (hf : AEStronglyMeasurable f μ) (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    {φ : S → 𝕜} (hφ : MemLp φ q μ) :
    PettisIntegrable 𝕜 (fun s ↦ φ s • f s) μ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  refine pettisIntegrable_iff.2 ⟨weaklyIntegrable_smul_of_memLp hfp hφ, fun A hA ↦ ?_⟩
  exact ⟨pettisLpCLM f hf hfp hq ((hφ.indicator hA.nullMeasurableSet).toLp _),
    strongDual_apply_pettisLpCLM_toLp_indicator hA.nullMeasurableSet (hφ.restrict A)⟩

/-- **Pettis integrability of scalarly `Lᵖ` functions on a finite measure space.** If `μ` is
finite, `f` is almost everywhere strongly measurable and every scalar test `x' ∘ f` lies in
`Lᵖ(μ)` for some `1 < p ≤ ∞`, then `f` is Pettis integrable. -/
theorem pettisIntegrable_of_weak_memLp [IsFiniteMeasure μ] (hp : 1 < p)
    (hf : AEStronglyMeasurable f μ) (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) :
    PettisIntegrable 𝕜 f μ := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  simpa using pettisIntegrable_smul_of_weak_memLp hp hf hfp
    (memLp_const (1 : 𝕜) : MemLp (fun _ ↦ (1 : 𝕜)) p.conjExponent μ)

/-- The multiplier criterion with the finite conjugate exponent used by the operator API. -/
private theorem pettisIntegrable_smul_of_weak_memLp_of_ne_top [p.HolderConjugate q]
    (hq : q ≠ ∞) (hf : AEStronglyMeasurable f μ)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    {φ : S → 𝕜} (hφ : MemLp φ q μ) : PettisIntegrable 𝕜 (φ • f) μ :=
  pettisIntegrable_smul_of_weak_memLp
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).1 hq.lt_top) hf hfp hφ

section Values

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] {hf : AEStronglyMeasurable f μ}
  {hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ} {hq : q ≠ ∞}

/-- The Pettis integral of `φ • f`, for `φ ∈ L^q(μ)`, is the value of the Pettis integration
operator of `f` at the class of `φ`. -/
theorem pettisLpCLM_toLp {φ : S → 𝕜} (hφ : MemLp φ q μ) :
    pettisLpCLM f hf hfp hq (hφ.toLp φ) = pettisIntegral 𝕜 μ (φ • f) := by
  rw [pettisLpCLM]
  exact liftDoubleDual_dunfordLpCLM_toLp hφ
    (pettisIntegrable_smul_of_weak_memLp_of_ne_top hq hf hfp hφ)

/-- A bounded operator `T : X → Y` commutes with the Pettis integral: `(P)∫ φ • (T ∘ f)` is
`T ((P)∫ φ • f)`. -/
theorem _root_.ContinuousLinearMap.pettisLpCLM_comp_comm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y) (φ : Lp 𝕜 q μ) :
    pettisLpCLM (fun s ↦ T (f s)) (T.continuous.comp_aestronglyMeasurable hf)
        (fun y' ↦ hfp (y'.comp T)) hq φ =
      T (pettisLpCLM f hf hfp hq φ) := by
  have hφ := Lp.memLp φ
  calc _ = pettisIntegral 𝕜 μ (T ∘ (⇑φ • f)) :=
        (congrArg _ (Lp.toLp_coeFn φ hφ).symm).trans <| (pettisLpCLM_toLp hφ).trans <|
          congrArg _ (funext fun s ↦ (map_smul T (φ s) (f s)).symm)
    _ = T (pettisLpCLM f hf hfp hq φ) := by
      rw [T.pettisIntegral_comp_comm (f := ⇑φ • f)
        (pettisIntegrable_smul_of_weak_memLp_of_ne_top hq hf hfp hφ),
        ← pettisLpCLM_toLp (hf := hf) (hfp := hfp) (hq := hq) hφ, Lp.toLp_coeFn]

/-- When `φ • f` is Bochner integrable, its Pettis integral is its Bochner integral. -/
theorem pettisLpCLM_apply_eq_integral [NormedSpace ℝ X] (φ : Lp 𝕜 q μ)
    (hφf : Integrable (fun s ↦ φ s • f s) μ) :
    pettisLpCLM f hf hfp hq φ = ∫ s, φ s • f s ∂μ :=
  (congrArg _ (Lp.toLp_coeFn φ (Lp.memLp φ)).symm).trans
    ((pettisLpCLM_toLp (Lp.memLp φ)).trans hφf.pettisIntegral_eq_integral)

/-- The value of the Pettis integration operator at the class of `𝟙_A φ`, for a null-measurable
set `A` and `φ ∈ L^q(μ|_A)`, is the Pettis integral of `φ • f` over `A`. -/
theorem pettisLpCLM_toLp_indicator {φ : S → 𝕜} {A : Set S} (hA : NullMeasurableSet A μ)
    (hφ : MemLp φ q (μ.restrict A)) :
    pettisLpCLM f hf hfp hq (((memLp_indicator_iff_restrict hA).2 hφ).toLp _) =
      pettisIntegral 𝕜 (μ.restrict A) (φ • f) := by
  rw [pettisLpCLM]
  exact liftDoubleDual_dunfordLpCLM_toLp_indicator hA hφ
    (pettisIntegrable_smul_of_weak_memLp_of_ne_top hq hf.restrict
      (fun x' ↦ (hfp x').restrict A) hφ)

/-- The value of the Pettis integration operator at the indicator of a measurable set `A` of
finite measure is the Pettis integral of `f` over `A`. -/
theorem pettisLpCLM_indicatorConstLp {A : Set S} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    pettisLpCLM f hf hfp hq (indicatorConstLp q hA hμA 1) = pettisIntegral 𝕜 (μ.restrict A) f := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA
  simpa only [indicatorConstLp, ← Pi.one_def, one_smul] using
    pettisLpCLM_toLp_indicator (hf := hf) (hfp := hfp) (hq := hq)
      hA.nullMeasurableSet (memLp_const (1 : 𝕜))

end Values

end TauCeti
