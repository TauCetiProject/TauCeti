/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage.LocallyAnalytic

/-!
# Functions analytic on the polydiscs of a fixed level

For a finite set of variables `ι` and a level `h`, the residue classes `a ∈ (ZMod (pʰ))ᶥ` cut
`ℤ_pᶥ` into the polydiscs `a + pʰℤ_pᶥ`. A function `f : ℤ_pᶥ → E` is *analytic on the polydiscs of
level `h`* (`TauCeti.IsPolydiscAnalytic h f`) when on each of them it is a restricted power series
in the polydisc coordinate, that is, when it is the evaluation of a coefficient vector of the
analytic stage `LA_h(ℤ_pᶥ, E) = TauCeti.MvAnalyticStage p ι h E`.

This is the property of functions, rather than the stage vector representing them, that is needed
to speak of functions on a group which are analytic in a chart `ℤ_pᶥ → G`, such as the matrix
coefficients of a representation. When multiplication by `p` on `E` is injective the representing
vector is unique (`TauCeti.MvAnalyticStage.eval_injective`), but the property makes sense, and is
used, for all coefficients.

The functions analytic at level `h` form a module over every scalar ring acting on `E` compatibly
with `ℤ_p`; they contain the constants; they are analytic at every finer level `k ≥ h`, through the
re-expansion `TauCeti.MvAnalyticStage.transitionLE`; and they are preserved by continuous
`ℤ_p`-linear maps of coefficients, with no boundedness assumption. A function is locally analytic,
that is, it is the evaluation of an element of `TauCeti.MvLocallyAnalytic`, exactly when it is
analytic at some level (`TauCeti.exists_isPolydiscAnalytic_iff`).

## Main definitions

* `TauCeti.IsPolydiscAnalytic h f`: `f` is analytic on the polydiscs of level `h`.

## Main results

* `TauCeti.isPolydiscAnalytic_iff_mem_range`, `TauCeti.isPolydiscAnalytic_coe_iff`: the functions
  analytic at level `h` are the range of the evaluation of the analytic stage.
* `TauCeti.MvAnalyticStage.isPolydiscAnalytic_eval`: evaluations of stage vectors are analytic.
* `TauCeti.IsPolydiscAnalytic.mono`: analyticity at level `h` implies analyticity at every
  finer level.
* `TauCeti.isPolydiscAnalytic_const`: constant functions are analytic at every level.
* `TauCeti.IsPolydiscAnalytic.add`, `TauCeti.IsPolydiscAnalytic.const_smul`,
  `TauCeti.IsPolydiscAnalytic.sum`: closure under the module operations.
* `TauCeti.IsPolydiscAnalytic.continuousLinearMap_comp`: closure under continuous `ℤ_p`-linear
  maps of coefficients.
* `TauCeti.exists_isPolydiscAnalytic_iff`: the functions analytic at some level are the locally
  analytic functions.

## References

* P. Schneider, *p-Adic Lie Groups*, Grundlehren der mathematischen Wissenschaften 344,
  Springer, 2011, §§5–6.
* G. Dospinescu, V. Paškūnas, B. Schraen, *Infinitesimal characters in arithmetic families*,
  arXiv:2012.01041 (2020), §7.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {h : ℕ}
  {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

variable (h) in
/-- A function `f : ℤ_pᶥ → E` is **analytic on the polydiscs of level `h`** when it is the
evaluation of a coefficient vector of the analytic stage `LA_h(ℤ_pᶥ, E)`: on each polydisc
`a + pʰℤ_pᶥ` it is given by a power series `∑ₙ wⁿ • c(a, n)` in the polydisc coordinate
`w = (z - a) / pʰ`, whose coefficients tend to zero. -/
def IsPolydiscAnalytic (f : (ι → ℤ_[p]) → E) : Prop :=
  f ∈ LinearMap.range (FunLike.coeLinearMap ℤ_[p] C(ι → ℤ_[p], E) ∘ₗ
    (MvAnalyticStage.eval (p := p) (ι := ι) (h := h) (E := E) ℤ_[p]).toLinearMap)

variable (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- The functions analytic at level `h` are the range of evaluation of the analytic stage, as an
`S`-submodule of the functions `ℤ_pᶥ → E`, for any choice of the scalar ring `S` of the
evaluation. -/
theorem isPolydiscAnalytic_iff_mem_range {f : (ι → ℤ_[p]) → E} :
    IsPolydiscAnalytic h f ↔ f ∈ LinearMap.range (FunLike.coeLinearMap S C(ι → ℤ_[p], E) ∘ₗ
      (MvAnalyticStage.eval (p := p) (ι := ι) (h := h) (E := E) S).toLinearMap) := by
  simp only [IsPolydiscAnalytic, LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_coe, FunLike.coeLinearMap_apply,
    MvAnalyticStage.eval_eq_eval_padicInt S]

/-- A function is analytic at level `h` exactly when it is the evaluation of a stage vector, for
any choice of the scalar ring `S` of the evaluation. -/
theorem isPolydiscAnalytic_iff {f : (ι → ℤ_[p]) → E} :
    IsPolydiscAnalytic h f ↔ ∃ c : MvAnalyticStage p ι h E, ⇑(MvAnalyticStage.eval S c) = f := by
  simp only [isPolydiscAnalytic_iff_mem_range S, LinearMap.mem_range, LinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_coe, FunLike.coeLinearMap_apply]

/-- A continuous function is analytic at level `h` exactly when it lies in the range of the
evaluation of the analytic stage of level `h`. -/
theorem isPolydiscAnalytic_coe_iff {f : C(ι → ℤ_[p], E)} :
    IsPolydiscAnalytic h ⇑f ↔ f ∈ Set.range (MvAnalyticStage.eval (p := p) (h := h) S) := by
  simp only [isPolydiscAnalytic_iff S, Set.mem_range, DFunLike.coe_fn_eq]

/-- The evaluation of a vector of the analytic stage of level `h` is analytic at level `h`. -/
@[simp]
theorem MvAnalyticStage.isPolydiscAnalytic_eval (c : MvAnalyticStage p ι h E) :
    IsPolydiscAnalytic h ⇑(MvAnalyticStage.eval S c) :=
  (isPolydiscAnalytic_iff S).mpr ⟨c, rfl⟩

namespace IsPolydiscAnalytic

variable {S} {f g : (ι → ℤ_[p]) → E}

/-- A function analytic at level `h` is continuous. -/
theorem continuous (hf : IsPolydiscAnalytic h f) : Continuous f := by
  obtain ⟨c, rfl⟩ := (isPolydiscAnalytic_iff ℤ_[p]).mp hf
  exact (MvAnalyticStage.eval ℤ_[p] c).continuous

/-- **Restriction to smaller polydiscs.** A function analytic on the polydiscs of level `h` is
analytic on the smaller polydiscs of every level `k ≥ h`: re-expand its power series. -/
theorem mono {k : ℕ} (hf : IsPolydiscAnalytic h f) (hhk : h ≤ k) : IsPolydiscAnalytic k f := by
  obtain ⟨c, rfl⟩ := (isPolydiscAnalytic_iff ℤ_[p]).mp hf
  exact (isPolydiscAnalytic_iff ℤ_[p]).mpr ⟨MvAnalyticStage.transitionLE ℤ_[p] hhk c,
    congrArg DFunLike.coe (MvAnalyticStage.eval_transitionLE ℤ_[p] hhk c)⟩

/-- Sums of functions analytic at level `h` are analytic at level `h`. -/
theorem add (hf : IsPolydiscAnalytic h f) (hg : IsPolydiscAnalytic h g) :
    IsPolydiscAnalytic h (f + g) :=
  Submodule.add_mem _ hf hg

/-- Scalar multiples of functions analytic at level `h` are analytic at level `h`. -/
theorem const_smul (hf : IsPolydiscAnalytic h f) (s : S) : IsPolydiscAnalytic h (s • f) :=
  (isPolydiscAnalytic_iff_mem_range S).mpr <|
    Submodule.smul_mem _ s ((isPolydiscAnalytic_iff_mem_range S).mp hf)

/-- Negatives of functions analytic at level `h` are analytic at level `h`. -/
theorem neg (hf : IsPolydiscAnalytic h f) : IsPolydiscAnalytic h (-f) :=
  Submodule.neg_mem _ hf

/-- Differences of functions analytic at level `h` are analytic at level `h`. -/
theorem sub (hf : IsPolydiscAnalytic h f) (hg : IsPolydiscAnalytic h g) :
    IsPolydiscAnalytic h (f - g) :=
  Submodule.sub_mem _ hf hg

/-- **Change of coefficients.** Composing a function analytic at level `h` with a continuous
`ℤ_p`-linear map of coefficients gives a function analytic at level `h`. No bound on the map is
needed: it is applied coefficientwise to a family tending to zero, and commutes with the sums of
the power series by continuity. -/
theorem continuousLinearMap_comp {F : Type*} [NormedAddCommGroup F] [Module ℤ_[p] F]
    [IsBoundedSMul ℤ_[p] F] [IsUltrametricDist F] [CompleteSpace F] (u : E →L[ℤ_[p]] F)
    (hf : IsPolydiscAnalytic h f) : IsPolydiscAnalytic h (u ∘ f) := by
  obtain ⟨c, rfl⟩ := (isPolydiscAnalytic_iff ℤ_[p]).mp hf
  refine (isPolydiscAnalytic_iff ℤ_[p]).mpr
    ⟨ZeroAtInftyContinuousMap.mkOfDiscrete (u ∘ c) ?_, funext fun z ↦ ?_⟩
  · simpa using (u.continuous.tendsto 0).comp c.tendsto_cofinite
  · refine (MvAnalyticStage.hasSum_eval_apply ℤ_[p] _ z).unique ?_
    simpa only [Function.comp_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, map_smul] using
      (MvAnalyticStage.hasSum_eval_apply ℤ_[p] c z).mapL u

end IsPolydiscAnalytic

/-- The zero function is analytic at every level. -/
@[simp]
theorem isPolydiscAnalytic_zero : IsPolydiscAnalytic h (0 : (ι → ℤ_[p]) → E) :=
  Submodule.zero_mem _

/-- Finite sums of functions analytic at level `h` are analytic at level `h`. -/
theorem IsPolydiscAnalytic.sum {κ : Type*} {s : Finset κ} {f : κ → (ι → ℤ_[p]) → E}
    (hf : ∀ i ∈ s, IsPolydiscAnalytic h (f i)) : IsPolydiscAnalytic h (∑ i ∈ s, f i) :=
  Submodule.sum_mem _ hf

/-- **Constant functions are analytic at every level**: on each polydisc the power series is the
constant one. -/
@[simp]
theorem isPolydiscAnalytic_const (e : E) :
    IsPolydiscAnalytic h fun _ : ι → ℤ_[p] ↦ e := by
  classical
  -- The vector with coefficient `e` in degree `0` on every polydisc, and zero otherwise.
  refine (isPolydiscAnalytic_iff ℤ_[p]).mpr
    ⟨ZeroAtInftyContinuousMap.mkOfDiscrete (fun x ↦ if x.2 = 0 then e else 0) ?_,
      funext fun z ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [((Set.toFinite (Set.univ ×ˢ {0} :
      Set ((ι → ZMod (p ^ h)) × (ι → ℕ))))).compl_mem_cofinite] with x hx
    simp_all
  · rw [MvAnalyticStage.eval_apply, tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp

/-- **Locally analytic functions are the functions analytic at some level.** A function on `ℤ_pᶥ`
is the evaluation of an element of `LA(ℤ_pᶥ, E)` exactly when it is analytic on the polydiscs of
some level. -/
theorem exists_isPolydiscAnalytic_iff {f : (ι → ℤ_[p]) → E} :
    (∃ h, IsPolydiscAnalytic h f) ↔
      ∃ g : MvLocallyAnalytic p ι S E, ⇑(MvLocallyAnalytic.eval S g) = f := by
  simp only [isPolydiscAnalytic_iff S]
  constructor
  · rintro ⟨h, c, rfl⟩
    obtain ⟨g, hg⟩ : MvAnalyticStage.eval S c ∈
        Set.range (MvLocallyAnalytic.eval (p := p) (ι := ι) S) := by
      rw [MvLocallyAnalytic.range_eval]
      exact Set.mem_iUnion.mpr ⟨h, c, rfl⟩
    exact ⟨g, by rw [hg]⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨h, c, hc⟩ :=
      Set.mem_iUnion.mp (MvLocallyAnalytic.range_eval (p := p) (ι := ι) (E := E) S ▸
        Set.mem_range_self g)
    exact ⟨h, c, by rw [hc]⟩

end TauCeti
