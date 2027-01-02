/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.OperatorNorm
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Multiplier.Complete
import TauCeti.Analysis.Fourier.Multiplier.Limit
import TauCeti.Analysis.Fourier.Multiplier.SymbolLowerBound
import TauCeti.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The Banach algebra of Fourier multipliers

A bounded operator on Bochner spaces has Fourier symbol `m` if it acts by `m` on the full
inverse Fourier core. Composition acts by pointwise composition of symbols. This only
requires strong measurability on each vector. A bounded operator between the fibres, acting
pointwise, has constant symbol. For a set `M` of symbols, `TauCeti.multiplierOperators p M` is the
set of all bounded operators on `Lᵖ` with symbol in `M`.

For symbols Bochner measurable in operator norm, the operator determines the symbol up to
a single null set, even on nonseparable fibres. The corresponding operators form the closed
subspace `TauCeti.fourierMultiplierSubmodule` and, for endomorphisms, the closed subalgebra
`TauCeti.fourierMultiplierAlgebra`. The symbol map into operator-valued `L∞` is contractive
and multiplicative. At finite exponents it is injective by density of the core. At infinity
these spaces consist of all bounded realizations, with no assertion of uniqueness off the core.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public noncomputable section

open Filter MeasureTheory Topology TauCeti
open scoped ENNReal NNReal FourierTransform

variable {V X Y Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace ContinuousLinearMap

/-- A bounded operator realizes an essentially bounded, vectorwise measurable symbol on
inverse Fourier transforms of integrable frequency data in its domain. -/
structure HasFourierSymbol
    (T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))
    (m : V → X →L[ℂ] Y) : Prop where
  /-- Uniform essential boundedness and strong measurability on each vector. -/
  isFourierSymbol : IsFourierSymbol volume m
  /-- The operator acts by the given symbol on the full inverse Fourier core. -/
  apply_fourierInv : ∀ (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
    (T (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ (a ξ))

variable {T S : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)}
  {m n : V → X →L[ℂ] Y}

/-- Replacing a symbol on a null set preserves its action. -/
theorem HasFourierSymbol.congr (h : T.HasFourierSymbol m) (he : m =ᵐ[volume] n) :
    T.HasFourierSymbol n := by
  refine ⟨h.isFourierSymbol.congr he, fun a ha hap ↦ (h.apply_fourierInv a ha hap).trans ?_⟩
  exact ae_of_all _ (Real.fourierInv_congr_ae (he.mono fun ξ hξ ↦
    congrArg (fun A : X →L[ℂ] Y ↦ A (a ξ)) hξ))

/-- The action of a realization on the classes of inverse Fourier transforms of data in the
inverse Fourier domain. -/
theorem HasFourierSymbol.apply_toLp (h : T.HasFourierSymbol m) (a : fourierInvLpDomain V X p) :
    (T (fourierInvLpDomain.toLp a) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ ((a : V → X) ξ)) := by
  rw [fourierInvLpDomain.toLp_def]
  exact h.apply_fourierInv a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a)

/-- The zero operator realizes the zero symbol. -/
@[simp] theorem hasFourierSymbol_zero :
    (0 : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)).HasFourierSymbol
      (0 : V → X →L[ℂ] Y) := by
  refine ⟨isFourierSymbol_zero, fun a _ hap ↦ ?_⟩
  rw [zero_apply]
  apply (Lp.coeFn_zero _ _ _).trans
  exact ae_of_all _ fun x ↦ by simp [Real.fourierInv_eq]

/-- The identity operator realizes the constant identity symbol. -/
@[simp] theorem hasFourierSymbol_one :
    (1 : Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V)).HasFourierSymbol
      (1 : V → X →L[ℂ] X) :=
  ⟨(1 : X →L[ℂ] X).isFourierSymbol_const volume, fun _ _ hap ↦ hap.coeFn_toLp⟩

/-- Addition of realizations adds their symbols. -/
theorem HasFourierSymbol.add (h : T.HasFourierSymbol m) (k : S.HasFourierSymbol n) :
    (T + S).HasFourierSymbol (m + n) := by
  refine ⟨h.isFourierSymbol.add k.isFourierSymbol, fun a ha hap ↦ ?_⟩
  rw [add_apply]
  refine (Lp.coeFn_add _ _).trans (((h.apply_fourierInv a ha hap).add
    (k.apply_fourierInv a ha hap)).trans ?_)
  rw [← (h.isFourierSymbol.integrable_apply ha).fourierInv_add
    (k.isFourierSymbol.integrable_apply ha)]
  simp only [Pi.add_def, FunLike.coe_add, EventuallyEq.rfl]

/-- A finite sum of realizations realizes the sum of their symbols. -/
theorem _root_.Finset.hasFourierSymbol_sum {ι : Type*} (s : Finset ι)
    {T : ι → Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)}
    {m : ι → V → X →L[ℂ] Y} (h : ∀ i ∈ s, (T i).HasFourierSymbol (m i)) :
    (∑ i ∈ s, T i).HasFourierSymbol (∑ i ∈ s, m i) := by
  have key := Finset.sum_induction (fun i ↦ (T i, m i)) (fun q ↦ q.1.HasFourierSymbol q.2)
    (fun _ _ h h' ↦ h.add h') hasFourierSymbol_zero h
  simpa only [Prod.fst_sum, Prod.snd_sum] using key

/-- Scalar multiplication of realizations scales their symbols. -/
theorem HasFourierSymbol.smul (h : T.HasFourierSymbol m) (c : ℂ) :
    (c • T).HasFourierSymbol (c • m) := by
  refine ⟨h.isFourierSymbol.smul c, fun a ha hap ↦ ?_⟩
  rw [smul_apply]
  refine (Lp.coeFn_smul _ _).trans (((h.apply_fourierInv a ha hap).const_smul c).trans ?_)
  rw [← Real.fourierInv_const_smul]
  simp only [Pi.smul_def, FunLike.coe_smul, EventuallyEq.rfl]

/-- Negating a realization negates its symbol. -/
theorem HasFourierSymbol.neg (h : T.HasFourierSymbol m) : (-T).HasFourierSymbol (-m) := by
  rw [← neg_one_smul ℂ T, ← neg_one_smul ℂ m]
  exact h.smul (-1)

/-- Subtraction of realizations subtracts their symbols. -/
theorem HasFourierSymbol.sub (h : T.HasFourierSymbol m) (k : S.HasFourierSymbol n) :
    (T - S).HasFourierSymbol (m - n) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

/-- Composition of realizations corresponds to composition on each fibre. -/
theorem HasFourierSymbol.comp
    {R : Lp Y p (volume : Measure V) →L[ℂ] Lp Z p (volume : Measure V)}
    {r : V → Y →L[ℂ] Z} (k : R.HasFourierSymbol r) (h : T.HasFourierSymbol m) :
    (R.comp T).HasFourierSymbol (fun ξ ↦ (r ξ).comp (m ξ)) :=
  ⟨k.isFourierSymbol.comp h.isFourierSymbol, fun a ha hap ↦
    R.comp_apply_of_fourier T h.apply_fourierInv k.apply_fourierInv a ha hap
      (h.isFourierSymbol.integrable_apply ha)⟩

/-- The algebra product realizes the pointwise product, in the same order. -/
theorem HasFourierSymbol.mul
    {T S : Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V)}
    {m n : V → X →L[ℂ] X} (h : T.HasFourierSymbol m) (k : S.HasFourierSymbol n) :
    (T * S).HasFourierSymbol (m * n) := by
  simpa only [mul_def, Pi.mul_def] using h.comp k

variable [CompleteSpace X] [CompleteSpace Y]

/-- The pointwise action of a bounded operator `A` between the fibres realizes the constant
symbol `A`. -/
@[simp]
theorem hasFourierSymbol_compLpL (A : X →L[ℂ] Y) :
    (A.compLpL p (volume : Measure V)).HasFourierSymbol fun _ ↦ A := by
  refine ⟨A.isFourierSymbol_const volume, fun a ha hap ↦ ?_⟩
  filter_upwards [A.coeFn_compLpL (hap.toLp (𝓕⁻ a)), hap.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, A.fourierInv_comp ha]

/-- A realization supplies a multiplier bound with its own operator norm. -/
theorem HasFourierSymbol.fourierMultiplierBound (h : T.HasFourierSymbol m) :
    FourierMultiplierBound p m ‖T‖₊ :=
  T.fourierMultiplierBound_of_fourier h.isFourierSymbol h.apply_fourierInv

/-- At finite exponents the operator norm of a realization equals the multiplier norm. -/
theorem HasFourierSymbol.opENorm_eq (h : T.HasFourierSymbol m) (hp : p ≠ ∞) :
    ‖T‖ₑ = fourierMultiplierNorm p m :=
  T.opENorm_eq_fourierMultiplierNorm hp h.isFourierSymbol h.apply_fourierInv

/-- An operator-norm Bochner measurable symbol is bounded almost everywhere by the norm
of its realization, with a single exceptional set for all vectors. -/
theorem HasFourierSymbol.ae_norm_le (h : T.HasFourierSymbol m)
    (hm : AEStronglyMeasurable m volume) : ∀ᵐ ξ, ‖m ξ‖ ≤ ‖T‖ :=
  h.fourierMultiplierBound.ae_norm_le (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hm

/-- The norm of an essentially bounded symbol class is at most the norm of any realization. -/
theorem HasFourierSymbol.norm_le
    {m : Lp (X →L[ℂ] Y) ∞ (volume : Measure V)} (h : T.HasFourierSymbol m) : ‖m‖ ≤ ‖T‖ :=
  Lp.norm_le_of_ae_bound_top (norm_nonneg T) (h.ae_norm_le (Lp.aestronglyMeasurable m))

/-- A realization determines its operator-norm Bochner measurable symbol almost everywhere. -/
theorem HasFourierSymbol.ae_eq (h : T.HasFourierSymbol m) (k : T.HasFourierSymbol n)
    (hm : AEStronglyMeasurable m volume) (hn : AEStronglyMeasurable n volume) :
    m =ᵐ[volume] n := by
  filter_upwards [(h.sub k).ae_norm_le (hm.sub hn)] with ξ hξ
  simpa [sub_eq_zero] using hξ

omit [CompleteSpace Y] in
/-- At finite exponents the symbol determines its realization on the entire space. -/
theorem HasFourierSymbol.unique (h : T.HasFourierSymbol m) (k : S.HasFourierSymbol m)
    (hp : p ≠ ∞) : T = S := by
  apply DFunLike.coe_injective
  refine (fourierInvLpDomain.denseRange_toLp (V := V) (X := X) hp).equalizer
    T.continuous S.continuous ?_
  funext a
  simp only [Function.comp_apply, fourierInvLpDomain.toLp_def]
  exact Lp.ext ((h.apply_fourierInv a (fourierInvLpDomain.integrable a) _).trans
    (k.apply_fourierInv a (fourierInvLpDomain.integrable a) _).symm)

end ContinuousLinearMap

namespace TauCeti

open ContinuousLinearMap

variable (p) in
/-- The bounded operators on `Lᵖ` that realize some symbol in the set `M`. -/
def multiplierOperators (M : Set (V → X →L[ℂ] Y)) :
    Set (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)) :=
  SetRel.preimage {q | q.1.HasFourierSymbol q.2} M

/-- The family of operators realizing symbols in `M`, as a set. -/
theorem multiplierOperators_def (M : Set (V → X →L[ℂ] Y)) :
    multiplierOperators p M = {T | ∃ m ∈ M, T.HasFourierSymbol m} := (rfl)

/-- Membership in the family of operators realizing symbols in `M`. -/
@[simp]
theorem mem_multiplierOperators {M : Set (V → X →L[ℂ] Y)}
    {T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)} :
    T ∈ multiplierOperators p M ↔ ∃ m ∈ M, T.HasFourierSymbol m := (Iff.rfl)

/-- Enlarging the set of symbols enlarges the family of operators. -/
@[gcongr]
theorem multiplierOperators_mono {M N : Set (V → X →L[ℂ] Y)} (h : M ⊆ N) :
    multiplierOperators p M ⊆ multiplierOperators p N :=
  SetRel.preimage_subset_preimage h

variable (V X Y p) in
/-- Operators on Bochner spaces admitting an operator-norm Bochner measurable Fourier symbol.
The norm is inherited from the ambient space of bounded linear maps. -/
def fourierMultiplierSubmodule :
    Submodule ℂ (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)) where
  carrier := {T | ∃ m : Lp (X →L[ℂ] Y) ∞ (volume : Measure V), T.HasFourierSymbol m}
  zero_mem' := ⟨0, hasFourierSymbol_zero.congr (Lp.coeFn_zero _ _ _).symm⟩
  add_mem' := by
    rintro _ _ ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, (hm.add hn).congr (Lp.coeFn_add m n).symm⟩
  smul_mem' := by
    rintro c _ ⟨m, hm⟩
    exact ⟨c • m, (hm.smul c).congr (Lp.coeFn_smul c m).symm⟩

variable {T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)}

/-- Membership is equivalent to realization of an operator-valued `L∞` symbol. -/
theorem mem_fourierMultiplierSubmodule_iff :
    T ∈ fourierMultiplierSubmodule V X Y p ↔
      ∃ m : Lp (X →L[ℂ] Y) ∞ (volume : Measure V), T.HasFourierSymbol m := Iff.rfl

/-- A realization of a Bochner measurable symbol belongs to the multiplier subspace. -/
theorem _root_.ContinuousLinearMap.HasFourierSymbol.mem_fourierMultiplierSubmodule
    {m : V → X →L[ℂ] Y} (h : T.HasFourierSymbol m) (hm : AEStronglyMeasurable m volume) :
    T ∈ fourierMultiplierSubmodule V X Y p := by
  have hm' := h.isFourierSymbol.memLp_top hm
  exact mem_fourierMultiplierSubmodule_iff.mpr ⟨hm'.toLp m, h.congr hm'.coeFn_toLp.symm⟩

/-- Composable multipliers with Bochner measurable symbols have Bochner measurable product. -/
theorem comp_mem_fourierMultiplierSubmodule
    {S : Lp Y p (volume : Measure V) →L[ℂ] Lp Z p (volume : Measure V)}
    (hS : S ∈ fourierMultiplierSubmodule V Y Z p) (hT : T ∈ fourierMultiplierSubmodule V X Y p) :
    S.comp T ∈ fourierMultiplierSubmodule V X Z p := by
  obtain ⟨m, hm⟩ := mem_fourierMultiplierSubmodule_iff.mp hT
  obtain ⟨n, hn⟩ := mem_fourierMultiplierSubmodule_iff.mp hS
  exact (hn.comp hm).mem_fourierMultiplierSubmodule
    ((Lp.memLp n).clm_comp ∞ (Lp.memLp m)).aestronglyMeasurable

variable (V X p) in
/-- The subalgebra of Fourier multipliers with operator-norm Bochner measurable symbols,
with composition as multiplication. -/
def fourierMultiplierAlgebra :
    Subalgebra ℂ (Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V)) :=
  (fourierMultiplierSubmodule V X X p).toSubalgebra
    (mem_fourierMultiplierSubmodule_iff.mpr ⟨1, hasFourierSymbol_one.congr Lp.coeFn_one.symm⟩)
    (fun S T hS hT ↦ by rw [mul_def]; exact comp_mem_fourierMultiplierSubmodule hS hT)

/-- Forgetting multiplication recovers the multiplier subspace. -/
@[simp] theorem fourierMultiplierAlgebra_toSubmodule :
    (fourierMultiplierAlgebra V X p).toSubmodule = fourierMultiplierSubmodule V X X p := (rfl)

/-- An endomorphism belongs to the algebra exactly when it realizes an `L∞` symbol. -/
theorem mem_fourierMultiplierAlgebra_iff
    {S : Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V)} :
    S ∈ fourierMultiplierAlgebra V X p ↔
      ∃ m : Lp (X →L[ℂ] X) ∞ (volume : Measure V), S.HasFourierSymbol m := Iff.rfl

variable [CompleteSpace X] [CompleteSpace Y]

/-- At finite exponents, the realizable symbols are exactly those with
finite multiplier norm. -/
theorem exists_hasFourierSymbol_iff (hp : p ≠ ∞) {m : V → X →L[ℂ] Y} :
    (∃ S : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V),
      S.HasFourierSymbol m) ↔ fourierMultiplierNorm p m ≠ ∞ := by
  rw [fourierMultiplierNorm_ne_top_iff]
  constructor
  · rintro ⟨S, h⟩
    exact ⟨_, h.fourierMultiplierBound⟩
  · rintro ⟨C, h⟩
    obtain ⟨S, _, hS, _⟩ := exists_fourierMultiplier_extension hp
      (fun _ ha _ ↦ h.isFourierSymbol.integrable_apply ha)
      (fun _ ha hap ↦ (h.memLp_and_eLpNorm_le ha hap).2)
    exact ⟨S, h.isFourierSymbol, hS⟩

/-- At finite exponents, a symbol with a Fourier multiplier bound is realized by an operator. -/
theorem FourierMultiplierBound.exists_hasFourierSymbol (hp : p ≠ ∞) {m : V → X →L[ℂ] Y} {C : ℝ≥0}
    (h : FourierMultiplierBound p m C) :
    ∃ S : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V), S.HasFourierSymbol m :=
  (exists_hasFourierSymbol_iff hp).2 (fourierMultiplierNorm_ne_top_iff.2 ⟨C, h⟩)

/-- Operator-norm limits of multipliers with operator-norm Bochner measurable symbols
still admit such symbols. This includes the endpoint exponents one and infinity. -/
theorem isClosed_fourierMultiplierSubmodule :
    IsClosed (fourierMultiplierSubmodule V X Y p :
      Set (Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro F S hF hlim
  choose M hM using fun n ↦ mem_fourierMultiplierSubmodule_iff.mp (hF n)
  -- Differences of realizations control the multiplier-norm Cauchy criterion.
  have hc (ε : ℝ≥0) (hε : 0 < ε) : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      fourierMultiplierNorm p (⇑(M i) - ⇑(M j)) ≤ ε := by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hlim.cauchySeq _ (ENNReal.coe_pos.mpr hε)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have h := (hM i).sub (hM j)
    have hdist := hN i hi j hj
    rw [eDist_eq_eNorm_sub, eNorm_eq_nnNorm] at hdist
    exact h.fourierMultiplierBound.norm_le.trans hdist.le
  obtain ⟨m, hm, hfin, _, hconv⟩ := exists_fourierMultiplierNorm_tendsto_of_cauchy
    (Fact.out : 1 ≤ p) (fun n ↦ Lp.aestronglyMeasurable (M n))
    (fun n ↦ fourierMultiplierNorm_ne_top_iff.mpr ⟨_, (hM n).fourierMultiplierBound⟩) hc
  suffices h : S.HasFourierSymbol m from h.mem_fourierMultiplierSubmodule hm.aestronglyMeasurable
  refine ⟨(fourierMultiplierBound_norm_toNNReal hfin).isFourierSymbol, fun a ha hap ↦ ?_⟩
  obtain ⟨B, hB⟩ := hlim.norm.bddAbove_range
  have hpt := tendsto_fourierInv_clm_apply_of_ae_tendsto
    (fun n ↦ (isFourierSymbol_iff.mp (hM n).isFourierSymbol).2)
    (fun n ↦ ((hM n).ae_norm_le (Lp.aestronglyMeasurable (M n))).mono
      fun _ hξ ↦ hξ.trans (hB (Set.mem_range_self n)))
    (hconv.mono fun ξ hξ x ↦ ((ContinuousLinearMap.apply ℂ Y x).continuous.tendsto _).comp hξ)
    ha
  -- The pointwise limit on the core must agree with the limit in measure.
  have happ := ((ContinuousLinearMap.apply ℂ _ (hap.toLp _)).continuous.tendsto S).comp hlim
  obtain ⟨φ, hφ, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp happ).exists_seq_tendsto_ae
  filter_upwards [hsub, ae_all_iff.mpr fun n ↦ (hM n).apply_fourierInv a ha hap] with x hx he
  exact tendsto_nhds_unique hx (((hpt x).comp hφ.tendsto_atTop).congr
    fun n ↦ (he (φ n)).symm)

/-- The Fourier multiplier algebra is closed for the operator norm. -/
theorem isClosed_fourierMultiplierAlgebra :
    IsClosed (fourierMultiplierAlgebra V X p :
      Set (Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V))) := by
  rw [← Subalgebra.coe_toSubmodule, fourierMultiplierAlgebra_toSubmodule]
  exact isClosed_fourierMultiplierSubmodule

instance : CompleteSpace (fourierMultiplierSubmodule V X Y p) :=
  isClosed_fourierMultiplierSubmodule.completeSpace_coe

instance : CompleteSpace (fourierMultiplierAlgebra V X p) :=
  isClosed_fourierMultiplierAlgebra.completeSpace_coe

namespace fourierMultiplierSubmodule

private theorem eq_of_hasFourierSymbol {m n : Lp (X →L[ℂ] Y) ∞ (volume : Measure V)}
    (hm : T.HasFourierSymbol m) (hn : T.HasFourierSymbol n) : m = n :=
  Lp.ext (hm.ae_eq hn (Lp.aestronglyMeasurable m) (Lp.aestronglyMeasurable n))

private def symbolAux (S : fourierMultiplierSubmodule V X Y p) :
    Lp (X →L[ℂ] Y) ∞ (volume : Measure V) :=
  (mem_fourierMultiplierSubmodule_iff.mp S.property).choose

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem hasFourierSymbol_symbolAux (S : fourierMultiplierSubmodule V X Y p) :
    S.val.HasFourierSymbol (symbolAux S) :=
  (mem_fourierMultiplierSubmodule_iff.mp S.property).choose_spec

/-- The unique symbol class of a Fourier multiplier, as a continuous linear map to `L∞`. -/
def symbol : fourierMultiplierSubmodule V X Y p →L[ℂ] Lp (X →L[ℂ] Y) ∞ (volume : Measure V) := by
  have hf := hasFourierSymbol_symbolAux (V := V) (X := X) (Y := Y) (p := p)
  let L : fourierMultiplierSubmodule V X Y p →ₗ[ℂ] Lp (X →L[ℂ] Y) ∞ (volume : Measure V) :=
    { toFun := symbolAux
      map_add' := fun S T ↦ eq_of_hasFourierSymbol (hf (S + T))
        (((hf S).add (hf T)).congr (Lp.coeFn_add _ _).symm)
      map_smul' := fun c S ↦ eq_of_hasFourierSymbol (hf (c • S))
        (((hf S).smul c).congr (Lp.coeFn_smul _ _).symm) }
  refine ⟨L, AddMonoidHomClass.continuous_of_bound L 1 fun S ↦ ?_⟩
  rw [one_mul, ← Submodule.norm_coe]
  exact (hf S).norm_le

/-- The canonical symbol acts on every input in the Fourier core. -/
theorem hasFourierSymbol_symbol (S : fourierMultiplierSubmodule V X Y p) :
    S.val.HasFourierSymbol (symbol S) := by
  have h : symbol S = symbolAux S := rfl
  rw [h]
  exact hasFourierSymbol_symbolAux S

/-- Identify the canonical symbol by checking the action of a proposed symbol. -/
theorem symbol_eq_iff {S : fourierMultiplierSubmodule V X Y p}
    {m : Lp (X →L[ℂ] Y) ∞ (volume : Measure V)} :
    symbol S = m ↔ S.val.HasFourierSymbol m :=
  ⟨fun h ↦ h ▸ hasFourierSymbol_symbol S, eq_of_hasFourierSymbol (hasFourierSymbol_symbol S)⟩

/-- The essential supremum of the symbol norm is at most the operator norm. -/
theorem norm_symbol_le (S : fourierMultiplierSubmodule V X Y p) : ‖symbol S‖ ≤ ‖S‖ := by
  rw [← Submodule.norm_coe]
  exact (hasFourierSymbol_symbol S).norm_le

/-- At a finite exponent the symbol map to `L∞` is injective. -/
theorem symbol_injective (hp : p ≠ ∞) :
    Function.Injective (symbol (V := V) (X := X) (Y := Y) (p := p)) := by
  intro S T h
  exact Subtype.ext ((symbol_eq_iff.mp h).unique (hasFourierSymbol_symbol T) hp)

/-- At finite exponents the range consists precisely of the essentially bounded classes
of finite multiplier norm. -/
theorem mem_range_symbol_iff (hp : p ≠ ∞) {m : Lp (X →L[ℂ] Y) ∞ (volume : Measure V)} :
    m ∈ Set.range (symbol (p := p)) ↔ fourierMultiplierNorm p m ≠ ∞ := by
  rw [← exists_hasFourierSymbol_iff hp]
  exact ⟨fun ⟨S, h⟩ ↦ ⟨S.val, symbol_eq_iff.mp h⟩, fun ⟨S, h⟩ ↦
    ⟨⟨S, mem_fourierMultiplierSubmodule_iff.mpr ⟨m, h⟩⟩, symbol_eq_iff.mpr h⟩⟩

/-- For finite `p`, the ambient operator norm is the multiplier norm of the symbol. -/
@[simp] theorem fourierMultiplierNorm_symbol (hp : p ≠ ∞)
    (S : fourierMultiplierSubmodule V X Y p) : fourierMultiplierNorm p (symbol S) = ‖S‖ₑ :=
  ((hasFourierSymbol_symbol S).opENorm_eq hp).symm

end fourierMultiplierSubmodule

namespace fourierMultiplierAlgebra

open fourierMultiplierSubmodule

/-- The symbol homomorphism sends composition to multiplication in the algebra of
essentially bounded operator fields. -/
def symbolHom : fourierMultiplierAlgebra V X p →A[ℂ] Lp (X →L[ℂ] X) ∞ (volume : Measure V) where
  -- Submodule.toSubalgebra keeps the same subtype, module structure and topology
  -- definitionally, so the linear map and its continuity proof apply unchanged.
  toAlgHom := AlgHom.ofLinearMap (symbol (V := V) (X := X) (Y := X) (p := p)).toLinearMap
    (symbol_eq_iff.mpr (hasFourierSymbol_one.congr Lp.coeFn_one.symm))
    fun S T ↦ symbol_eq_iff.mpr (((hasFourierSymbol_symbol S).mul
      (hasFourierSymbol_symbol T)).congr (Lp.coeFn_mul _ _).symm)
  cont := symbol.continuous

/-- The symbol homomorphism agrees with the underlying linear symbol map. -/
theorem symbolHom_apply (S : fourierMultiplierAlgebra V X p) :
    symbolHom S = symbol (⟨S.val, mem_fourierMultiplierSubmodule_iff.mpr
      (mem_fourierMultiplierAlgebra_iff.mp S.property)⟩ : fourierMultiplierSubmodule V X X p) :=
  (rfl)

/-- Identify the symbol of an algebra element by its action on the Fourier core. -/
theorem symbolHom_eq_iff {S : fourierMultiplierAlgebra V X p}
    {m : Lp (X →L[ℂ] X) ∞ (volume : Measure V)} :
    symbolHom S = m ↔ S.val.HasFourierSymbol m := by
  rw [symbolHom_apply, symbol_eq_iff]

/-- The symbol homomorphism is contractive, including at the infinite exponent. -/
theorem norm_symbolHom_le (S : fourierMultiplierAlgebra V X p) : ‖symbolHom S‖ ≤ ‖S‖ := by
  -- Both subtype norms are the norm of the same ambient operator.
  rw [symbolHom_apply]
  exact norm_symbol_le _

/-- The symbol homomorphism is faithful at every finite exponent. -/
theorem symbolHom_injective (hp : p ≠ ∞) :
    Function.Injective (symbolHom (V := V) (X := X) (p := p)) := by
  intro S T h
  exact Subtype.ext ((symbolHom_eq_iff.mp h).unique (symbolHom_eq_iff.mp rfl) hp)

/-- At finite exponents the symbol homomorphism has range exactly the classes of finite
multiplier norm. -/
theorem mem_range_symbolHom_iff (hp : p ≠ ∞) {m : Lp (X →L[ℂ] X) ∞ (volume : Measure V)} :
    m ∈ Set.range (symbolHom (p := p)) ↔ fourierMultiplierNorm p m ≠ ∞ := by
  rw [← mem_range_symbol_iff hp]
  simp only [Set.mem_range, symbolHom_eq_iff, symbol_eq_iff, Subtype.exists,
    mem_fourierMultiplierAlgebra_iff, mem_fourierMultiplierSubmodule_iff]

-- Use the inherited seminorm directly to avoid a long instance search for the extended norm.
attribute [local instance high] NNNorm.toENorm SeminormedAddGroup.toNNNorm in
/-- At finite exponents the multiplier norm of an algebra element's symbol is its operator
norm. -/
@[simp] theorem fourierMultiplierNorm_symbolHom (hp : p ≠ ∞)
    (S : fourierMultiplierAlgebra V X p) : fourierMultiplierNorm p (symbolHom S) = ‖S‖ₑ := by
  rw [symbolHom_apply, fourierMultiplierNorm_symbol hp]
  rfl

end fourierMultiplierAlgebra

end TauCeti
