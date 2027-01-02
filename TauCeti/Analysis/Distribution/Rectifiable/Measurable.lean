/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Sets.VietorisTopology
import TauCeti.Analysis.Distribution.Mass.Measurable
import TauCeti.Analysis.Distribution.Rectifiable.Integer.CompactPatches
import TauCeti.Analysis.Distribution.Rectifiable.Integer.Series
import TauCeti.Analysis.Distribution.Rectifiable.LipschitzPatch
import TauCeti.MeasureTheory.Integral.MeasurablePullback
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.Topology.Compactness.SigmaCompact
import TauCeti.Topology.MetricSpace.Antilipschitz.Measurable

/-!
# Measurability of integrality in families of currents

Let `a ↦ T a` be a family of `k`-currents on an open subset `Ω` of a Euclidean space that is
weakly measurable, that is `a ↦ T a φ` is measurable for every test form `φ`. This file shows that
the parameters `a` for which `T a` is integer-rectifiable, locally integral, or an integral current
form a null-measurable set for every s-finite measure on the parameter space. This allows
Fubini's theorem to be applied to integrality, for instance when a current is sliced successively
by several functions.

An integer-rectifiable current is a limit, in mass on each relatively compact open set, of finite
sums of integer multiples of integrals over bi-Lipschitz images `f(K)` of compact sets
`K ⊆ ℝᵏ` (`Distribution.IsIntegerRectifiable.exists_compact_patches_localMass_sub_lt`), and the
integer-rectifiable currents are closed under such limits
(`Distribution.IsIntegerRectifiable.of_forall_exists_localMass_sub_lt`). The pairs `(K, f)` range
over a Polish space, and the integral over `f(K)` depends measurably on `(K, f)`. So
integer-rectifiability is described by projections along Polish spaces of measurable sets, which are
null-measurable by the measurable projection theorem. No Borel measurability is claimed.

## Main declarations

* `Distribution.nullMeasurableSet_isIntegerRectifiable`,
  `Distribution.nullMeasurableSet_isLocallyIntegral`,
  `Distribution.nullMeasurableSet_isIntegralCurrent`: the parameters at which a weakly measurable
  family of currents is integer-rectifiable, locally integral, or an integral current, form a
  null-measurable set.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.28 (representation of rectifiable currents).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin k)

/-! ### Compact bi-Lipschitz patches -/

/-- The pairs `(K, f)` of a compact set `K ⊆ ℝᵏ` and a Lipschitz map `f` that is bi-Lipschitz
on `K`. -/
private def bilipschitzPatches (V : Type*) [NormedAddCommGroup V] (k : ℕ) :
    Set (Compacts (EuclideanSpace ℝ (Fin k)) × C(EuclideanSpace ℝ (Fin k), V)) :=
  {p | (∃ C : ℝ≥0, LipschitzWith C p.2) ∧
    ∃ L : ℝ≥0, AntilipschitzWith L ((p.1 : Set (EuclideanSpace ℝ (Fin k))).domRestrict p.2)}

/-- The current of integration over the patch `f(K)` with constant integer multiplicity, for the
parameters `(m, K, f)`. It is zero if `f` is not bi-Lipschitz on `K`. -/
private def patchCurrent (Ω : Opens V) (p : ℤ × Compacts D × C(D, V)) :
    𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  open scoped Classical in
  if h : p.2 ∈ bilipschitzPatches V k then
    p.1 • (exists_isIntegerRectifiable_of_bilipschitz (Ω := Ω) h.1.choose_spec
      p.2.1.isCompact.measurableSet h.2.choose_spec).choose
  else 0

private theorem isIntegerRectifiable_patchCurrent (p : ℤ × Compacts D × C(D, V)) :
    IsIntegerRectifiable (patchCurrent Ω p) := by
  rw [patchCurrent]
  split_ifs with h
  · exact (exists_isIntegerRectifiable_of_bilipschitz h.1.choose_spec
      p.2.1.isCompact.measurableSet h.2.choose_spec).choose_spec.1.zsmul _
  · exact isIntegerRectifiable_zero

private theorem patchCurrent_apply {p : ℤ × Compacts D × C(D, V)}
    (h : p.2 ∈ bilipschitzPatches V k) (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    patchCurrent Ω p φ = p.1 * ∫ u in (p.2.1 : Set D),
      φ (p.2.2 u) (fderiv ℝ p.2.2 u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  rw [patchCurrent, dite_eq_left h, FunLike.coe_smul, Pi.smul_apply, zsmul_eq_mul,
    (exists_isIntegerRectifiable_of_bilipschitz h.1.choose_spec
      p.2.1.isCompact.measurableSet h.2.choose_spec).choose_spec.2 φ]

private theorem measurable_patchCurrent_apply [MeasurableSpace (Compacts D)]
    [BorelSpace (Compacts D)] (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    Measurable fun p : ℤ × Compacts D × C(D, V) ↦ patchCurrent Ω p φ := by
  classical
  have h : (fun p : ℤ × Compacts D × C(D, V) ↦ patchCurrent Ω p φ) =
      (Prod.snd ⁻¹' bilipschitzPatches V k).indicator
        fun p : ℤ × Compacts D × C(D, V) ↦ (p.1 : ℝ) *
        ∫ u in (p.2.1 : Set D),
          φ (p.2.2 u) (fderiv ℝ p.2.2 u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
    ext p
    by_cases hp : p.2 ∈ bilipschitzPatches V k
    · rw [indicator_of_mem (mem_preimage.2 hp), patchCurrent_apply hp]
    · rw [indicator_of_notMem (by simpa using hp), patchCurrent, dite_eq_right hp,
        _root_.zero_apply]
  have hm : MeasurableSet (bilipschitzPatches V k) := by
    rw [bilipschitzPatches]
    exact measurableSet_setOfPred_lipschitzWith_and_antilipschitzWith_domRestrict
  rw [h]
  exact (((measurable_of_countable fun m : ℤ ↦ (m : ℝ)).comp measurable_fst).mul
    ((stronglyMeasurable_setIntegral_comp_fderiv volume φ.continuous _).measurable.comp
      measurable_snd)).indicator (hm.preimage measurable_snd)

/-- The approximation of an integer-rectifiable current by compact patches, in terms of
`patchCurrent`. -/
private theorem IsIntegerRectifiable.exists_localMass_sub_sum_patchCurrent_lt
    {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegerRectifiable T) {W : Opens V}
    (hWc : IsCompact (closure (W : Set V))) (hWΩ : closure (W : Set V) ⊆ Ω) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ (N : ℕ) (p : Fin N → ℤ × Compacts D × C(D, V)),
      localMass (T - ∑ i, patchCurrent Ω (p i)) W < ε := by
  obtain ⟨N, m, K, f, S, hf, hi, hS, hlt⟩ :=
    hT.exists_compact_patches_localMass_sub_lt hWc hWΩ hε
  refine ⟨N, fun i ↦ (m i, K i, f i), ?_⟩
  convert hlt using 4
  ext φ
  rw [_root_.sum_apply, hS φ]
  exact Finset.sum_congr rfl fun i _ ↦ patchCurrent_apply ⟨hf i, hi i⟩ φ

/-! ### Null-measurability of integrality -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
  {T : α → 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}

/-- **Integer-rectifiability is null-measurable in families.** The parameters at which a weakly
measurable family of currents is integer-rectifiable form a null-measurable set. -/
theorem nullMeasurableSet_isIntegerRectifiable (hT : ∀ φ, Measurable fun a ↦ T a φ) :
    NullMeasurableSet {a | IsIntegerRectifiable (T a)} μ := by
  borelize (Compacts D)
  -- In steps, since instance search does not find the last of these instances directly.
  have : StandardBorelSpace (Compacts D) := inferInstance
  have : StandardBorelSpace C(D, V) := inferInstance
  have : StandardBorelSpace (ℤ × Compacts D × C(D, V)) := inferInstance
  have (N : ℕ) : StandardBorelSpace (Fin N → ℤ × Compacts D × C(D, V)) := inferInstance
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  obtain ⟨W, hWc, -, hWΩ, hWU⟩ := Ω.exists_isCompact_closure_subset_succ_forall_exists_le
  let A (j i N : ℕ) : Set ((Fin N → ℤ × Compacts D × C(D, V)) × α) :=
    {q | localMass (T q.2 - ∑ l, patchCurrent Ω (q.1 l)) (W j) < (i : ℝ≥0∞)⁻¹}
  have hA (j i N : ℕ) : MeasurableSet (A j i N) := by
    refine measurable_localMass (T := fun q : (Fin N → ℤ × Compacts D × C(D, V)) × α ↦
      T q.2 - ∑ l, patchCurrent Ω (q.1 l)) (fun φ ↦ ?_) (W j) measurableSet_Iio
    simp only [_root_.sub_apply, _root_.sum_apply]
    exact ((hT φ).comp measurable_snd).sub (Finset.measurable_sum _ fun l _ ↦
      (measurable_patchCurrent_apply φ).comp ((measurable_pi_apply l).comp measurable_fst))
  have heq : {a | IsIntegerRectifiable (T a)} = ⋂ (j : ℕ) (i : ℕ), ⋃ N, Prod.snd '' A j i N := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_image, Prod.exists, exists_eq_right, A]
    refine ⟨fun h j i ↦ h.exists_localMass_sub_sum_patchCurrent_lt (hWc j) (hWΩ j) (by simp),
      fun h ↦ .of_forall_exists_localMass_sub_lt fun U hUc hUΩ ε hε ↦ ?_⟩
    obtain ⟨j, hj⟩ := hWU U hUc hUΩ
    obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hε
    obtain ⟨N, p, hp⟩ := h j i
    exact ⟨_, mem_integerRectifiableCurrents.1 (sum_mem fun l _ ↦
      mem_integerRectifiableCurrents.2 (isIntegerRectifiable_patchCurrent (p l))),
      ((localMass_mono (SetLike.coe_subset_coe.2 hj)).trans_lt hp).trans hi⟩
  rw [heq]
  exact .iInter fun j ↦ .iInter fun i ↦ .iUnion fun N ↦ (hA j i N).nullMeasurableSet_image_snd

/-- **Local integrality is null-measurable in families.** The parameters at which a weakly
measurable family of currents is locally integral form a null-measurable set. -/
theorem nullMeasurableSet_isLocallyIntegral (hT : ∀ φ, Measurable fun a ↦ T a φ) :
    NullMeasurableSet {a | IsLocallyIntegral (T a)} μ := by
  cases k with
  | zero => simpa only [isLocallyIntegral_finZero_iff] using
      nullMeasurableSet_isIntegerRectifiable hT
  | succ k =>
    simp only [isLocallyIntegral_succ_iff, ofPred_and]
    exact (nullMeasurableSet_isIntegerRectifiable hT).inter
      (nullMeasurableSet_isIntegerRectifiable fun φ ↦ hT (extDerivCLM φ))

/-- **Integrality is null-measurable in families.** The parameters at which a weakly measurable
family of currents is an integral current form a null-measurable set. -/
theorem nullMeasurableSet_isIntegralCurrent (hT : ∀ φ, Measurable fun a ↦ T a φ) :
    NullMeasurableSet {a | IsIntegralCurrent (T a)} μ := by
  simp only [isIntegralCurrent_iff, ofPred_and]
  exact (nullMeasurableSet_isLocallyIntegral hT).inter (measurableSet_isNormal hT).nullMeasurableSet

end Distribution
