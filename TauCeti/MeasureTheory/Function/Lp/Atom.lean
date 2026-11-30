/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Measure.Atom
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum

/-!
# Bochner spaces over atoms

Let `A` be an atom of a measure `μ` (`MeasureTheory.Measure.IsAtom`): a measurable set of positive
measure whose measurable subsets have measure `0` or `μ A`. This file describes functions and
functionals on the Bochner space `Lᵖ(μ; X)` on and over atoms.

If `μ A < ∞`, every a.e. strongly measurable function is a.e. constant on `A`
(`MeasureTheory.AEStronglyMeasurable.exists_ae_eq_const_restrict_of_atom`), so the part of
`Lᵖ(μ; X)` living on `A` is a copy of `X`. A continuous linear map `T` on `Lᵖ(μ; X)` therefore
acts on functions supported on `A` through the single map `x ↦ T (1_A x)`, whose norm is at most
`‖T‖ μ(A) ^ (1 / p)` (`ContinuousLinearMap.norm_comp_indicatorConstLpL_le`). In integral form,
`T (1_A f) = ∫_A μ(A)⁻¹ T (1_A f(s)) dμ(s)`
(`ContinuousLinearMap.apply_toLp_indicator_eq_setIntegral_of_atom`): for a functional `Φ`,
the density of `Φ` on `A` is the functional `x ↦ μ(A)⁻¹ Φ (1_A x)`. If instead `μ A = ∞`, an `Lᵖ`
function with `p < ∞` vanishes almost everywhere on `A`
(`MeasureTheory.MemLp.ae_eq_zero_restrict_of_measure_eq_top_of_isAtom`).

If almost every point lies in one of countably many pairwise disjoint finite-measure atoms `Aᵢ`
and `p < ∞`, then `f ∈ Lᵖ(μ; X)` is the sum of its cut-offs to the atoms
(`MeasureTheory.MemLp.hasSum_toLp_indicator`), so `T f` is the sum over `i` of these integrals over
`Aᵢ` (`ContinuousLinearMap.hasSum_setIntegral_of_atoms`). For a functional `Φ` and Hölder
conjugate exponents `p` and `q`, the local densities `x ↦ μ(Aᵢ)⁻¹ Φ (1_{Aᵢ} x)` assemble into one
`X*`-valued density `g ∈ L^q(μ; X*)`: over finitely many atoms the integral pairing with the
partial density is the functional `f ↦ Φ (1_{⋃ Aᵢ} f)`, so the partial densities have `L^q` norm at
most `‖Φ‖`, and so does their pointwise limit `g`. Atoms of infinite measure contribute nothing.
The family of atoms may be uncountable, as long as every set of finite measure is covered, up to a
null set, by countably many of them. This holds whenever the atoms cover `S` and generate its
σ-algebra (`MeasureTheory.Measure.exists_countable_subset_biUnion_of_le_generateFrom`). Then each
`f ∈ Lᵖ(μ; X)` lives on countably many atoms, and only countably many densities `cᵢ` are nonzero:
for `p ≠ 1` because the `L^q` bound controls `∑ᵢ ‖cᵢ‖ ^ q μ(Aᵢ)`, and for σ-finite `μ` because
there are only countably many disjoint atoms. Hence, for every normed space `X`, with no
Radon–Nikodým condition on `X*`, the integral pairing
`TauCeti.bochnerDualMap 𝕜 X μ p q : L^q(μ; X*) → Lᵖ(μ; X)*` is onto for `1 < p < ∞` on any such
atomic measure space, and for `p = 1` if `μ` is moreover σ-finite. Since it is isometric, it is a
linear isometric equivalence. This is the Bochner-space counterpart of the constant-fibre case of
the duality `ℓᵖ(I; X)* ≃ ℓ^q(I; X*)` given by `lp.strongDualEquiv`.

## Main results

* `TauCeti.exists_bochnerDualMap_eq_of_atoms`: every functional on `Lᵖ(μ; X)` is the integral
  pairing with a density equal on each finite-measure atom `Aᵢ` to `x ↦ μ(Aᵢ)⁻¹ Φ (1_{Aᵢ} x)`.
* `TauCeti.bochnerDualMap_surjective_of_atoms`: the integral pairing is onto.
* `TauCeti.bochnerDualEquivOfAtoms`: the linear isometric equivalence `L^q(μ; X*) ≃ₗᵢ Lᵖ(μ; X)*`,
  with the density formula `TauCeti.bochnerDualEquivOfAtoms_symm_ae_eq` for its inverse.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I, Springer,
  2016, Proposition 1.3.3 and the discussion of atomic measure spaces preceding it.
* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, errata to *Analysis in Banach Spaces*, Vol. I,
  <https://fa.ewi.tudelft.nl/~neerven/ABS/errata-vol1.pdf>, entry for p. 39, which corrects an
  inequality in the proof there.
-/

public section

noncomputable section

open Filter Function Set MeasureTheory Measure
open scoped ENNReal NNReal Topology

variable {𝕜 S X : Type*} [MeasurableSpace S] {μ : Measure S} [NormedAddCommGroup X] {p : ℝ≥0∞}

namespace MeasureTheory.MemLp

/-- **Infinite atoms carry no `Lᵖ` functions for finite `p`.** A function in `Lᵖ`, `0 < p < ∞`,
vanishes almost everywhere on an atom of infinite measure. -/
theorem ae_eq_zero_restrict_of_measure_eq_top_of_isAtom {f : S → X} (hf : MemLp f p μ)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {A : Set S} (hAinf : μ A = ∞) (hAatom : μ.IsAtom A) :
    f =ᵐ[μ.restrict A] 0 := by
  -- A nonzero `Lᵖ` function on `A` sees a subset of `A` of positive finite measure.
  by_contra hne
  obtain ⟨t, ht, ht0, htfin⟩ :=
    ((hf.restrict A).aefinStronglyMeasurable hp0 hp).exists_measurableSet_measure_pos_lt_top hne
  rw [restrict_apply ht] at ht0 htfin
  exact htfin.ne (((hAatom.measure_eq_zero_or_eq inter_subset_right).resolve_left ht0.ne').trans
    hAinf)

end MeasureTheory.MemLp

namespace ContinuousLinearMap

variable {Y : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **A continuous linear map on `Lᵖ` over a finite atom.** On a finite-measure atom `A`, a
continuous linear map `T` on `Lᵖ(μ; X)` acts on the cut-off `1_A f` of `f ∈ Lᵖ(μ; X)` by
integrating the density `μ(A)⁻¹ T (1_A ·)` against `f` over `A`. -/
theorem apply_toLp_indicator_eq_setIntegral_of_atom [Fact (1 ≤ p)] (T : Lp X p μ →L[𝕜] Y)
    {f : S → X} (hf : MemLp f p μ) {A : Set S} (hAfin : μ A ≠ ∞) (hAatom : μ.IsAtom A) :
    T ((hf.indicator hAatom.measurableSet.nullMeasurableSet).toLp (A.indicator f)) =
      ∫ x in A, (μ.real A)⁻¹ • T.comp (TauCeti.indicatorConstLpL 𝕜 p hAatom.measurableSet hAfin)
        (f x) ∂μ := by
  obtain ⟨c, hc⟩ :=
    hf.aestronglyMeasurable.restrict.exists_ae_eq_const_restrict_of_atom hAfin hAatom
  have hA : μ.real A ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hAatom.measure_ne_zero, hAfin⟩
  rw [hf.toLp_indicator_eq_indicatorConstLp hAatom.measurableSet hAfin hc,
    integral_congr_ae (hc.mono fun x hx ↦ by rw [hx]),
    setIntegral_const, smul_inv_smul₀ hA, comp_apply, TauCeti.indicatorConstLpL_apply]

/-- **A continuous linear map on `Lᵖ` of a purely atomic measure**, `1 ≤ p < ∞`. If almost every
point lies in one of countably many pairwise disjoint finite-measure atoms `Aᵢ`, the value of a
continuous linear map `T` at `f ∈ Lᵖ(μ; X)` is the sum over the atoms of the integrals over `Aᵢ` of
the densities `μ(Aᵢ)⁻¹ T (1_{Aᵢ} ·)` against `f`. -/
theorem hasSum_setIntegral_of_atoms [Fact (1 ≤ p)] (hp : p ≠ ∞) (T : Lp X p μ →L[𝕜] Y)
    {ι : Type*} [Countable ι] {A : ι → Set S} (hA : ∀ i, μ.IsAtom (A i))
    (hAfin : ∀ i, μ (A i) ≠ ∞) (hd : Pairwise (Disjoint on A)) (hcov : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i)
    (f : Lp X p μ) :
    HasSum (fun i ↦ ∫ x in A i, (μ.real (A i))⁻¹ •
      T.comp (TauCeti.indicatorConstLpL 𝕜 p (hA i).measurableSet (hAfin i)) (f x) ∂μ) (T f) := by
  have h := ((Lp.memLp f).hasSum_toLp_indicator hp
    (fun i ↦ (hA i).measurableSet.nullMeasurableSet) hd hcov).mapL T
  rw [Lp.toLp_coeFn] at h
  exact h.congr_fun fun i ↦
    (T.apply_toLp_indicator_eq_setIntegral_of_atom (Lp.memLp f) (hAfin i) (hA i)).symm

end ContinuousLinearMap

namespace TauCeti

variable [RCLike 𝕜] [NormedSpace 𝕜 X] {q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [q.HolderConjugate p] {ι : Type*} {A : ι → Set S}

/-- The density of a functional `Φ` on `Lᵖ(μ; X)` on the atom `Aᵢ`: the functional
`x ↦ μ(Aᵢ)⁻¹ Φ (1_{Aᵢ} x)` if `μ(Aᵢ) < ∞`, and `0` on an atom of infinite measure. -/
private noncomputable def atomDensity (hA : ∀ i, μ.IsAtom (A i))
    (Φ : StrongDual 𝕜 (Lp X p μ)) (i : ι) : StrongDual 𝕜 X :=
  if h : μ (A i) = ∞ then 0 else
    (μ.real (A i))⁻¹ • Φ.comp (indicatorConstLpL 𝕜 p (hA i).measurableSet h)

omit [Fact (1 ≤ q)] [q.HolderConjugate p] in
private theorem memLp_indicator_atomDensity (hA : ∀ i, μ.IsAtom (A i))
    (Φ : StrongDual 𝕜 (Lp X p μ)) (i : ι) :
    MemLp ((A i).indicator fun _ ↦ atomDensity hA Φ i) q μ :=
  memLp_indicator_const q (hA i).measurableSet.nullMeasurableSet _ <|
    (em (μ (A i) = ∞)).imp (fun hi ↦ by simp [atomDensity, hi]) id

/-- Integrating `f ∈ Lᵖ(μ; X)` against the density of `Φ` over the atom `Aᵢ` gives
`Φ (1_{Aᵢ} f)`. On an atom of infinite measure both sides vanish. -/
private theorem setIntegral_atomDensity (hp : p ≠ ∞) (hA : ∀ i, μ.IsAtom (A i))
    (Φ : StrongDual 𝕜 (Lp X p μ)) (f : Lp X p μ) (i : ι) :
    ∫ x in A i, atomDensity hA Φ i (f x) ∂μ =
      Φ (((Lp.memLp f).indicator (hA i).measurableSet.nullMeasurableSet).toLp
        ((A i).indicator f)) := by
  by_cases hi : μ (A i) = ∞
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have h0 : ((Lp.memLp f).indicator (hA i).measurableSet.nullMeasurableSet).toLp
        ((A i).indicator f) = 0 :=
      Lp.eq_zero_iff_ae_eq_zero.2 <| (MemLp.coeFn_toLp _).trans <|
        indicator_ae_eq_zero_of_restrict_ae_eq_zero (hA i).measurableSet <|
          (Lp.memLp f).ae_eq_zero_restrict_of_measure_eq_top_of_isAtom hp0 hp hi (hA i)
    simp [h0, atomDensity, hi]
  · rw [Φ.apply_toLp_indicator_eq_setIntegral_of_atom (Lp.memLp f) hi (hA i)]
    simp [atomDensity, hi]

/-- **Finitely many atoms.** For finitely many pairwise disjoint atoms `Aᵢ`, `i ∈ F`, and a
functional `Φ` on `Lᵖ(μ; X)`, `1 ≤ p < ∞`, the function equal on each `Aᵢ` to the density of `Φ`
on `Aᵢ` and vanishing elsewhere has `L^q` norm at most `‖Φ‖`, provided that `p ≠ 1` or `μ` is
σ-finite. -/
private theorem eLpNorm_sum_indicator_le (hp : p ≠ ∞) (hμ : p ≠ 1 ∨ SigmaFinite μ)
    (hA : ∀ i, μ.IsAtom (A i)) (hd : Pairwise (Disjoint on A)) (Φ : StrongDual 𝕜 (Lp X p μ))
    (F : Finset ι) :
    eLpNorm (fun x ↦ ∑ i ∈ F, (A i).indicator (fun _ ↦ atomDensity hA Φ i) x) q μ ≤
      ENNReal.ofReal ‖Φ‖ := by
  set c : ι → StrongDual 𝕜 X := atomDensity hA Φ
  set G : Lp (StrongDual 𝕜 X) q μ := ∑ i ∈ F, (memLp_indicator_atomDensity hA Φ i).toLp _
  have hG : ⇑G =ᵐ[μ] fun x ↦ ∑ i ∈ F, (A i).indicator (fun _ ↦ c i) x :=
    (Lp.coeFn_finsetSum _ _).trans <| (eventuallyEq_sum fun _ _ ↦ MemLp.coeFn_toLp _).trans
      (.of_forall fun x ↦ Finset.sum_apply x _ _)
  -- the cut-offs `1_{Aᵢ} f` of `f ∈ Lᵖ(μ; X)`
  set h : Lp X p μ → ι → Lp X p μ := fun f i ↦
    ((Lp.memLp f).indicator (hA i).measurableSet.nullMeasurableSet).toLp ((A i).indicator f)
  -- Integrating against `G` is the functional `f ↦ Φ (∑ i ∈ F, 1_{Aᵢ} f)`.
  have hpair (f : Lp X p μ) : bochnerDualMap 𝕜 X μ p q G f = Φ (∑ i ∈ F, h f i) := by
    rw [_root_.map_sum, _root_.map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bochnerDualMap_apply_of_ae_eq (MemLp.coeFn_toLp _) (ae_eq_refl _),
      ← setIntegral_atomDensity hp hA Φ f i, ← integral_indicator (hA i).measurableSet]
    congr 1 with x
    by_cases hx : x ∈ A i <;> simp [hx]
  -- The cut-offs to disjoint sets add up to a function of norm at most `‖f‖`.
  have hnorm (f : Lp X p μ) : ‖∑ i ∈ F, h f i‖ ≤ ‖f‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have hh : ∀ᵐ x ∂μ, ∀ i ∈ F, h f i x = (A i).indicator f x :=
      (eventually_all_finset F).2 fun i _ ↦ MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_finsetSum F (h f), hh] with x hx hhx
    rw [hx, Finset.sum_apply, Finset.sum_congr rfl hhx,
      ← Finset.indicator_biUnion_apply F A (hd.set_pairwise _)]
    exact norm_indicator_le_norm_self _ _
  have hle : ‖bochnerDualMap 𝕜 X μ p q G‖ ≤ ‖Φ‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun f ↦ by
      rw [hpair]
      exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hnorm f) (norm_nonneg Φ))
  -- The pairing is isometric: for `q < ∞` on any measure space, and for σ-finite `μ` at `q = ∞`.
  have hiso : ‖bochnerDualMap 𝕜 X μ p q G‖ = ‖G‖ := by
    rcases hμ with hp1 | _
    · exact norm_bochnerDualMap_of_ne_top ((ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp1) G
    · exact norm_bochnerDualMap G
  rw [← eLpNorm_congr_ae hG, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G), ← Lp.norm_def, ← hiso]
  exact ENNReal.ofReal_le_ofReal hle

include q in
/-- **Only countably many atoms carry a nonzero density.** For a functional `Φ` on `Lᵖ(μ; X)`,
`1 ≤ p < ∞`, the density of `Φ` vanishes on all but countably many of the pairwise disjoint atoms
`Aᵢ`, provided that `p ≠ 1` or `μ` is σ-finite. For `p ≠ 1` the weights `‖cᵢ‖ ^ q μ(Aᵢ)` of the
densities `cᵢ` have all finite sums at most `‖Φ‖ ^ q`; for σ-finite `μ` there are only countably
many disjoint atoms. -/
private theorem countable_atomDensity_ne_zero (hp : p ≠ ∞) (hμ : p ≠ 1 ∨ SigmaFinite μ)
    (hA : ∀ i, μ.IsAtom (A i)) (hd : Pairwise (Disjoint on A)) (Φ : StrongDual 𝕜 (Lp X p μ)) :
    {i | atomDensity hA Φ i ≠ 0}.Countable := by
  rcases hμ with hp1 | _
  · have hq : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp1
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
    have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    set c := atomDensity hA Φ
    have hsum (F : Finset ι) :
        ∑ i ∈ F, ‖c i‖ₑ ^ q.toReal * μ (A i) ≤ ENNReal.ofReal ‖Φ‖ ^ q.toReal := by
      have h := eLpNorm_sum_indicator_le (q := q) hp (.inl hp1) hA hd Φ F
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq (Finset.aestronglyMeasurable_fun_sum F
        fun i _ ↦ aestronglyMeasurable_const.indicator (hA i).measurableSet), one_div,
        ENNReal.rpow_inv_le_iff hr] at h
      refine le_trans (le_of_eq ?_) ((setLIntegral_le_lintegral (⋃ i ∈ F, A i) _).trans h)
      rw [lintegral_biUnion_finset (hd.set_pairwise _) fun i _ ↦ (hA i).measurableSet]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← setLIntegral_const, setLIntegral_congr_fun (hA i).measurableSet fun x hx ↦ ?_]
      rw [Finset.sum_eq_single i
        (fun j _ hj ↦ indicator_of_notMem (disjoint_left.1 (hd hj.symm) hx) _)
        (fun h ↦ (h hi).elim), indicator_of_mem hx]
    have htsum : ∑' i, ‖c i‖ₑ ^ q.toReal * μ (A i) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top)
        (CompleteLattice.summable.tsum_le_of_sum_le hsum)
    refine (Summable.countable_support_ennreal htsum).mono fun i hi ↦ ?_
    have hci : 0 < ‖c i‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_pos.2 (norm_pos_iff.2 hi)
    exact mul_ne_zero (ENNReal.rpow_pos hci (by simp)).ne'
      (hA i).measure_ne_zero
  · exact (countable_meas_pos_of_disjoint_iUnion (fun i ↦ (hA i).measurableSet) hd).mono
      fun i _ ↦ pos_iff_ne_zero.2 (hA i).measure_ne_zero

omit [RCLike 𝕜] [NormedSpace 𝕜 X] [Fact (1 ≤ q)] [q.HolderConjugate p] in
/-- **An `Lᵖ` function lives on countably many atoms.** If every set of finite measure is covered
up to a null set by countably many of the sets `Aᵢ`, then so is the set where a function in `Lᵖ`,
`1 ≤ p < ∞`, does not vanish. -/
private theorem exists_countable_ae_mem_of_ne_zero (hp : p ≠ ∞)
    (hcov : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ J : Set ι, J.Countable ∧
      μ (s \ ⋃ i ∈ J, A i) = 0) (f : Lp X p μ) :
    ∃ J : Set ι, J.Countable ∧ ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ ⋃ i ∈ J, A i := by
  -- `f` vanishes outside a σ-finite set `t`, a countable union of sets of finite measure.
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hf := (Lp.memLp f).aefinStronglyMeasurable hp0 hp
  have := hf.sigmaFinite_restrict
  set t := hf.sigmaFiniteSet
  set s : ℕ → Set S := fun n ↦ spanningSets (μ.restrict t) n ∩ t
  choose J hJ hJ0 using fun n ↦
    hcov (s n) ((measurableSet_spanningSets _ n).inter hf.measurableSet) (by
      rw [← Measure.restrict_apply (measurableSet_spanningSets _ n)]
      exact (measure_spanningSets_lt_top _ n).ne)
  refine ⟨⋃ n, J n, countable_iUnion hJ, ?_⟩
  have h₁ : ∀ᵐ x ∂μ, x ∉ t → f x = 0 :=
    (ae_restrict_iff' hf.measurableSet.compl).1 hf.ae_eq_zero_compl
  have h₂ : ∀ᵐ x ∂μ, ∀ n, x ∈ s n → x ∈ ⋃ i ∈ J n, A i :=
    ae_all_iff.2 fun n ↦ (measure_eq_zero_iff_ae_notMem.1 (hJ0 n)).mono fun x hx hxs ↦
      by_contra fun h ↦ hx ⟨hxs, h⟩
  filter_upwards [h₁, h₂] with x hx₁ hx₂ hfx
  have hxt : x ∈ t := by_contra fun h ↦ hfx (hx₁ h)
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_spanningSets (μ.restrict t)).symm ▸ mem_univ x)
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hx₂ n ⟨hn, hxt⟩)
  exact mem_iUnion₂.2 ⟨i, mem_iUnion.2 ⟨n, hi⟩, hxi⟩

/-- **A density equal to the atomwise densities represents `Φ`.** If every set of finite measure
is covered, up to a null set, by countably many of the pairwise disjoint atoms `Aᵢ`, and
`g ∈ L^q(μ; X*)` equals on each atom `Aᵢ` the density of a functional `Φ` on `Lᵖ(μ; X)`,
`1 ≤ p < ∞`, then the integral pairing with `g` is `Φ`: a function `f ∈ Lᵖ(μ; X)` lives on
countably many atoms `Aᵢ`, so `Φ f` is the sum over those `i` of `Φ (1_{Aᵢ} f) = ∫_{Aᵢ} g f`. -/
private theorem bochnerDualMap_toLp_eq_of_eq_atomDensity (hp : p ≠ ∞) (hA : ∀ i, μ.IsAtom (A i))
    (hd : Pairwise (Disjoint on A))
    (hcov : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ J : Set ι, J.Countable ∧
      μ (s \ ⋃ i ∈ J, A i) = 0) (Φ : StrongDual 𝕜 (Lp X p μ)) {g : S → StrongDual 𝕜 X}
    (hg : MemLp g q μ) (hg_eq : ∀ i, ∀ x ∈ A i, g x = atomDensity hA Φ i) :
    bochnerDualMap 𝕜 X μ p q (hg.toLp g) = Φ := by
  ext f
  rw [bochnerDualMap_apply_of_ae_eq hg.coeFn_toLp (ae_eq_refl _)]
  obtain ⟨J, hJc, hfJ⟩ := exists_countable_ae_mem_of_ne_zero hp hcov f
  have := hJc.to_subtype
  simp only [biUnion_eq_iUnion] at hfJ
  have hdJ : Pairwise (Disjoint on fun i : J ↦ A i) := hd.comp_of_injective Subtype.val_injective
  have hAJ (i : J) : NullMeasurableSet (A i) μ := (hA i).measurableSet.nullMeasurableSet
  have h₀ : HasSum (fun i : J ↦ ((Lp.memLp f).indicator (hAJ i)).toLp ((A i).indicator f)) f := by
    unfold HasSum
    simp only [SummationFilter.unconditional_filter, (Lp.memLp f).sum_toLp_indicator hAJ hdJ]
    refine TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le hp _ (ae_eq_refl _)
      (fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _) ?_
    filter_upwards [hfJ] with x hx
    by_cases hfx : f x = 0
    · rw [hfx]
      exact tendsto_const_nhds.congr fun F ↦ (indicator_apply_eq_zero.2 fun _ ↦ hfx).symm
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hx hfx)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop {i}).mono fun F hF ↦ ?_)
    exact (indicator_of_mem (mem_biUnion (Finset.singleton_subset_iff.1 hF) hi) f).symm
  have h₂ := hasSum_integral_iUnion (fun i : J ↦ (hA i).measurableSet) hdJ
    (hg.integrable_apply (Lp.memLp f)).integrableOn
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero
    (hfJ.mono fun x hx hxJ ↦ by rw [not_imp_comm.1 hx hxJ, map_zero])] at h₂
  refine h₂.unique ((h₀.mapL Φ).congr_fun fun i ↦ ?_)
  exact (setIntegral_congr_fun (hA i).measurableSet fun x hx ↦ by rw [hg_eq i x hx]).trans
    (setIntegral_atomDensity hp hA Φ f i)

/-- **The dual of a Bochner space of an atomic measure**, `1 ≤ p < ∞`. Let `Aᵢ` be pairwise
disjoint atoms such that every set of finite measure is covered, up to a null set, by countably
many of them, and let `p ≠ 1` or `μ` be σ-finite. Every continuous linear functional `Φ` on
`Lᵖ(μ; X)` is the integral pairing `f ↦ ∫ ⟨f, g⟩ dμ` with some `g ∈ L^q(μ; X*)`,
`1 / p + 1 / q = 1`, equal on each finite-measure atom `Aᵢ` to the functional
`x ↦ μ(Aᵢ)⁻¹ Φ (1_{Aᵢ} x)`. Atoms of infinite measure carry no nonzero `Lᵖ` functions
(`MeasureTheory.MemLp.ae_eq_zero_restrict_of_measure_eq_top_of_isAtom`), and there `g` may be
taken to vanish. No condition on `X` is needed: the density on an atom is a single functional.
Since the pairing is isometric (`TauCeti.norm_bochnerDualMap_of_ne_top`,
`TauCeti.norm_bochnerDualMap`), `‖g‖ = ‖Φ‖`.

The covering hypothesis `hcov` holds for a countable family covering almost every point (take all
indices), and for any family, countable or not, that covers `S` and generates its σ-algebra
(`MeasureTheory.Measure.exists_countable_subset_biUnion_of_le_generateFrom`). It cannot be
weakened to covering almost every point by uncountably many atoms: on `[0, 1] × {0, 1}` with
Lebesgue measure on the first copy and counting measure on the second, the pairs
`{(t, 0), (t, 1)}` are disjoint atoms covering the space, but `Lᵖ` contains the diffuse functions
on the first copy. -/
theorem exists_bochnerDualMap_eq_of_atoms (hp : p ≠ ∞) (hμ : p ≠ 1 ∨ SigmaFinite μ)
    (hA : ∀ i, μ.IsAtom (A i)) (hd : Pairwise (Disjoint on A))
    (hcov : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ J : Set ι, J.Countable ∧
      μ (s \ ⋃ i ∈ J, A i) = 0) (Φ : StrongDual 𝕜 (Lp X p μ)) :
    ∃ g : Lp (StrongDual 𝕜 X) q μ,
      (∀ i (hi : μ (A i) ≠ ∞), ∀ᵐ x ∂μ.restrict (A i), g x = (μ.real (A i))⁻¹ •
        Φ.comp (indicatorConstLpL 𝕜 p (hA i).measurableSet hi)) ∧
      bochnerDualMap 𝕜 X μ p q g = Φ := by
  set c : ι → StrongDual 𝕜 X := atomDensity hA Φ
  set g : S → StrongDual 𝕜 X := fun x ↦ ∑' i, (A i).indicator (fun _ ↦ c i) x
  have hg_eq (i : ι) (x : S) (hx : x ∈ A i) : g x = c i := by
    refine (tsum_eq_single i fun j hj ↦ ?_).trans (indicator_of_mem hx _)
    exact indicator_of_notMem (disjoint_left.1 (hd hj.symm) hx) _
  -- Only the countably many atoms `Aᵢ`, `i ∈ J₀`, carry a nonzero density.
  set J₀ : Set ι := {i | c i ≠ 0}
  have := (countable_atomDensity_ne_zero (q := q) hp hμ hA hd Φ).to_subtype
  have hg_zero (x : S) (hx : ∀ i ∈ J₀, x ∉ A i) : g x = 0 := by
    by_cases hx' : ∃ i, x ∈ A i
    · obtain ⟨i, hi⟩ := hx'
      rw [hg_eq i x hi]
      exact not_not.1 fun h ↦ hx i h hi
    · push Not at hx'
      simp [g, hx']
  -- `g` is the pointwise limit of its partial sums over finitely many atoms `Aᵢ`, `i ∈ J₀`.
  set G : Finset J₀ → S → StrongDual 𝕜 X := fun F x ↦
    ∑ i ∈ F.map (Embedding.subtype _), (A i).indicator (fun _ ↦ c i) x
  have hlim (x : S) : Tendsto (G · x) atTop (𝓝 (g x)) := by
    by_cases hx : ∃ i ∈ J₀, x ∈ A i
    · obtain ⟨i, hi, hxi⟩ := hx
      rw [hg_eq i x hxi]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop {⟨i, hi⟩}).mono fun F hF ↦ ?_)
      simp only [G]
      rw [Finset.sum_eq_single i
        (fun j _ hj ↦ indicator_of_notMem (disjoint_left.1 (hd hj.symm) hxi) _)
        (fun h ↦ (h (Finset.mem_map_of_mem _ (hF (Finset.mem_singleton_self _)))).elim),
        indicator_of_mem hxi]
    · push Not at hx
      rw [hg_zero x hx]
      refine tendsto_const_nhds.congr fun F ↦ (Finset.sum_eq_zero fun j hj ↦ ?_).symm
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hj
      exact indicator_of_notMem (hx j j.property) _
  have hG (F : Finset J₀) : AEStronglyMeasurable (G F) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      aestronglyMeasurable_const.indicator (hA i).measurableSet
  have hg_le : eLpNorm g q μ ≤ ENNReal.ofReal ‖Φ‖ :=
    Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun F ↦ eLpNorm_sum_indicator_le hp hμ hA hd Φ _) hG
      (aestronglyMeasurable_of_tendsto_ae atTop hG (.of_forall hlim)) (.of_forall hlim)
  have hg_mem : MemLp g q μ := hg_le.trans_lt ENNReal.ofReal_lt_top
  have hJ := bochnerDualMap_toLp_eq_of_eq_atomDensity hp hA hd hcov Φ hg_mem hg_eq
  refine ⟨hg_mem.toLp g, fun i hi ↦ ?_, hJ⟩
  filter_upwards [ae_restrict_of_ae hg_mem.coeFn_toLp, ae_restrict_mem (hA i).measurableSet]
    with x hx hxA
  rw [hx, hg_eq i x hxA]
  simp [c, atomDensity, hi]

/-- **The integral pairing of an atomic measure is onto.** Let `Aᵢ` be pairwise disjoint atoms such
that every set of finite measure is covered, up to a null set, by countably many of them, let
`1 ≤ p < ∞`, and let `p ≠ 1` or `μ` be σ-finite. Then every continuous linear functional on
`Lᵖ(μ; X)` is the integral pairing with some `g ∈ L^q(μ; X*)`, `1 / p + 1 / q = 1`. -/
theorem bochnerDualMap_surjective_of_atoms (hp : p ≠ ∞) (hμ : p ≠ 1 ∨ SigmaFinite μ)
    (hA : ∀ i, μ.IsAtom (A i)) (hd : Pairwise (Disjoint on A))
    (hcov : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ J : Set ι, J.Countable ∧
      μ (s \ ⋃ i ∈ J, A i) = 0) :
    Function.Surjective (bochnerDualMap 𝕜 X μ p q) := fun Φ ↦
  (exists_bochnerDualMap_eq_of_atoms hp hμ hA hd hcov Φ).imp fun _ ↦ And.right

variable (𝕜 X p q) in
/-- **Duality of Bochner spaces of an atomic measure.** Let `Aᵢ` be pairwise disjoint atoms such
that every set of finite measure is covered, up to a null set, by countably many of them, let
`1 ≤ p < ∞` and `1 < q ≤ ∞` be Hölder conjugate, and let `p ≠ 1` or `μ` be σ-finite. Then the
integral pairing is a linear isometric equivalence `L^q(μ; X*) ≃ₗᵢ (Lᵖ(μ; X))*`. Its inverse sends
`Φ` to the density equal on each finite-measure atom `Aᵢ` to `x ↦ μ(Aᵢ)⁻¹ Φ (1_{Aᵢ} x)`
(`TauCeti.bochnerDualEquivOfAtoms_symm_ae_eq`). -/
noncomputable def bochnerDualEquivOfAtoms (hp : p ≠ ∞) (hμ : p ≠ 1 ∨ SigmaFinite μ)
    (hA : ∀ i, μ.IsAtom (A i)) (hd : Pairwise (Disjoint on A))
    (hcov : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ J : Set ι, J.Countable ∧
      μ (s \ ⋃ i ∈ J, A i) = 0) :
    Lp (StrongDual 𝕜 X) q μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp X p μ) :=
  LinearIsometryEquiv.ofSurjective ⟨(bochnerDualMap 𝕜 X μ p q).toLinearMap, fun g ↦ by
      rcases hμ with hp1 | _
      · exact norm_bochnerDualMap_of_ne_top
          ((ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp1) g
      · exact norm_bochnerDualMap g⟩
    (bochnerDualMap_surjective_of_atoms hp hμ hA hd hcov)

@[simp]
theorem bochnerDualEquivOfAtoms_apply (hp : p ≠ ∞) (hμ : p ≠ 1 ∨ SigmaFinite μ)
    (hA : ∀ i, μ.IsAtom (A i)) (hd : Pairwise (Disjoint on A))
    (hcov : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ J : Set ι, J.Countable ∧
      μ (s \ ⋃ i ∈ J, A i) = 0) (g : Lp (StrongDual 𝕜 X) q μ) :
    bochnerDualEquivOfAtoms 𝕜 X p q hp hμ hA hd hcov g = bochnerDualMap 𝕜 X μ p q g :=
  (rfl)

/-- The density representing a functional `Φ` on the Bochner space of an atomic measure is, on
each finite-measure atom `Aᵢ`, the functional `x ↦ μ(Aᵢ)⁻¹ Φ (1_{Aᵢ} x)`. -/
theorem bochnerDualEquivOfAtoms_symm_ae_eq (hp : p ≠ ∞) (hμ : p ≠ 1 ∨ SigmaFinite μ)
    (hA : ∀ i, μ.IsAtom (A i)) (hd : Pairwise (Disjoint on A))
    (hcov : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ J : Set ι, J.Countable ∧
      μ (s \ ⋃ i ∈ J, A i) = 0) (Φ : StrongDual 𝕜 (Lp X p μ)) (i : ι) (hi : μ (A i) ≠ ∞) :
    ∀ᵐ x ∂μ.restrict (A i), (bochnerDualEquivOfAtoms 𝕜 X p q hp hμ hA hd hcov).symm Φ x =
      (μ.real (A i))⁻¹ • Φ.comp (indicatorConstLpL 𝕜 p (hA i).measurableSet hi) := by
  obtain ⟨g, hg, hgΦ⟩ := exists_bochnerDualMap_eq_of_atoms (q := q) hp hμ hA hd hcov Φ
  rw [(bochnerDualEquivOfAtoms 𝕜 X p q hp hμ hA hd hcov).symm_apply_eq.2 hgΦ.symm]
  exact hg i hi

end TauCeti
