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
public import TauCeti.MeasureTheory.Function.Lp.VanishingOn
public import TauCeti.MeasureTheory.Measure.Atom
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Bochner spaces over atoms

Let `A` be an atom of a measure `μ` (`MeasureTheory.Measure.IsAtom`): a measurable set of positive
measure whose measurable subsets have measure `0` or `μ A`. This file describes functions and
functionals on the Bochner space `Lᵖ(μ; X)` on and over atoms.

If `μ A < ∞`, every a.e. strongly measurable function is a.e. constant on `A`
(`MeasureTheory.AEStronglyMeasurable.exists_ae_eq_const_restrict_of_atom`), so the part of
`Lᵖ(μ; X)` living on `A` is a copy of `X`: its classes are the indicator classes of constants
(`MeasureTheory.Measure.IsAtom.exists_eq_indicatorConstLp`), and for scalar classes they form a
finite-dimensional space (`MeasureTheory.Measure.IsAtom.finiteDimensional_vanishingOn_compl`).
A continuous linear map `T` on
`Lᵖ(μ; X)` therefore acts on functions supported on `A` through the single map `x ↦ T (1_A x)`,
whose norm is at most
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
σ-algebra (`TauCeti.exists_countable_subset_biUnion_of_le_generateFrom`). Then each
`f ∈ Lᵖ(μ; X)` lives on countably many atoms, and only countably many densities `cᵢ` are nonzero:
for `p ≠ 1` because the `L^q` bound controls `∑ᵢ ‖cᵢ‖ ^ q μ(Aᵢ)`, and for σ-finite `μ` because
there are only countably many disjoint atoms. Hence, for every normed space `X`, with no
Radon–Nikodým condition on `X*`, the integral pairing
`TauCeti.bochnerDualMap 𝕜 X μ p q : L^q(μ; X*) → Lᵖ(μ; X)*` is onto for `1 < p < ∞` on any such
atomic measure space, and for `p = 1` if `μ` is moreover σ-finite. Since it is isometric, it is a
linear isometric equivalence. This is the Bochner-space counterpart of the constant-fibre case of
the duality `ℓᵖ(I; X)* ≃ ℓ^q(I; X*)` given by `lp.strongDualEquiv`.

The same local densities represent a functional on the functions that factor through a measurable
map `t` into a finite discrete space, over a finite measure, even though the fibres of `t` need not
be atoms of `μ`: such functions are constant on each fibre. Testing against simple functions of
`t` bounds the `L^q` norm of the assembled density by `‖Φ‖`
(`ContinuousLinearMap.exists_density_comp_of_finite`). This is the finite-algebra step in the
duality of finite coefficient spaces.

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

/-- **Infinite atoms carry no `Lᵖ` functions for finite `p`.** A function in `Lᵖ`, `p < ∞`,
vanishes almost everywhere on an atom of infinite measure. -/
theorem ae_eq_zero_restrict_of_measure_eq_top_of_isAtom {f : S → X} (hf : MemLp f p μ)
    (hp : p ≠ ∞) {A : Set S} (hAinf : μ A = ∞) (hAatom : μ.IsAtom A) :
    f =ᵐ[μ.restrict A] 0 :=
  hf.ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top hp
    hAatom.measurableSet.nullMeasurableSet fun _ htA _ ↦
      (hAatom.measure_eq_zero_or_eq htA).imp_right (·.trans hAinf)

end MeasureTheory.MemLp

namespace MeasureTheory.Measure.IsAtom

/-- **`Lᵖ` classes living on a finite atom are indicator classes.** An `Lᵖ` class that vanishes
almost everywhere off an atom `A` of finite measure is the indicator class of a constant on `A`. -/
theorem exists_eq_indicatorConstLp {A : Set S} (hA : μ.IsAtom A) (hfin : μ A ≠ ∞)
    {f : Lp X p μ} (hf : ∀ᵐ x ∂μ, x ∉ A → f x = 0) :
    ∃ c : X, f = indicatorConstLp p hA.measurableSet.nullMeasurableSet hfin c := by
  obtain ⟨c, hc⟩ :=
    (Lp.aestronglyMeasurable f).restrict.exists_ae_eq_const_restrict_of_atom hfin hA
  refine ⟨c, ?_⟩
  rw [← (Lp.memLp f).toLp_indicator_eq_indicatorConstLp hA.measurableSet hfin hc]
  refine Lp.ext ?_
  filter_upwards [((Lp.memLp f).indicator hA.measurableSet.nullMeasurableSet).coeFn_toLp, hf]
    with x hx hfx
  rw [hx]
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA]
  · rw [indicator_of_notMem hxA, hfx hxA]

/-- **Scalar `Lᵖ` classes living on a finite atom form a finite-dimensional space.** The scalar
`Lᵖ` classes vanishing off an atom `A` of finite measure are the multiples of its indicator. -/
theorem finiteDimensional_vanishingOn_compl [NormedField 𝕜] {A : Set S}
    (hA : μ.IsAtom A) (hfin : μ A ≠ ∞) : FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 p μ Aᶜ) :=
  Submodule.finiteDimensional_of_le
    (S₂ := 𝕜 ∙ indicatorConstLp p hA.measurableSet.nullMeasurableSet hfin (1 : 𝕜)) fun g hg ↦ by
      obtain ⟨c, rfl⟩ := hA.exists_eq_indicatorConstLp hfin (Lp.mem_vanishingOn_iff.1 hg)
      exact Submodule.mem_span_singleton.2
        ⟨c, (TauCeti.indicatorConstLp_eq_smul_one hA.measurableSet hfin c).symm⟩

end MeasureTheory.Measure.IsAtom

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
    (fun i ↦ (hA i).measurableSet.nullMeasurableSet) hd (hcov.mono fun _ hx _ ↦ hx)).mapL T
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
  · have h0 : ((Lp.memLp f).indicator (hA i).measurableSet.nullMeasurableSet).toLp
        ((A i).indicator f) = 0 :=
      Lp.eq_zero_iff_ae_eq_zero.2 <| (MemLp.coeFn_toLp _).trans <|
        indicator_ae_eq_zero_of_restrict_ae_eq_zero (hA i).measurableSet <|
          (Lp.memLp f).ae_eq_zero_restrict_of_measure_eq_top_of_isAtom hp hi (hA i)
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
  rw [← eLpNorm_congr_ae hG, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G), ← Lp.norm_def,
    ← norm_bochnerDualMap_of_ne_one_or_sigmaFinite hμ G]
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
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq (Finset.aestronglyMeasurable_fun_sum F
        fun i _ ↦ aestronglyMeasurable_const.indicator (hA i).measurableSet), one_div,
        ENNReal.rpow_inv_le_iff hr, lintegral_enorm_rpow_sum_indicator_const μ
          (fun i _ ↦ (hA i).measurableSet) (hd.set_pairwise _) c hr] at h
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
  obtain ⟨J, hJc, hfJ⟩ :=
    ((Lp.memLp f).aefinStronglyMeasurable hp).exists_countable_ae_mem_biUnion_of_ne_zero hcov
  have := hJc.to_subtype
  simp only [biUnion_eq_iUnion] at hfJ
  have hdJ : Pairwise (Disjoint on fun i : J ↦ A i) := hd.comp_of_injective Subtype.val_injective
  have hAJ (i : J) : NullMeasurableSet (A i) μ := (hA i).measurableSet.nullMeasurableSet
  have h₀ : HasSum (fun i : J ↦ ((Lp.memLp f).indicator (hAJ i)).toLp ((A i).indicator f)) f := by
    simpa only [Lp.toLp_coeFn] using (Lp.memLp f).hasSum_toLp_indicator hp hAJ hdJ hfJ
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
Since the pairing is isometric (`TauCeti.norm_bochnerDualMap_of_ne_one_or_sigmaFinite`),
`‖g‖ = ‖Φ‖`.

The covering hypothesis `hcov` holds for a countable family covering almost every point (take all
indices), and for any family, countable or not, that covers `S` and generates its σ-algebra
(`TauCeti.exists_countable_subset_biUnion_of_le_generateFrom`). It cannot be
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
  have hg_eq (i : ι) (x : S) (hx : x ∈ A i) : g x = c i :=
    hd.tsum_indicator_apply_of_mem (fun i _ ↦ c i) hx
  -- Only the countably many atoms `Aᵢ`, `i ∈ J₀`, carry a nonzero density.
  set J₀ : Set ι := {i | c i ≠ 0}
  have := (countable_atomDensity_ne_zero (q := q) hp hμ hA hd Φ).to_subtype
  -- `g` is the pointwise limit of its partial sums over finitely many atoms `Aᵢ`, `i ∈ J₀`.
  set G : Finset J₀ → S → StrongDual 𝕜 X := fun F x ↦
    ∑ i ∈ F.map (Embedding.subtype _), (A i).indicator (fun _ ↦ c i) x
  have hlim (x : S) : Tendsto (G · x) atTop (𝓝 (g x)) := by
    have hJ₀ : support (fun j ↦ (A j).indicator (fun _ ↦ c j) x) ⊆ J₀ :=
      fun j hj hcj ↦ hj (by simp [hcj])
    have h := (hasSum_subtype_iff_of_support_subset hJ₀).2
      (hd.hasSum_indicator_apply (fun i _ ↦ c i) x)
    simpa only [HasSum, SummationFilter.unconditional_filter, G, Finset.sum_map,
      Embedding.coe_subtype, comp_apply] using h
  have hG (F : Finset J₀) : AEStronglyMeasurable (G F) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      aestronglyMeasurable_const.indicator (hA i).measurableSet
  have hg_le : eLpNorm g q μ ≤ ENNReal.ofReal ‖Φ‖ :=
    Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun F ↦ eLpNorm_sum_indicator_le hp hμ hA hd Φ _) hG
      (aestronglyMeasurable_of_tendsto_ae atTop hG (.of_forall hlim)) (.of_forall hlim)
  have hg_mem : MemLp g q μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').2
      (hg_le.trans_lt ENNReal.ofReal_lt_top)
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
  LinearIsometryEquiv.ofSurjective ⟨(bochnerDualMap 𝕜 X μ p q).toLinearMap,
      norm_bochnerDualMap_of_ne_one_or_sigmaFinite hμ⟩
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

namespace ContinuousLinearMap

variable [RCLike 𝕜] [NormedSpace 𝕜 X] {q : ℝ≥0∞} [Fact (1 ≤ p)] [q.HolderConjugate p]
  {K : Type*} [Finite K] [MeasurableSpace K] [DiscreteMeasurableSpace K] [IsFiniteMeasure μ]

/-- **Densities on the fibres of a finite partition.** Let `t` be a measurable map from a finite
measure space into a finite discrete space. A functional `Φ` on `Lᵖ(μ; X)` acts on the functions
that factor through `t` as the integral pairing with a density `c ∘ t` of `L^q` norm at most
`‖Φ‖`, `1 / p + 1 / q = 1`. -/
theorem exists_density_comp_of_finite (Φ : StrongDual 𝕜 (Lp X p μ)) {t : S → K}
    (ht : Measurable t) :
    ∃ c : K → StrongDual 𝕜 X,
      (∀ (φ : K → X) (F : Lp X p μ), F =ᵐ[μ] (fun s ↦ φ (t s)) →
        Φ F = ∫ s, c (t s) (φ (t s)) ∂μ) ∧
      eLpNorm (fun s ↦ c (t s)) q μ ≤ ‖Φ‖ₑ := by
  classical
  have := Fintype.ofFinite K
  have hA (k : K) : MeasurableSet (t ⁻¹' {k}) := ht (.of_discrete)
  -- On the fibre over `k` the density is `x ↦ μ(t⁻¹{k})⁻¹ Φ (1_{t⁻¹{k}} x)`, zero on null fibres.
  let c : K → StrongDual 𝕜 X := fun k ↦
    (μ.real (t ⁻¹' {k}))⁻¹ • Φ.comp (TauCeti.indicatorConstLpL 𝕜 p (hA k) (measure_ne_top μ _))
  -- A function of `t` is the sum of its indicator classes on the fibres, where `c` reproduces `Φ`.
  have hrep (φ : K → X) (F : Lp X p μ) (hF : F =ᵐ[μ] fun s ↦ φ (t s)) :
      Φ F = ∫ s, c (t s) (φ (t s)) ∂μ := by
    have hsum :
        F = ∑ k, indicatorConstLp p (hA k).nullMeasurableSet (measure_ne_top μ _) (φ k) := by
      refine Lp.ext ?_
      filter_upwards [hF, Lp.coeFn_fun_finsetSum Finset.univ
          fun k ↦ indicatorConstLp p (hA k).nullMeasurableSet (measure_ne_top μ _) (φ k),
        ae_all_iff.2 fun k ↦ indicatorConstLp_coeFn (p := p) (hs := (hA k).nullMeasurableSet)
          (hμs := measure_ne_top μ _) (c := φ k)] with s h₀ h₁ h₂
      simp only [h₀, h₁, h₂]
      rw [Finset.sum_eq_single (t s) (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp
    rw [← integral_map (f := fun k ↦ c k (φ k)) ht.aemeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable, integral_fintype Integrable.of_finite,
      hsum, _root_.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_measureReal_apply ht (.of_discrete)]
    by_cases h0 : μ (t ⁻¹' {k}) = 0
    · simp [measureReal_def, h0, TauCeti.indicatorConstLp_eq_zero_iff.2 (Or.inl h0)]
    · have h0' : μ.real (t ⁻¹' {k}) ≠ 0 :=
        ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top μ _⟩
      simp [c, smul_smul, mul_inv_cancel₀ h0']
  refine ⟨c, hrep, ?_⟩
  -- Test the density against simple functions of `t`, on the image measure.
  have hc : StronglyMeasurable c := .of_discrete
  rw [← Function.comp_def, ← eLpNorm_map_measure hc.aestronglyMeasurable ht.aemeasurable]
  refine hc.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le
    (p := p) fun g _ ↦ ?_
  have hg : MemLp (fun s ↦ g (t s)) p μ :=
    (memLp_map_measure_iff g.aestronglyMeasurable ht.aemeasurable).1
      (g.memLp_of_isFiniteMeasure _ _)
  rw [integral_map (f := fun k ↦ c k (g k)) ht.aemeasurable
    StronglyMeasurable.of_discrete.aestronglyMeasurable, ← hrep g (hg.toLp _) hg.coeFn_toLp,
    eLpNorm_map_measure g.aestronglyMeasurable ht.aemeasurable]
  exact Φ.le_opENorm_of_le (Lp.eNorm_toLp hg).le

end ContinuousLinearMap
