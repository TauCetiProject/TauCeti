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
most `‖Φ‖`, and so does their pointwise limit `g`. Hence, for σ-finite `μ` and every normed space
`X`, with no Radon–Nikodým condition on `X*`, the integral pairing
`TauCeti.bochnerDualMap 𝕜 X μ p q : L^q(μ; X*) → Lᵖ(μ; X)*` is onto for `1 ≤ p < ∞`.
Since it is isometric, it is a linear isometric equivalence. This is the Bochner-space counterpart
of the constant-fibre case of the duality `ℓᵖ(I; X)* ≃ ℓ^q(I; X*)` given by `lp.strongDualEquiv`.

## Main results

* `TauCeti.exists_bochnerDualMap_eq_of_atoms`: every functional on `Lᵖ(μ; X)` is the integral
  pairing with a density equal on each atom `Aᵢ` to `x ↦ μ(Aᵢ)⁻¹ Φ (1_{Aᵢ} x)`.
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
open scoped ENNReal NNReal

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

/-- **Finitely many atoms.** For finitely many pairwise disjoint atoms `Aᵢ`, `i ∈ F`, of a σ-finite
measure and a functional `Φ` on `Lᵖ(μ; X)`, the function equal on each `Aᵢ` to the functional
`x ↦ μ(Aᵢ)⁻¹ Φ (1_{Aᵢ} x)` and vanishing elsewhere has `L^q` norm at most `‖Φ‖`. -/
private theorem eLpNorm_sum_indicator_le [SigmaFinite μ] (hA : ∀ i, μ.IsAtom (A i))
    (hd : Pairwise (Disjoint on A)) (Φ : StrongDual 𝕜 (Lp X p μ)) (F : Finset ι) :
    eLpNorm (fun x ↦ ∑ i ∈ F, (A i).indicator (fun _ ↦ (μ.real (A i))⁻¹ •
      Φ.comp (indicatorConstLpL 𝕜 p (hA i).measurableSet (hA i).measure_ne_top)) x) q μ ≤
      ENNReal.ofReal ‖Φ‖ := by
  set c : ι → StrongDual 𝕜 X := fun i ↦ (μ.real (A i))⁻¹ •
    Φ.comp (indicatorConstLpL 𝕜 p (hA i).measurableSet (hA i).measure_ne_top)
  set G : Lp (StrongDual 𝕜 X) q μ :=
    ∑ i ∈ F, indicatorConstLp q (hA i).measurableSet (hA i).measure_ne_top (c i)
  have hG : ⇑G =ᵐ[μ] fun x ↦ ∑ i ∈ F, (A i).indicator (fun _ ↦ c i) x :=
    (Lp.coeFn_finsetSum _ _).trans <| (eventuallyEq_sum fun _ _ ↦ indicatorConstLp_coeFn).trans
      (.of_forall fun x ↦ Finset.sum_apply x _ _)
  -- the cut-offs `1_{Aᵢ} f` of `f ∈ Lᵖ(μ; X)`
  set h : Lp X p μ → ι → Lp X p μ := fun f i ↦
    ((Lp.memLp f).indicator (hA i).measurableSet.nullMeasurableSet).toLp ((A i).indicator f)
  -- Integrating against `G` is the functional `f ↦ Φ (∑ i ∈ F, 1_{Aᵢ} f)`.
  have hpair (f : Lp X p μ) : bochnerDualMap 𝕜 X μ p q G f = Φ (∑ i ∈ F, h f i) := by
    rw [_root_.map_sum, _root_.map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bochnerDualMap_apply_of_ae_eq indicatorConstLp_coeFn (ae_eq_refl _),
      Φ.apply_toLp_indicator_eq_setIntegral_of_atom (Lp.memLp f) (hA i).measure_ne_top (hA i),
      ← integral_indicator (hA i).measurableSet]
    congr 1 with x
    by_cases hx : x ∈ A i <;> simp [hx, c]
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
    ← norm_bochnerDualMap (p := p)]
  exact ENNReal.ofReal_le_ofReal hle

/-- **The dual of a Bochner space of an atomic measure**, `1 ≤ p < ∞`. Let `μ` be σ-finite and let
almost every point lie in one of the pairwise disjoint atoms `Aᵢ`. Every continuous linear
functional `Φ` on `Lᵖ(μ; X)` is the integral pairing `f ↦ ∫ ⟨f, g⟩ dμ` with some
`g ∈ L^q(μ; X*)`, `1 / p + 1 / q = 1`, equal on each atom `Aᵢ` to the functional
`x ↦ μ(Aᵢ)⁻¹ Φ (1_{Aᵢ} x)`. No condition on `X` is needed: the density on an atom is a single
functional. Since the pairing is isometric (`TauCeti.norm_bochnerDualMap`), `‖g‖ = ‖Φ‖`. -/
theorem exists_bochnerDualMap_eq_of_atoms [SigmaFinite μ] (hp : p ≠ ∞)
    (hA : ∀ i, μ.IsAtom (A i)) (hd : Pairwise (Disjoint on A)) (hcov : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i)
    (Φ : StrongDual 𝕜 (Lp X p μ)) :
    ∃ g : Lp (StrongDual 𝕜 X) q μ,
      (∀ i, ∀ᵐ x ∂μ.restrict (A i), g x = (μ.real (A i))⁻¹ •
        Φ.comp (indicatorConstLpL 𝕜 p (hA i).measurableSet (hA i).measure_ne_top)) ∧
      bochnerDualMap 𝕜 X μ p q g = Φ := by
  -- Disjoint sets of positive measure for a σ-finite measure are countably many.
  have : Countable ι := Set.countable_univ_iff.1 <|
    (countable_meas_pos_of_disjoint_iUnion (fun i ↦ (hA i).measurableSet) hd).mono
      fun i _ ↦ pos_iff_ne_zero.2 (hA i).measure_ne_zero
  set c : ι → StrongDual 𝕜 X := fun i ↦ (μ.real (A i))⁻¹ •
    Φ.comp (indicatorConstLpL 𝕜 p (hA i).measurableSet (hA i).measure_ne_top)
  set g : S → StrongDual 𝕜 X := fun x ↦ ∑' i, (A i).indicator (fun _ ↦ c i) x
  have hg_eq (i : ι) (x : S) (hx : x ∈ A i) : g x = c i := by
    refine (tsum_eq_single i fun j hj ↦ ?_).trans (indicator_of_mem hx _)
    exact indicator_of_notMem (disjoint_left.1 (hd hj.symm) hx) _
  -- At each point at most one term of the series defining `g` is nonzero.
  have hsum (x : S) : HasSum (fun i ↦ (A i).indicator (fun _ ↦ c i) x) (g x) := by
    by_cases hx : ∃ i, x ∈ A i
    · obtain ⟨i, hi⟩ := hx
      exact (hasSum_single i fun j hj ↦
        indicator_of_notMem (disjoint_left.1 (hd hj.symm) hi) _).summable.hasSum
    · push Not at hx
      simp [g, hx]
  have hg_meas : AEStronglyMeasurable g μ := by
    rw [← restrict_eq_self_of_ae_mem hcov, aestronglyMeasurable_iUnion_iff]
    exact fun i ↦ aestronglyMeasurable_const.congr
      ((ae_restrict_mem (hA i).measurableSet).mono fun x hx ↦ (hg_eq i x hx).symm)
  -- `g` is the pointwise limit of its partial sums over finitely many atoms, of norm `≤ ‖Φ‖`.
  have hg_le : eLpNorm g q μ ≤ ENNReal.ofReal ‖Φ‖ :=
    Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter (Finset ι)))
      (.of_forall (eLpNorm_sum_indicator_le hA hd Φ))
      (fun F ↦ (memLp_finsetSum F fun i _ ↦ memLp_indicator_const q
        (hA i).measurableSet.nullMeasurableSet (c i)
          (.inr (hA i).measure_ne_top)).aestronglyMeasurable)
      hg_meas (.of_forall hsum)
  have hg_mem : MemLp g q μ := hg_le.trans_lt ENNReal.ofReal_lt_top
  -- `Φ f` is the sum over the atoms of `Φ (1_{Aᵢ} f) = ∫_{Aᵢ} g f`.
  have hJ : bochnerDualMap 𝕜 X μ p q (hg_mem.toLp g) = Φ := by
    ext f
    rw [bochnerDualMap_apply_of_ae_eq hg_mem.coeFn_toLp (ae_eq_refl _)]
    have h₁ := Φ.hasSum_setIntegral_of_atoms hp hA (fun i ↦ (hA i).measure_ne_top) hd hcov f
    have h₂ := hasSum_integral_iUnion (fun i ↦ (hA i).measurableSet) hd
      (hg_mem.integrable_apply (Lp.memLp f)).integrableOn
    rw [restrict_eq_self_of_ae_mem hcov] at h₂
    refine h₂.unique (h₁.congr_fun fun i ↦ setIntegral_congr_fun (hA i).measurableSet fun x hx ↦ ?_)
    simp [hg_eq i x hx, c]
  refine ⟨hg_mem.toLp g, fun i ↦ ?_, hJ⟩
  filter_upwards [ae_restrict_of_ae hg_mem.coeFn_toLp, ae_restrict_mem (hA i).measurableSet]
    with x hx hxA
  rw [hx, hg_eq i x hxA]

/-- **The integral pairing of an atomic measure is onto.** For a σ-finite measure `μ` almost all
of whose points lie in pairwise disjoint atoms and `1 ≤ p < ∞`, every continuous linear functional
on `Lᵖ(μ; X)` is the integral pairing with some `g ∈ L^q(μ; X*)`, `1 / p + 1 / q = 1`. -/
theorem bochnerDualMap_surjective_of_atoms [SigmaFinite μ] (hp : p ≠ ∞)
    (hA : ∀ i, μ.IsAtom (A i)) (hd : Pairwise (Disjoint on A)) (hcov : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i) :
    Function.Surjective (bochnerDualMap 𝕜 X μ p q) := fun Φ ↦
  (exists_bochnerDualMap_eq_of_atoms hp hA hd hcov Φ).imp fun _ ↦ And.right

variable (𝕜 X p q) in
/-- **Duality of Bochner spaces of an atomic measure.** For a σ-finite measure `μ` almost all of
whose points lie in pairwise disjoint atoms `Aᵢ` and Hölder conjugate exponents `1 ≤ p < ∞`,
`1 < q ≤ ∞`, the integral pairing is a linear isometric equivalence
`L^q(μ; X*) ≃ₗᵢ (Lᵖ(μ; X))*`. Its inverse sends `Φ` to the density equal on each atom `Aᵢ` to
`x ↦ μ(Aᵢ)⁻¹ Φ (1_{Aᵢ} x)` (`TauCeti.bochnerDualEquivOfAtoms_symm_ae_eq`). -/
noncomputable def bochnerDualEquivOfAtoms [SigmaFinite μ] (hp : p ≠ ∞)
    (hA : ∀ i, μ.IsAtom (A i)) (hd : Pairwise (Disjoint on A)) (hcov : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i) :
    Lp (StrongDual 𝕜 X) q μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp X p μ) :=
  LinearIsometryEquiv.ofSurjective ⟨(bochnerDualMap 𝕜 X μ p q).toLinearMap, norm_bochnerDualMap⟩
    (bochnerDualMap_surjective_of_atoms hp hA hd hcov)

@[simp]
theorem bochnerDualEquivOfAtoms_apply [SigmaFinite μ] (hp : p ≠ ∞) (hA : ∀ i, μ.IsAtom (A i))
    (hd : Pairwise (Disjoint on A)) (hcov : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i) (g : Lp (StrongDual 𝕜 X) q μ) :
    bochnerDualEquivOfAtoms 𝕜 X p q hp hA hd hcov g = bochnerDualMap 𝕜 X μ p q g :=
  (rfl)

/-- The density representing a functional `Φ` on the Bochner space of an atomic measure is, on
each atom `Aᵢ`, the functional `x ↦ μ(Aᵢ)⁻¹ Φ (1_{Aᵢ} x)`. -/
theorem bochnerDualEquivOfAtoms_symm_ae_eq [SigmaFinite μ] (hp : p ≠ ∞)
    (hA : ∀ i, μ.IsAtom (A i)) (hd : Pairwise (Disjoint on A)) (hcov : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i)
    (Φ : StrongDual 𝕜 (Lp X p μ)) (i : ι) :
    ∀ᵐ x ∂μ.restrict (A i), (bochnerDualEquivOfAtoms 𝕜 X p q hp hA hd hcov).symm Φ x =
      (μ.real (A i))⁻¹ •
        Φ.comp (indicatorConstLpL 𝕜 p (hA i).measurableSet (hA i).measure_ne_top) := by
  obtain ⟨g, hg, hgΦ⟩ := exists_bochnerDualMap_eq_of_atoms (q := q) hp hA hd hcov Φ
  rw [(bochnerDualEquivOfAtoms 𝕜 X p q hp hA hd hcov).symm_apply_eq.2 hgΦ.symm]
  exact hg i

end TauCeti
