/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Filling.Checks
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.AlgebraicTopology.Singular.Lipschitz.Volume.Checks
import TauCeti.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The filling volume of a pair of points

Two points `y₀`, `y₁` of an extended metric space `Y` give the Lipschitz zero-cycle
`⟨y₁⟩ - ⟨y₀⟩`. Every Lipschitz one-chain `β` with `∂β = ⟨y₁⟩ - ⟨y₀⟩` has mass at least
`edist y₀ y₁`, so the filling volume of `⟨y₁⟩ - ⟨y₀⟩` is at least the distance
(`TauCeti.TopCat.edist_le_lipschitzChainFillingVolume_lipschitzPointChain_sub`). In a real
normed space the affine segment from `y₀` to `y₁` (`TauCeti.TopCat.lipschitzSegmentChain`) is a
filling of mass `edist y₀ y₁`, so the filling volume is the distance
(`TauCeti.TopCat.lipschitzChainFillingVolume_lipschitzPointChain_sub`).

**Lower bound.** Let `f : Y → ℝ` be `1`-Lipschitz and `β = ∑ₖ cₖ σₖ` a filling. For a real `t`
put `gₜ y = 1` if `t < f y` and `gₜ y = 0` otherwise. Evaluating `gₜ` on the zero-chain
`∂β = ∑ₖ cₖ (⟨σₖ(e₁)⟩ - ⟨σₖ(e₀)⟩)` gives

`∑ₖ cₖ (gₜ(σₖ(e₁)) - gₜ(σₖ(e₀))) = gₜ(y₁) - gₜ(y₀)`,

which is `1` for `f y₀ ≤ t < f y₁`. When `gₜ(σₖ(e₁)) ≠ gₜ(σₖ(e₀))`, the value `t` lies between
the values of `f ∘ σₖ` at the two vertices, so the connected simplex has a point with
`f ∘ σₖ = t`. Hence
`1 ≤ ∑ₖ |cₖ| #(f ∘ σₖ)⁻¹(t)` for these `t`. Integrating over `t` against `μHE[1]`, which is
Lebesgue measure on `ℝ`, and using that the `1`-Lipschitz map `f` does not increase the volume
of a simplex counted with multiplicity (`LipschitzWith.lintegral_toENNReal_encard_fiber_comp_le`)
gives `f y₁ - f y₀ ≤ mass β` (`LipschitzWith.ofReal_sub_le_lipschitzSingularChainMass`). The
function `f y = min (edist y y₀) R`, for real `R`, then gives `edist y₀ y₁ ≤ mass β`.

This is the check `FV₁(⟨y₁⟩ - ⟨y₀⟩) = |y₁ - y₀|` of Leuzinger and Young's filling volume,
with the projection onto the line through `y₀` and `y₁` replaced by the distance from `y₀`, so
that the lower bound holds in every extended metric space.

## Main results

* `LipschitzWith.ofReal_sub_le_lipschitzSingularChainMass`: a `1`-Lipschitz function `f`
  bounds the mass of a filling of `⟨y₁⟩ - ⟨y₀⟩` below by `f y₁ - f y₀`.
* `TauCeti.TopCat.edist_le_lipschitzSingularChainMass`,
  `TauCeti.TopCat.edist_le_lipschitzChainFillingVolume_lipschitzPointChain_sub`: every filling,
  hence the filling volume, of `⟨y₁⟩ - ⟨y₀⟩` is at least `edist y₀ y₁`.
* `TauCeti.TopCat.lipschitzSegmentChain`: the affine segment from `y₀` to `y₁` in a real normed
  space, with boundary `⟨y₁⟩ - ⟨y₀⟩` and mass `edist y₀ y₁`.
* `TauCeti.TopCat.lipschitzChainFillingVolume_lipschitzPointChain_sub`: in a real normed space
  the filling volume of `⟨y₁⟩ - ⟨y₀⟩` is `edist y₀ y₁`.

## References

* E. Leuzinger and R. Young, *Filling functions of arithmetic groups*, §2.4, pp. 15–16.
-/

public section

noncomputable section

open CategoryTheory MeasureTheory Set
open scoped ENNReal NNReal Simplicial

universe u

namespace TauCeti.TopCat

open _root_.TopCat _root_.Convexity TauCeti.Convexity.StdSimplex

section ZeroChainEval

variable {Y : Type u} [PseudoEMetricSpace Y]

/-- The boundary of a Lipschitz one-simplex `σ` with coefficient `a` is
`a ⟨σ(e₁)⟩ - a ⟨σ(e₀)⟩`, written with the two faces of `σ`. -/
private theorem ιChainComplex_d_one_apply (σ : LipschitzSingularSimplex Y 1) (a : ℤ) :
    (lipschitzSingularChainComplex Y).d 1 0 ((lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
      (R := ModuleCat.of ℤ (ULift.{u} ℤ)) σ (ULift.up a)) =
      (lipschitzSingularSubcomplex Y).toSSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ))
          ((lipschitzSingularSubcomplex Y).toSSet.δ 0 σ) (ULift.up a) -
        (lipschitzSingularSubcomplex Y).toSSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ))
          ((lipschitzSingularSubcomplex Y).toSSet.δ 1 σ) (ULift.up a) := by
  let L := (lipschitzSingularSubcomplex Y).toSSet
  let R := ModuleCat.of ℤ (ULift.{u} ℤ)
  have hd : L.ιChainComplex σ ≫ (L.chainComplex R).d 1 0 =
      L.ιChainComplex (L.δ 0 σ) - L.ιChainComplex (L.δ 1 σ) := by
    rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  exact congrArg (fun k ↦ (ModuleCat.Hom.hom k) (ULift.up a)) hd

/-- Evaluation of an integer-valued function `g` on Lipschitz zero-chains:
`∑ᵢ aᵢ ⟨yᵢ⟩ ↦ ∑ᵢ aᵢ g(yᵢ)`. -/
private def zeroChainEval (g : Y → ℤ) : (lipschitzSingularChainComplex Y).X 0 →ₗ[ℤ] ℤ :=
  (Finsupp.linearCombination ℤ fun τ : (lipschitzSingularSubcomplex Y).obj (.op ⦋0⦌) ↦
    g (toSSetObj₀Equiv τ.val)).comp lipschitzSingularChainCoefficients.toLinearMap

private theorem zeroChainEval_ι (g : Y → ℤ) (τ : LipschitzSingularSimplex Y 0) (a : ℤ) :
    zeroChainEval g ((lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
      (R := ModuleCat.of ℤ (ULift.{u} ℤ)) τ (ULift.up a)) =
        a * g (toSSetObj₀Equiv τ.val) := by
  rw [zeroChainEval, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    lipschitzSingularChainCoefficients_ι, Finsupp.linearCombination_single, smul_eq_mul]

private theorem zeroChainEval_lipschitzPointChain (g : Y → ℤ) (y : Y) :
    zeroChainEval g (lipschitzPointChain y) = g y := by
  rw [lipschitzPointChain_def, zeroChainEval_ι, one_mul, toSSetObj₀Equiv_apply,
    toSSetObjEquiv_lipschitzPointSimplex_apply]

/-- The evaluation of `g` on the boundary of a one-chain `∑ₖ cₖ σₖ` is
`∑ₖ cₖ (g(σₖ(e₁)) - g(σₖ(e₀)))`. -/
private theorem zeroChainEval_d (g : Y → ℤ) (b : (lipschitzSingularChainComplex Y).X 1) :
    zeroChainEval g ((lipschitzSingularChainComplex Y).d 1 0 b) =
      (lipschitzSingularChainCoefficients b).sum fun σ c ↦
        c * (g (target₁ σ.val) - g (source₁ σ.val)) := by
  let L := (lipschitzSingularSubcomplex Y).toSSet
  let R := ModuleCat.of ℤ (ULift.{u} ℤ)
  let F₁ : (lipschitzSingularChainComplex Y).X 1 →ₗ[ℤ] ℤ :=
    (zeroChainEval g).comp ((lipschitzSingularChainComplex Y).d 1 0).hom
  let F₂ : (lipschitzSingularChainComplex Y).X 1 →ₗ[ℤ] ℤ :=
    (Finsupp.linearCombination ℤ fun σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋1⦌) ↦
      g (target₁ σ.val) - g (source₁ σ.val)).comp
        lipschitzSingularChainCoefficients.toLinearMap
  have h : F₁ = F₂ := by
    refine SSet.chainComplex_linearMap_ext L fun σ v ↦ ?_
    obtain ⟨a⟩ := v
    change zeroChainEval g ((lipschitzSingularChainComplex Y).d 1 0
      (L.ιChainComplex (R := R) σ (ULift.up a))) = F₂ _
    rw [ιChainComplex_d_one_apply, map_sub, zeroChainEval_ι, zeroChainEval_ι]
    simp only [F₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [lipschitzSingularChainCoefficients_ι, Finsupp.linearCombination_single, smul_eq_mul]
    -- The faces of the Lipschitz simplex are the faces of the underlying singular simplex.
    have h₀ : toSSetObj₀Equiv (L.δ 0 σ).val = target₁ σ.val := toSSetObj₀Equiv_δ_zero σ.val
    have h₁ : toSSetObj₀Equiv (L.δ 1 σ).val = source₁ σ.val := toSSetObj₀Equiv_δ_one σ.val
    rw [h₀, h₁, mul_sub]
  have hb := congrArg (· b) h
  simpa [F₁, F₂, Finsupp.linearCombination_apply, smul_eq_mul] using hb

end ZeroChainEval

section Crossing

variable {Y : Type u} [PseudoEMetricSpace Y]

/-- The indicator of the superlevel set `{y | t < f y}`, as an integer-valued function. -/
private def crossing (f : Y → ℝ) (t : ℝ) (y : Y) : ℤ := if t < f y then 1 else 0

/-- If the superlevel set `{t < f}` contains exactly one vertex of a one-simplex `σ`, then
`f ∘ σ` takes the value `t`, since the simplex is connected. -/
private theorem natAbs_crossing_sub_le_encard {f : Y → ℝ} (hf : Continuous f)
    (σ : (toSSet.obj (of Y)) _⦋1⦌) (t : ℝ) :
    ((crossing f t (target₁ σ) - crossing f t (source₁ σ)).natAbs : ℝ≥0∞) ≤
      ((f ∘ (of Y).toSSetObjEquiv _ σ) ⁻¹' {t}).encard := by
  set s := (of Y).toSSetObjEquiv _ σ
  by_cases h : crossing f t (target₁ σ) = crossing f t (source₁ σ)
  · simp [h]
  have hpre : _root_.IsPreconnected (range (f ∘ s)) := isPreconnected_range (hf.comp s.continuous)
  have h₀ : f (source₁ σ) ∈ range (f ∘ s) := ⟨_, rfl⟩
  have h₁ : f (target₁ σ) ∈ range (f ∘ s) := ⟨_, rfl⟩
  have hmem : t ∈ range (f ∘ s) := by
    unfold crossing at h
    split_ifs at h with ha hb hb
    · exact (h rfl).elim
    · exact hpre.Icc_subset h₀ h₁ ⟨not_lt.1 hb, ha.le⟩
    · exact hpre.Icc_subset h₁ h₀ ⟨not_lt.1 ha, hb.le⟩
    · exact (h rfl).elim
  have hone : (crossing f t (target₁ σ) - crossing f t (source₁ σ)).natAbs = 1 := by
    unfold crossing at h ⊢
    split_ifs at h ⊢ <;> simp_all
  rw [hone, Nat.cast_one, ← ENat.toENNReal_one, ENat.toENNReal_le]
  exact Set.one_le_encard_iff_nonempty.2 hmem

/-- For `f y₀ ≤ t < f y₁`, the simplices of a filling `∑ₖ cₖ σₖ` of `⟨y₁⟩ - ⟨y₀⟩` meet the level
set `{f = t}` at least once in total, counted with `|cₖ|` and multiplicity. -/
private theorem one_le_sum_encard_preimage {f : Y → ℝ} (hf : Continuous f) {y₀ y₁ : Y}
    {b : (lipschitzSingularChainComplex Y).X 1}
    (hb : (lipschitzSingularChainComplex Y).d 1 0 b =
      lipschitzPointChain y₁ - lipschitzPointChain y₀)
    {t : ℝ} (ht : t ∈ Ico (f y₀) (f y₁)) :
    1 ≤ ∑ σ ∈ (lipschitzSingularChainCoefficients b).support,
      ((lipschitzSingularChainCoefficients b σ).natAbs : ℝ≥0∞) *
        ((f ∘ (of Y).toSSetObjEquiv _ σ.val) ⁻¹' {t}).encard := by
  set a := lipschitzSingularChainCoefficients b
  let D : (lipschitzSingularSubcomplex Y).obj (.op ⦋1⦌) → ℤ := fun σ ↦
    crossing f t (target₁ σ.val) - crossing f t (source₁ σ.val)
  have h := zeroChainEval_d (crossing f t) b
  rw [hb, map_sub, zeroChainEval_lipschitzPointChain, zeroChainEval_lipschitzPointChain] at h
  have h₁ : crossing f t y₁ - crossing f t y₀ = 1 := by
    simp [crossing, ht.2, not_lt.2 ht.1]
  rw [h₁, Finsupp.sum] at h
  have hnat : 1 ≤ ∑ σ ∈ a.support, (a σ).natAbs * (D σ).natAbs := by
    calc 1 = (∑ σ ∈ a.support, a σ * D σ).natAbs := by rw [← h]; rfl
      _ ≤ ∑ σ ∈ a.support, (a σ * D σ).natAbs := Int.natAbs_sum_le _ _
      _ = _ := by simp only [Int.natAbs_mul]
  calc (1 : ℝ≥0∞) ≤ ((∑ σ ∈ a.support, (a σ).natAbs * (D σ).natAbs : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hnat
    _ = ∑ σ ∈ a.support, ((a σ).natAbs : ℝ≥0∞) * ((D σ).natAbs : ℝ≥0∞) := by push_cast; rfl
    _ ≤ _ := Finset.sum_le_sum fun σ _ ↦ by
        gcongr
        exact natAbs_crossing_sub_le_encard hf σ.val t

/-- The distance from `y₀`, truncated at a finite height `r`, is a `1`-Lipschitz real
function. -/
private theorem lipschitzWith_toReal_min_edist (y₀ : Y) (r : ℝ≥0) :
    LipschitzWith 1 fun y ↦ (min (edist y y₀) (r : ℝ≥0∞)).toReal := by
  have hle (x y : Y) : ENNReal.ofReal ((min (edist x y₀) (r : ℝ≥0∞)).toReal -
      (min (edist y y₀) (r : ℝ≥0∞)).toReal) ≤ edist x y := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.coe_lt_top).ne,
      ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.coe_lt_top).ne, tsub_le_iff_right]
    rcases le_total (edist y y₀) r with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (edist_triangle x y y₀)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans le_add_self
  refine LipschitzWith.of_edist_le fun x y ↦ ?_
  rw [edist_dist, Real.dist_eq, abs_eq_max_neg, ENNReal.ofReal_max, neg_sub]
  exact max_le (hle x y) ((hle y x).trans_eq (edist_comm y x))

end Crossing

section LowerBound

variable {Y : Type u} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Fillings of a pair of points are long.** If `f` is `1`-Lipschitz, every Lipschitz one-chain
with boundary `⟨y₁⟩ - ⟨y₀⟩` has mass at least `f y₁ - f y₀`. -/
theorem _root_.LipschitzWith.ofReal_sub_le_lipschitzSingularChainMass {f : Y → ℝ}
    (hf : LipschitzWith 1 f) {y₀ y₁ : Y} {b : (lipschitzSingularChainComplex Y).X 1}
    (hb : (lipschitzSingularChainComplex Y).d 1 0 b =
      lipschitzPointChain y₁ - lipschitzPointChain y₀) :
    ENNReal.ofReal (f y₁ - f y₀) ≤ lipschitzSingularChainMass b := by
  set a := lipschitzSingularChainCoefficients b
  let N : (lipschitzSingularSubcomplex Y).obj (.op ⦋1⦌) → ℝ → ℝ≥0∞ := fun σ t ↦
    ((f ∘ (of Y).toSSetObjEquiv _ σ.val) ⁻¹' {t}).encard
  have hN (σ) : Measurable (N σ) :=
    (hf.continuous.comp
      ((of Y).toSSetObjEquiv _ σ.val).continuous).measurable_toENNReal_encard_fiber
  -- A `1`-Lipschitz map does not increase the volume counted with multiplicity.
  have hvol (σ) : ∫⁻ t, N σ t ∂μHE[1] ≤ lipschitzSimplexVolume σ := by
    simpa [lipschitzSimplexVolume_def] using
      hf.lintegral_toENNReal_encard_fiber_comp_le ((of Y).toSSetObjEquiv _ σ.val).continuous 1
  have hμ : (μHE[1] : Measure ℝ) = volume := by
    rw [Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real]
  calc ENNReal.ofReal (f y₁ - f y₀) = ∫⁻ t, (Ico (f y₀) (f y₁)).indicator 1 t ∂μHE[1] := by
        rw [lintegral_indicator_one measurableSet_Ico, hμ, Real.volume_Ico]
    _ ≤ ∫⁻ t, ∑ σ ∈ a.support, ((a σ).natAbs : ℝ≥0∞) * N σ t ∂μHE[1] := by
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : t ∈ Ico (f y₀) (f y₁)
        · rw [indicator_of_mem ht, Pi.one_apply]
          exact one_le_sum_encard_preimage hf.continuous hb ht
        · rw [indicator_of_notMem ht]
          exact zero_le
    _ = ∑ σ ∈ a.support, ((a σ).natAbs : ℝ≥0∞) * ∫⁻ t, N σ t ∂μHE[1] := by
        rw [lintegral_finsetSum _ fun σ _ ↦ (hN σ).const_mul _]
        exact Finset.sum_congr rfl fun σ _ ↦ lintegral_const_mul _ (hN σ)
    _ ≤ lipschitzSingularChainMass b := by
        rw [lipschitzSingularChainMass_def, Finsupp.sum]
        exact Finset.sum_le_sum fun σ _ ↦ by
          gcongr
          exact hvol σ

/-- **Fillings of a pair of points are at least as long as their distance.** Every Lipschitz
one-chain with boundary `⟨y₁⟩ - ⟨y₀⟩` has mass at least `edist y₀ y₁`. -/
theorem edist_le_lipschitzSingularChainMass {y₀ y₁ : Y}
    {b : (lipschitzSingularChainComplex Y).X 1}
    (hb : (lipschitzSingularChainComplex Y).d 1 0 b =
      lipschitzPointChain y₁ - lipschitzPointChain y₀) :
    edist y₀ y₁ ≤ lipschitzSingularChainMass b := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have h := (lipschitzWith_toReal_min_edist y₀ r).ofReal_sub_le_lipschitzSingularChainMass hb
  rwa [edist_self, min_eq_left zero_le, ENNReal.toReal_zero, sub_zero, edist_comm,
    min_eq_right hr.le, ENNReal.coe_toReal, ENNReal.ofReal_coe_nnreal] at h

/-- **The filling volume of a pair of points is at least their distance**:
`edist y₀ y₁ ≤ FV₁(⟨y₁⟩ - ⟨y₀⟩)`. -/
theorem edist_le_lipschitzChainFillingVolume_lipschitzPointChain_sub (y₀ y₁ : Y) :
    edist y₀ y₁ ≤ lipschitzChainFillingVolume (lipschitzPointChain y₁ - lipschitzPointChain y₀) :=
  le_lipschitzChainFillingVolume_iff.2 fun _ hb ↦
    edist_le_lipschitzSingularChainMass (mem_lipschitzChainFillings_iff.1 hb)

end LowerBound

section Segment

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine segment from `y₀` to `y₁` as a Lipschitz singular one-simplex: the weight
vector `(1 - t, t)` goes to `y₀ + t (y₁ - y₀)`. -/
def lipschitzSegmentSimplex (y₀ y₁ : E) : LipschitzSingularSimplex E 1 :=
  ⟨simplex₁ ⟨fun t ↦ AffineMap.lineMap y₀ y₁ (t : ℝ), by fun_prop⟩, by
    rw [mem_lipschitzSingularSubcomplex_iff, toSSetObjEquiv_simplex₁]
    refine lipschitzWeights_iff.2 ⟨nnDist y₀ y₁, lipschitzWithWeights_iff.2 fun w v ↦ ?_⟩
    refine ((lipschitzWith_lineMap y₀ y₁).edist_le_mul _ _).trans ?_
    gcongr
    have h := PiLp.edist_apply_le (WithLp.toLp 2 (⇑w.weights)) (WithLp.toLp 2 (⇑v.weights))
      (1 : Fin 2)
    rwa [WithLp.ofLp_toLp, WithLp.ofLp_toLp, ← StdSimplex.homeomorphI_apply_coe,
      ← StdSimplex.homeomorphI_apply_coe] at h⟩

/-- The segment simplex reads `(1 - t, t) ↦ y₀ + t (y₁ - y₀)` in barycentric coordinates. -/
@[simp]
theorem toSSetObjEquiv_lipschitzSegmentSimplex_apply (y₀ y₁ : E) (w : StdSimplex ℝ (Fin 2)) :
    (of E).toSSetObjEquiv _ (lipschitzSegmentSimplex y₀ y₁).val w =
      AffineMap.lineMap y₀ y₁ (w.weights 1) := by
  rw [lipschitzSegmentSimplex, toSSetObjEquiv_simplex₁, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, ContinuousMap.coe_mk, StdSimplex.homeomorphI_apply_coe]

/-- The segment simplex is the line map `t ↦ y₀ + t (y₁ - y₀)` read through the
parametrization of the standard one-simplex by the unit interval. -/
private theorem coe_toSSetObjEquiv_lipschitzSegmentSimplex (y₀ y₁ : E) :
    ⇑((of E).toSSetObjEquiv _ (lipschitzSegmentSimplex y₀ y₁).val) =
      AffineMap.lineMap y₀ y₁ ∘ ((↑) : unitInterval → ℝ) ∘ StdSimplex.homeomorphI := by
  funext w
  rw [toSSetObjEquiv_lipschitzSegmentSimplex_apply, Function.comp_apply, Function.comp_apply,
    StdSimplex.homeomorphI_apply_coe]

/-- The image of the segment simplex is the segment `[y₀, y₁]`. -/
theorem range_toSSetObjEquiv_lipschitzSegmentSimplex (y₀ y₁ : E) :
    range ((of E).toSSetObjEquiv _ (lipschitzSegmentSimplex y₀ y₁).val) = segment ℝ y₀ y₁ := by
  rw [coe_toSSetObjEquiv_lipschitzSegmentSimplex, range_comp, range_comp,
    StdSimplex.homeomorphI.range_coe, image_univ, Subtype.range_coe, segment_eq_image_lineMap]

/-- The affine segment has volume `edist y₀ y₁`. -/
theorem lipschitzSimplexVolume_lipschitzSegmentSimplex [MeasurableSpace E] [BorelSpace E]
    (y₀ y₁ : E) : lipschitzSimplexVolume (lipschitzSegmentSimplex y₀ y₁) = edist y₀ y₁ := by
  by_cases h : y₀ = y₁
  · subst h
    rw [edist_self]
    exact lipschitzSimplexVolume_eq_zero_of_constant _ one_pos y₀ fun w ↦ by
      rw [toSSetObjEquiv_lipschitzSegmentSimplex_apply, AffineMap.lineMap_same_apply]
  have hinj : Function.Injective ((of E).toSSetObjEquiv _ (lipschitzSegmentSimplex y₀ y₁).val) := by
    rw [coe_toSSetObjEquiv_lipschitzSegmentSimplex]
    exact (AffineMap.lineMap_injective ℝ h).comp
      (Subtype.val_injective.comp StdSimplex.homeomorphI.injective)
  rw [lipschitzSimplexVolume_eq_measure_range_of_injective _ hinj,
    range_toSSetObjEquiv_lipschitzSegmentSimplex, Measure.euclideanHausdorffMeasure_one,
    hausdorffMeasure_segment]

/-- The affine segment from `y₀` to `y₁` as a Lipschitz one-chain. -/
def lipschitzSegmentChain (y₀ y₁ : E) : (lipschitzSingularChainComplex E).X 1 :=
  (lipschitzSingularSubcomplex E).toSSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ))
    (lipschitzSegmentSimplex y₀ y₁) (ULift.up 1)

/-- The boundary of the segment from `y₀` to `y₁` is `⟨y₁⟩ - ⟨y₀⟩`. -/
theorem lipschitzSingularChainComplex_d_lipschitzSegmentChain (y₀ y₁ : E) :
    (lipschitzSingularChainComplex E).d 1 0 (lipschitzSegmentChain y₀ y₁) =
      lipschitzPointChain y₁ - lipschitzPointChain y₀ := by
  let L := (lipschitzSingularSubcomplex E).toSSet
  -- The two faces of the segment are its endpoints.
  have hface (i : Fin 2) (y : E)
      (hy : AffineMap.lineMap y₀ y₁
        ((StdSimplex.single (i.succAbove 0) : StdSimplex ℝ (Fin 2)).weights 1) = y) :
      L.δ i (lipschitzSegmentSimplex y₀ y₁) = lipschitzPointSimplex y := by
    apply Subtype.ext
    rw [lipschitzPointSimplex_val]
    change (toSSet.obj (of E)).δ i (lipschitzSegmentSimplex y₀ y₁).val = _
    rw [← Equiv.symm_apply_apply ((of E).toSSetObjEquiv (.op ⦋1⦌))
      (lipschitzSegmentSimplex y₀ y₁).val]
    refine δ_toSSetObjEquiv_symm_eq _ i _ fun z ↦ ?_
    rw [toSSetObjEquiv_lipschitzSegmentSimplex_apply, ContinuousMap.const_apply,
      Subsingleton.elim z (StdSimplex.single 0), StdSimplex.map_single, hy]
  rw [lipschitzSegmentChain, ιChainComplex_d_one_apply, hface 0 y₁ (by simp),
    hface 1 y₀ (by simp), lipschitzPointChain_def, lipschitzPointChain_def]

/-- The affine segment from `y₀` to `y₁` has mass `edist y₀ y₁`. -/
@[simp]
theorem lipschitzSingularChainMass_lipschitzSegmentChain [MeasurableSpace E] [BorelSpace E]
    (y₀ y₁ : E) : lipschitzSingularChainMass (lipschitzSegmentChain y₀ y₁) = edist y₀ y₁ := by
  rw [lipschitzSegmentChain, lipschitzSingularChainMass_ι,
    lipschitzSimplexVolume_lipschitzSegmentSimplex]
  simp

/-- **The filling volume of a pair of points in a normed space is their distance**:
`FV₁(⟨y₁⟩ - ⟨y₀⟩) = ‖y₁ - y₀‖`, attained by the affine segment. -/
theorem lipschitzChainFillingVolume_lipschitzPointChain_sub [MeasurableSpace E] [BorelSpace E]
    (y₀ y₁ : E) :
    lipschitzChainFillingVolume (lipschitzPointChain y₁ - lipschitzPointChain y₀) =
      edist y₀ y₁ :=
  le_antisymm ((lipschitzChainFillingVolume_le
      (lipschitzSingularChainComplex_d_lipschitzSegmentChain y₀ y₁)).trans_eq
        (lipschitzSingularChainMass_lipschitzSegmentChain y₀ y₁))
    (edist_le_lipschitzChainFillingVolume_lipschitzPointChain_sub y₀ y₁)

end Segment

end TauCeti.TopCat
