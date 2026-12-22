/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.IsRectifiable
public import TauCeti.Geometry.MeasureTheory.Varifold.LineVarifold
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Subspace

/-!
# Checks for rectifiable and integral varifolds

* *Lines.* A line with multiplicity one is integral (`isIntegral_lineVarifold`), and with
  multiplicity `1 / 2` it is rectifiable but not integral
  (`isRectifiable_inv_two_smul_lineVarifold`, `not_isIntegral_inv_two_smul_lineVarifold`).
* *Wrong planes.* A line carrying a constant plane other than its own direction is not rectifiable
  (`not_isRectifiable_lineVarifold`), although its weight is that of an integral varifold. In
  particular the vertical lift of a line is not rectifiable (`not_isRectifiable_verticalLift`).
* *Wrong dimensions.* For `k ≥ 1` the Dirac varifold `δ_{(x, P)}` is not rectifiable
  (`not_isRectifiable_dirac`), and for `k < dim E` neither is Lebesgue measure lifted with a
  constant `k`-plane (`not_isRectifiable_graphPlan_volume`).
* *Crossing lines.* For two different lines `L₁`, `L₂` through `0`,
  `v(L₁ ∪ L₂, 1) = v(L₁, 1) + v(L₂, 1)` (`rectifiableVarifold_union_span_singleton`).
-/

open MeasureTheory Measure Set TopologicalSpace Module Euclidean TauCeti
open scoped ENNReal

public section

namespace TauCeti.Examples.VarifoldRectifiable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {a u : E}

/-! ### Lines -/

/-- The parametrization of the line `a + ℝu` by `ℝ¹`. -/
private noncomputable def lineMap (a u : E) (t : EuclideanSpace ℝ (Fin 1)) : E := a + t 0 • u

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_lineMap (a u : E) (t : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (lineMap a u) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight u) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.smul_const u).const_add a

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem range_lineMap (a u : E) : range (lineMap a u) = range fun t : ℝ ↦ a + t • u := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t 0, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨EuclideanSpace.single 0 t, by simp [lineMap]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem range_fderiv_lineMap (a u : E) (t : EuclideanSpace ℝ (Fin 1)) :
    (fderiv ℝ (lineMap a u) t).range = ℝ ∙ u := by
  rw [(hasFDerivAt_lineMap a u t).fderiv]
  ext y
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s 0, by simp⟩
  · rintro ⟨s, rfl⟩
    exact ⟨EuclideanSpace.single 0 s, by simp⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem injective_fderiv_lineMap (a : E) (hu₀ : u ≠ 0) (t : EuclideanSpace ℝ (Fin 1)) :
    Function.Injective (fderiv ℝ (lineMap a u) t) := by
  rw [(hasFDerivAt_lineMap a u t).fderiv]
  intro s s' hs
  ext i
  obtain rfl := Subsingleton.elim i 0
  exact smul_left_injective ℝ hu₀ (by simpa using hs)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem isometry_line (a : E) (hu : ‖u‖ = 1) : Isometry fun t : ℝ ↦ a + t • u :=
  Isometry.of_dist_eq fun s t ↦ by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, dist_eq_norm]

/-- The weight of a line with a unit direction vector is `μHE[1]` on the line. -/
private theorem weight_lineVarifold_eq_restrict (hu : ‖u‖ = 1) (P : grassmannian ℝ E k) :
    weight (lineVarifold a u P) = μHE[1].restrict (range fun t : ℝ ↦ a + t • u) := by
  rw [weight_lineVarifold, ← (isometry_line a hu).map_euclideanHausdorffMeasure,
    euclideanHausdorffMeasure_one, hausdorffMeasure_real]

/-- Almost every pair of a line varifold has the constant plane. -/
private theorem ae_snd_eq_lineVarifold (a u : E) (P : grassmannian ℝ E k) :
    ∀ᵐ p ∂lineVarifold a u P, p.2 = P := by
  rw [lineVarifold_def]
  refine (ae_map_iff (continuous_lineVarifoldParam a u P).measurable.aemeasurable ?_).2
    (.of_forall fun t ↦ by simp)
  exact (measurableSet_singleton P).preimage measurable_snd

/-- **A line with multiplicity one is integral.** -/
theorem isIntegral_lineVarifold (hu : ‖u‖ = 1) (hu₀ : u ≠ 0) :
    IsIntegral (lineVarifold a u (grassmannian.spanLine ℝ u hu₀)) := by
  refine IsIntegral.of_contDiffOn (ι := Unit) (f := fun _ ↦ lineMap a u) (U := fun _ ↦ univ)
    (n := fun _ ↦ 1) (fun _ ↦ isOpen_univ) (fun _ ↦ ?_) (fun _ t _ ↦ ?_) aemeasurable_const ?_ ?_
  · exact (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.smul
      contDiff_const)).contDiffOn
  · exact injective_fderiv_lineMap a hu₀ t
  · simp only [iUnion_const, image_univ, Nat.cast_one]
    rw [range_lineMap, weight_lineVarifold_eq_restrict hu]
    exact withDensity_one.symm
  · have hm := (continuous_lineVarifoldParam a u (grassmannian.spanLine ℝ u hu₀)).measurable
    have hplane := ae_snd_eq_lineVarifold a u (grassmannian.spanLine ℝ u hu₀)
    have hline : ∀ᵐ p ∂lineVarifold a u (grassmannian.spanLine ℝ u hu₀),
        (p.1 : E) ∈ range fun t : ℝ ↦ a + t • u := by
      rw [lineVarifold_def]
      refine (ae_map_iff hm.aemeasurable ?_).2 (.of_forall fun t ↦ ⟨t, by simp⟩)
      exact (isometry_line a hu).isClosedEmbedding.isClosed_range.measurableSet.preimage
        (measurable_subtypeVal.comp measurable_fst)
    filter_upwards [hplane, hline] with p hp ⟨t, ht⟩
    exact ⟨(), EuclideanSpace.single 0 t, mem_univ _, by simpa [lineMap] using ht,
      by rw [range_fderiv_lineMap, hp, grassmannian.range_coe_spanLine]⟩

private theorem lineVarifold_ne_zero (hu : ‖u‖ = 1) (P : grassmannian ℝ E k) :
    lineVarifold a u P ≠ 0 := by
  intro h
  have hw := congrArg (fun V ↦ weight V univ) h
  simp only [weight_lineVarifold, weight_zero, FunLike.coe_zero, Pi.zero_apply] at hw
  rw [Measure.map_apply (isometry_line a hu).continuous.measurable .univ, preimage_univ,
    Real.volume_univ] at hw
  exact ENNReal.top_ne_zero hw

private theorem countablyRectifiable_line (a : E) (hu₀ : u ≠ 0) :
    CountablyRectifiable 1 (range fun t : ℝ ↦ a + t • u) := by
  rw [← range_lineMap, ← image_univ]
  exact .of_injective_fderiv .univ (fun t _ ↦ (hasFDerivAt_lineMap a u t).differentiableAt)
    fun t _ ↦ injective_fderiv_lineMap a hu₀ t

/-- The line `a + ℝu` with its own direction as plane is `v(a + ℝu, 1)`. -/
theorem lineVarifold_eq_rectifiableVarifold (hu : ‖u‖ = 1) (hu₀ : u ≠ 0) :
    lineVarifold a u (grassmannian.spanLine ℝ u hu₀) =
      rectifiableVarifold 1 ⊤ (range fun t : ℝ ↦ a + t • u) 1 := by
  have hL := countablyRectifiable_line a hu₀
  have hLm : NullMeasurableSet (range fun t : ℝ ↦ a + t • u) μHE[1] :=
    (isometry_line a hu).isClosedEmbedding.isClosed_range.measurableSet.nullMeasurableSet
  refine (isIntegral_lineVarifold hu hu₀).isRectifiable.eq_of_weight_eq
    (isRectifiable_rectifiableVarifold hL hLm aemeasurable_const) ?_
  rw [weight_lineVarifold_eq_restrict hu, weight_rectifiableVarifold hL hLm, Opens.coe_top,
    inter_univ, withDensity_one]

/-- A line with multiplicity `1 / 2` is rectifiable. -/
theorem isRectifiable_inv_two_smul_lineVarifold (hu : ‖u‖ = 1) (hu₀ : u ≠ 0) :
    IsRectifiable ((2⁻¹ : ℝ≥0∞) • lineVarifold a u (grassmannian.spanLine ℝ u hu₀)) :=
  (isIntegral_lineVarifold hu hu₀).isRectifiable.smul (by simp)

/-- **A line with multiplicity `1 / 2` is not integral.** -/
theorem not_isIntegral_inv_two_smul_lineVarifold (hu : ‖u‖ = 1) (hu₀ : u ≠ 0) :
    ¬ IsIntegral ((2⁻¹ : ℝ≥0∞) • lineVarifold a u (grassmannian.spanLine ℝ u hu₀)) := by
  have hL := countablyRectifiable_line a hu₀
  have hLm : NullMeasurableSet (range fun t : ℝ ↦ a + t • u) μHE[1] :=
    (isometry_line a hu).isClosedEmbedding.isClosed_range.measurableSet.nullMeasurableSet
  rw [lineVarifold_eq_rectifiableVarifold hu hu₀, ← rectifiableVarifold_smul hL hLm (by simp),
    isIntegral_rectifiableVarifold_iff hL hLm (measurable_one.aemeasurable.const_smul _)]
  intro h
  have hnull : μHE[1] (range fun t : ℝ ↦ a + t • u) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (h.mono fun x hx hxL ↦ ?_)
    obtain ⟨n, hn⟩ := hx ⟨hxL, mem_univ x⟩
    have hn' : (1 : ℝ≥0∞) = (2 * n : ℕ) := by
      rw [Nat.cast_mul, ← hn, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Nat.cast_ofNat,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    have h2 : 1 = 2 * n := by exact_mod_cast hn'
    omega
  exact lineVarifold_ne_zero hu _ (lineVarifold_eq_rectifiableVarifold hu hu₀ |>.trans
    (rectifiableVarifold_of_null hnull))

/-! ### Wrong planes -/

/-- **A line carrying a constant plane other than its own direction is not rectifiable**, although
it has the weight of an integral varifold. -/
theorem not_isRectifiable_lineVarifold (hu : ‖u‖ = 1) (hu₀ : u ≠ 0) {P : grassmannian ℝ E 1}
    (hP : P ≠ grassmannian.spanLine ℝ u hu₀) : ¬ IsRectifiable (lineVarifold a u P) := by
  intro h
  have heq : lineVarifold a u P = lineVarifold a u (grassmannian.spanLine ℝ u hu₀) :=
    h.eq_of_weight_eq (isIntegral_lineVarifold hu hu₀).isRectifiable (by simp)
  have hae := ae_snd_eq_lineVarifold a u (grassmannian.spanLine ℝ u hu₀)
  rw [← heq] at hae
  have hfalse : ∀ᵐ _ ∂lineVarifold a u P, False := by
    filter_upwards [hae, ae_snd_eq_lineVarifold a u P] with p h₁ h₂ using hP (h₂.symm.trans h₁)
  exact lineVarifold_ne_zero hu P (Measure.measure_univ_eq_zero.1 (by simpa [ae_iff] using hfalse))

/-- The vertical lift of a line, whose plane is a line orthogonal to it, is not rectifiable. -/
theorem not_isRectifiable_verticalLift (hu : ‖u‖ = 1) {w : E} (hw : w ≠ 0)
    (huw : inner ℝ w u = 0) : ¬ IsRectifiable (verticalLift a u w hw) := by
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  rw [verticalLift_def]
  refine not_isRectifiable_lineVarifold hu hu₀ fun h ↦ hu₀ ?_
  have hmem : u ∈ ℝ ∙ w := by
    rw [← grassmannian.range_coe_spanLine w hw, h, grassmannian.range_coe_spanLine]
    exact Submodule.mem_span_singleton_self u
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hmem
  simpa [inner_smul_right, hw] using huw

/-! ### Wrong dimensions -/

/-- **Dirac varifolds are not rectifiable** in positive dimension. -/
theorem not_isRectifiable_dirac {W : Opens E} (hk : k ≠ 0) (p : W × grassmannian ℝ E k) :
    ¬ IsRectifiable (Measure.dirac p) := by
  intro h
  have hac := h.weight_absolutelyContinuous
  have h0 : (μHE[k] : Measure E) {(p.1 : E)} = 0 := by
    rw [euclideanHausdorffMeasure_eq_zero_iff]
    have := nullSingletonClass_hausdorff E (d := (k : ℝ)) (by positivity)
    exact measure_singleton _
  simpa using hac h0

/-- **Lebesgue measure lifted with a constant `k`-plane is not rectifiable** for `k < dim E`. -/
theorem not_isRectifiable_graphPlan_volume (hk : k < finrank ℝ E) (P : grassmannian ℝ E k) :
    ¬ IsRectifiable (graphPlan (fun _ ↦ P)
      ((volume : Measure E).comap (Subtype.val : (⊤ : Opens E) → E))) := by
  intro h
  obtain ⟨S, hS, -, hSc⟩ := h.exists_weight_compl_eq_zero
  have he : MeasurableEmbedding (Subtype.val : (⊤ : Opens E) → E) :=
    .subtypeVal isOpen_univ.measurableSet
  have hvol : (volume : Measure E) Sᶜ = 0 := by
    rwa [weight_graphPlan aemeasurable_const, he.map_comap, Subtype.range_coe, Opens.coe_top,
      Measure.restrict_univ] at hSc
  have : Nontrivial E := finrank_pos_iff.1 (k.zero_le.trans_lt hk)
  refine (NeZero.ne (volume : Measure E)) (Measure.measure_univ_eq_zero.1 ?_)
  rw [← union_compl_self S]
  exact measure_union_null (hS.volume_eq_zero hk) hvol

/-! ### Crossing lines -/

/-- **Crossing lines.** For two different lines through `0` the varifold of the union with
multiplicity one is the sum of the varifolds of the lines: the crossing point is a null set. -/
theorem rectifiableVarifold_union_span_singleton {W : Opens E} {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : (ℝ ∙ u) ≠ ℝ ∙ v) :
    rectifiableVarifold 1 W ((ℝ ∙ u : Submodule ℝ E) ∪ (ℝ ∙ v : Submodule ℝ E)) 1 =
      rectifiableVarifold 1 W (ℝ ∙ u : Submodule ℝ E) 1 +
        rectifiableVarifold 1 W (ℝ ∙ v : Submodule ℝ E) 1 := by
  have hr {w : E} (hw : w ≠ 0) : CountablyRectifiable 1 ((ℝ ∙ w : Submodule ℝ E) : Set E) := by
    simpa [finrank_span_singleton hw] using (ℝ ∙ w).countablyRectifiable
  have hm (w : E) : NullMeasurableSet ((ℝ ∙ w : Submodule ℝ E) : Set E) μHE[1] :=
    (Submodule.isClosed_of_finiteDimensional _).measurableSet.nullMeasurableSet
  refine rectifiableVarifold_union (hr hu) (hm u) (hr hv) (hm v) aemeasurable_const ?_
  have hinter : ((ℝ ∙ u : Submodule ℝ E) ∩ (ℝ ∙ v : Submodule ℝ E) : Set E) = {0} := by
    have hdisj : Disjoint (ℝ ∙ u) (ℝ ∙ v) := by
      refine Submodule.disjoint_span_singleton_of_notMem fun hmem ↦ huv ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hmem
      exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 (left_ne_zero_of_smul hv))
        u).symm
    rw [← Submodule.coe_inf, hdisj.eq_bot, Submodule.bot_coe]
  rw [hinter, euclideanHausdorffMeasure_eq_zero_iff]
  have := nullSingletonClass_hausdorff E (d := ((1 : ℕ) : ℝ)) (by norm_num)
  exact measure_singleton _

end TauCeti.Examples.VarifoldRectifiable
