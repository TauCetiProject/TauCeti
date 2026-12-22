/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.ApproximateIdentity
public import TauCeti.Geometry.Lie.TestFunction.Convolution.Basic
public import TauCeti.Geometry.Lie.TestFunction.Discrete
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect

/-!
# When does convolution of Lie test functions have a unit?

For a left Haar measure, a one-sided convolution unit must be supported at the identity
and have integral one. Indeed, if `e` is a right unit then `u_U * e = u_U` for the smooth
approximate identities. The left side tends pointwise to `e` while the right side eventually
vanishes at each point away from the identity. Inversion exchanges the two sides.

Consequently a unit exists precisely for discrete groups, where it is the point mass at
the identity divided by the measure of that singleton. In positive dimension the delta
distribution cannot be represented by a test function.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- A kernel supported at the identity and of mass one acts as a left unit even without
invariance of the measure. -/
theorem convolution_eq_self_of_support_subset_one {e : LieTestFunction I G}
    (hs : support e ⊆ {1}) (hi : ∫ x, e x ∂μ = 1) (a : LieTestFunction I G) :
    convolution μ e a = a := by
  ext g
  rw [convolution_apply]
  calc
    _ = ∫ x, e x * a g ∂μ := by
      congr 1 with x
      by_cases hx : e x = 0
      · simp [hx]
      · have : x = 1 := hs hx
        simp [this]
    _ = a g := by rw [integral_mul_const, hi, one_mul]

/-- A left convolution unit and a right convolution unit coincide. -/
theorem eq_of_forall_convolution_left_eq_self_of_forall_convolution_right_eq_self
    {e f : LieTestFunction I G} (hl : ∀ a, convolution μ e a = a)
    (hr : ∀ a, convolution μ a f = a) : e = f :=
  (hr e).symm.trans (hl f)

section Invariant

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- Inversion takes a left unit to a right unit and conversely. -/
theorem forall_convolution_left_eq_self_iff_inversion (e : LieTestFunction I G) :
    (∀ a, convolution μ e a = a) ↔ ∀ a, convolution μ a (inversion e) = a := by
  constructor <;> intro h a <;>
    simpa only [inversion_convolution, inversion_inversion] using
      congrArg inversion (h (inversion a))

/-- A one-sided unit is two-sided, even on a non-unimodular group. -/
theorem forall_convolution_left_eq_self_iff_right (e : LieTestFunction I G) :
    (∀ a, convolution μ e a = a) ↔ ∀ a, convolution μ a e = a := by
  constructor
  · intro hl
    have hr := (forall_convolution_left_eq_self_iff_inversion μ e).mp hl
    have hinv : inversion e = e :=
      (eq_of_forall_convolution_left_eq_self_of_forall_convolution_right_eq_self μ hl hr).symm
    simpa only [hinv] using hr
  · intro hr
    have hl := (forall_convolution_left_eq_self_iff_inversion μ (inversion e)).mpr
      (by rwa [inversion_inversion])
    have hinv : inversion e = e :=
      (eq_of_forall_convolution_left_eq_self_of_forall_convolution_right_eq_self μ hl hr)
    simpa only [hinv] using hl

end Invariant

section Discrete

variable [DiscreteTopology G]

variable (I) in
/-- The normalized point mass at the identity of a discrete Lie group. -/
def convolutionUnit : LieTestFunction I G :=
  (finsuppEquiv I G).symm (Finsupp.single 1 (μ.real {1} : ℂ)⁻¹)

omit [LieGroup I ∞ G] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ] in
@[simp]
theorem convolutionUnit_apply [DecidableEq G] (x : G) :
    convolutionUnit I μ x = if x = 1 then (μ.real {1} : ℂ)⁻¹ else 0 := by
  simp [convolutionUnit, Finsupp.single_apply]

/-- The normalized point mass acts on the left by the identity. -/
@[simp]
theorem convolutionUnit_convolution [μ.IsOpenPosMeasure] (a : LieTestFunction I G) :
    convolution μ (convolutionUnit I μ) a = a := by
  classical
  have h : ∀ x : G, x ∉ ({1} : Set G) → convolutionUnit I μ x = 0 :=
    fun x hx ↦ by rw [convolutionUnit_apply, ite_eq_right (mt mem_singleton_iff.mpr hx)]
  refine convolution_eq_self_of_support_subset_one μ (support_subset_iff'.2 h) ?_ a
  have hm : μ.real {(1 : G)} ≠ 0 :=
    (measureReal_ne_zero_iff isCompact_singleton.measure_lt_top.ne).2
      ((isOpen_discrete _).measure_ne_zero μ (singleton_nonempty _))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h, integral_singleton]
  simp [Complex.real_smul, hm]

/-- For a left-invariant measure the normalized point mass also acts on the right. -/
@[simp]
theorem convolution_convolutionUnit [μ.IsOpenPosMeasure] [MeasurableMul G]
    [μ.IsMulLeftInvariant] (a : LieTestFunction I G) :
    convolution μ a (convolutionUnit I μ) = a :=
  (forall_convolution_left_eq_self_iff_right μ _).mp (convolutionUnit_convolution μ) a

variable [μ.IsOpenPosMeasure] [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- A right unit on a discrete group is exactly the normalized point mass. -/
theorem forall_convolution_right_eq_self_iff_eq_convolutionUnit (e : LieTestFunction I G) :
    (∀ a, convolution μ a e = a) ↔ e = convolutionUnit I μ :=
  ⟨fun he ↦ (eq_of_forall_convolution_left_eq_self_of_forall_convolution_right_eq_self μ
    (convolutionUnit_convolution μ) he).symm,
    fun h ↦ h.symm ▸ convolution_convolutionUnit μ⟩

/-- A left unit on a discrete group is exactly the normalized point mass. -/
theorem forall_convolution_left_eq_self_iff_eq_convolutionUnit (e : LieTestFunction I G) :
    (∀ a, convolution μ e a = a) ↔ e = convolutionUnit I μ :=
  (forall_convolution_left_eq_self_iff_right μ e).trans
    (forall_convolution_right_eq_self_iff_eq_convolutionUnit μ e)

end Discrete

variable [FiniteDimensional ℝ E] [μ.IsOpenPosMeasure]

/-- A right convolution unit vanishes off the identity. No invariance
of the measure is required. -/
theorem support_subset_one_of_convolution_eq_self {e : LieTestFunction I G}
    (he : ∀ a, convolution μ a e = a) : support e ⊆ {1} := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := I.t2Space_of_lieGroup ∞ (G := G)
  intro g hg
  by_contra h
  have hc : Continuous fun x : G ↦ e (x⁻¹ * g) :=
    e.continuous.comp (continuous_inv.mul continuous_const)
  have ht : Tendsto (fun U ↦ smoothApproximateIdentity I μ U g) atBot (𝓝 (e g)) := by
    simpa only [smul_eq_mul, ← convolution_apply, he, inv_one, one_mul] using
      tendsto_integral_smoothApproximateIdentity_smul I μ hc
  have hU : {g}ᶜ ∈ 𝓝 (1 : G) := isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm h)
  apply (mem_support.mp hg)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [tendsto_smallSets_iff.1 (tendsto_tsupport_smoothApproximateIdentity I μ)
    _ hU] with U hsub
  exact (image_eq_zero_of_notMem_tsupport (fun hmem ↦ hsub hmem rfl)).symm

/-- The nonzero locus of a right unit forces the identity to be isolated. -/
theorem discreteTopology_of_convolution_eq_self {e : LieTestFunction I G}
    (he : ∀ a, convolution μ a e = a) : DiscreteTopology G := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have hn : (support e).Nonempty := by
    refine support_nonempty_iff.mpr fun hz ↦ ?_
    have he0 : e = 0 := ext fun x ↦ by simp [hz]
    have hu := he (smoothApproximateIdentity I μ ⊤)
    rw [he0, map_zero] at hu
    have hi := integral_smoothApproximateIdentity I μ ⊤
    simp [← hu] at hi
  have h := hn.subset_singleton_iff.mp (support_subset_one_of_convolution_eq_self μ he)
  exact discreteTopology_iff_isOpen_singleton_one.mpr (h ▸ e.continuous.isOpen_support)

/-- In positive dimension even a right convolution unit is impossible. -/
theorem not_exists_right_convolution_unit [Nontrivial E] :
    ¬ ∃ e : LieTestFunction I G, ∀ a, convolution μ a e = a := by
  rintro ⟨e, he⟩
  have := discreteTopology_of_convolution_eq_self μ he
  have := I.perfectSpace G
  exact (PerfectSpace.not_isolated (1 : G)).ne
    ((isOpen_singleton_iff_punctured_nhds _).1 (isOpen_discrete _))

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- Right convolution units are exactly the mass-one test functions supported at the identity. -/
theorem forall_convolution_right_eq_self_iff (e : LieTestFunction I G) :
    (∀ a, convolution μ a e = a) ↔ support e ⊆ {1} ∧ ∫ x, e x ∂μ = 1 := by
  constructor
  · intro he
    refine ⟨support_subset_one_of_convolution_eq_self μ he, ?_⟩
    have h := integral_convolution μ (smoothApproximateIdentity I μ ⊤) e
    simpa only [he, integral_smoothApproximateIdentity, one_mul] using h.symm
  · rintro ⟨hs, hi⟩
    exact (forall_convolution_left_eq_self_iff_right μ e).mp
      (convolution_eq_self_of_support_subset_one μ hs hi)

/-- Left convolution units are exactly the mass-one test functions supported at the identity. -/
theorem forall_convolution_left_eq_self_iff (e : LieTestFunction I G) :
    (∀ a, convolution μ e a = a) ↔ support e ⊆ {1} ∧ ∫ x, e x ∂μ = 1 :=
  (forall_convolution_left_eq_self_iff_right μ e).trans (forall_convolution_right_eq_self_iff μ e)

/-- Convolution of test functions admits a two-sided unit exactly on discrete groups. -/
theorem exists_convolution_unit_iff_discreteTopology :
    (∃ e : LieTestFunction I G, (∀ a, convolution μ e a = a) ∧
      ∀ a, convolution μ a e = a) ↔ DiscreteTopology G := by
  refine ⟨fun ⟨_, _, h⟩ ↦ discreteTopology_of_convolution_eq_self μ h, fun h ↦ ?_⟩
  exact ⟨convolutionUnit I μ, convolutionUnit_convolution μ, convolution_convolutionUnit μ⟩

end TauCeti.LieTestFunction
