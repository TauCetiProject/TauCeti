/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.IdentDistrib
import TauCeti.MeasureTheory.Measure.Map.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic -- Measurable.tsum

/-!
# Lifting an orbit measure to the group

Let the measurable orbit of `y` carry the measure `μ`. Choose a measurable section
of the orbit map `k ↦ k • y`. Its image is a transversal for the right action of
the stabilizer of `y` on `G`. The lift is the sum of the pushforwards of `μ` by
the section and its right translates by stabilizer elements.

Suppose these right translations are measurable. They preserve the lift.
If the stabilizer is countable, integration against the lift amounts to
integrating the sum over each fiber.

For a countable stabilizer, assume also that left multiplication by `g` is measurable.
If the action of `g` preserves `μ`, left multiplication by `g` preserves the lift.
If the diagonal of `G` and the orbit map at `y` are measurable, the transversal
is measurable. In this case, if left multiplication by `g` scales the lift,
the action of `g` scales `μ` by the same factor. Thus it preserves `μ` when `μ` is finite.

## References

G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), Lemmas 10.1–10.2 and the proof in §10, pp. 386–387.
-/

public section

open Filter Set MeasureTheory MulAction Topology
open scoped ENNReal

namespace MulAction

variable {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
  [MulAction G X] {y : X} {μ : Measure X}

/-- A measurable choice of orbit representatives and a measure carried by
the orbit. -/
@[ext] structure OrbitLift (G : Type*) [Group G] [MeasurableSpace G] [MulAction G X]
    (y : X) (μ : Measure X) where
  /-- A representative for each point in the orbit. -/
  sectionOn : orbit G y → G
  /-- The section is measurable on the orbit. -/
  measurable_sectionOn : Measurable sectionOn
  /-- Each chosen representative realizes its orbit point. -/
  sectionOn_smul : ∀ x, sectionOn x • y = x.val
  /-- The orbit is measurable in the ambient space. -/
  measurableSet_orbit : MeasurableSet (orbit G y)
  /-- The orbit carries the measure. -/
  measure_compl_orbit : μ (orbit G y)ᶜ = 0

namespace OrbitLift

attribute [simp] sectionOn_smul

variable (a : OrbitLift G y μ)

/-- Use the identity outside the orbit to integrate on the ambient space. -/
noncomputable def repr (x : X) : G := by
  classical
  exact if h : x ∈ orbit G y then a.sectionOn ⟨x, h⟩ else 1

@[simp] theorem repr_of_mem {x : X} (hx : x ∈ orbit G y) :
    a.repr x = a.sectionOn ⟨x, hx⟩ := by simp [repr, hx]

@[simp] theorem repr_of_notMem {x : X} (hx : x ∉ orbit G y) : a.repr x = 1 := by simp [repr, hx]

theorem measurable_repr : Measurable a.repr := by
  classical
  exact a.measurable_sectionOn.dite (g := fun _ ↦ 1) measurable_const a.measurableSet_orbit

theorem repr_smul (x : X) (hx : x ∈ orbit G y) : a.repr x • y = x := by
  simp [hx]

include a in
theorem ae_mem_orbit : ∀ᵐ x ∂μ, x ∈ orbit G y :=
  mem_ae_iff.mpr a.measure_compl_orbit

include a in
/-- On a measure supported on the orbit at `y`, measurability of the orbit map and
left multiplication by `g` suffices for almost everywhere measurability of the action
of `g`. -/
theorem aemeasurable_const_smul {g : G} (hy : Measurable (fun k : G ↦ k • y))
    (hm : Measurable (g * ·)) : AEMeasurable (g • ·) μ := by
  refine ⟨fun x ↦ (g * a.repr x) • y, hy.comp (hm.comp a.measurable_repr), ?_⟩
  filter_upwards [a.ae_mem_orbit] with x hx
  rw [mul_smul, a.repr_smul x hx]

/-- The original measure, counted once for each lift through the orbit map. -/
noncomputable def measure : Measure G :=
  Measure.sum fun s : stabilizer G y ↦ μ.map (fun x ↦ a.repr x * s.val)

/-- The lift is the sum of the translates of the section measure. -/
theorem measure_def :
    a.measure = Measure.sum fun s : stabilizer G y ↦ μ.map (fun x ↦ a.repr x * s.val) := by rfl

/-- Sum a nonnegative function over all representatives of an orbit point. -/
noncomputable def periodize (f : G → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' s : stabilizer G y, f (a.repr x * s.val)

/-- Periodization sums over the stabilizer using the chosen representative. -/
theorem periodize_def (f : G → ℝ≥0∞) (x : X) :
    a.periodize f x = ∑' s : stabilizer G y, f (a.repr x * s.val) := by rfl

/-- The periodization can use any representative of the point. -/
theorem periodize_smul (f : G → ℝ≥0∞) (g : G) :
    a.periodize f (g • y) = ∑' s : stabilizer G y, f (g * s.val) := by
  let k : stabilizer G y :=
    ⟨g⁻¹ * a.repr (g • y), by
      rw [mem_stabilizer_iff, mul_smul, a.repr_smul _ ⟨g, rfl⟩, inv_smul_smul]⟩
  rw [← (Equiv.mulLeft k).tsum_eq (fun s : stabilizer G y ↦ f (g * s.val))]
  simp [periodize_def, k, ← mul_assoc]

/-- A nonzero measure gives a nonzero lift, even for an uncountable stabilizer. -/
theorem neZero_measure [NeZero μ] : NeZero a.measure := by
  constructor
  intro h
  rw [measure, Measure.sum_eq_zero] at h
  have h₁ := h 1
  simp only [Subgroup.coe_one, mul_one] at h₁
  exact (Measure.map_ne_zero_iff a.measurable_repr.aemeasurable).mpr (NeZero.ne μ) h₁

variable [MeasurableConstSMul (stabilizer G y).op G]

omit [MeasurableSpace X] in
private theorem measurable_mul_right_stabilizer (s : stabilizer G y) :
    Measurable (· * s.val : G → G) := by
  simpa only [Subgroup.smul_def, Subgroup.equivOp_apply_coe, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op] using measurable_const_smul (α := G) ((stabilizer G y).equivOp s)

/-- If right translations by elements of the stabilizer are measurable, each such
translation of the extended section is measurable. -/
theorem measurable_repr_mul (s : stabilizer G y) :
    Measurable (fun x ↦ a.repr x * s.val) :=
  (measurable_mul_right_stabilizer s).comp a.measurable_repr

/-- For measurable right translations by the stabilizer, the lifted mass of a measurable
set is the sum of the masses of its preimages under the translates of the section. -/
theorem measure_apply {V : Set G} (hV : MeasurableSet V) :
    a.measure V = ∑' s : stabilizer G y, μ ((fun x ↦ a.repr x * s.val) ⁻¹' V) := by
  rw [a.measure_def, Measure.sum_apply _ hV]
  exact tsum_congr fun s ↦ Measure.map_apply (a.measurable_repr_mul s) hV

/-- Measurable right translations by stabilizer elements preserve the lift. -/
theorem map_mul_right_eq_self (s : stabilizer G y) :
    a.measure.map (· * s.val) = a.measure := by
  have hm := measurable_mul_right_stabilizer s
  rw [measure, Measure.map_sum hm.aemeasurable]
  refine Eq.trans ?_ (Measure.sum_comp_equiv (Equiv.mulRight s) _)
  congr 1
  funext k
  rw [Measure.map_map hm (a.measurable_repr_mul k)]
  simp [Function.comp_def, mul_assoc]

/-- Suppose right translations by stabilizer elements are measurable.
On a measurable set where the orbit map is injective, the lifted mass is at most
the measure of the image. The image need not be measurable. -/
theorem measure_le_of_injOn {V : Set G} (hV : MeasurableSet V)
    (hi : InjOn (fun g : G ↦ g • y) V) : a.measure V ≤ μ ((fun g : G ↦ g • y) '' V) := by
  let B (s : stabilizer G y) := (fun x ↦ a.repr x * s.val) ⁻¹' V
  have hm (s : stabilizer G y) : MeasurableSet (B s) := a.measurable_repr_mul s hV
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro s t hst
    refine disjoint_left.mpr fun x hs ht ↦ hst (Subtype.ext (mul_left_cancel (a := a.repr x) ?_))
    apply hi hs ht
    simp only [mul_smul, mem_stabilizer_iff.mp s.property, mem_stabilizer_iff.mp t.property]
  rw [a.measure_apply hV]
  refine (tsum_meas_le_meas_iUnion_of_disjoint μ hm hd).trans ?_
  apply measure_mono_ae
  filter_upwards [a.ae_mem_orbit] with x hx h
  obtain ⟨s, hs⟩ := mem_iUnion.mp h
  refine ⟨a.repr x * s.val, hs, ?_⟩
  simp only [mul_smul, mem_stabilizer_iff.mp s.property, a.repr_smul x hx]

variable [Countable (stabilizer G y)]

/-- Measurable right translations by the countable stabilizer make periodization
of a nonnegative measurable function measurable. -/
theorem measurable_periodize {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (a.periodize f) :=
  Measurable.tsum fun s : stabilizer G y ↦ hf.comp (a.measurable_repr_mul s)

/-- For a countable stabilizer with measurable right translations, integration
against the lift is integration of the sum over each fiber. -/
theorem lintegral_measure {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂a.measure = ∫⁻ x, a.periodize f x ∂μ := by
  rw [measure, lintegral_sum_measure]
  simp_rw [periodize_def]
  rw [lintegral_tsum (f := fun (s : stabilizer G y) x ↦ f (a.repr x * s.val))
    (fun s ↦ (hf.comp (a.measurable_repr_mul s)).aemeasurable)]
  exact tsum_congr fun s ↦ lintegral_map hf (a.measurable_repr_mul s)

/-- If translation by `g` preserves the measure of measurable preimages on `X`, then
left translation by `g` preserves the lift. This requires a countable stabilizer,
measurable right translations by its elements and measurable left multiplication by `g`. -/
theorem map_mul_left_eq_self {g : G} (hm : Measurable (g * ·))
    (hg : ∀ s, MeasurableSet s → μ ((fun x ↦ g • x) ⁻¹' s) = μ s) :
    a.measure.map (g * ·) = a.measure := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hm, a.lintegral_measure (f := fun x ↦ f (g * x)) (hf.comp hm),
    a.lintegral_measure hf]
  have h₁ := a.measurable_periodize (hf.comp hm)
  have h₂ := a.measurable_periodize hf
  have he : a.periodize (f ∘ (g * ·)) =ᵐ[μ] a.periodize f ∘ (fun x ↦ g • x) := by
    filter_upwards [a.ae_mem_orbit]
    rintro _ ⟨h, rfl⟩
    simp only [Function.comp_apply, a.periodize_smul, ← mul_smul, mul_assoc]
  have hp := Measure.map_eq_map_of_ae_eq_comp hg h₂ h₁.aemeasurable he
  exact ProbabilityTheory.IdentDistrib.lintegral_eq ⟨h₁.aemeasurable, h₂.aemeasurable, hp⟩

/-- For a countable stabilizer with measurable right translations, an injective
chart has the mass of its image. It suffices to identify the image on the orbit. -/
theorem measure_eq_of_injOn {V : Set G} {W : Set X} (hV : MeasurableSet V)
    (hi : InjOn (fun g : G ↦ g • y) V)
    (he : ∀ x ∈ orbit G y, x ∈ W ↔ x ∈ (fun g : G ↦ g • y) '' V) :
    a.measure V = μ W := by
  apply le_antisymm
  · refine (a.measure_le_of_injOn hV hi).trans (measure_mono_ae ?_)
    filter_upwards [a.ae_mem_orbit] with x hx
    exact (he x hx).mpr
  let B (s : stabilizer G y) := (fun x ↦ a.repr x * s.val) ⁻¹' V
  rw [a.measure_apply hV]
  refine le_trans (measure_mono_ae ?_) (measure_iUnion_le B)
  filter_upwards [a.ae_mem_orbit] with x hx hw
  obtain ⟨g, hg, heq⟩ := (he x hx).mp hw
  have hs : (a.repr x)⁻¹ * g ∈ stabilizer G y := by
    dsimp only at heq
    rw [mem_stabilizer_iff, mul_smul, heq, inv_smul_eq_iff, a.repr_smul x hx]
  exact mem_iUnion.mpr ⟨⟨_, hs⟩, by simpa only [B, mem_preimage, mul_inv_cancel_left] using hg⟩

/-- The set of chosen representatives. It is measurable when the diagonal of `G`
and the orbit map at `y` are measurable. -/
def transversal : Set G := {g | a.repr (g • y) = g}

omit [Countable (stabilizer G y)] [MeasurableConstSMul (stabilizer G y).op G] in
@[simp] theorem mem_transversal {g : G} : g ∈ a.transversal ↔ a.repr (g • y) = g := by
  simp only [transversal, mem_ofPred_eq]

variable [MeasurableEq G]

omit [Countable (stabilizer G y)] [MeasurableConstSMul (stabilizer G y).op G] in
theorem measurableSet_transversal (hy : Measurable (fun g : G ↦ g • y)) :
    MeasurableSet a.transversal :=
  measurableSet_eq_fun (a.measurable_repr.comp hy) measurable_id

omit [Countable (stabilizer G y)] in
/-- Suppose the orbit map at `y` and right translations by stabilizer elements are
measurable and the diagonal of `G` is measurable. The transversal has the mass of the
original measure even for an uncountable stabilizer. -/
theorem measure_transversal
    (hy : Measurable (fun g : G ↦ g • y)) :
    a.measure a.transversal = μ univ := by
  have hV := a.measurableSet_transversal hy
  apply le_antisymm
  · refine (a.measure_le_of_injOn hV ?_).trans (measure_mono (subset_univ _))
    exact Set.LeftInvOn.injOn (f₁' := a.repr) fun _ hg ↦ a.mem_transversal.mp hg
  rw [a.measure_def]
  refine le_trans ?_ (Measure.le_sum _ (1 : stabilizer G y) a.transversal)
  simp only [Subgroup.coe_one, mul_one, Measure.map_apply a.measurable_repr hV]
  apply measure_mono_ae
  filter_upwards [a.ae_mem_orbit] with x hx _
  exact a.mem_transversal.mpr (congrArg a.repr (a.repr_smul x hx))

/-- Suppose the stabilizer is countable and its right translations are measurable.
Assume that the diagonal of `G`, the orbit map at `y` and left multiplication by `g` are
measurable. For a measurable set `W`, take the part of the transversal over `W`.
Its preimage under left multiplication by `g` has the same lifted mass as the mass under
`μ` of the preimage of `W` under the action of `g`. -/
theorem measure_preimage_transversal {g : G} (hy : Measurable (fun k : G ↦ k • y))
    (hm : Measurable (g * ·)) {W : Set X} (hW : MeasurableSet W) :
    a.measure ((g * ·) ⁻¹' (a.transversal ∩ (fun k : G ↦ k • y) ⁻¹' W)) =
      μ ((g • ·) ⁻¹' W) := by
  apply a.measure_eq_of_injOn (hm ((a.measurableSet_transversal hy).inter (hy hW)))
  · intro k hk l hl hkl
    simp only [mem_preimage, mem_inter_iff, mem_transversal] at hk hl
    have hk' := hk.1
    have hl' := hl.1
    dsimp only at hkl
    rw [mul_smul, hkl, ← mul_smul, hl'] at hk'
    exact (mul_left_cancel hk').symm
  intro x hx
  constructor
  · intro hx'
    have hgx : g • x ∈ orbit G y := by
      obtain ⟨k, rfl⟩ := hx
      exact ⟨_, mul_smul g k y⟩
    have he := a.repr_smul _ hgx
    refine ⟨g⁻¹ * a.repr (g • x), ?_, ?_⟩
    · simp only [mem_preimage, mul_inv_cancel_left, mem_inter_iff, mem_transversal, he]
      exact ⟨trivial, hx'⟩
    · simp only [mul_smul, he, inv_smul_smul]
  · rintro ⟨k, hk, rfl⟩
    simpa only [mem_preimage, mul_smul] using hk.2

/-- Suppose the diagonal of `G` and the orbit map at `y` are measurable and the stabilizer
is countable with measurable right translations. A measurable left translation that scales
the lift scales the orbit measure by the same factor. -/
theorem map_smul_of_map_mul_left {g : G} {c : ℝ≥0∞}
    (hy : Measurable (fun k : G ↦ k • y)) (hm : Measurable (g * ·))
    (hg : a.measure.map (g * ·) = c • a.measure) :
    μ.map (g • ·) = c • μ := by
  ext W hW
  have hV := (a.measurableSet_transversal hy).inter (hy hW)
  rw [Measure.map_apply_of_aemeasurable (a.aemeasurable_const_smul hy hm) hW,
    ← a.measure_preimage_transversal hy hm hW,
    ← Measure.map_apply hm hV, hg, smul_apply, smul_apply]
  congr 1
  have h1 : Measurable ((1 : G) * ·) := by
    simp only [one_mul]
    exact measurable_id
  simpa using a.measure_preimage_transversal hy h1 hW

/-- Suppose the diagonal of `G` and the orbit map at `y` are measurable and the stabilizer
is countable with measurable right translations. If the orbit measure is finite, a measurable
left translation that scales the lift preserves the orbit measure. -/
theorem map_smul_eq_self_of_map_mul_left [IsFiniteMeasure μ] {g : G} {c : ℝ≥0∞}
    (hy : Measurable (fun k : G ↦ k • y)) (hm : Measurable (g * ·))
    (hg : a.measure.map (g * ·) = c • a.measure) : μ.map (g • ·) = μ := by
  have he := a.map_smul_of_map_mul_left hy hm hg
  by_cases h0 : μ = 0
  · simp [h0]
  have h := congrArg (fun ν : Measure X ↦ ν univ) he
  rw [Measure.map_apply_univ (a.aemeasurable_const_smul hy hm), smul_apply, smul_eq_mul] at h
  have hc : c = 1 := (ENNReal.mul_eq_right (mt Measure.measure_univ_eq_zero.mp h0)
    (measure_ne_top μ univ)).mp h.symm
  simpa [hc] using he

end OrbitLift

end MulAction
