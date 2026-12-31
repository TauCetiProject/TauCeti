/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Normalizes
import TauCeti.Dynamics.Ergodic.Action.DenseSubgroup
import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Dynamics.Ergodic.Action.UniversalComponents
public import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Probability.Kernel.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.StandardBorel

/-!
# Exact equivariance on a conull set

`exists_ae_ae_eq_map_actionComponentKernel` gives a single function that
recovers the translated component law for `μ`-almost every point and
`m`-almost every element of `K`.
Here `m` can be any s-finite measure on the group `K` that normalizes the action.

For nonzero left-invariant `m`, `exists_conull_forall_map_actionComponentKernel_eq` gives
one conull set.
If `x` and `k • x` belong to this set, their component laws are related by
translation by `k`. This holds for every `k`.

For a single nonsingular translation that normalizes a subgroup, the component law
at almost every translated point is the translate of the original component law
(`MeasureTheory.QuasiMeasurePreserving.ae_actionComponentKernel_smul_eq_map`).

## Implementation notes

The first result averages over `K` with a finite measure equivalent to `m`.
The second uses preservation of the measure class under right translation.

## References

The equivariance of the component laws is used in the
opposite leaf argument of G. A. Margulis and G. M. Tomanov, *Invariant measures for actions
of unipotent groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.
-/

public section

open MeasureTheory Set Filter TauCeti ProbabilityTheory

open scoped Pointwise

namespace TauCeti.NormalizesAction

variable {U K X : Type*} [Group U] [Group K] [MulAction U X] [MulAction K X]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace K] [MeasurableSMul₂ K X]
  {μ : Measure X} [IsFiniteMeasure μ]

private theorem ae_ae_map_swap (m : Measure K) [SFinite m]
    {F : X → ProbabilityMeasure X} (hF : Measurable F)
    (he : ∀ᵐ k ∂m, ∀ᵐ x ∂μ,
      (F (k • x) : Measure X) = (actionComponentKernel U μ x).map (k • ·)) :
    ∀ᵐ x ∂μ, ∀ᵐ k ∂m, (F (k • x) : Measure X) = (actionComponentKernel U μ x).map (k • ·) := by
  let κ := actionComponentKernel U μ
  let P (p : K × X) := F (p.1 • p.2)
  let Q (p : K × X) := ((κ.probabilityMeasure (mβ := aeSMulInvariants U μ)) p.2).map (p.1 • ·)
  have hp : Measurable P := hF.comp measurable_smul
  have hq : Measurable Q :=
    (MeasureTheory.measurable_probabilityMeasure_map_of_measurable_uncurry
      (f := fun k : K ↦ fun x : X ↦ k • x) measurable_smul).comp
        (((κ.measurable_probabilityMeasure (mβ := aeSMulInvariants U μ)).comp
          (measurable_snd.mono le_rfl aeSMulInvariants_le)).prodMk measurable_fst)
  have hm : MeasurableSet {p : K × X | (P p : Measure X) = (Q p : Measure X)} := by
    simp_rw [ProbabilityMeasure.toMeasure_injective.eq_iff]
    exact measurableSet_eq_fun hp hq
  simp only [P, Q, κ, ProbabilityMeasure.toMeasure_map, Kernel.probabilityMeasure_toMeasure] at hm
  exact (Measure.ae_ae_comm hm).mp he

variable [TopologicalSpace X] [BorelSpace X] [PolishSpace X]
  [TopologicalSpace U] [FirstCountableTopology U] [TopologicalSpace.SeparableSpace U]
  [ContinuousSMul U X] [SMulInvariantMeasure U X μ]
  (h : NormalizesAction U K X)

include h

/-- A single selector recovers the translates of almost every component
for almost all elements of the normalizing group. -/
theorem exists_ae_ae_eq_map_actionComponentKernel (μ : Measure X)
    [IsFiniteMeasure μ] [SMulInvariantMeasure U X μ]
    (m : Measure K) [SFinite m] :
    ∃ F : X → Measure X, ∀ᵐ x ∂μ, ∀ᵐ k ∂m,
      F (k • x) = (actionComponentKernel U μ x).map (k • ·) := by
  obtain ⟨m', hm', hm, -⟩ := exists_isFiniteMeasure_absolutelyContinuous m
  let η := (m'.prod μ).map (fun p : K × X ↦ p.1 • p.2)
  have : SMulInvariantMeasure U X η := h.smulInvariantMeasure_map_prod m'
  obtain ⟨D, hD, hd⟩ := exists_countable_dense_subgroup U
  obtain ⟨S, hs, hsel⟩ := exists_conull_forall_ergodicSMul_ae_actionComponentKernel_eq D η
  let F := actionComponentKernel D η
  refine ⟨F, ?_⟩
  have hs' := ae_ae_map_swap (μ := μ) (U := U) m
    (F := F.probabilityMeasure (mβ := aeSMulInvariants D η))
    ((F.measurable_probabilityMeasure (mβ := aeSMulInvariants D η)).mono
      aeSMulInvariants_le le_rfl)
  simp only [Kernel.probabilityMeasure_toMeasure] at hs'
  apply hs'
  have hf : Measurable (fun p : K × X ↦ p.1 • p.2) := measurable_smul
  have hgood := Measure.ae_ae_of_ae_prod (ae_of_ae_map hf.aemeasurable hs)
  filter_upwards [hm.ae_le hgood] with k hk
  apply ae_eq_map_actionComponentKernel U
    (ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := U) (μ := μ))
    (F.measurable.mono aeSMulInvariants_le le_rfl)
    (measurable_const_smul k) hk
  intro ν hν her hsν
  have : IsProbabilityMeasure (ν.map (k • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul k).aemeasurable).mpr hν
  have := h.ergodicSMul_map (μ := ν) k
  exact ae_of_ae_map (measurable_const_smul k).aemeasurable (hsel _ inferInstance
    (D.ergodicSMul_of_dense (μ := ν.map (k • ·)) hd)
    ((measurableEmbedding_const_smul k).ae_map_iff.mpr hsν))

/-- The component map is equivariant whenever both points lie in a single
conull set. The exceptional set is independent of the group element. -/
theorem exists_conull_forall_map_actionComponentKernel_eq (μ : Measure X)
    [IsFiniteMeasure μ] [SMulInvariantMeasure U X μ]
    [MeasurableMul₂ K] [MeasurableInv K] (m : Measure K) [SFinite m] [NeZero m]
    [m.IsMulLeftInvariant] :
    ∃ Q : Set X, (∀ᵐ x ∂μ, x ∈ Q) ∧ ∀ x ∈ Q, ∀ k : K, k • x ∈ Q →
      (actionComponentKernel U μ x).map (k • ·) = actionComponentKernel U μ (k • x) := by
  obtain ⟨F, hF⟩ := h.exists_ae_ae_eq_map_actionComponentKernel μ m
  refine ⟨{x | ∀ᵐ b ∂m, F (b • x) = (actionComponentKernel U μ x).map (b • ·)},
    hF, fun x hx k hk ↦ ?_⟩
  simp only [mem_ofPred_eq] at hx hk
  obtain ⟨b, hb, hbk⟩ := (hk.and ((quasiMeasurePreserving_mul_right m k).ae hx)).exists
  rw [← mul_smul] at hb
  have hmap := congrArg (fun ν : Measure X ↦ ν.map (b⁻¹ • ·)) (hbk.symm.trans hb)
  simp only [Measure.map_map (measurable_const_smul _) (measurable_const_smul _)] at hmap
  simpa [Function.comp_def, mul_smul] using hmap

end TauCeti.NormalizesAction

namespace MeasureTheory.QuasiMeasurePreserving

/-- A nonsingular translation by an element of the normalizer of `P` transports
the `P`-component measure at almost every point to that at its translate. -/
theorem ae_actionComponentKernel_smul_eq_map {G X : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [PolishSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [IsFiniteMeasure μ]
    {P : Subgroup G} [SMulInvariantMeasure P X μ]
    [FirstCountableTopology P] [TopologicalSpace.SeparableSpace P]
    {g : G} (hg : QuasiMeasurePreserving (g • ·) μ μ)
    (hn : g ∈ Subgroup.normalizer (P : Set G)) :
    ∀ᵐ x ∂μ, actionComponentKernel P μ (g • x) = (actionComponentKernel P μ x).map (g • ·) := by
  let K := Subgroup.normalizer (P : Set G)
  let k : K := ⟨g, hn⟩
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have h : NormalizesAction P K X := .of_le_normalizer le_rfl
  -- The selector only needs to agree at the identity and at this normalizer element.
  obtain ⟨F, hF⟩ := h.exists_ae_ae_eq_map_actionComponentKernel μ
    (Measure.dirac 1 + Measure.dirac k)
  simp only [ae_add_measure_iff] at hF
  filter_upwards [hF, hg.ae hF] with x hx hx'
  have hk := eventually_pure.mp (hx.2.filter_mono (Measure.pure_le_ae_dirac k))
  have h1 := eventually_pure.mp (hx'.1.filter_mono (Measure.pure_le_ae_dirac 1))
  simp only [one_smul, Measure.map_id'] at h1
  exact h1.symm.trans hk

end MeasureTheory.QuasiMeasurePreserving
