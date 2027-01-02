/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Constructions.Baire.Haar
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Product measures on groups: skew translations, factorization and strong measurability

On a product `G × H` of right invariant s-finite measures, a skew translation
`(x, y) ↦ (x * a, y * g x)` with measurable `g` preserves the product measure, since it translates
the base and each fibre. For the same reason a skew product `(x, z) ↦ (T x, f x * z)`, for a
measure-preserving map `T` between two base spaces and a left invariant measure on the fibre,
carries the product measure over the first base to the one over the second. Likewise, on a product
`μ.prod P` with `μ` right invariant and `P` arbitrary, translating the first coordinate by a
constant or by a further variable preserves almost everywhere strong measurability.

Suppose `G` is a σ-compact group with measurable multiplication `MeasurableMul₂ G` and measurable
inversion, and `F` is a σ-compact space, where both are R₁ spaces (for instance Hausdorff) whose
open sets are measurable. A measure on `G × F` that is finite on compact sets and invariant under
left translations in the first factor is the product of any chosen Haar measure on `G` and a
transverse measure finite on compact sets. The transverse factor is unique among s-finite measures.
The proof restricts the first coordinate to a closed compact cell of positive Haar measure, takes
the second marginal, and normalizes by the Haar measure of the cell.
The comparison over compact windows uses Mathlib's
`MeasureTheory.measure_eq_div_smul` from `Mathlib.MeasureTheory.Group.Prod`.

On a locally compact Hausdorff group `G` that is not assumed second countable, `borel (G × G)` can
be strictly larger than the product σ-algebra `borel G × borel G`, so `G` need not satisfy
`MeasurableMul₂ G` and the measurable-group product lemmas in `Mathlib.MeasureTheory.Group.Prod` do
not apply directly.

When `G` is σ-compact and `μ` is a regular Haar measure, Haar completion regularity
(`MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_baire`) resolves this obstacle: any
`μ`-almost everywhere strongly measurable function `f : G → β` agrees outside a Baire `μ`-null set
`N` with a function `g` strongly measurable for `TauCeti.baire G`. Along a continuous map
`Φ : X × Y → G` out of a product of σ-compact spaces (`T2Space Y`), `g ∘ Φ` is strongly measurable
for the product σ-algebra (`Continuous.measurable_baire_prod_of_sigmaCompact`), and `Φ ⁻¹' N` is
measurable in `X × Y` of product measure zero whenever almost every horizontal slice of `Φ` is
quasi-measure-preserving into `μ`. In particular, `(x, y) ↦ f (x⁻¹ * y)`, `(x, y) ↦ f (y⁻¹ * x)`,
`(x, y) ↦ f (x * y)`, and `(x, y) ↦ f (y * x)` are almost everywhere strongly measurable for
product measures without `MeasurableMul₂ G`.

## Main results

* `MeasureTheory.AEStronglyMeasurable.comp_continuous_prod_of_sigmaCompact`: product
  `AEStronglyMeasurable` for `f ∘ Φ` along continuous slicewise quasi-measure-preserving maps into a
  σ-compact locally compact Hausdorff group.
* `MeasureTheory.AEStronglyMeasurable.comp_div_fst` and
  `MeasureTheory.AEStronglyMeasurable.comp_div_fst_prod`: for a right invariant `μ` on a measurable
  group, `(x, ω) ↦ f (x / a, ω)` and `((x, ω), a) ↦ f (x / a, ω)` are almost everywhere strongly
  measurable whenever `f` is, for `μ.prod P` and `(μ.prod P).prod ν`; their additive forms are
  `MeasureTheory.AEStronglyMeasurable.comp_sub_fst` and
  `MeasureTheory.AEStronglyMeasurable.comp_sub_fst_prod`.
* `TauCeti.measurePreserving_skew_mul_right`: for right invariant s-finite measures,
  `(x, y) ↦ (x * a, y * g x)` preserves the product measure for measurable `g`; its additive form
  is `TauCeti.measurePreserving_skew_add_right`.
* `TauCeti.measurePreserving_skew_mul_left`: if `T` carries `μ` to `μ'` and `ν` is left invariant,
  the skew product `(x, z) ↦ (T x, f x * z)` carries `μ.prod ν` to `μ'.prod ν` for measurable `f`;
  its additive form is `TauCeti.measurePreserving_skew_add_left`.
* `MeasureTheory.Measure.measurePreserving_prod_apply_inv_inv`: for s-finite measures invariant
  under inversion, `(u, h) ↦ (φ h u⁻¹, h⁻¹)` preserves the product measure when `φ` is jointly
  measurable and every `φ h` preserves the first measure; its additive form is
  `MeasureTheory.Measure.measurePreserving_prod_apply_neg_neg`.
* `MeasureTheory.Measure.isMulLeftInvariant_map_fst_restrict_prod` and
  `MeasureTheory.Measure.isAddLeftInvariant_map_fst_restrict_prod`: first-coordinate invariance
  passes to the first marginal of the measure restricted to a measurable transverse window.
* `MeasureTheory.Measure.exists_eq_prod_of_map_mul_fst_eq` and
  `MeasureTheory.Measure.existsUnique_eq_prod_of_map_mul_fst_eq`: existence and uniqueness of the
  transverse factor of a measure invariant under translations in the first coordinate; their
  additive forms are `MeasureTheory.Measure.exists_eq_prod_of_map_add_fst_eq` and
  `MeasureTheory.Measure.existsUnique_eq_prod_of_map_add_fst_eq`.
* `MeasureTheory.Measure.exists_isHaarMeasure_eq_prod`: a Haar measure on a product of σ-compact
  groups, the first of which satisfies `MeasurableMul₂`, is a product of Haar measures; its additive
  form is `MeasureTheory.Measure.exists_isAddHaarMeasure_eq_prod`.
* `MeasureTheory.AEStronglyMeasurable.comp_inv_mul_prod`,
  `MeasureTheory.AEStronglyMeasurable.comp_inv_mul_swap_prod`,
  `MeasureTheory.AEStronglyMeasurable.comp_mul_prod`, and
  `MeasureTheory.AEStronglyMeasurable.comp_mul_swap_prod`: product strong measurability of
  `(x, y) ↦ f (x⁻¹ * y)`, `(x, y) ↦ f (y⁻¹ * x)`, `(x, y) ↦ f (x * y)`, and `(x, y) ↦ f (y * x)`.

## References

* D. H. Fremlin, *Measure Theory*, Vol. 4, Torres Fremlin (2003), §443M.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press (2016), §2.5.
* `MeasureTheory.Measure.measurePreserving_prod_apply_inv_inv` is generalised from the inversion of
  the measure `du dh` on the fixer `U⁰ ι(U(κ))` of the Bessel frame in the proof of
  `New.RealPlace.lintegral_lintegral_gramSection_le` in `src/New/Spanning/Bessel/SobolevBound.lean`
  of leanprover-community/riemann-hypothesis at `bc0e48a9c6`
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright 2026
  Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983.
-/

public section

open Function Set
open scoped ENNReal

namespace MeasureTheory

variable {X Y G β : Type*}
  [TopologicalSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [SigmaCompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [TopologicalSpace β]

/-- **Product strong measurability via Baire completion regularity.** Let `G` be a σ-compact locally
compact Hausdorff group with a regular Haar measure `μ`, and let `Φ : X × Y → G` be a continuous map
from a product of σ-compact spaces (`T2Space Y`) such that for `ν`-almost every `x : X`,
`y ↦ Φ (x, y)` is quasi-measure-preserving from `η` to `μ`. Then `f ∘ Φ` is `(ν.prod η)`-almost
everywhere strongly measurable for every `μ`-almost everywhere strongly measurable `f : G → β`,
without assuming `borel (X × Y) = borel X × borel Y`. -/
theorem AEStronglyMeasurable.comp_continuous_prod_of_sigmaCompact {ν : Measure X} {η : Measure Y}
    {f : G → β} (hf : AEStronglyMeasurable f μ) {Φ : X × Y → G} (hΦ : Continuous Φ)
    (hslice : ∀ᵐ x ∂ν, QuasiMeasurePreserving (fun y => Φ (x, y)) η μ) :
    AEStronglyMeasurable (f ∘ Φ) (ν.prod η) := by
  obtain ⟨g, N, hg, -, hNb, hN0, hfg⟩ := hf.exists_stronglyMeasurable_baire
  have hΦm : @Measurable (X × Y) G Prod.instMeasurableSpace (TauCeti.baire G) Φ :=
    hΦ.measurable_baire_prod_of_sigmaCompact
  refine (hg.comp_measurable hΦm).aestronglyMeasurable.congr ?_
  have hM0 : (ν.prod η) (Φ ⁻¹' N) = 0 := by
    refine Measure.measure_prod_null_of_ae_null (hΦm hNb) ?_
    filter_upwards [hslice] with x hx
    exact hx.preimage_null hN0
  exact ae_iff.2 (measure_mono_null (fun _ hp => hfg (Ne.symm hp)) hM0)

/-- On a σ-compact locally compact Hausdorff group `G` with a regular Haar measure `μ`,
`(x, y) ↦ f (x⁻¹ * y)` is `(ν.prod μ)`-almost everywhere strongly measurable for any measure `ν` on
`G` and any `μ`-almost everywhere strongly measurable `f`. -/
theorem AEStronglyMeasurable.comp_inv_mul_prod {ν : Measure G} {f : G → β}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun q : G × G => f (q.1⁻¹ * q.2)) (ν.prod μ) :=
  hf.comp_continuous_prod_of_sigmaCompact (continuous_fst.inv.mul continuous_snd)
    (.of_forall fun x => (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving)

/-- On a σ-compact locally compact Hausdorff group `G` with a regular Haar measure `μ`, the
convolution translate `(x, y) ↦ f (y⁻¹ * x)` is `(ν.prod μ)`-almost everywhere strongly measurable
for any measure `ν` on `G` and any `μ`-almost everywhere strongly measurable `f`. -/
theorem AEStronglyMeasurable.comp_inv_mul_swap_prod {ν : Measure G} {f : G → β}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun q : G × G => f (q.2⁻¹ * q.1)) (ν.prod μ) :=
  hf.comp_continuous_prod_of_sigmaCompact (continuous_snd.inv.mul continuous_fst)
    (.of_forall fun x => Measure.quasiMeasurePreserving_inv_mul_of_regular μ x)

/-- On a σ-compact locally compact Hausdorff group `G` with a regular Haar measure `μ`,
`(x, y) ↦ f (x * y)` is `(ν.prod μ)`-almost everywhere strongly measurable for any measure `ν` on
`G` and any `μ`-almost everywhere strongly measurable `f`. -/
theorem AEStronglyMeasurable.comp_mul_prod {ν : Measure G} {f : G → β}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun q : G × G => f (q.1 * q.2)) (ν.prod μ) :=
  hf.comp_continuous_prod_of_sigmaCompact continuous_mul
    (.of_forall fun x => (measurePreserving_mul_left μ x).quasiMeasurePreserving)

/-- On a σ-compact locally compact Hausdorff group `G` with a regular Haar measure `μ`,
`(x, y) ↦ f (y * x)` is `(ν.prod μ)`-almost everywhere strongly measurable for any measure `ν` on
`G` and any `μ`-almost everywhere strongly measurable `f`. -/
theorem AEStronglyMeasurable.comp_mul_swap_prod {ν : Measure G} {f : G → β}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun q : G × G => f (q.2 * q.1)) (ν.prod μ) :=
  hf.comp_continuous_prod_of_sigmaCompact (continuous_snd.mul continuous_fst)
    (.of_forall fun x => Measure.quasiMeasurePreserving_mul_right_of_regular μ x)

end MeasureTheory

namespace MeasureTheory

variable {G Ω β : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [TopologicalSpace β]
  {μ : Measure G} [SFinite μ] [μ.IsMulRightInvariant] {P : Measure Ω} [SFinite P]
  {f : G × Ω → β}

/-- For a right invariant measure `μ`, translating the first coordinate,
`(x, ω) ↦ f (x / a, ω)`, preserves almost everywhere strong measurability for `μ.prod P`. -/
@[to_additive /-- For a right invariant measure `μ`, translating the first coordinate,
`(x, ω) ↦ f (x - a, ω)`, preserves almost everywhere strong measurability for `μ.prod P`. -/]
theorem AEStronglyMeasurable.comp_div_fst [MeasurableMul G]
    (hf : AEStronglyMeasurable f (μ.prod P)) (a : G) :
    AEStronglyMeasurable (fun z : G × Ω => f (z.1 / a, z.2)) (μ.prod P) :=
  hf.comp_measurePreserving ((measurePreserving_div_right μ a).prod (.id P))

/-- For a right invariant measure `μ`, translating the first coordinate by a further variable,
`((x, ω), a) ↦ f (x / a, ω)`, preserves almost everywhere strong measurability, from `μ.prod P`
to `(μ.prod P).prod ν`. -/
@[to_additive comp_sub_fst_prod
/-- For a right invariant measure `μ`, translating the first coordinate by a further variable,
`((x, ω), a) ↦ f (x - a, ω)`, preserves almost everywhere strong measurability, from `μ.prod P`
to `(μ.prod P).prod ν`. -/]
theorem AEStronglyMeasurable.comp_div_fst_prod [MeasurableMul₂ G] [MeasurableInv G]
    {ν : Measure G} [SFinite ν] (hf : AEStronglyMeasurable f (μ.prod P)) :
    AEStronglyMeasurable (fun q : (G × Ω) × G => f (q.1.1 / q.2, q.1.2)) ((μ.prod P).prod ν) :=
  hf.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prod_of_left (by fun_prop)
    (.of_forall fun a => ((measurePreserving_div_right μ a).prod (.id P)).quasiMeasurePreserving))

end MeasureTheory

namespace MeasureTheory.Measure

variable {G F : Type*}

/-- If a measure is invariant under left multiplication in the first factor, its first marginal
after restriction to `univ ×ˢ T` for measurable `T` is left invariant. -/
@[to_additive isAddLeftInvariant_map_fst_restrict_prod
/-- If a measure is invariant under left addition in the first factor, its first marginal after
restriction to `univ ×ˢ T` for measurable `T` is left invariant. -/]
theorem isMulLeftInvariant_map_fst_restrict_prod
    [Mul G] [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace F]
    (μ : Measure (G × F))
    (hμ : ∀ a : G, μ.map (fun p ↦ (a * p.1, p.2)) = μ)
    {T : Set F} (hT : MeasurableSet T) :
    ((μ.restrict (univ ×ˢ T)).map Prod.fst).IsMulLeftInvariant := by
  refine ⟨fun a ↦ ?_⟩
  ext A hA
  rw [map_apply (measurable_const_mul a) hA,
    map_fst_restrict_prod_apply μ univ T (hA.preimage (measurable_const_mul a)), inter_univ,
    map_fst_restrict_prod_apply μ univ T hA, inter_univ]
  have heq := congrArg (fun m : Measure (G × F) ↦ m (A ×ˢ T)) (hμ a)
  rwa [map_apply ((measurable_fst.const_mul a).prodMk measurable_snd) (hA.prod hT),
    ← prod_preimage_left] at heq

variable [TopologicalSpace G] [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] [OpensMeasurableSpace G] [R1Space G] [SigmaCompactSpace G]
  [TopologicalSpace F] [MeasurableSpace F]

@[to_additive measure_prod_eq_of_subset_compact_add]
private theorem measure_prod_eq_of_subset_compact (η : Measure G) [η.IsHaarMeasure]
    (μ : Measure (G × F)) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ a : G, μ.map (fun p ↦ (a * p.1, p.2)) = μ)
    {C : Set G} (hC : MeasurableSet C) (hC0 : η C ≠ 0) (hCfin : η C ≠ ∞)
    (A : Set G) (hA : MeasurableSet A) (T : Set F) (hT : MeasurableSet T)
    (K : Set F) (hK : IsCompact K) (hTK : T ⊆ K) :
    μ (A ×ˢ T) = η A * ((η C)⁻¹ * μ (C ×ˢ T)) := by
  let mT := (μ.restrict (univ ×ˢ T)).map Prod.fst
  have : IsFiniteMeasureOnCompacts mT :=
    isFiniteMeasureOnCompacts_map_fst_restrict_prod μ hK hTK
  have : mT.IsMulLeftInvariant := isMulLeftInvariant_map_fst_restrict_prod μ hμ hT
  have hmarg := congrArg (fun m : Measure G ↦ m A) (measure_eq_div_smul mT η hC0 hCfin)
  simp only [mT, smul_apply, smul_eq_mul, map_fst_restrict_prod_apply μ univ T hC,
    map_fst_restrict_prod_apply μ univ T hA, inter_univ, ENNReal.div_eq_inv_mul] at hmarg
  exact hmarg.trans (mul_comm _ _)

variable [OpensMeasurableSpace F] [R1Space F] [SigmaCompactSpace F]

/-- A measure finite on compact sets and invariant under all left translations in the first
factor is a product of any chosen Haar measure and a transverse measure finite on compact sets. -/
@[to_additive exists_eq_prod_of_map_add_fst_eq
/-- A measure finite on compact sets and invariant under all translations in the first factor is
a product of any chosen additive Haar measure and a transverse measure finite on compact sets. -/]
theorem exists_eq_prod_of_map_mul_fst_eq (η : Measure G) [η.IsHaarMeasure]
    (μ : Measure (G × F)) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ a : G, μ.map (fun p ↦ (a * p.1, p.2)) = μ) :
    ∃ ν : Measure F, IsFiniteMeasureOnCompacts ν ∧ μ = η.prod ν := by
  obtain ⟨C, hC, hCm, hC0⟩ : ∃ C : Set G, IsCompact C ∧ MeasurableSet C ∧ η C ≠ 0 := by
    obtain ⟨C, hC, hC0⟩ := η.exists_isCompact_measure_ne_zero (NeZero.ne η)
    exact ⟨closure C, hC.closure, isClosed_closure.measurableSet,
      (measure_pos_of_superset subset_closure hC0).ne'⟩
  let ν₀ := (μ.restrict (C ×ˢ univ)).map Prod.snd
  let ν := (η C)⁻¹ • ν₀
  have : IsFiniteMeasureOnCompacts ν₀ :=
    isFiniteMeasureOnCompacts_map_snd_restrict_prod μ hC Subset.rfl
  have hνfin : IsFiniteMeasureOnCompacts ν :=
    IsFiniteMeasureOnCompacts.smul ν₀ (ENNReal.inv_ne_top.mpr hC0)
  have hν (T : Set F) (hT : MeasurableSet T) :
      ν T = (η C)⁻¹ * μ (C ×ˢ T) := by
    rw [smul_apply, smul_eq_mul, map_snd_restrict_prod_apply μ _ _ hT, inter_univ]
  refine ⟨ν, hνfin, ?_⟩
  symm
  apply prod_eq
  intro A T hA hT
  let Tn (n : ℕ) := T ∩ closure (compactCovering F n)
  have hTm (n : ℕ) : MeasurableSet (Tn n) := hT.inter isClosed_closure.measurableSet
  have hTn : Monotone Tn := fun n m hnm ↦ inter_subset_inter_right _
    (closure_mono (compactCovering_subset F hnm))
  have hcover : ⋃ n, Tn n = T := by simp [Tn, ← inter_iUnion, iUnion_closure_compactCovering]
  have hprod : ⋃ n, A ×ˢ Tn n = A ×ˢ T := by rw [← prod_iUnion, hcover]
  have hAn : Monotone (fun n ↦ A ×ˢ Tn n) := fun i j hij ↦
    Set.prod_mono Subset.rfl (hTn hij)
  have hνsup : ν T = ⨆ n, ν (Tn n) := by rw [← hcover, hTn.measure_iUnion]
  calc
    μ (A ×ˢ T) = ⨆ n, μ (A ×ˢ Tn n) := by rw [← hprod, hAn.measure_iUnion]
    _ = ⨆ n, η A * ν (Tn n) := by
      apply iSup_congr
      intro n
      rw [hν (Tn n) (hTm n)]
      exact measure_prod_eq_of_subset_compact η μ hμ hCm hC0 hC.measure_ne_top A hA (Tn n) (hTm n)
        _ (isCompact_compactCovering F n).closure inter_subset_right
    _ = η A * ν T := by rw [← ENNReal.mul_iSup, ← hνsup]

/-- For a measure finite on compact sets and invariant under all left translations in the first
factor, the transverse factor exists and is unique among s-finite measures. -/
@[to_additive existsUnique_eq_prod_of_map_add_fst_eq
/-- For a measure finite on compact sets and invariant under all translations in the first factor,
the transverse factor exists and is unique among s-finite measures. -/]
theorem existsUnique_eq_prod_of_map_mul_fst_eq (η : Measure G) [η.IsHaarMeasure]
    (μ : Measure (G × F)) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ a : G, μ.map (fun p ↦ (a * p.1, p.2)) = μ) :
    ∃! ν : Measure F, SFinite ν ∧ μ = η.prod ν := by
  obtain ⟨ν, hν, hμν⟩ := exists_eq_prod_of_map_mul_fst_eq η μ hμ
  have := hν
  refine ⟨ν, ⟨inferInstance, hμν⟩, ?_⟩
  intro ν' hν'
  have := hν'.1
  apply eq_of_prod_eq_left (μ := η)
  · obtain ⟨C, hC, hC0⟩ := η.exists_isCompact_measure_ne_zero (NeZero.ne η)
    exact ⟨C, hC0, hC.measure_ne_top⟩
  · exact hν'.2.symm.trans hμν

/-- **A Haar measure on a product is a product of Haar measures.** On a product of σ-compact
topological groups `G` and `H`, where `G` satisfies `MeasurableMul₂ G` (for instance because it is
second countable), the Haar measure on `G` can be prescribed. -/
@[to_additive exists_isAddHaarMeasure_eq_prod
/-- **An additive Haar measure on a product is a product of additive Haar measures.** On a product
of σ-compact topological additive groups `G` and `H`, where `G` satisfies `MeasurableAdd₂ G` (for
instance because it is second countable), the Haar measure on `G` can be prescribed. -/]
theorem exists_isHaarMeasure_eq_prod {G H : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] [TopologicalSpace H] [Group H] [IsTopologicalGroup H] [SigmaCompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (η : Measure G) [η.IsHaarMeasure] (ρ : Measure (G × H)) [ρ.IsHaarMeasure] :
    ∃ ν : Measure H, ν.IsHaarMeasure ∧ ρ = η.prod ν := by
  have hρ (a : G) : ρ.map (fun p ↦ (a * p.1, p.2)) = ρ := by
    simpa [Prod.mul_def] using map_mul_left_eq_self ρ (a, 1)
  obtain ⟨ν, _, hν⟩ := exists_eq_prod_of_map_mul_fst_eq η ρ hρ
  refine ⟨ν, { map_mul_left_eq_self := fun b ↦ ?_, open_pos := fun U hU hne h0 ↦ ?_ }, hν⟩
  · obtain ⟨C, hC, hC0⟩ := η.exists_isCompact_measure_ne_zero (NeZero.ne η)
    refine map_eq_self_of_prod_map_right (measurable_const_mul b).aemeasurable
      ⟨C, hC0, hC.measure_ne_top⟩ ?_
    rw [← hν]
    simpa [Prod.mul_def, Prod.map_def] using map_mul_left_eq_self ρ (1, b)
  · refine (isOpen_univ.prod hU).measure_ne_zero ρ (Set.univ_nonempty.prod hne) ?_
    rw [hν, prod_prod, h0, mul_zero]

end MeasureTheory.Measure

open MeasureTheory

namespace TauCeti

/-- On a product of right invariant s-finite measures, the skew translation
`(x, y) ↦ (x * a, y * g x)` preserves the product measure for every measurable `g`: it translates
the base and each fibre. -/
@[to_additive /-- On a product of right invariant s-finite measures, the skew translation
`(x, y) ↦ (x + a, y + g x)` preserves the product measure for every measurable `g`: it translates
the base and each fibre. -/]
theorem measurePreserving_skew_mul_right {G H : Type*} [MeasurableSpace G] [Mul G]
    [MeasurableMul G] [MeasurableSpace H] [Mul H] [MeasurableMul₂ H] (μ : Measure G)
    (ν : Measure H) [SFinite μ] [SFinite ν] [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]
    (a : G) {g : G → H} (hg : Measurable g) :
    MeasurePreserving (fun p : G × H ↦ (p.1 * a, p.2 * g p.1)) (μ.prod ν) (μ.prod ν) :=
  (measurePreserving_mul_right μ a).skew_product (g := fun x y ↦ y * g x)
    (measurable_snd.mul (hg.comp measurable_fst))
    (Filter.Eventually.of_forall fun x ↦ (measurePreserving_mul_right ν (g x)).map_eq)

/-- If `T : X → Y` carries the s-finite measure `μ` to `μ'`, the skew product
`(x, z) ↦ (T x, f x * z)` carries `μ.prod ν` to `μ'.prod ν` for every s-finite measure `ν` on the
fibre that is invariant under left translations. -/
@[to_additive /-- If `T : X → Y` carries the s-finite measure `μ` to `μ'`, the skew product
`(x, z) ↦ (T x, f x + z)` carries `μ.prod ν` to `μ'.prod ν` for every s-finite measure `ν` on the
fibre that is invariant under left translations. -/]
theorem measurePreserving_skew_mul_left {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] [Mul G] [MeasurableMul₂ G] {μ : Measure X} [SFinite μ] {μ' : Measure Y}
    {ν : Measure G} [SFinite ν] [ν.IsMulLeftInvariant] {T : X → Y} {f : X → G}
    (hT : MeasurePreserving T μ μ') (hf : Measurable f) :
    MeasurePreserving (fun q : X × G ↦ (T q.1, f q.1 * q.2)) (μ.prod ν) (μ'.prod ν) :=
  hT.skew_product (g := fun x z ↦ f x * z) (by fun_prop)
    (.of_forall fun x ↦ (measurePreserving_mul_left ν (f x)).map_eq)

end TauCeti

namespace MeasureTheory.Measure

/-- **Inversion twisted by measure-preserving fibre maps preserves product measures.** Let `ν` on
`U` and `μ` on `H` be s-finite and invariant under inversion, and let `φ : H → U → U` be jointly
measurable with every `φ h` preserving `ν`. Then `(u, h) ↦ (φ h u⁻¹, h⁻¹)` preserves `ν.prod μ`. -/
@[to_additive measurePreserving_prod_apply_neg_neg
/-- **Negation twisted by measure-preserving fibre maps preserves product measures.** Let `ν` on
`U` and `μ` on `H` be s-finite and invariant under negation, and let `φ : H → U → U` be jointly
measurable with every `φ h` preserving `ν`. Then `(u, h) ↦ (φ h (-u), -h)` preserves `ν.prod μ`. -/]
theorem measurePreserving_prod_apply_inv_inv {U H : Type*} [MeasurableSpace U]
    [MeasurableSpace H] [InvolutiveInv U] [MeasurableInv U] [InvolutiveInv H] [MeasurableInv H]
    {ν : Measure U} {μ : Measure H} [SFinite ν] [SFinite μ] [ν.IsInvInvariant] [μ.IsInvInvariant]
    {φ : H → U → U} (hmeas : Measurable (Function.uncurry φ))
    (hν : ∀ h, MeasurePreserving (φ h) ν ν) :
    MeasurePreserving (fun q : U × H ↦ (φ q.2 q.1⁻¹, q.2⁻¹)) (ν.prod μ) (ν.prod μ) := by
  have hg : Measurable (Function.uncurry fun (h : H) (u : U) ↦ φ h u⁻¹) :=
    hmeas.comp (measurable_fst.prodMk (measurable_inv.comp measurable_snd))
  -- Over `h ↦ h⁻¹`, each fibre is moved by `u ↦ φ h u⁻¹`, which preserves `ν`.
  have hskew := (measurePreserving_inv μ).skew_product (μc := ν) (μd := ν) hg
    (.of_forall fun h ↦ ((hν h).comp (measurePreserving_inv ν)).map_eq)
  convert measurePreserving_swap.comp (hskew.comp measurePreserving_swap) using 1
  ext q <;> simp

end MeasureTheory.Measure
