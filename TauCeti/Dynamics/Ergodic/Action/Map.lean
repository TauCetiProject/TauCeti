/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor
public import Mathlib.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Measure.Comap

/-!
# Ergodic actions along equivariant maps

Let a group act on two measurable spaces `α` and `β`, and let `f : α → β` be equivariant. Then
ergodicity passes to factors: if `f` is measurable, every translation of `β` is measurable and the
action on `(α, μ)` is ergodic, so is the action on `(β, μ.map f)` (`ErgodicSMul.map`, a special case
of `TauCeti.IsFactorMapSMul.ergodicSMul`).
When `f` is a measurable embedding the converse holds as well: the pushforward is invariant,
respectively ergodic, exactly when `μ` is
(`MeasurableEmbedding.smulInvariantMeasure_map_iff`, `MeasurableEmbedding.ergodicSMul_map_iff`).
This lets ergodicity of a law be checked on whichever of two equivariantly embedded carriers is
more convenient, for instance a structure and its coordinate array.

## Main results

* `ErgodicSMul.map` — the pushforward of an ergodic measure along a measurable equivariant map is
  ergodic, if the translations of the target are measurable;
* `MeasurableEmbedding.smulInvariantMeasure_map_iff` — along an equivariant measurable embedding,
  the pushforward is invariant exactly when the measure is (additive version
  `MeasurableEmbedding.vaddInvariantMeasure_map_iff`);
* `MeasurableEmbedding.exists_smulInvariantMeasure_measurePreserving_iff` characterizes
  invariant measures that lift along an equivariant measurable embedding. The additive
  version is `MeasurableEmbedding.exists_vaddInvariantMeasure_measurePreserving_iff`. Suppose the
  orbit map from the quotient by a point stabilizer is a measurable embedding and the
  orbit has full measure. Then the quotient carries an invariant measure whose
  pushforward is the given invariant measure.
* `MeasurableEmbedding.ergodicSMul_map_iff` — along an equivariant measurable embedding, the
  pushforward is ergodic exactly when the measure is.
* The variants with suffix `_of_surjective` allow different scalar types.
  A surjection sends the source scalars to the target scalars.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3 and §10,
  pp. 356–358 and 386–387. The orbit model is used in the reduction to minimal
  algebraic support and the proof of closedness.
-/

public section

open Filter MeasureTheory Set

variable {G α β : Type*} [SMul G α] [SMul G β] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {f : α → β}

omit [MeasurableSpace α] [MeasurableSpace β] in
/-- Along an equivariant map, taking the preimage under `f` commutes with taking the preimage
under the action. -/
@[to_additive]
private theorem preimage_smul_preimage (hfg : ∀ (g : G) x, f (g • x) = g • f x) (g : G)
    (s : Set β) : (g • ·) ⁻¹' (f ⁻¹' s) = f ⁻¹' ((g • ·) ⁻¹' s) := by
  ext x
  simp [hfg]

/-- **Ergodicity passes to factors**: the pushforward of an ergodic measure along a measurable
equivariant map is ergodic, provided that every translation `(g • ·)` of the target is
measurable. -/
theorem ErgodicSMul.map [MeasurableConstSMul G β] [ErgodicSMul G α μ] (hf : Measurable f)
    (hfg : ∀ (g : G) x, f (g • x) = g • f x) : ErgodicSMul G β (μ.map f) :=
  (TauCeti.IsFactorMapSMul.of_map_smul (hf.measurePreserving μ) hfg).ergodicSMul

namespace MeasurableEmbedding

/-- **Invariance along an equivariant embedding**: the pushforward of a measure along an
equivariant measurable embedding is invariant exactly when the measure is. -/
@[to_additive /-- **Invariance along an equivariant embedding**: the pushforward of a measure
along an equivariant measurable embedding is invariant under an additive action exactly when the
measure is. -/]
theorem smulInvariantMeasure_map_iff (hf : MeasurableEmbedding f)
    (hfg : ∀ (g : G) x, f (g • x) = g • f x) :
    SMulInvariantMeasure G β (μ.map f) ↔ SMulInvariantMeasure G α μ := by
  refine ⟨fun h => ⟨fun g s hs => ?_⟩, fun h => ⟨fun g s hs => ?_⟩⟩
  · -- Write `s` as the preimage of its image, which is measurable.
    rw [← hf.injective.preimage_image s, preimage_smul_preimage hfg, ← hf.map_apply,
      ← hf.map_apply, h.measure_preimage_smul g (hf.measurableSet_image' hs)]
  · rw [hf.map_apply, hf.map_apply, ← preimage_smul_preimage hfg,
      h.measure_preimage_smul g (hf.measurable hs)]

/-- An invariant measure lifts to an invariant measure along an equivariant
measurable embedding exactly when the range has full measure. -/
@[to_additive /-- For an additive action, an invariant measure lifts to an invariant
measure along an equivariant measurable embedding exactly when the range has full measure. -/]
theorem exists_smulInvariantMeasure_measurePreserving_iff {ν : Measure β}
    [SMulInvariantMeasure G β ν] (hf : MeasurableEmbedding f)
    (hfg : ∀ (g : G) x, f (g • x) = g • f x) :
    (∃ μ : Measure α, SMulInvariantMeasure G α μ ∧ MeasurePreserving f μ ν) ↔
      ∀ᵐ y ∂ν, y ∈ range f := by
  constructor
  · rintro ⟨μ, _, hp⟩
    rw [← hp.map_eq]
    exact ae_map_mem_range hf.measurableSet_range hf.measurable.aemeasurable
  · intro h
    have hp := hf.measurePreserving_comap h
    refine ⟨_, ?_, hp⟩
    rw [← hf.smulInvariantMeasure_map_iff hfg, hp.map_eq]
    infer_instance

/-- **Ergodicity along an equivariant embedding**: the pushforward of a measure along an
equivariant measurable embedding is ergodic exactly when the measure is. -/
theorem ergodicSMul_map_iff (hf : MeasurableEmbedding f)
    (hfg : ∀ (g : G) x, f (g • x) = g • f x) :
    ErgodicSMul G β (μ.map f) ↔ ErgodicSMul G α μ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine { toSMulInvariantMeasure := (hf.smulInvariantMeasure_map_iff hfg).1 inferInstance
             aeconst_of_forall_preimage_smul_ae_eq := fun {s} hs hinv => ?_ }
    -- An almost invariant set upstairs is the preimage of its image, which is almost invariant
    -- downstairs.
    have himage : ∀ g : G, (g • ·) ⁻¹' (f '' s) =ᵐ[μ.map f] f '' s := fun g => by
      have hg := hinv g
      rw [← hf.injective.preimage_image s, preimage_smul_preimage hfg] at hg
      exact hf.ae_map_iff.2 hg
    have := aeconst_of_forall_preimage_smul_ae_eq G (hf.measurableSet_image' hs).nullMeasurableSet
      himage
    rwa [← (hf.measurable.measurePreserving μ).aeconst_preimage
      (hf.measurableSet_image' hs).nullMeasurableSet, hf.injective.preimage_image] at this
  · exact { toSMulInvariantMeasure := (hf.smulInvariantMeasure_map_iff hfg).2 inferInstance
            aeconst_of_forall_preimage_smul_ae_eq :=
              (TauCeti.IsFactorMapSMul.of_map_smul (hf.measurable.measurePreserving μ)
                hfg).aeconst_of_forall_preimage_smul_ae_eq }

section Surjective

variable {M N X Y : Type*} [SMul M X] [SMul N Y] [MeasurableSpace X] [MeasurableSpace Y]
  {ν : Measure X} {e : X → Y} {φ : M → N}

/-- An equivariant measurable embedding preserves and reflects invariance
when the map between the acting types is surjective. -/
@[to_additive /-- An equivariant measurable embedding preserves and reflects additive
invariance when the map between the acting types is surjective. -/]
theorem smulInvariantMeasure_map_iff_of_surjective (he : MeasurableEmbedding e)
    (hφ : Function.Surjective φ) (h : ∀ m x, e (m • x) = φ m • e x) :
    SMulInvariantMeasure N Y (ν.map e) ↔ SMulInvariantMeasure M X ν := by
  let : SMul M Y := ⟨fun m y ↦ φ m • y⟩
  have hsmul (m : M) (y : Y) : m • y = φ m • y := rfl
  rw [← he.smulInvariantMeasure_map_iff (G := M) h]
  simp only [smulInvariantMeasure_iff, hφ.forall, hsmul]

/-- An equivariant measurable embedding preserves and reflects ergodicity
when the map between the acting types is surjective. -/
theorem ergodicSMul_map_iff_of_surjective (he : MeasurableEmbedding e)
    (hφ : Function.Surjective φ) (h : ∀ m x, e (m • x) = φ m • e x) :
    ErgodicSMul N Y (ν.map e) ↔ ErgodicSMul M X ν := by
  let : SMul M Y := ⟨fun m y ↦ φ m • y⟩
  have hsmul (m : M) (y : Y) : m • y = φ m • y := rfl
  rw [← he.ergodicSMul_map_iff (G := M) h]
  simp only [ergodicSMul_iff, smulInvariantMeasure_iff, hφ.forall, hsmul]

end Surjective

end MeasurableEmbedding

namespace Subgroup

variable {K X : Type*} [Group K] [MulAction K X] {H : Subgroup K} [MeasurableSpace X]
  {μ : Measure X}

/-- Let `K` act on `X` by measurable translations. If the subgroup `H` of `K` preserves `μ`, the
conjugate subgroup `g H g⁻¹` preserves the image of `μ` under translation by `g`. -/
theorem smulInvariantMeasure_map_conj [MeasurableConstSMul K X] (g : K)
    [SMulInvariantMeasure H X μ] :
    SMulInvariantMeasure (H.map (MulAut.conj g).toMonoidHom) X (μ.map (g • ·)) := by
  refine ((measurableEmbedding_const_smul g).smulInvariantMeasure_map_iff_of_surjective
    ((MulAut.conj g).toMonoidHom.subgroupMap_surjective H) ?_).mpr inferInstance
  intro a y
  simp only [Subgroup.smul_def, MonoidHom.subgroupMap_apply_coe, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, mul_smul, inv_smul_smul]

end Subgroup
