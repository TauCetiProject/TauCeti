/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor

/-!
# Ergodic actions along equivariant maps

Let a group act on two measurable spaces `α` and `β`, and let `f : α → β` be equivariant. Then
ergodicity passes to factors: if the action on `(α, μ)` is ergodic, so is the action on
`(β, μ.map f)` (`ErgodicSMul.map`, a special case of `TauCeti.IsFactorMapSMul.ergodicSMul`).
When `f` is a measurable embedding the converse holds as well: the pushforward is invariant,
respectively ergodic, exactly when `μ` is
(`MeasurableEmbedding.smulInvariantMeasure_map_iff`, `MeasurableEmbedding.ergodicSMul_map_iff`).
This lets ergodicity of a law be checked on whichever of two equivariantly embedded carriers is
more convenient, for instance a structure and its coordinate array.

## Main results

* `ErgodicSMul.map` — the pushforward of an ergodic measure along a measurable equivariant map is
  ergodic;
* `MeasurableEmbedding.smulInvariantMeasure_map_iff` — along an equivariant measurable embedding,
  the pushforward is invariant exactly when the measure is (additive version
  `MeasurableEmbedding.vaddInvariantMeasure_map_iff`);
* `MeasurableEmbedding.ergodicSMul_map_iff` — along an equivariant measurable embedding, the
  pushforward is ergodic exactly when the measure is.
* The variants with suffix `_of_surjective` allow different scalar types.
  A surjection sends the source scalars to the target scalars.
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
equivariant map is ergodic. -/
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
