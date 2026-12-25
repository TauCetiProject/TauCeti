/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Bundle.Equivalence
public import TauCeti.MeasureTheory.Measure.Haar.SmulAdd

/-!
# Translations and dilations of rough principal bundles

For `c ≠ 0` and `b` in the finite-dimensional space `E`, the map `φ x = c x + b`
(`TauCeti.smulAddMap`) pulls back a rough bundle on the open set `X`
(`ClosedSubgroup.RoughBundle`) to one on `φ⁻¹ X`, with cover `φ⁻¹ (U i)` and transition maps
`O i j ∘ φ`. For `c = 1` this is a translation and for `b = 0` a dilation.
Isomorphisms pull back as well, so equivalent bundles have equivalent pullbacks.

## Main declarations

* `ClosedSubgroup.RoughBundle.rescale`, `ClosedSubgroup.RoughBundle.Isomorphism.rescale`: the
  pullbacks of rough bundles and of their isomorphisms.
* `ClosedSubgroup.RoughBundle.IsEquivalent.rescale`: the pullback respects equivalence.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {X : Opens E} {μ : Measure E}
  [μ.IsAddHaarMeasure]

namespace RoughBundle

universe w₁ w₂ w

private theorem memWkpLoc_rescale {O : E → Matrix n n 𝕜} {p : ENNReal}
    (h : G.MemWkpLoc 2 p X O μ) {c : ℝ} (hc : c ≠ 0) (b : E) :
    G.MemWkpLoc 2 p (Opens.comap (TauCeti.smulAddMap c b) X) (fun x => O (c • x + b)) μ :=
  (h.comp_add_right (Ω' := Opens.comap (TauCeti.smulAddMap 1 b) X)
    fun x hx => by simpa using hx).comp_smul hc fun x hx => by simpa using hx

/-- The **pullback of a rough bundle** along `x ↦ c x + b`, for `c ≠ 0`. -/
@[expose, simps]
def rescale (P : RoughBundle.{w} G X μ) {c : ℝ} (hc : c ≠ 0) (b : E) :
    RoughBundle.{w} G (Opens.comap (TauCeti.smulAddMap c b) X) μ where
  ι := P.ι
  cover i := Opens.comap (TauCeti.smulAddMap c b) (P.cover i)
  iSup_cover := by rw [← map_iSup, P.iSup_cover]
  transition i j x := P.transition i j (c • x + b)
  memWkpLoc_transition i j := by exact memWkpLoc_rescale (P.memWkpLoc_transition i j) hc b
  ae_transition_self i := by
    simpa using (TauCeti.quasiMeasurePreserving_smulAddMap μ hc b).ae (P.ae_transition_self i)
  ae_transition_mul i j k := by
    simpa using (TauCeti.quasiMeasurePreserving_smulAddMap μ hc b).ae (P.ae_transition_mul i j k)

/-- The members of the cover of the pullback along `x ↦ c x + b` are the preimages. -/
theorem mem_cover_rescale (P : RoughBundle.{w} G X μ) {c : ℝ} (hc : c ≠ 0) (b : E) {i : P.ι}
    {x : E} : x ∈ (P.rescale hc b).cover i ↔ c • x + b ∈ P.cover i := by
  simp

variable {P : RoughBundle.{w₁} G X μ} {Q : RoughBundle.{w₂} G X μ}

/-- The pullback of an isomorphism of rough bundles along `x ↦ c x + b`, for `c ≠ 0`. -/
@[expose, simps]
def Isomorphism.rescale (f : Isomorphism.{w₁, w₂, w} P Q) {c : ℝ} (hc : c ≠ 0) (b : E) :
    Isomorphism.{w₁, w₂, w} (P.rescale hc b) (Q.rescale hc b) where
  κ := f.κ
  cover k := Opens.comap (TauCeti.smulAddMap c b) (f.cover k)
  iSup_cover := by rw [← map_iSup, f.iSup_cover]
  left := f.left
  right := f.right
  cover_le_left k := Opens.comap_mono _ (f.cover_le_left k)
  cover_le_right k := Opens.comap_mono _ (f.cover_le_right k)
  gauge k x := f.gauge k (c • x + b)
  memWkpLoc_gauge k := by exact memWkpLoc_rescale (f.memWkpLoc_gauge k) hc b
  ae_gauge_mul k m := by
    simpa using (TauCeti.quasiMeasurePreserving_smulAddMap μ hc b).ae (f.ae_gauge_mul k m)

/-- The members of the common refinement of the pullback along `x ↦ c x + b` are the preimages. -/
theorem Isomorphism.mem_cover_rescale (f : Isomorphism.{w₁, w₂, w} P Q) {c : ℝ} (hc : c ≠ 0)
    (b : E) {k : f.κ} {x : E} : x ∈ (f.rescale hc b).cover k ↔ c • x + b ∈ f.cover k := by
  simp

/-- Equivalent rough bundles have equivalent pullbacks along `x ↦ c x + b`. -/
theorem IsEquivalent.rescale (h : P.IsEquivalent Q) {c : ℝ} (hc : c ≠ 0) (b : E) :
    (P.rescale hc b).IsEquivalent (Q.rescale hc b) :=
  isEquivalent_iff_nonempty_isomorphism.2 <|
    (isEquivalent_iff_nonempty_isomorphism.1 h).map fun f => f.rescale hc b

end RoughBundle

end ClosedSubgroup
