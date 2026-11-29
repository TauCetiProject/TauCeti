/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Topology.Circle.Normalize

/-!
# Archimedean phase of a CM type on the ideles

`TauCeti.CMType.idelePhase` multiplies the normalized infinite coordinates, using the embedding
chosen by the CM type at each place. It is a continuous homomorphism to the circle.
-/

public noncomputable section

open NumberField
open scoped NumberField

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E]

/-- The phase of the coordinate at one infinite place. -/
private def idelePhaseFactor (Φ : CMType E) (w : InfinitePlace E) :
    ContinuousMonoidHom (IdeleGroup (𝓞 E) E) Circle :=
  let f : C(IdeleGroup (𝓞 E) E, ℂ) :=
    ⟨fun x ↦ Φ.completionEmbedding w (w.ideleInfiniteCoord x),
      (Φ.continuous_completionEmbedding w).comp
        (Units.continuous_val.comp w.continuous_ideleInfiniteCoord)⟩
  let hf (x) : f x ≠ 0 := (map_ne_zero (Φ.completionEmbedding w)).2 (Units.ne_zero _)
  { toFun := f.normalizeToCircle hf
    map_one' := Circle.ext (by
      simp only [ContinuousMap.coe_normalizeToCircle_apply, f, ContinuousMap.coe_mk, map_one,
        Units.val_one, norm_one, Complex.ofReal_one, div_one, Circle.coe_one])
    map_mul' x y := Circle.ext (by
      simp only [ContinuousMap.coe_normalizeToCircle_apply, f, ContinuousMap.coe_mk, map_mul,
        Units.val_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm, Circle.coe_mul])
    continuous_toFun := (f.normalizeToCircle hf).continuous }

private theorem coe_idelePhaseFactor_apply (Φ : CMType E) (w : InfinitePlace E)
    (x : IdeleGroup (𝓞 E) E) :
    (idelePhaseFactor Φ w x : ℂ) =
      Φ.completionEmbedding w (w.ideleInfiniteCoord x) /
        ‖(w.ideleInfiniteCoord x : w.Completion)‖ := by
  change (ContinuousMap.normalizeToCircle
    ⟨fun y ↦ Φ.completionEmbedding w (w.ideleInfiniteCoord y), _⟩ _ x : ℂ) = _
  simp only [ContinuousMap.coe_normalizeToCircle_apply, ContinuousMap.coe_mk,
    Φ.norm_completionEmbedding]

/-- The product of the phases of the archimedean coordinates in the given CM type. -/
def idelePhase (Φ : CMType E) : ContinuousMonoidHom (IdeleGroup (𝓞 E) E) Circle :=
  ∏ w : InfinitePlace E, idelePhaseFactor Φ w

/-- The complex value of the phase is the product of the normalized complex coordinates. -/
@[simp] theorem coe_idelePhase_apply (Φ : CMType E) (x : IdeleGroup (𝓞 E) E) :
    (Φ.idelePhase x : ℂ) = ∏ w : InfinitePlace E,
      Φ.completionEmbedding w (w.ideleInfiniteCoord x) /
        ‖(w.ideleInfiniteCoord x : w.Completion)‖ := by
  let ev : ContinuousMonoidHom (IdeleGroup (𝓞 E) E) Circle →* Circle :=
    ⟨⟨fun f ↦ f x, rfl⟩, fun _ _ ↦ rfl⟩
  change ((Circle.coeHom.comp ev) (∏ w : InfinitePlace E, idelePhaseFactor Φ w)) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun w _ ↦ coe_idelePhaseFactor_apply Φ w x

end TauCeti.CMType
