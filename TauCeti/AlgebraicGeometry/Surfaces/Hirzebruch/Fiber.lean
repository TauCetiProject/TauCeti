/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Fiber
public import TauCeti.AlgebraicGeometry.Surfaces.Hirzebruch.Basic
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# Fibres of Hirzebruch surfaces

The fibre over a field-valued point of the projective line is parametrized by a projective line.
We identify its pullback square and compute the restrictions of the two Picard generators.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace TauCeti.AlgebraicGeometry.hirzebruchSurface

variable (k : Type u) [Field k] (n : ℕ)

/-- The fibre map over `p`, parametrized by the choice of `projectiveBundle.fiberIso`. -/
def fiberToTotalSpace (p : Spec (.of k) ⟶ projectiveLine k) :
    projectiveLine k ⟶ hirzebruchSurface k n :=
  projectiveBundle.fiberToTotalSpace k (bundle k n) p

/-- The fibre map is the specialization of the fixed-rank bundle construction. -/
theorem fiberToTotalSpace_def (p : Spec (.of k) ⟶ projectiveLine k) :
    fiberToTotalSpace k n p = projectiveBundle.fiberToTotalSpace k (bundle k n) p := (rfl)

/-- The parametrized fibre is the pullback of the ruling along the point. -/
theorem isPullback_fiberToTotalSpace (p : Spec (.of k) ⟶ projectiveLine k) :
    IsPullback (fiberToTotalSpace k n p) (projectiveLine k ↘ Spec (.of k)) (projection k n) p := by
  rw [fiberToTotalSpace_def, projection_def]
  exact projectiveBundle.isPullback_fiberToTotalSpace k (bundle k n) p

/-- The fibre map over `p` composes with the ruling projection to the constant map at `p`. -/
@[reassoc (attr := simp)]
theorem fiberToTotalSpace_projection (p : Spec (.of k) ⟶ projectiveLine k) :
    fiberToTotalSpace k n p ≫ projection k n = (projectiveLine k ↘ Spec (.of k)) ≫ p :=
  (isPullback_fiberToTotalSpace k n p).w

/-- For a `k`-rational point `p`, the fibre map `ℙ¹_k ⟶ F_n` is a morphism over `Spec k`. -/
@[reassoc]
theorem fiberToTotalSpace_over {p : Spec (.of k) ⟶ projectiveLine k}
    (hp : p ≫ (projectiveLine k ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    fiberToTotalSpace k n p ≫ (hirzebruchSurface k n ↘ Spec (.of k)) =
      projectiveLine k ↘ Spec (.of k) := by
  rw [over_eq, fiberToTotalSpace_projection_assoc, hp, Category.comp_id]

/-- The parametrized fibre over a rational point maps to the surface over the base field. -/
instance isOver_fiberToTotalSpace (p : Spec (.of k) ⟶ projectiveLine k) [p.IsOver (Spec (.of k))] :
    (fiberToTotalSpace k n p).IsOver (Spec (.of k)) := by
  refine ⟨fiberToTotalSpace_over k n ?_⟩
  simpa only [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using
    (Scheme.Hom.isOver_iff (Spec (.of k)) (f := p)).mp inferInstance

/-- The fibre map over a closed immersion is itself a closed immersion. -/
instance isClosedImmersion_fiberToTotalSpace (p : Spec (.of k) ⟶ projectiveLine k)
    [IsClosedImmersion p] : IsClosedImmersion (fiberToTotalSpace k n p) := by
  rw [fiberToTotalSpace_def]
  infer_instance

/-- Pulling back `𝒪(1)` to the parametrized fibre over any `p` gives `𝒪_{ℙ¹}(1)`. -/
@[simp]
theorem pullback_fiberToTotalSpace_twistingSheaf_one
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (fiberToTotalSpace k n p)).obj
        (twistingSheaf k n 1)) =
      projectiveLine.twistingSheafClass k 1 := by
  rw [fiberToTotalSpace_def, twistingSheaf_def, projectiveLine.twistingSheafClass_eq_mk]
  exact projectiveBundle.pullback_fiberToTotalSpace_twistingSheaf_one k (bundle k n) p

/-- The pullback of the fibre class `f` to the parametrized fibre over any `p` is trivial. -/
@[simp]
theorem pullback_fiberToTotalSpace_fiberClass (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.pullback (fiberToTotalSpace k n p) (fiberClass k n) = 1 := by
  rw [fiberClass_def, ← (isPullback_fiberToTotalSpace k n p).isoPullback_hom_fst,
    ← LineBundleClass.pullback_comp, LineBundleClass.pullback_fst_pullback_eq_one,
    LineBundleClass.pullback_one]

/-- Pulling back `s = [𝒪(1)] - n f` to the parametrized fibre over any `p` gives `𝒪_{ℙ¹}(1)`. -/
@[simp]
theorem pullback_fiberToTotalSpace_negativeSectionClass
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.pullback (fiberToTotalSpace k n p)
        (negativeSectionClass k n) =
      projectiveLine.twistingSheafClass k 1 := by
  rw [pullback_negativeSectionClass, pullback_fiberToTotalSpace_twistingSheaf_one,
    pullback_fiberToTotalSpace_fiberClass, inv_one, one_pow, mul_one]

end TauCeti.AlgebraicGeometry.hirzebruchSurface
