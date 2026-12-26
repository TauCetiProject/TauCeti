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

Over a local-ring-valued point the fibre is parametrized by a projective line.
We identify its pullback square and compute the restrictions of the classes `s` and `f`
(`negativeSectionClass`, `fiberClass`).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace TauCeti.AlgebraicGeometry.hirzebruchSurface

variable (R : Type u) [CommRing R] (k : Type u) [CommRing k] [IsLocalRing k] (n : ℕ)

/-- The fibre map over `p`, parametrized by the choice of `projectiveBundle.fiberIso`. -/
def fiberToTotalSpace (p : Spec (.of k) ⟶ projectiveLine R) :
    projectiveLine k ⟶ hirzebruchSurface R n :=
  projectiveBundle.fiberToTotalSpace k (bundle R n).obj p
    ((bundle R n).rank_apply _)

/-- The fibre map is the specialization of the fixed-rank bundle construction. -/
theorem fiberToTotalSpace_def (p : Spec (.of k) ⟶ projectiveLine R) :
    fiberToTotalSpace R k n p = projectiveBundle.fiberToTotalSpace k (bundle R n).obj p
    ((bundle R n).rank_apply _) := (rfl)

/-- The parametrized fibre is the pullback of the ruling along the point. -/
theorem isPullback_fiberToTotalSpace (p : Spec (.of k) ⟶ projectiveLine R) :
    IsPullback (fiberToTotalSpace R k n p) (projectiveLine k ↘ Spec (.of k))
      (projection R n) p := by
  rw [fiberToTotalSpace_def, projection_def]
  exact projectiveBundle.isPullback_fiberToTotalSpace k (bundle R n).obj p
    ((bundle R n).rank_apply _)

/-- The fibre map over `p` composes with the ruling projection to the constant map at `p`. -/
@[reassoc (attr := simp)]
theorem fiberToTotalSpace_projection (p : Spec (.of k) ⟶ projectiveLine R) :
    fiberToTotalSpace R k n p ≫ projection R n = (projectiveLine k ↘ Spec (.of k)) ≫ p :=
  (isPullback_fiberToTotalSpace R k n p).w

/-- The fibre map over a closed immersion is itself a closed immersion. -/
instance isClosedImmersion_fiberToTotalSpace (p : Spec (.of k) ⟶ projectiveLine R)
    [IsClosedImmersion p] : IsClosedImmersion (fiberToTotalSpace R k n p) := by
  rw [fiberToTotalSpace_def]
  infer_instance

/-- Pulling back `𝒪(m)` to the parametrized fibre over any `p` gives `𝒪_{ℙ¹}(m)`. -/
@[simp]
theorem pullback_fiberToTotalSpace_twistingSheaf (m : ℤ)
    (p : Spec (.of k) ⟶ projectiveLine R) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (fiberToTotalSpace R k n p)).obj
        (twistingSheaf R n m)) =
      projectiveLine.twistingSheafClass k m := by
  rw [fiberToTotalSpace_def, twistingSheaf_def, projectiveLine.twistingSheafClass_eq_mk]
  exact projectiveBundle.pullback_fiberToTotalSpace_twistingSheaf k (bundle R n).obj p
    ((bundle R n).rank_apply _) m

/-- The pullback of the fibre class `f` to the parametrized fibre over any `p` is trivial. -/
@[simp]
theorem pullback_fiberToTotalSpace_fiberClass (p : Spec (.of k) ⟶ projectiveLine R) :
    LineBundleClass.pullback (fiberToTotalSpace R k n p) (fiberClass R n) = 1 := by
  rw [fiberClass_def, ← (isPullback_fiberToTotalSpace R k n p).isoPullback_hom_fst,
    ← LineBundleClass.pullback_comp, LineBundleClass.pullback_fst_pullback_eq_one,
    LineBundleClass.pullback_one]

/-- Pulling back `s = [𝒪(1)] - n f` to the parametrized fibre over any `p` gives `𝒪_{ℙ¹}(1)`. -/
@[simp]
theorem pullback_fiberToTotalSpace_negativeSectionClass
    (p : Spec (.of k) ⟶ projectiveLine R) :
    LineBundleClass.pullback (fiberToTotalSpace R k n p)
        (negativeSectionClass R n) =
      projectiveLine.twistingSheafClass k 1 := by
  rw [pullback_negativeSectionClass, pullback_fiberToTotalSpace_twistingSheaf,
    pullback_fiberToTotalSpace_fiberClass, inv_one, one_pow, mul_one]

/-- The composite to the base is the structure map followed by the map underlying `p`. -/
@[reassoc]
theorem fiberToTotalSpace_comp_over {p : Spec (.of k) ⟶ projectiveLine R}
    {q : Spec (.of k) ⟶ Spec (.of R)} (hp : p ≫ (projectiveLine R ↘ Spec (.of R)) = q) :
    fiberToTotalSpace R k n p ≫ (hirzebruchSurface R n ↘ Spec (.of R)) =
      (projectiveLine k ↘ Spec (.of k)) ≫ q := by
  rw [over_eq, fiberToTotalSpace_projection_assoc, hp]

/-- The parametrized fibre over a rational point maps to the surface over the base ring. -/
instance isOver_fiberToTotalSpace (p : Spec (.of k) ⟶ projectiveLine k) [p.IsOver (Spec (.of k))] :
    (fiberToTotalSpace k k n p).IsOver (Spec (.of k)) := by
  refine ⟨(fiberToTotalSpace_comp_over k k n (p := p) (q := 𝟙 _) ?_).trans (Category.comp_id _)⟩
  simpa only [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using
    (Scheme.Hom.isOver_iff (Spec (.of k)) (f := p)).mp inferInstance

end TauCeti.AlgebraicGeometry.hirzebruchSurface
