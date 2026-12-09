/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.Riemannian.Isometry.HodgeStar
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction

/-!
# Hodge star on open submanifolds

Restriction with the induced metric and orientation commutes with the Hodge star. This
identifies duality on forms on an open submanifold with ambient Hodge duality.
-/

public section

noncomputable section

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold TauCeti

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Hodge star commutes with restriction to an open submanifold with its induced
metric and orientation. -/
theorem hodgeStar_mpullback_subtypeVal {m k l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (U : Opens M) (a : SmoothForm I M ℝ k) :
    hodgeStar (o.restrict U) hkl (mpullback (Subtype.val : U → M) contMDiff_subtypeVal a) =
      mpullback (Subtype.val : U → M) contMDiff_subtypeVal (hodgeStar o hkl a) :=
  (IsLocalRiemannianIsometry.subtype_val U).hodgeStar_mpullback
    (o.isOrientationPreservingAt_restrict U) hkl a

end TauCeti.SmoothForm
