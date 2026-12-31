/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# The regular-fibre atlas on a fibre of a submersion

Every value `b` of a `C^n` submersion `f : P → B`, `1 ≤ n`, is a regular value
(`Manifold.IsSubmersion.isRegularValue`), so between finite-dimensional boundaryless manifolds the
fibre `f⁻¹(b)` has the regular-fibre atlas `TauCeti.regularFiberChartedSpace`.
`Manifold.IsSubmersion.fiberChartedSpace` is this atlas, as a function of the submersion and `b`.
It unfolds to `TauCeti.regularFiberChartedSpace`, so the results on regular fibres, such as
`TauCeti.isManifold_regularFiber` and `TauCeti.isSmoothEmbedding_coe_regularFiber`, apply to it.
-/

public section

open Manifold Module TauCeti
open scoped ContDiff Manifold

namespace Manifold.IsSubmersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {n : ℕ∞ω}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I n P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J n B]
  [BoundarylessManifold J B]
  {f : P → B}

/-- The **regular-fibre atlas on a fibre of a `C^n` submersion**, `1 ≤ n`: the atlas
`TauCeti.regularFiberChartedSpace` on `f⁻¹(b)`, every value `b` of a submersion being regular. It
is not a global instance. -/
noncomputable abbrev fiberChartedSpace (hf : IsSubmersion I J n f) (hn : 1 ≤ n) (b : B) :
    ChartedSpace (Fin (finrank ℝ E - finrank ℝ F) → ℝ) {p : P // f p = b} :=
  regularFiberChartedSpace hn hf.contMDiff BoundarylessManifold.isInteriorPoint
    (hf.isRegularValue (ENat.one_le_iff_ne_zero_withTop.mp hn) b)

end Manifold.IsSubmersion
