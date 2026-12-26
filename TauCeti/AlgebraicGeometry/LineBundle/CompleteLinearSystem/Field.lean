/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.LineBundle.CompleteLinearSystem
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-!
# Complete linear systems over a field

For a quasi-compact and quasi-separated scheme over a field, each point of a complete linear
system induces a nonzero map from its tautological line to the sections on the corresponding
fibre. The result applies to any finite locally free presentation of the direct image.
-/

public noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry FiniteLocallyFreeSheaf ProjectiveBundles

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}
local notation "S" => Spec (CommRingCat.of k)

variable (L : InvertibleSheaf X) (f : X ⟶ Spec (.of k)) [QuasiCompact f] [QuasiSeparated f]
variable (E : FiniteLocallyFreeSheaf (Spec (.of k))) (e : E.obj ≅ (pushforward f).obj L.obj)

local notation "Eᵛ" => ObjectProperty.FullSubcategory.obj (FiniteLocallyFreeSheaf.dual E)
local notation "π" => projectiveBundle.projection S Eᵛ

/-- At every point of the complete linear system, the map from the selected tautological line
to the sections of `L` on the fibre is nonzero. -/
theorem completeLinearSystemSectionMap_ne_zero_of_field (s : projectiveBundle S Eᵛ) :
    completeLinearSystemSectionMap E f L e
      (CommSq.mk (Scheme.Hom.fiber_fac (pullback.snd f π) s)) ≠ 0 := by
  let b := IsPullback.of_hasPullback f π
  have v : IsPullback ((pullback.snd f π).fiberι s)
      ((pullback.snd f π).fiberToSpecResidueField s) (pullback.snd f π)
      (Scheme.fromSpecResidueField _ s) := .of_hasPullback _ _
  have : IsIso ((pushforwardBaseChange (v.toCommSq.horiz_comp b.toCommSq)).app L.obj) :=
    isIso_pushforwardBaseChange_app (v.paste_horiz b) L.obj
  have := mono_completeLinearSystemSectionMap E f L e v.toCommSq
  exact fun h ↦ Scheme.Modules.not_isZero_of_isInvertible _ (IsZero.of_mono_eq_zero _ h)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
