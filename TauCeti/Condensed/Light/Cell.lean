/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Light.Module
public import TauCeti.Topology.Category.LightProfinite.Cell

import TauCeti.Condensed.Light.Basic
import TauCeti.Condensed.Light.NullSequence.Sections

/-!
# Differences of approximations descend along the cells

Let `x` be a section of a light condensed module `M` over a light profinite set `S`, and let
`rₙ : S ⟶ S` be the maps through the finite quotients of `S` that converge to the identity
(`LightProfinite.sequenceApprox`). The family `rₙ* x - rₙ₊₁* x` over `ℕ∪{∞} × S` vanishes over
infinity (`TauCeti.map_inftyPoint_map_sequenceApprox_sub`). Its term at `(n, s)` only depends on
the cell of `s` at level `n + 1`: the family has the same restrictions along any two maps with the
same composites with `natShift ▷ S ≫ levelCell S`
(`TauCeti.map_map_sequenceApprox_sub_eq_of_comp_levelCell_eq`). So it descends along this map to a
section over `ℕ∪{∞}`, as in the proofs of `TauCeti.isSeparator_lightSolidPi` and
`TauCeti.lightMeasuresUnit_comp_bijective`.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite LightProfinite

namespace TauCeti

variable {R : Type u} [Ring R] (M : LightCondMod.{u} R) {S : LightProfinite.{u}}
  (x : M.obj.obj (op S))

/-- The differences `rₙ* x - rₙ₊₁* x` of the approximations of a section `x` vanish over
infinity. -/
lemma map_inftyPoint_map_sequenceApprox_sub :
    M.obj.map (inftyPoint ▷ S).op (M.obj.map S.sequenceApprox.op x -
      M.obj.map (natShift ▷ S ≫ S.sequenceApprox).op x) = 0 := by
  rw [map_sub, LightCondMod.map_map, LightCondMod.map_map, ← comp_whiskerRight_assoc,
    inftyPoint_comp_natShift, sub_self]

/-- The differences `rₙ* x - rₙ₊₁* x` of the approximations of a section `x` have the same
restrictions along any two maps with the same composites with `natShift ▷ S ≫ levelCell S`. -/
lemma map_map_sequenceApprox_sub_eq_of_comp_levelCell_eq {W : LightProfinite.{u}}
    (f g : W ⟶ liftedSequence.{u} ⊗ S)
    (hfg : f ≫ natShift ▷ S ≫ levelCell S = g ≫ natShift ▷ S ≫ levelCell S) :
    M.obj.map f.op (M.obj.map S.sequenceApprox.op x -
        M.obj.map (natShift ▷ S ≫ S.sequenceApprox).op x) =
      M.obj.map g.op (M.obj.map S.sequenceApprox.op x -
        M.obj.map (natShift ▷ S ≫ S.sequenceApprox).op x) := by
  have hz := map_inftyPoint_map_sequenceApprox_sub M x
  let A := S.sequenceApprox
  let A' := natShift ▷ S ≫ S.sequenceApprox
  -- The two maps agree after the approximations, or both lie over infinity.
  refine LightCondMod.ext_of_isClosed_cover M
    (K₁ := {w | A (f w) = A (g w) ∧ A' (f w) = A' (g w)})
    (K₂ := {w | fst liftedSequence.{u} S (f w) = sequenceInfty ∧
      fst liftedSequence.{u} S (g w) = sequenceInfty})
    ((isClosed_eq (f ≫ A).hom.hom.continuous (g ≫ A).hom.hom.continuous).inter
      (isClosed_eq (f ≫ A').hom.hom.continuous (g ≫ A').hom.hom.continuous))
    ((isClosed_singleton.preimage (f ≫ fst _ _).hom.hom.continuous).inter
      (isClosed_singleton.preimage (g ≫ fst _ _).hom.hom.continuous))
    (fun w ↦ (eq_sequenceInfty_or_sequenceApprox_eq_of_levelCell_natShift_eq
      (ConcreteCategory.congr_hom hfg w)).symm)
    (fun T π hπ ↦ ?_) fun T π hπ ↦ ?_
  · simp only [map_sub, LightCondMod.map_map]
    rw [show π ≫ f ≫ A = π ≫ g ≫ A from ConcreteCategory.hom_ext _ _ fun t ↦ (hπ t).1,
      show π ≫ f ≫ A' = π ≫ g ≫ A' from ConcreteCategory.hom_ext _ _ fun t ↦ (hπ t).2]
  · rw [LightCondMod.map_map, LightCondMod.map_map,
      map_eq_zero_of_fst_eq_sequenceInfty hz (π ≫ f) fun t ↦ (hπ t).1,
      map_eq_zero_of_fst_eq_sequenceInfty hz (π ≫ g) fun t ↦ (hπ t).2]

end TauCeti
