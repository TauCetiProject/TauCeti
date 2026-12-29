/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RealForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.RealReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Real forms of complex reductive groups are real reductive data

A real form of a connected reductive group over `ℂ` is a connected reductive group over `ℝ`, since
reductivity descends along `ℂ/ℝ`. Its full group of real points, which is the group of fixed points
of the conjugation of the real form, is therefore part of a real reductive datum, and so is the
identity component of that group (`TauCeti.RealReductiveDatum.identityComponent`).

## Main declarations

* `TauCeti.RealForm.reductive`: a real form of a reductive group is reductive.
* `TauCeti.RealForm.realReductiveDatum`: the real reductive datum of all real points of a real form.
* `TauCeti.RealForm.existsUnique_bialgEquiv_of_reductive`: a real form of a reductive group is
  determined by its conjugation, up to a unique isomorphism over the identity of the complex group.
* `TauCeti.RealForm.conjugation_eq_iff_of_reductive`: a real form of a reductive group is determined
  by its conjugation, up to an isomorphism over the identity of the complex group.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.RealForm

variable {H : FiniteTypeCommHopfAlgCat.{0, 0} ℂ}

/-- A real form of a connected reductive group over `ℂ` is a connected reductive group over `ℝ`. -/
theorem reductive (F : RealForm H) (hH : reductiveCommHopfAlgProperty ℂ H) :
    reductiveCommHopfAlgProperty ℝ (FiniteTypeCommHopfAlgCat.of ℝ F.coordinateRing) := by
  refine reductiveCommHopfAlgProperty.of_baseChange (K := ℂ) ?_
  refine (reductiveCommHopfAlgProperty ℂ).prop_of_iso ?_ hH
  exact ObjectProperty.isoMk _ (CommHopfAlgCat.isoMk F.equiv.symm)

/-- The real reductive datum of a real form of a connected reductive group over `ℂ`, with the full
group of real points. -/
@[expose, simps]
noncomputable def realReductiveDatum (F : RealForm H) (hH : reductiveCommHopfAlgProperty ℂ H) :
    RealReductiveDatum where
  coordinateRing := FiniteTypeCommHopfAlgCat.of ℝ F.coordinateRing
  reductive := F.reductive hH
  points := ⊤

/-- **A real form of a connected reductive group over `ℂ` is determined by its conjugation.** Two
real forms with the same conjugation are isomorphic by exactly one isomorphism over the identity of
the complex group. -/
theorem existsUnique_bialgEquiv_of_reductive (hH : reductiveCommHopfAlgProperty ℂ H)
    {F G : RealForm H} (h : F.conjugation = G.conjugation) :
    ∃! α : F.coordinateRing ≃ₐc[ℝ] G.coordinateRing,
      ∀ a, G.equiv (1 ⊗ₜ α a) = F.equiv (1 ⊗ₜ a) := by
  have : Algebra.Smooth ℂ H := hH.smooth
  have : IsReduced H := isReduced_of_smooth ℂ H
  exact existsUnique_bialgEquiv h

/-- Two real forms of a connected reductive group over `ℂ` have the same conjugation exactly when
they are isomorphic over the identity of the complex group. -/
theorem conjugation_eq_iff_of_reductive (hH : reductiveCommHopfAlgProperty ℂ H)
    {F G : RealForm H} :
    F.conjugation = G.conjugation ↔
      ∃ α : F.coordinateRing ≃ₐc[ℝ] G.coordinateRing,
        ∀ a, G.equiv (1 ⊗ₜ α a) = F.equiv (1 ⊗ₜ a) := by
  have : Algebra.Smooth ℂ H := hH.smooth
  have : IsReduced H := isReduced_of_smooth ℂ H
  exact conjugation_eq_iff

end TauCeti.RealForm
