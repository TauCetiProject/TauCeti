/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Connected
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Center
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Descent

/-!
# Semisimplicity over perfect fields

Over a perfect field `k`, `AlgebraicClosure k / k` is separable algebraic, so formation of the
solvable radical commutes with passage to the geometric fibre
(`TauCeti.FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_solvableRadicalDefiningIdeal`). In
particular the geometric solvable radical is trivial exactly when the solvable radical over `k` is
(`TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_baseChange_eq_augmentation_iff`).
A smooth geometrically connected affine group over `k` is therefore semisimple exactly when its
solvable radical over `k` is trivial. Algebraically closed fields are perfect, so the criterion
applies in particular over them.

Perfectness is used only through this base-change comparison. Over an arbitrary field the
geometric solvable radical need not descend to the ground field, and only the implication from
semisimplicity to triviality of the radical over the ground field remains
(`TauCeti.semisimpleCommHopfAlgProperty.solvableRadicalDefiningIdeal_eq_augmentation`).

For a reductive group over a perfect field the radical is the reduced connected center
`Z(G)°_red`, so such a group is semisimple exactly when its reduced connected center is trivial.
The reduction matters in positive characteristic: `SL_p` is semisimple in characteristic `p`,
while the identity component of its center `μ_p` is all of `μ_p`.

## Main declarations

* `TauCeti.semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_eq_augmentation`: over a
  perfect field, semisimplicity is equivalent to smoothness, geometric connectedness and
  triviality of the solvable radical over the ground field.
* `TauCeti.reductiveCommHopfAlgProperty.
    semisimple_iff_reducedConnectedCenterDefiningIdeal_eq_augmentation`:
  a reductive group over a perfect field is semisimple exactly when its reduced connected center
  is trivial.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 19.1, §19.a and Chapters 19 and 21.
-/

public section

namespace TauCeti

universe u

/-- Over a perfect field, semisimplicity can be tested using the solvable radical over the
ground field. -/
theorem semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_eq_augmentation
    (k : Type u) [Field k] [PerfectField k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    semisimpleCommHopfAlgProperty k H ↔
      Algebra.Smooth k H ∧
        geometricallyConnectedCommHopfAlgProperty k H.obj ∧
          FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H =
            HopfIdeal.augmentation k H := by
  rw [semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_baseChange_eq_augmentation,
    FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_baseChange_eq_augmentation_iff]

namespace reductiveCommHopfAlgProperty

/-- **A reductive group over a perfect field is semisimple exactly when its reduced connected
center is trivial.** The reduced connected center is the radical of a reductive group, so its
triviality is the triviality of the radical. -/
theorem semisimple_iff_reducedConnectedCenterDefiningIdeal_eq_augmentation
    {k : Type u} [Field k] [PerfectField k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : reductiveCommHopfAlgProperty k H) :
    semisimpleCommHopfAlgProperty k H ↔
      FiniteTypeCommHopfAlgCat.reducedConnectedCenterDefiningIdeal H =
        HopfIdeal.augmentation k H := by
  rw [semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_eq_augmentation,
    hH.solvableRadicalDefiningIdeal_eq_reducedConnectedCenterDefiningIdeal]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hH.smooth, hH.geometricallyConnected, h⟩⟩

end reductiveCommHopfAlgProperty

end TauCeti
