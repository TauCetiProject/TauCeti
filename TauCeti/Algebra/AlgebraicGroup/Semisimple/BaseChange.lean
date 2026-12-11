/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Descent

/-!
# Semisimplicity under extension of the base field

Semisimplicity of a finite-type affine group over a field is preserved and reflected by every
field extension, in every characteristic. Neither field needs to be perfect or algebraically
closed, the extension may be transcendental or inseparable, and the group need not split. In
particular, one can establish semisimplicity on a split model over an extension and descend to
the original group.

A group `G` over `k` is semisimple when it is smooth and geometrically connected and the solvable
radical of `G` over `AlgebraicClosure k` is trivial. Smoothness and geometric connectedness are
insensitive to field extension. For an extension `K / k`, the field `AlgebraicClosure K` is an
extension of `AlgebraicClosure k`, which is perfect, and the solvable radical commutes with
every extension of a perfect field
(`TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.baseChangeHopfIdeal_eq_of_perfectField`). So
the solvable radical over `AlgebraicClosure K` is trivial exactly when the solvable radical over
`AlgebraicClosure k` is. The solvable radical over the ground field itself need not commute with
an inseparable extension; semisimplicity is a condition on the geometric fibre, which is why it
does.

## Main declarations

* `TauCeti.semisimpleCommHopfAlgProperty.baseChange_iff`: a finite-type affine group is semisimple
  exactly when it becomes semisimple after a field extension.
* `TauCeti.semisimpleCommHopfAlgProperty.baseChange`: preservation of semisimplicity.
* `TauCeti.semisimpleCommHopfAlgProperty.of_baseChange`: descent of semisimplicity.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 6.44–6.46 and Chapter 19 (Proposition 19.1
  for the solvable radical under separable extensions).
* A. Borel, *Linear Algebraic Groups*, §11.21.
-/

public section

namespace TauCeti.semisimpleCommHopfAlgProperty

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

-- The defining simp lemma `semisimpleCommHopfAlgProperty_iff` already expands the left-hand side,
-- so adding this equivalence to the simp set would violate simpNF.
/-- **Semisimplicity is invariant under every field extension.** A finite-type affine group over
a field is semisimple exactly when it becomes semisimple after a field extension, which may be
transcendental or inseparable. -/
theorem baseChange_iff (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    semisimpleCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) ↔
      semisimpleCommHopfAlgProperty k H := by
  rw [semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_baseChange_eq_augmentation,
    semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_baseChange_eq_augmentation,
    FiniteTypeCommHopfAlgCat.isRadicalFamily_solvableRadicalDefiningIdeal
      |>.algebraicClosure_baseChange_eq_augmentation_iff,
    FiniteTypeCommHopfAlgCat.smooth_baseChange_iff]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    geometricallyConnectedCommHopfAlgProperty.baseChange_iff k K H.obj

/-- A semisimple affine group remains semisimple after every extension of the ground field. -/
theorem baseChange (hH : semisimpleCommHopfAlgProperty k H) :
    semisimpleCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) :=
  (baseChange_iff H).mpr hH

/-- Semisimplicity descends along every field extension: a finite-type affine group that becomes
semisimple over an extension field is semisimple. No smoothness, connectedness, or splitting
hypothesis on the original group needs to be supplied. -/
theorem of_baseChange
    (hH : semisimpleCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)) :
    semisimpleCommHopfAlgProperty k H :=
  (baseChange_iff H).mp hH

end TauCeti.semisimpleCommHopfAlgProperty
