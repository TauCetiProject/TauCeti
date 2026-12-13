/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Descent

/-!
# Reductivity under extension of the base field

Reductivity of a finite-type affine group over a field is preserved and reflected by every field
extension, in every characteristic. Neither field needs to be perfect or algebraically closed, and
the extension may be transcendental or inseparable. In particular, a group is reductive as soon as
it becomes reductive over some extension field, for instance over an algebraic closure or over a
field where it splits.

A group `G` over `k` is reductive when it is smooth and geometrically connected and the unipotent
radical of `G` over `AlgebraicClosure k` is trivial. Smoothness and geometric connectedness are
insensitive to field extension. For an extension `K / k`, the field `AlgebraicClosure K` is an
extension of `AlgebraicClosure k`, which is perfect, and the unipotent radical commutes with
every extension of a perfect field
(`TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.baseChangeHopfIdeal_eq_of_perfectField`). So
the unipotent radical over `AlgebraicClosure K` is trivial exactly when the unipotent radical over
`AlgebraicClosure k` is. The unipotent radical over the ground field itself need not commute with
an inseparable extension; reductivity is a condition on the geometric fibre, which is why it
does.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.baseChange_iff`: a finite-type affine group is reductive
  exactly when it becomes reductive after a field extension.
* `TauCeti.reductiveCommHopfAlgProperty.baseChange`: preservation of reductivity.
* `TauCeti.reductiveCommHopfAlgProperty.of_baseChange`: descent of reductivity.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 6.44–6.46 and Chapter 19 (Proposition 19.9
  for the unipotent radical under separable extensions).
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), Proposition 1.1.9.
* A. Borel, *Linear Algebraic Groups*, §11.21.
-/

public section

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

-- The defining simp lemma `reductiveCommHopfAlgProperty_iff` already expands the left-hand side,
-- so adding this equivalence to the simp set would violate simpNF.
/-- **Reductivity is invariant under every field extension.** A finite-type affine group over a
field is reductive exactly when it becomes reductive after a field extension, which may be
transcendental or inseparable. -/
theorem baseChange_iff (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) ↔
      reductiveCommHopfAlgProperty k H := by
  rw [reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation,
    reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation,
    FiniteTypeCommHopfAlgCat.isRadicalFamily_unipotentRadicalDefiningIdeal
      |>.algebraicClosure_baseChange_eq_augmentation_iff,
    FiniteTypeCommHopfAlgCat.smooth_baseChange_iff]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    geometricallyConnectedCommHopfAlgProperty.baseChange_iff k K H.obj

/-- A reductive affine group remains reductive after every extension of the ground field. -/
theorem baseChange (hH : reductiveCommHopfAlgProperty k H) :
    reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) :=
  (baseChange_iff H).mpr hH

/-- Reductivity descends along every field extension: a finite-type affine group that becomes
reductive over an extension field is reductive. -/
theorem of_baseChange
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)) :
    reductiveCommHopfAlgProperty k H :=
  (baseChange_iff H).mp hH

end TauCeti.reductiveCommHopfAlgProperty
