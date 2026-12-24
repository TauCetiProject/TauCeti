/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Faithful

/-!
# The general linear group is reductive

The coordinate Hopf algebra of `GL_n` is reductive over every field and in every natural rank.
The proof uses the geometric definition, so it works in arbitrary characteristic.

First, the determinant localization defining `O(GL_n)` is smooth and geometrically connected.
For the normal-subgroup condition, work over an algebraically closed field and let `I` cut out a
normal smooth unipotent closed subgroup. The simple standard `GL_n`-comodule is completely
reducible, so the general normal-unipotent elimination theorem makes the subgroup act trivially.
Faithfulness of the standard representation then identifies `I` with the augmentation ideal.

The final theorem transports this argument across the canonical identification

`AlgebraicClosure k ⊗[k] O(GL_n) ≃ O(GL_n, AlgebraicClosure k)`.

## Main declarations

* `TauCeti.GeneralLinear.eq_augmentation_of_isNormal_of_smoothUnipotent`: a normal smooth
  unipotent closed subgroup of `GL_n` over an algebraically closed field is trivial.
* `TauCeti.GeneralLinear.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra`:
  **`GL_n` is reductive.**
* `TauCeti.GeneralLinear.reductiveCoordinateHopfAlgebra`: `GL_n` as an object of the category of
  reductive groups in coordinates. The definition is exposed, so that its underlying Hopf algebra
  is `TauCeti.GeneralLinear.coordinateHopfAlgebra k n` by definition.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§4.a, 5, 19.b, and Chapter 14.
* T. A. Springer, *Linear Algebraic Groups*, §§2.2 and 2.4.

For the characteristic-zero complete-reducibility theorem, see
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic`.
-/

public section

open CategoryTheory

namespace TauCeti.GeneralLinear

universe u v

noncomputable section

open HopfIdeal

/-- A normal smooth unipotent closed subgroup of `GL_n` over an algebraically closed field is
trivial. No positivity hypothesis on `n` is needed. -/
theorem eq_augmentation_of_isNormal_of_smoothUnipotent
    (k : Type u) [Field k] [IsAlgClosed k] (n : Nat)
    (I : HopfIdeal k (finiteTypeCoordinateHopfAlgebra k n)) (hI : I.IsNormal)
    (hU : smoothUnipotentCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient (finiteTypeCoordinateHopfAlgebra k n) I)) :
    I = HopfIdeal.augmentation k (finiteTypeCoordinateHopfAlgebra k n) := by
  let e := eqToIso (finiteTypeCoordinateHopfAlgebra_obj k n).symm
  let H : FiniteTypeCommHopfAlgCat k :=
    ⟨coordinateHopfAlgebra k n, by
      rw [← finiteTypeCoordinateHopfAlgebra_obj]
      exact (finiteTypeCoordinateHopfAlgebra k n).property⟩
  let _ : IsReduced H := by
    -- `H` packages this coordinate algebra with its finite-type proof, so its carrier is
    -- definitionally the coordinate algebra on which smoothness supplies reducedness.
    change IsReduced (coordinateHopfAlgebra k n)
    exact isReduced_of_smooth k _
  let _ : Comodule k (coordinateHopfAlgebra k n) (Fin n → k) := standardComodule k n
  have hcr : Comodule.IsCompletelyReducible k (coordinateHopfAlgebra k n) (Fin n → k) := by
    cases n with
    | zero => exact Comodule.isCompletelyReducible_of_subsingleton
    | succ n =>
        let _ : NeZero n.succ := ⟨Nat.succ_ne_zero n⟩
        exact Comodule.isCompletelyReducible_of_isSimpleOrder
  exact HopfIdeal.eq_augmentation_of_isNormal_of_smoothUnipotent_of_isFaithful_of_iso
    k H (Fin n → k) (finiteTypeCoordinateHopfAlgebra k n) e hcr
      (isFaithful_standardComodule k n) I hI hU

/-- **The general linear group is reductive over every field.** -/
theorem reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra
    (k : Type u) [Field k] (n : Nat) :
    reductiveCommHopfAlgProperty k (finiteTypeCoordinateHopfAlgebra k n) := by
  let e := eqToIso (finiteTypeCoordinateHopfAlgebra_obj k n).symm
  apply reductiveCommHopfAlgProperty_of_geometricFiber_iso k _
    (finiteTypeCoordinateHopfAlgebra (AlgebraicClosure k) n)
    ((smoothCommHopfAlgProperty_iff _).mp <|
      (smoothCommHopfAlgProperty k).prop_of_iso e
        ((smoothCommHopfAlgProperty_iff _).mpr inferInstance))
    ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e
      (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n))
    (finiteTypeCoordinateHopfAlgebraBaseChangeIso k (AlgebraicClosure k) n)
  intro I hI hU
  exact eq_augmentation_of_isNormal_of_smoothUnipotent
    (AlgebraicClosure k) n I hI hU

/-- The coordinate Hopf algebra of `GLₙ` over a field, as an object of the category of reductive
groups in coordinates. -/
-- Constructions on the bundled object are compared with morphisms out of `coordinateHopfAlgebra`.
@[expose]
def reductiveCoordinateHopfAlgebra (k : Type u) [Field k] (n : ℕ) :
    ReductiveCommHopfAlgCat k where
  obj := ⟨coordinateHopfAlgebra k n, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩
  property := by
    have h : finiteTypeCoordinateHopfAlgebra k n =
        ⟨coordinateHopfAlgebra k n, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩ :=
      ObjectProperty.FullSubcategory.ext (finiteTypeCoordinateHopfAlgebra_obj k n)
    exact h ▸ reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k n

/-- The Hopf algebra underlying `reductiveCoordinateHopfAlgebra` is `coordinateHopfAlgebra`. -/
@[simp]
theorem reductiveCoordinateHopfAlgebra_obj_obj (k : Type u) [Field k] (n : ℕ) :
    (reductiveCoordinateHopfAlgebra k n).obj.obj = coordinateHopfAlgebra k n :=
  rfl

end

end TauCeti.GeneralLinear
