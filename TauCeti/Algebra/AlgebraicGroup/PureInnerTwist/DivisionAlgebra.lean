/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Group
import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Hilbert90
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DivisionRing

/-!
# Units of algebras without zero divisors are not pure inner forms of GLₙ for n ≥ 2

* `TauCeti.PureInnerTwist.not_nonempty_iso_unitGroup_of_generalLinear`: for a field extension
  with fixed field the base field, no pure inner twist of `GLₙ` with `n ≥ 2` has form isomorphic
  to the unit group of a finite-dimensional algebra without zero divisors over the base field.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §1.
-/

public section

open CategoryTheory

namespace TauCeti.PureInnerTwist

universe u

/-- For an extension `L/k` with fixed field `k` and `n ≥ 2`, the form of a pure inner twist of
`GLₙ` is never isomorphic to the unit group of a finite-dimensional `k`-algebra without zero
divisors. -/
theorem not_nonempty_iso_unitGroup_of_generalLinear {k L : Type u} [Field k] [Field L]
    [Algebra k L] [Algebra.IsInvariant k L (L ≃ₐ[k] L)] {n : ℕ}
    (P : PureInnerTwist (GeneralLinear.coordinateHopfAlgebra k n) L) (hn : 2 ≤ n)
    (D : Type u) [Ring D] [NoZeroDivisors D] [Algebra k D] [Module.Finite k D] :
    ¬ Nonempty (P.form ≅ UnitGroup.coordinateHopfAlgebra k D) := by
  rintro ⟨i⟩
  obtain ⟨e⟩ := nonempty_iso_trivial_generalLinear P
  let j : GeneralLinear.coordinateHopfAlgebra k n ≅ UnitGroup.coordinateHopfAlgebra k D :=
    e.hom.iso ≪≫ i
  let points := (_root_.CommHopfAlgCat.ofIso j.symm).mapDomainMulEquiv (A := k)
  let equiv := ((GeneralLinear.pointsMulEquiv (R := k) (A := k) n).symm.trans points).trans
    (UnitGroup.basePointsMulEquiv k D)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact MonoidHom.not_injective_generalLinearGroup_of_noZeroDivisors
    ((Units.coeHom D).comp equiv.toMonoidHom) (Units.val_injective.comp equiv.injective)

end TauCeti.PureInnerTwist
