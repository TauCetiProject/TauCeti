/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Existence
import TauCeti.Algebra.Coalgebra.Comodule.AbsolutelySimple
import TauCeti.Algebra.Coalgebra.Subcomodule.Corestrict

/-!
# Simple representations of `GLₙ` are absolutely simple

Let `k` be any field and `L` a simple representation of `GLₙ` over `k`, a simple comodule over
the coordinate Hopf algebra. Then `L` has a highest weight vector, and the vectors of its weight
form a line, so every endomorphism of `L` is multiplication by an element of `k`
(`TauCeti.GeneralLinear.exists_eq_smul_id_of_isSimpleOrder`). The field need not be algebraically
closed: this is the statement `End_G(L(λ)) = k` for the split group `GLₙ`.

Consequently `L` is absolutely simple: for every field extension `K` of `k`, the comodule
`K ⊗[k] L` over `K ⊗[k] k[GLₙ]` is simple (`TauCeti.GeneralLinear.isSimpleOrder_baseChange`), and
it is a simple representation of `GLₙ` over `K` once its coaction is transported to the
coordinate Hopf algebra of `GLₙ` over `K`
(`TauCeti.GeneralLinear.isSimpleOrder_corestrict_baseChange`). The general criterion is
`TauCeti.Comodule.isSimpleOrder_baseChange_of_forall_exists_eq_smul_id`: a simple comodule with
only scalar endomorphisms stays simple after every extension of the base field.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 22.2 and 22.4–22.5.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§2.8–2.9.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [Field k] {n : ℕ} {L : Type*} [AddCommGroup L] [Module k L]
  [Comodule k (coordinateHopfAlgebra k n) L]
  [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L)]

/-- **Schur's lemma for `GLₙ` over an arbitrary field.** Every endomorphism of a simple
representation of `GLₙ` is multiplication by a scalar; the field need not be algebraically
closed. A simple representation has a highest weight vector, and the vectors of its weight form a
line. -/
theorem exists_eq_smul_id_of_isSimpleOrder
    (φ : Comodule.Hom k (coordinateHopfAlgebra k n) L L) :
    ∃ c : k, φ = c • Comodule.Hom.id k (coordinateHopfAlgebra k n) L := by
  have := Comodule.nontrivial_of_isSimpleOrder k (coordinateHopfAlgebra k n) L
  obtain ⟨x, v, hv, hv₀, hu⟩ :=
    exists_mem_weightSpace_diagonalTorus_lTensor_coact_eq_tmul_one k (n := n) (V := L)
  exact exists_eq_smul_id_of_mem_weightSpace_diagonalTorus k hv hu hv₀ φ

variable (K : Type*) [Field K] [Algebra k K]

/-- **The simple representations of `GLₙ` are absolutely simple.** If `L` is a simple
representation of `GLₙ` over a field `k`, then `K ⊗[k] L` is a simple representation of the base
change of `GLₙ` to `K`, for every field extension `K` of `k`. -/
theorem isSimpleOrder_baseChange :
    letI := Comodule.baseChange (R := k) (H := coordinateHopfAlgebra k n) (M := L) K
    IsSimpleOrder (Subcomodule K (K ⊗[k] coordinateHopfAlgebra k n) (K ⊗[k] L)) :=
  Comodule.isSimpleOrder_baseChange_of_forall_exists_eq_smul_id K
    exists_eq_smul_id_of_isSimpleOrder

/-- **The base change of a simple representation of `GLₙ` is a simple representation of `GLₙ`
over the larger field.** If `L` is a simple representation of `GLₙ` over a field `k` and `K` is a
field extension of `k`, then `K ⊗[k] L` is simple as a comodule over the coordinate Hopf algebra
of `GLₙ` over `K`, to which the comodule structure over `K ⊗[k] k[GLₙ]` is transported along
`TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv`. So
`TauCeti.GeneralLinear.exists_eq_smul_id_of_isSimpleOrder` applies to it: its endomorphisms are
the elements of `K`. -/
theorem isSimpleOrder_corestrict_baseChange :
    letI := Comodule.baseChange (R := k) (H := coordinateHopfAlgebra k n) (M := L) K
    letI : Comodule K (coordinateHopfAlgebra K n) (K ⊗[k] L) := Comodule.Corestrict
      (coordinateHopfAlgebraBaseChangeBialgEquiv k K n).toCoalgEquiv.toCoalgHom
    IsSimpleOrder (Subcomodule K (coordinateHopfAlgebra K n) (K ⊗[k] L)) := by
  let _ := Comodule.baseChange (R := k) (H := coordinateHopfAlgebra k n) (M := L) K
  have := isSimpleOrder_baseChange (k := k) (n := n) (L := L) K
  let e := coordinateHopfAlgebraBaseChangeBialgEquiv k K n
  exact (Subcomodule.corestrictOrderIsoOfSplit e.toCoalgEquiv.toCoalgHom
    e.symm.toCoalgEquiv.toLinearMap (LinearMap.ext e.symm_apply_apply)).symm.isSimpleOrder

end TauCeti.GeneralLinear
