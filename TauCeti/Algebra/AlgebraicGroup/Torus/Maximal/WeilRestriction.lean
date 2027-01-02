/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Product
import TauCeti.Algebra.AlgebraicGroup.WeilRestriction.Splitting

/-!
# The Weil restriction of a maximal torus

Let `L/K` be a finite separable extension and let `T` be a torus of an affine group `G` over `L`
that is a maximal torus over an algebraic closure. Then `Res_{L/K} T` is a torus of `Res_{L/K} G`
that is a maximal torus over every extension `Ω` of `K`. In fact, if `Ω` is algebraically closed,
then over `Ω` the group `Res_{L/K} G` is the product of the conjugates of `G`, and `Res_{L/K} T` is
the product of the conjugates of `T`.

## Main results

* `TauCeti.HopfIdeal.IsMaximalTorus.baseChange_weilRestriction`: `Res_{L/K} T` is a maximal
  torus over `Ω`.

## References

* A. Borel, *Automorphic L-functions*, §5.
* J. S. Milne, *Algebraic Groups* (2017), §2.i and §17.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

variable (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]

/-- **The Weil restriction of a maximal torus is a maximal torus.** If a closed subgroup `T` of `G`
is a maximal torus over an algebraic closure of `L`, then `Res_{L/K} T` is a maximal torus of
`Res_{L/K} G` over every extension `Ω` of `K`. It is not enough that `T` is a maximal torus over
`L`. -/
theorem IsMaximalTorus.baseChange_weilRestriction {H : _root_.CommHopfAlgCat.{u} L}
    [Algebra.FiniteType L H] {T : HopfIdeal L H} (hT : IsMaximalTorus (AlgebraicClosure L)
      (CommHopfAlgCat.baseChange (K := AlgebraicClosure L) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure L) T))
    (Ω : Type u) [Field Ω] [Algebra K Ω] :
    IsMaximalTorus Ω (CommHopfAlgCat.baseChange (K := Ω) (.of K (Algebra.WeilRestriction K L H)))
      (CommHopfAlgCat.baseChangeHopfIdeal (K := Ω) (T.weilRestriction K)) := by
  -- It suffices to prove this over the algebraic closure of `Ω`.
  refine .of_baseChange_of_isAlgebraic (L := AlgebraicClosure Ω)
    ((isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff (AlgebraicClosure Ω)).mpr ?_)
  have := Algebra.IsFiniteSplit.finite_algHom K (AlgebraicClosure Ω) L
  have := CommHopfAlgCat.isIso_iteratedTensorProductDesc_conjugateProjection K L
    (AlgebraicClosure Ω) H
  have := CommHopfAlgCat.isIso_iteratedTensorProductDesc_conjugateProjection K L
    (AlgebraicClosure Ω) (CommHopfAlgCat.quotient H T)
  rw [CommHopfAlgCat.baseChangeHopfIdeal_weilRestriction]
  refine isMaximalTorus_kerOfSurjective_of_forall_factor
    (ConcreteCategory.bijective_of_isIso _).2 (ConcreteCategory.bijective_of_isIso _).1
    (fun τ ↦ CommHopfAlgCat.conjugateMap_surjective τ (CommHopfAlgCat.mkQuotient_surjective H T)) _
    (CommHopfAlgCat.conjugateProjection_naturality K L (AlgebraicClosure Ω) _) fun τ ↦ ?_
  let _ := (τ : L →+* AlgebraicClosure Ω).toAlgebra
  have hker : kerOfSurjective (CommHopfAlgCat.conjugateMap τ (CommHopfAlgCat.mkQuotient H T)).hom
      (CommHopfAlgCat.conjugateMap_surjective τ (CommHopfAlgCat.mkQuotient_surjective H T)) =
        CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure Ω) T := by
    ext x
    rw [mem_kerOfSurjective, CommHopfAlgCat.hom_conjugateMap]
    -- `conjugate τ H` is by definition `baseChange H`, for the algebra structure given by `τ`.
    exact (CommHopfAlgCat.mem_baseChangeHopfIdeal_iff T x).symm
  -- Embed the algebraic closure of `L` over `τ`, to extend scalars from there.
  let φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure Ω := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure L) (AlgebraicClosure Ω) := φ.toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure Ω) := .of_algHom φ
  exact hker ▸ (isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff (AlgebraicClosure Ω)).mp
    (hT.baseChange (AlgebraicClosure Ω))

end TauCeti.HopfIdeal
