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
import TauCeti.Algebra.AlgebraicGroup.Torus.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.WeilRestriction.Splitting

/-!
# The Weil restriction of a maximal torus

Let `L/K` be a finite separable extension and let `T` be a torus of an affine group `G` over `L`
that is a maximal torus over an algebraic closure. Then `Res_{L/K} T` is a torus of `Res_{L/K} G`
that is a maximal torus over every extension `Ω` of `K`. In fact, if `Ω` is algebraically closed,
then over `Ω` the group `Res_{L/K} G` is the product of the conjugates of `G`, and `Res_{L/K} T` is
the product of the conjugates of `T`.

## Main results

* `TauCeti.HopfIdeal.torus_quotient_weilRestriction`: `Res_{L/K} T` is a torus.
* `TauCeti.HopfIdeal.IsMaximalTorus.baseChange_weilRestriction`: it is a maximal torus over `Ω`.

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

/-- **The Weil restriction of a torus of `G` is a torus of the Weil restriction of `G`.** -/
theorem torus_quotient_weilRestriction {H : FiniteTypeCommHopfAlgCat.{u, u} L}
    {T : HopfIdeal L H.obj}
    (hT : torusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.quotient H T)) :
    torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient
      (.of K (Algebra.WeilRestriction K L H)) (T.weilRestriction K)) :=
  (torusCommHopfAlgProperty K).prop_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientWeilRestrictionIso K H.obj T).symm)
    (hT.weilRestriction K)

variable {K} in
omit [FiniteDimensional K L] [Algebra.IsSeparable K L] in
/-- A torus that is maximal over an algebraic closure of `L` is maximal over every algebraically
closed field, for every embedding of `L`. -/
private theorem isMaximalTorus_conjugate {H : _root_.CommHopfAlgCat.{u} L} [Algebra.FiniteType L H]
    {T : HopfIdeal L H} (hT : IsMaximalTorus (AlgebraicClosure L)
      (CommHopfAlgCat.baseChange (K := AlgebraicClosure L) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure L) T))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (τ : L →ₐ[K] Ω) :
    IsMaximalTorus Ω (CommHopfAlgCat.conjugate τ H)
      (kerOfSurjective (CommHopfAlgCat.conjugateMap τ (CommHopfAlgCat.mkQuotient H T)).hom
        (CommHopfAlgCat.conjugateMap_surjective τ (CommHopfAlgCat.mkQuotient_surjective H T))) := by
  let _ := (τ : L →+* Ω).toAlgebra
  let φ : AlgebraicClosure L →ₐ[L] Ω := IsAlgClosed.lift
  let _ := (φ : AlgebraicClosure L →+* Ω).toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) Ω := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have h := (isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff Ω).mp (hT.baseChange Ω)
  have hker : kerOfSurjective (CommHopfAlgCat.conjugateMap τ (CommHopfAlgCat.mkQuotient H T)).hom
      (CommHopfAlgCat.conjugateMap_surjective τ (CommHopfAlgCat.mkQuotient_surjective H T)) =
        CommHopfAlgCat.baseChangeHopfIdeal (K := Ω) T := by
    ext x
    rw [mem_kerOfSurjective, CommHopfAlgCat.hom_conjugateMap]
    -- `conjugate τ H` is by definition `baseChange H`, for the algebra structure given by `τ`.
    exact (CommHopfAlgCat.mem_baseChangeHopfIdeal_iff T x).symm
  exact hker ▸ h

omit [Algebra.IsSeparable K L] in
/-- Over an extension `Ω` of `K`, the ideal of `Res_{L/K} T` is the kernel of the restriction of
functions from `Res_{L/K} G` to `Res_{L/K} T`. -/
private theorem baseChangeHopfIdeal_weilRestriction (H : _root_.CommHopfAlgCat.{u} L)
    (T : HopfIdeal L H) (Ω : Type u) [Field Ω] [Algebra K Ω] :
    CommHopfAlgCat.baseChangeHopfIdeal (K := Ω) (T.weilRestriction K) =
      kerOfSurjective (CommHopfAlgCat.baseChangeMap (K := Ω) (_root_.CommHopfAlgCat.ofHom
        (Algebra.WeilRestriction.mapBialgHom K L (CommHopfAlgCat.mkQuotient H T).hom))).hom
        (CommHopfAlgCat.baseChangeMap_surjective _
          (Algebra.WeilRestriction.mapBialgHom_surjective
            (CommHopfAlgCat.mkQuotient_surjective H T))) := by
  rw [weilRestriction_eq_kerOfSurjective K T,
    CommHopfAlgCat.baseChangeHopfIdeal_kerOfSurjective]
  ext x
  rw [mem_kerOfSurjective, CommHopfAlgCat.hom_baseChangeMap]
  exact mem_kerOfSurjective _ _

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
  rw [baseChangeHopfIdeal_weilRestriction]
  exact isMaximalTorus_kerOfSurjective_of_forall_factor
    (ConcreteCategory.bijective_of_isIso _).2 (ConcreteCategory.bijective_of_isIso _).1 _ _
    (CommHopfAlgCat.conjugateProjection_naturality K L (AlgebraicClosure Ω) _)
    (isMaximalTorus_conjugate hT)

end TauCeti.HopfIdeal
