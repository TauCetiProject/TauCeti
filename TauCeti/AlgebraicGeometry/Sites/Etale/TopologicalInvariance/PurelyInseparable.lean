/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Fibers.FieldTower
public import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange
import TauCeti.AlgebraicGeometry.Frobenius.Basic
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.CharP

/-!
# The small étale site and purely inseparable field extensions

Let `L / K` be a purely inseparable field extension and `Y` a `K`-scheme. Base change along
`Y_L ⟶ Y` is an equivalence from étale `Y`-schemes to étale `Y_L`-schemes
(`AlgebraicGeometry.Scheme.Hom.isEquivalence_smallEtaleBaseChange_of_isPurelyInseparable`), with no
hypothesis on `Y` and no bound on the exponent of `L / K`. In characteristic zero `L = K`, and in
characteristic `p` the projection `Y_L ⟶ Y` is a universal homeomorphism.

In particular, let `X` be a scheme over a field `k`, with separable closure `k^sep` and algebraic
closure `k^alg`. The small étale sites of `X_{k^sep}` and `X_{k^alg}` are equivalent
(`isEquivalence_smallEtaleBaseChange_fiberTowerMap_separableClosure_algebraicClosure`, in the
namespace `TauCeti.AlgebraicGeometry`), as a case of the same statement for the projection
`X_K ⟶ X_L` of a tower `k → L → K` with `K / L` purely inseparable
(`TauCeti.AlgebraicGeometry.isEquivalence_smallEtaleBaseChange_fiberTowerMap`). For the comparison
map `X_{Ω'} ⟶ X_Ω` of a purely inseparable extension `Ω → Ω'` of fields over a commutative ring, it
is `TauCeti.isEquivalence_smallEtaleBaseChange_genericFiberMap`. By
`AlgebraicGeometry.Scheme.Hom.isDenseSubsite_smallEtaleBaseChange`, these equivalences respect the
étale topologies.

## References

* The Stacks Project, [Tag 04DZ](https://stacks.math.columbia.edu/tag/04DZ), topological
  invariance of the small étale site.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Purely inseparable field extensions do not change the small étale site.** Let `L / K` be a
purely inseparable field extension and `f : X ⟶ Y` the base change of `Spec L ⟶ Spec K` along a
morphism `Y ⟶ Spec K`. Then base change along `f` is an equivalence from étale `Y`-schemes to étale
`X`-schemes. -/
theorem isEquivalence_smallEtaleBaseChange_of_isPurelyInseparable (K L : Type u) [Field K]
    [Field L] [Algebra K L] [IsPurelyInseparable K L] {x' : X ⟶ Spec (.of L)}
    {x : Y ⟶ Spec (.of K)}
    (h : IsPullback f x' x (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    f.smallEtaleBaseChange.IsEquivalence := by
  obtain ⟨p, hp⟩ := ExpChar.exists K
  cases hp with
  | zero =>
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
      have : IsIso (CommRingCat.ofHom (algebraMap K L)) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr
          (IsPurelyInseparable.bijective_algebraMap_of_isSeparable K L)
      inferInstance
    have : IsIso f := h.isIso_fst_of_isIso
    exact f.smallEtaleEquivOfIsIso.isEquivalence_functor
  | prime hp' =>
    have : Fact p.Prime := ⟨hp'⟩
    have : IsUniversalHomeomorphism f :=
      MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism) h.flip inferInstance
    exact f.isEquivalence_smallEtaleBaseChange_of_natCast_eq_zero p
      (natCast_eq_zero_of_hom x (natCast_spec_eq_zero (.of K)))

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S) {k : Type u}

/-- Let `f : X ⟶ S` be a morphism, `g : Spec k ⟶ S` a point with values in a ring `k`, and `K / L` a
purely inseparable extension of fields over `k`. Base change along the morphism `X_K ⟶ X_L` between
the base changes of `X` to `Spec K` and `Spec L` is an equivalence from étale `X_L`-schemes to étale
`X_K`-schemes. -/
instance isEquivalence_smallEtaleBaseChange_fiberTowerMap [CommRing k] (g : Spec (.of k) ⟶ S)
    (L K : Type u) [Field L] [Field K] [Algebra k L] [Algebra k K] [Algebra L K]
    [IsScalarTower k L K] [IsPurelyInseparable L K] :
    (fiberTowerMap f g L K).smallEtaleBaseChange.IsEquivalence :=
  (fiberTowerMap f g L K).isEquivalence_smallEtaleBaseChange_of_isPurelyInseparable L K
    (isPullback_fiberTowerMap f g L K)

/-- **The small étale sites over the separable and the algebraic closure agree.** For a morphism
`f : X ⟶ S` and a point `g : Spec k ⟶ S` with values in a field `k`, with separable closure `k^sep`
and algebraic closure `k^alg`, base change along `X_{k^alg} ⟶ X_{k^sep}` is an equivalence from
étale `X_{k^sep}`-schemes to étale `X_{k^alg}`-schemes. For a scheme `X` over `k`, take `f` to be
its structure morphism and `g = 𝟙 (Spec k)`. -/
theorem isEquivalence_smallEtaleBaseChange_fiberTowerMap_separableClosure_algebraicClosure
    [Field k] (g : Spec (.of k) ⟶ S) :
    (fiberTowerMap f g (SeparableClosure k) (AlgebraicClosure k)).smallEtaleBaseChange
      |>.IsEquivalence :=
  inferInstance

end TauCeti.AlgebraicGeometry

namespace TauCeti

open _root_.AlgebraicGeometry

/-- For a scheme `X` over a commutative ring `R` and a purely inseparable extension `φ : Ω → Ω'` of
fields over `R`, base change along the comparison map `X_{Ω'} ⟶ X_Ω` is an equivalence from étale
`X_Ω`-schemes to étale `X_{Ω'}`-schemes. -/
theorem isEquivalence_smallEtaleBaseChange_genericFiberMap (R : Type u) [CommRing R]
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra R Ω] [Algebra R Ω'] {φ : Ω →ₐ[R] Ω'}
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) (hφ : φ.toRingHom.IsPurelyInseparable) :
    (genericFiberMap R φ toBase).smallEtaleBaseChange.IsEquivalence := by
  algebraize [φ.toRingHom]
  exact Scheme.Hom.isEquivalence_smallEtaleBaseChange_of_isPurelyInseparable _ Ω Ω'
    (isPullback_genericFiberMap R φ toBase)

end TauCeti
