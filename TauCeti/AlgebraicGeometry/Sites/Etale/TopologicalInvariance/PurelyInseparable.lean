/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Gluing
import TauCeti.AlgebraicGeometry.Frobenius.Iterate
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.CharP

/-!
# The small étale site and purely inseparable field extensions

Let `L / K` be a purely inseparable field extension and `Y` a `K`-scheme. Base change along
`Y_L ⟶ Y` is an equivalence from étale `Y`-schemes to étale `Y_L`-schemes
(`AlgebraicGeometry.Scheme.Hom.isEquivalence_smallEtaleBaseChange_of_isPurelyInseparable`), with no
hypothesis on `Y` and no bound on the exponent of `L / K`. In characteristic zero `L = K`, and in
characteristic `p` the projection `Y_L ⟶ Y` is a universal homeomorphism.

In particular, let `X` be a scheme over a field `k`, with separable closure `k^sep` and algebraic
closure `k^alg`. The small étale sites of `X_{k^sep}` and `X_{k^alg}` are equivalent, by
`AlgebraicGeometry.Scheme.Hom.isEquivalence_smallEtaleBaseChange_separableClosure_algebraicClosure`.
By `AlgebraicGeometry.Scheme.Hom.isDenseSubsite_smallEtaleBaseChange`, these equivalences respect
the étale topologies.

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

variable {K : Type u} (L M : Type u) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
  [Algebra L M] [IsScalarTower K L M] (x : X ⟶ Spec (.of K))

/-- For `M / L` purely inseparable, the projection `X_M ⟶ X_L` is a universal homeomorphism. -/
instance isUniversalHomeomorphism_baseChangeTowerMap [IsPurelyInseparable L M] :
    IsUniversalHomeomorphism (x.baseChangeTowerMap L M) :=
  MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism)
    (x.isPullback_baseChangeTowerMap L M).flip inferInstance

/-- For a tower of fields `M / L / K` with `M / L` purely inseparable and a `K`-scheme `X`, base
change along `X_M ⟶ X_L` is an equivalence of étale schemes. -/
instance isEquivalence_smallEtaleBaseChange_baseChangeTowerMap [IsPurelyInseparable L M] :
    (x.baseChangeTowerMap L M).smallEtaleBaseChange.IsEquivalence :=
  isEquivalence_smallEtaleBaseChange_of_isPurelyInseparable _ L M
    (x.isPullback_baseChangeTowerMap L M)

/-- **The small étale sites over the separable and the algebraic closure agree.** For a scheme `X`
over a field `k`, with separable closure `k^sep` and algebraic closure `k^alg`, base change along
`X_{k^alg} ⟶ X_{k^sep}` is an equivalence from étale `X_{k^sep}`-schemes to étale
`X_{k^alg}`-schemes. -/
theorem isEquivalence_smallEtaleBaseChange_separableClosure_algebraicClosure (k : Type u) [Field k]
    (x : X ⟶ Spec (.of k)) :
    (x.baseChangeTowerMap (SeparableClosure k) (AlgebraicClosure k)).smallEtaleBaseChange
      |>.IsEquivalence :=
  inferInstance

end AlgebraicGeometry.Scheme.Hom
