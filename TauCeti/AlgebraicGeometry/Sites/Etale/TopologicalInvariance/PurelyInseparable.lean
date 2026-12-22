/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.SeparableClosure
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

In particular, for a scheme `X` over a field `k` the small étale sites of `X_{k^sep}` and
`X_{k^alg}` are equivalent, `k^sep` and `k^alg` being the separable and the algebraic closure of `k`
(`AlgebraicGeometry.Scheme.isEquivalence_smallEtaleBaseChange_separableClosure`). By
`AlgebraicGeometry.Scheme.Hom.isDenseSubsite_smallEtaleBaseChange`, these equivalences respect the
étale topologies.

## References

* The Stacks Project, [Tag 04DZ](https://stacks.math.columbia.edu/tag/04DZ), topological
  invariance of the small étale site.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- For a purely inseparable field extension `L / K`, the morphism `Spec L ⟶ Spec K` is a universal
homeomorphism. -/
instance isUniversalHomeomorphism_specMap_algebraMap_of_isPurelyInseparable (K L : Type u)
    [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L] :
    IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  (IsUniversalHomeomorphism.SpecMap_iff _).mpr ⟨fun a ↦ Algebra.IsIntegral.isIntegral a,
    fun M _ ↦ IsPurelyInseparable.injective_comp_algebraMap K L M,
    fun _ ↦ ⟨⊥, Subsingleton.elim _ _⟩⟩

end TauCeti.AlgebraicGeometry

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

namespace AlgebraicGeometry.Scheme

variable (K L M : Type u) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M] {X : Scheme.{u}} (x : X ⟶ Spec (.of K))

/-- For a tower of fields `M / L / K` and a `K`-scheme `X`, the projection `X_M ⟶ X_L`. -/
noncomputable def baseChangeTowerMap :
    pullback x (Spec.map (CommRingCat.ofHom (algebraMap K M))) ⟶
      pullback x (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap L M))) (by
      rw [pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq])

/-- The projection `X_M ⟶ X_L` is compatible with the projections to `X`. -/
@[reassoc (attr := simp)]
theorem baseChangeTowerMap_fst :
    baseChangeTowerMap K L M x ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

/-- The projection `X_M ⟶ X_L` lies over `Spec M ⟶ Spec L`. -/
@[reassoc (attr := simp)]
theorem baseChangeTowerMap_snd :
    baseChangeTowerMap K L M x ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap L M)) :=
  pullback.lift_snd _ _ _

/-- The projection `X_M ⟶ X_L` is the base change of `Spec M ⟶ Spec L`. -/
theorem isPullback_baseChangeTowerMap :
    IsPullback (baseChangeTowerMap K L M x) (pullback.snd _ _) (pullback.snd _ _)
      (Spec.map (CommRingCat.ofHom (algebraMap L M))) := by
  refine .of_right ?_ (baseChangeTowerMap_snd K L M x)
    (IsPullback.of_hasPullback x (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  rw [baseChangeTowerMap_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]
  exact IsPullback.of_hasPullback _ _

/-- For `M / L` purely inseparable, the projection `X_M ⟶ X_L` is a universal homeomorphism. -/
instance isUniversalHomeomorphism_baseChangeTowerMap [IsPurelyInseparable L M] :
    IsUniversalHomeomorphism (baseChangeTowerMap K L M x) :=
  MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism)
    (isPullback_baseChangeTowerMap K L M x).flip inferInstance

/-- For a tower of fields `M / L / K` with `M / L` purely inseparable and a `K`-scheme `X`, base
change along `X_M ⟶ X_L` is an equivalence of étale schemes. -/
instance isEquivalence_smallEtaleBaseChange_baseChangeTowerMap [IsPurelyInseparable L M] :
    (baseChangeTowerMap K L M x).smallEtaleBaseChange.IsEquivalence :=
  Hom.isEquivalence_smallEtaleBaseChange_of_isPurelyInseparable _ L M
    (isPullback_baseChangeTowerMap K L M x)

/-- **The small étale sites over the separable and the algebraic closure agree.** For a scheme `X`
over a field `k`, with separable closure `k^sep` and algebraic closure `k^alg`, base change along
`X_{k^alg} ⟶ X_{k^sep}` is an equivalence from étale `X_{k^sep}`-schemes to étale
`X_{k^alg}`-schemes. -/
theorem isEquivalence_smallEtaleBaseChange_separableClosure (k : Type u) [Field k]
    (x : X ⟶ Spec (.of k)) :
    (baseChangeTowerMap k (SeparableClosure k) (AlgebraicClosure k) x).smallEtaleBaseChange
      |>.IsEquivalence :=
  inferInstance

end AlgebraicGeometry.Scheme
