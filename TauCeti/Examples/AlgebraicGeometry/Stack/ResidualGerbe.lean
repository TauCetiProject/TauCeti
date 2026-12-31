/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.AlgebraicGeometry.Stack.ResidualGerbe.Scheme

/-!
# Examples of residual gerbes

* The residual gerbe of `Spec K[ε]` at its point is the closed substack `Spec K`, and not
  `Spec K[ε]`, although `Spec K[ε]` has a single point: residual gerbes are reduced. In particular
  `Spec K[ε]` has no surjective, flat and locally finitely presented morphism from the spectrum of a
  field.
* For an open subscheme `U` of a scheme `S` and a point `u` of `U`, the residual gerbe of `U` at `u`
  is the inverse image of that of `S`.

## References

* [Stacks Project, Section 100.11](https://stacks.math.columbia.edu/tag/06ML)
-/

public section

open CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry SchPseudofunctor

universe u

section DualNumber

variable (K : Type u) [Field K]

/-- The closed immersion `Spec K ⟶ Spec K[ε]` given by `ε ↦ 0`. -/
noncomputable def specToSpecDualNumber : Spec (.of K) ⟶ Spec (.of (DualNumber K)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)

/-- The definition of `specToSpecDualNumber`. -/
theorem specToSpecDualNumber_def : specToSpecDualNumber K =
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) :=
  (rfl)

instance isClosedImmersion_specToSpecDualNumber : IsClosedImmersion (specToSpecDualNumber K) :=
  .spec_of_surjective _ TrivSqZeroExt.fst_surjective

/-- The closed substack `Spec K` of `Spec K[ε]` is not all of `Spec K[ε]`. -/
theorem ofMono_specToSpecDualNumber_ne_top : Substack.ofMono (specToSpecDualNumber K) ≠ ⊤ := by
  intro h
  -- Otherwise the identity of `Spec K[ε]` factors through `Spec K`, and `ε = 0`.
  have hid := Substack.top_prop ((ofScheme.objEquiv (Spec (.of (DualNumber K))) _).symm (𝟙 _))
  rw [← h, Substack.ofMono_prop_iff, Equiv.apply_symm_apply] at hid
  obtain ⟨t, ht⟩ := hid
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective t
  rw [specToSpecDualNumber_def, ← Spec.map_comp, ← Spec.map_id] at ht
  have hε := congr(TrivSqZeroExt.snd ($(Spec.map_injective ht) (DualNumber.eps : DualNumber K)))
  simp at hε

/-- The residual gerbe of `Spec K[ε]` at its point is `Spec K`. -/
theorem residualGerbe_specDualNumber (t : Spec (.of K))
    (h : ResidualGerbeExists (X := ofScheme (Spec (.of (DualNumber K))))
      (schemeEquivPointSet _ (specToSpecDualNumber K t))) :
    residualGerbe h = Substack.ofMono (specToSpecDualNumber K) :=
  residualGerbe_eq_ofMono (specToSpecDualNumber K) rfl h

/-- `Spec K[ε]` has no surjective, flat and locally finitely presented morphism from the spectrum of
a field, although it has a single point. -/
theorem not_hasFppfPoint_ofScheme_specDualNumber :
    ¬ HasFppfPoint (ofScheme (Spec (.of (DualNumber K)))).toSchPseudofunctor := by
  intro hX
  have h := (isResidualGerbe_ofSheafMap_yoneda_map (specToSpecDualNumber K)
    default).residualGerbeExists
  exact ofMono_specToSpecDualNumber_ne_top K ((residualGerbe_specDualNumber K _ h).symm.trans
    ((residualGerbe_eq_top_iff h).2 ⟨.ofScheme _, hX⟩))

end DualNumber

/-- The residual gerbe of an open subscheme `U` of `S` at a point `u` is the inverse image of the
residual gerbe of `S` at `u`. -/
example {S : Scheme.{u}} (U : S.Opens) (u : U)
    (h : ResidualGerbeExists (X := ofScheme U) (schemeEquivPointSet U u))
    (h' : ResidualGerbeExists (X := ofScheme S) (pointSetMap
      (ofSheafMap (Scheme.fppfTopology.yoneda.map U.ι)) (schemeEquivPointSet U u))) :
    (residualGerbe h').comap (Y := ofScheme U)
      (ofSheafMap (Scheme.fppfTopology.yoneda.map U.ι)) = residualGerbe h :=
  comap_residualGerbe_pointSetMap ((isMonomorphism_ofSheafMap_yoneda_map_iff _).2 inferInstance)
    h h'

/-- The residual gerbe at a point `x` of an open substack `U` of `X`, viewed as a substack of `X`,
is the residual gerbe of `X` at `x`. -/
example {X : StackInGroupoids.{u}} {U : Substack X} (hU : U.IsOpen)
    {x : U.toStack.toSchPseudofunctor.pointSet} (h : ResidualGerbeExists x) :
    ∃ h' : ResidualGerbeExists (pointSetMap U.ι x),
      Substack.range (Pseudofunctor.StrongTrans.vcomp (residualGerbe h).ι U.ι)
        ((residualGerbe h).isFiberwiseFullyFaithful_ι.comp U.isFiberwiseFullyFaithful_ι) =
          residualGerbe h' :=
  have hm := (U.isOpen_iff.1 hU).isImmersion.isMonomorphism
  ⟨(residualGerbeExists_pointSetMap_iff hm).2 h, range_residualGerbe_ι_vcomp hm h _⟩

end TauCeti.AlgebraicGeometry.StackInGroupoids
