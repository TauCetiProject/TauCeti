/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Discrete.LocallyConstant
public import TauCeti.Condensed.Quasiseparated

/-!
# Quasicompact and quasiseparated discrete condensed sets

A discrete condensed set is quasiseparated, and it is quasicompact exactly when its underlying set
is finite. So an infinite discrete condensed set, such as the one on `ℕ`, is quasiseparated but not
quasicompact: quasiseparatedness does not imply quasicompactness.

We work with Mathlib's model `CondensedSet.LocallyConstant.functor.obj A` of the discrete condensed
set on a set `A`, whose sections over a compact Hausdorff space `S` are the locally constant maps
`S → A`, and transfer the results to every condensed set satisfying `Condensed.IsDiscrete` through
`CondensedSet.locallyConstantFunctorObjIso`.

* `CondensedSet.LocallyConstant.isQuasiseparated_functor_obj`: the discrete condensed set on `A` is
  quasiseparated, since it is the condensed set of the discrete topological space `A`
  (Mathlib's `CompHausLike.LocallyConstant.functorIso`), which is Hausdorff
  (`TopCat.isQuasiseparated_toCondensedSet`).
* `CondensedSet.LocallyConstant.isQuasicompact_functor_obj_iff`: it is quasicompact if and only if
  `A` is finite. If a compact Hausdorff space `S` maps epimorphically onto it, by a locally constant
  map `f : S → A` (`CondensedSet.LocallyConstant.toCondensedHomEquiv`), then every point of `A`
  lifts along this epimorphism, since the condensed set of a point is projective
  (`Stonean.projective_toCondensed`); so `A` is the image of `f`, which is finite. Conversely, the
  discrete condensed set on a finite set is represented by a finite profinite set
  (`TauCeti.toProfiniteCompProfiniteToCondensedIso`).
* `CondensedSet.isQuasiseparated_of_isDiscrete` and
  `CondensedSet.isQuasicompact_iff_finite_of_isDiscrete`: the same statements for a condensed set
  `X` with `X.IsDiscrete`, with the finiteness condition on its underlying set
  `(Condensed.underlying _).obj X`.

The empty condensed set is quasicompact and quasiseparated by
`TauCeti.Topos.isQuasicompact_of_isInitial` and `TauCeti.Topos.isQuasiseparated_of_isInitial`,
since condensed sets have strict initial objects.

## References

* V. Paškūnas and J. Quast, *On local Galois deformation rings: generalised reductive groups*,
  Appendix A.
-/

public section

universe u

open CategoryTheory Limits Opposite TauCeti.Topos

namespace CondensedSet.LocallyConstant

variable (A : Type (u + 1))

/-- The discrete condensed set on a set `A` is quasiseparated. -/
@[simp]
theorem isQuasiseparated_functor_obj : IsQuasiseparated (functor.obj A) :=
  (TopCat.isQuasiseparated_toCondensedSet _).of_mono
    ((CompHausLike.LocallyConstant.functorIso _ _).app A).hom

/-- The discrete condensed set on a set `A` is quasicompact if and only if `A` is finite. -/
@[simp]
theorem isQuasicompact_functor_obj_iff : IsQuasicompact (functor.obj A) ↔ Finite A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨S, p, hp⟩ := (isQuasicompact_iff_exists_epi_compHaus _).1 h
    -- Every point `a` of `A` is a value of the locally constant map `S → A` given by `p`: the
    -- constant section at `a` over the point lifts along `p`, the point being projective.
    have hsurj : Function.Surjective (toCondensedHomEquiv p) := fun a ↦ by
      let P : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
      -- The condensed set of the point is that of the extremally disconnected point.
      have : Projective P.toCondensed := Stonean.projective_toCondensed (Stonean.of PUnit.{u + 1})
      let z : P.toCondensed ⟶ functor.obj A := toCondensedHomEquiv.symm (LocallyConstant.const P a)
      have hz : toCondensedHomEquiv z = LocallyConstant.const P a := Equiv.apply_symm_apply _ _
      obtain ⟨t', ht⟩ := Projective.factors z p
      obtain ⟨t, rfl⟩ := compHausToCondensed.map_surjective t'
      have h := (map_comp_eq_map_comp_iff t (𝟙 P) p z).1
        (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact ht) PUnit.unit
      rw [hz] at h
      exact ⟨t PUnit.unit, h⟩
    exact Set.finite_univ_iff.1 (hsurj.range_eq ▸ (toCondensedHomEquiv p).range_finite)
  · -- A finite `A` is in bijection with a finite set of the base universe, and the discrete
    -- condensed set on such a set is represented by a finite profinite set.
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
    exact IsQuasicompact.of_iso
      (TauCeti.toProfiniteCompProfiniteToCondensedIso.{u}.app (FintypeCat.of (ULift (Fin n))) ≪≫
        functor.mapIso (Equiv.ulift.trans (Equiv.ulift.trans e.symm)).toIso)
      (Profinite.isQuasicompact_toCondensed _)

end CondensedSet.LocallyConstant

namespace CondensedSet

section IsDiscrete

variable (X : CondensedSet.{u}) [X.IsDiscrete]

/-- A discrete condensed set is quasiseparated. -/
@[simp]
theorem isQuasiseparated_of_isDiscrete : IsQuasiseparated X :=
  (LocallyConstant.isQuasiseparated_functor_obj _).of_mono (locallyConstantFunctorObjIso X).inv

/-- A discrete condensed set is quasicompact if and only if its underlying set is finite. -/
@[simp]
theorem isQuasicompact_iff_finite_of_isDiscrete :
    IsQuasicompact X ↔ Finite ((Condensed.underlying _).obj X) :=
  (isQuasicompact_iff_of_iso (locallyConstantFunctorObjIso X)).symm.trans
    (LocallyConstant.isQuasicompact_functor_obj_iff _)

end IsDiscrete

end CondensedSet
