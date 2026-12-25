/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Discrete.Characterization
public import TauCeti.Condensed.Quasiseparated

import TauCeti.Condensed.Discrete.LocallyConstant

/-!
# Quasicompact and quasiseparated discrete condensed sets

A discrete condensed set is quasiseparated, and it is quasicompact exactly when its underlying set
is finite. So an infinite discrete condensed set, such as the one on `ℕ`, is quasiseparated but not
quasicompact: the two conditions of being qcqs are independent.

We work with Mathlib's model `CondensedSet.LocallyConstant.functor.obj A` of the discrete condensed
set on a set `A`, whose sections over a compact Hausdorff space `S` are the locally constant maps
`S → A`, and transfer the results to every condensed set satisfying `Condensed.IsDiscrete`.

* `CondensedSet.LocallyConstant.isQuasiseparated_functor_obj`: the discrete condensed set on `A` is
  quasiseparated. Morphisms to it from the condensed sets of compact Hausdorff spaces `S` and `S'`
  are locally constant maps `f : S → A` and `g : S' → A`, and composites with continuous maps
  agree exactly when they agree pointwise, so the fibre product of `f` and `g` is cut out by the
  closed subset `{(s, s') | f s = g s'}` of `S × S'`
  (`CondensedSet.isQuasicompact_pullback_of_isClosed`).
* `CondensedSet.LocallyConstant.isQuasicompact_functor_obj_iff`: it is quasicompact if and only if
  `A` is finite. If a compact Hausdorff space `S` maps epimorphically onto it, by a locally constant
  map `f : S → A`, then every point of `A` lifts along this epimorphism, since the condensed set of
  a point is projective (`Stonean.projective_toCondensed`); so `A` is the image of `f`, which is
  finite. Conversely, the discrete condensed set on a finite set is represented by a finite
  profinite set (`TauCeti.toProfiniteCompProfiniteToCondensedIso`).
* `CondensedSet.isQuasiseparated_of_isDiscrete` and
  `CondensedSet.isQuasicompact_iff_finite_of_isDiscrete`: the same statements for a condensed set
  `X` with `X.IsDiscrete`, with the finiteness condition on its underlying set
  `(Condensed.underlying _).obj X`.
* `CondensedSet.isQuasiseparated_of_isInitial`: the empty condensed set, the discrete condensed set
  on the empty set, is quasiseparated; it is quasicompact by
  `TauCeti.Topos.isQuasicompact_of_isInitial`.

## References

* V. Paškūnas and J. Quast, *On local Galois deformation rings: generalised reductive groups*,
  Appendix A.
-/

public section

universe u

open CategoryTheory Limits Opposite TauCeti.Topos

namespace CondensedSet.LocallyConstant

variable {A : Type (u + 1)}

/-- The locally constant map `S → A` corresponding to a morphism from the condensed set of a
compact Hausdorff space `S` to the discrete condensed set on `A`, by the Yoneda lemma. -/
private noncomputable def toLocallyConstant {S : CompHaus.{u}}
    (F : S.toCondensed ⟶ functor.obj A) : LocallyConstant S A :=
  (coherentTopology CompHaus.{u}).uliftYonedaEquiv.{u + 1} F

private theorem toLocallyConstant_injective {S : CompHaus.{u}} :
    Function.Injective (toLocallyConstant : (S.toCondensed ⟶ functor.obj A) → _) :=
  Equiv.injective _

/-- Composing with a continuous map `α` composes the corresponding locally constant map with `α`. -/
private theorem toLocallyConstant_map_comp {L S : CompHaus.{u}} (α : L ⟶ S)
    (F : S.toCondensed ⟶ functor.obj A) :
    toLocallyConstant (compHausToCondensed.map α ≫ F) = (toLocallyConstant F).comap α.hom.hom :=
  ((coherentTopology CompHaus.{u}).uliftYonedaEquiv_naturality F α).symm

/-- For morphisms `F` and `G` from the condensed sets of compact Hausdorff spaces to the discrete
condensed set on `A`, the composites with continuous maps `α` and `β` agree exactly when the
corresponding locally constant maps agree at `α l` and `β l` for every point `l`. -/
private theorem map_comp_eq_map_comp_iff {L S S' : CompHaus.{u}} (α : L ⟶ S) (β : L ⟶ S')
    (F : S.toCondensed ⟶ functor.obj A) (G : S'.toCondensed ⟶ functor.obj A) :
    compHausToCondensed.map α ≫ F = compHausToCondensed.map β ≫ G ↔
      ∀ l, toLocallyConstant F (α l) = toLocallyConstant G (β l) := by
  refine toLocallyConstant_injective.eq_iff.symm.trans ?_
  rw [toLocallyConstant_map_comp, toLocallyConstant_map_comp, LocallyConstant.ext_iff]
  -- The underlying function of a morphism of compact Hausdorff spaces is its continuous map.
  simp only [LocallyConstant.coe_comap, Function.comp_apply]
  exact Iff.rfl

variable (A)

/-- The discrete condensed set on a set `A` is quasiseparated. -/
@[simp]
theorem isQuasiseparated_functor_obj : IsQuasiseparated (functor.obj A) := by
  rw [isQuasiseparated_iff_isQuasicompact_pullback_compHaus]
  intro S S' F G
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  -- The fibre product is cut out by the pairs of points with the same value in `A`.
  exact isQuasicompact_pullback_of_isClosed F G
    (isClosed_eq ((toLocallyConstant F).continuous.comp continuous_fst)
      ((toLocallyConstant G).continuous.comp continuous_snd))
    fun _ α β ↦ map_comp_eq_map_comp_iff α β F G

/-- The discrete condensed set on a set `A` is quasicompact if and only if `A` is finite. -/
@[simp]
theorem isQuasicompact_functor_obj_iff : IsQuasicompact (functor.obj A) ↔ Finite A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨S, p, hp⟩ := (isQuasicompact_iff_exists_epi_compHaus _).1 h
    -- Every point `a` of `A` is a value of the locally constant map `S → A` given by `p`: the
    -- constant section at `a` over the point lifts along `p`, the point being projective.
    have hsurj : Function.Surjective (toLocallyConstant p) := fun a ↦ by
      let P : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
      -- The condensed set of the point is that of the extremally disconnected point.
      have : Projective P.toCondensed := Stonean.projective_toCondensed (Stonean.of PUnit.{u + 1})
      let z : P.toCondensed ⟶ functor.obj A :=
        (coherentTopology CompHaus.{u}).uliftYonedaEquiv.{u + 1}.symm (LocallyConstant.const P a)
      have hz : toLocallyConstant z = LocallyConstant.const P a := Equiv.apply_symm_apply _ _
      obtain ⟨t', ht⟩ := Projective.factors z p
      obtain ⟨t, rfl⟩ := compHausToCondensed.map_surjective t'
      have h := (map_comp_eq_map_comp_iff t (𝟙 P) p z).1
        (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact ht) PUnit.unit
      rw [hz] at h
      exact ⟨t PUnit.unit, h⟩
    exact Set.finite_univ_iff.1 (hsurj.range_eq ▸ (toLocallyConstant p).range_finite)
  · -- A finite `A` is in bijection with a finite set of the base universe, and the discrete
    -- condensed set on such a set is represented by a finite profinite set.
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
    exact IsQuasicompact.of_iso
      (TauCeti.toProfiniteCompProfiniteToCondensedIso.{u}.app (FintypeCat.of (ULift (Fin n))) ≪≫
        functor.mapIso (Equiv.ulift.trans (Equiv.ulift.trans e.symm)).toIso)
      (Profinite.isQuasicompact_toCondensed _)

end CondensedSet.LocallyConstant

namespace CondensedSet

/-- An initial condensed set is quasiseparated: it is the discrete condensed set on the empty
set, since `CondensedSet.LocallyConstant.functor` is a left adjoint. -/
theorem isQuasiseparated_of_isInitial {X : CondensedSet.{u}} (hX : IsInitial X) :
    IsQuasiseparated X :=
  have := LocallyConstant.adjunction.leftAdjoint_preservesColimits
  (LocallyConstant.isQuasiseparated_functor_obj PEmpty).of_mono
    (hX.uniqueUpToIso (Types.isInitialPEmpty.isInitialObj LocallyConstant.functor)).hom

section IsDiscrete

variable (X : CondensedSet.{u}) [X.IsDiscrete]

/-- A discrete condensed set is the discrete condensed set on its underlying set. -/
private noncomputable def locallyConstantFunctorObjIso :
    LocallyConstant.functor.obj ((Condensed.underlying _).obj X) ≅ X :=
  have : IsIso (LocallyConstant.adjunction.counit.app X) :=
    ((isDiscrete_tfae X).out 1 5).1 ‹X.IsDiscrete›
  asIso (LocallyConstant.adjunction.counit.app X)

/-- A discrete condensed set is quasiseparated. -/
theorem isQuasiseparated_of_isDiscrete : IsQuasiseparated X :=
  (LocallyConstant.isQuasiseparated_functor_obj _).of_mono (locallyConstantFunctorObjIso X).inv

/-- A discrete condensed set is quasicompact if and only if its underlying set is finite. -/
theorem isQuasicompact_iff_finite_of_isDiscrete :
    IsQuasicompact X ↔ Finite ((Condensed.underlying _).obj X) :=
  (isQuasicompact_iff_of_iso (locallyConstantFunctorObjIso X)).symm.trans
    (LocallyConstant.isQuasicompact_functor_obj_iff _)

end IsDiscrete

end CondensedSet
