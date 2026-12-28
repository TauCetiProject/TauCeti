/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.FiniteEtale.Conservative
public import TauCeti.AlgebraicGeometry.FiniteEtale.Quotient
public import TauCeti.CategoryTheory.Galois.FiberFunctorIso
public import TauCeti.CategoryTheory.Limits.Shapes.SingleObj
import Mathlib.CategoryTheory.Galois.Decomposition
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# The Galois category of finite étale covers of a connected scheme

Let `S` be a scheme and `x : Spec Ω ⟶ S` a geometric point, with `Ω` separably closed. The
geometric fibre functor `FiniteEtaleScheme.fiber x` preserves quotients by finite groups: if a
finite group `G` acts on a finite étale `S`-scheme `Y`, the geometric fibre of the quotient `Y / G`
is the set of `G`-orbits on the geometric fibre of `Y`. This is the quotient part of Lenstra's
axiom (G5) for a fibre functor.

Finite étale schemes over every scheme form a `CategoryTheory.PreGaloisCategory`
(`TauCeti.AlgebraicGeometry.FiniteEtale.Quotient`). Together with the axioms already established
for geometric fibre functors, it follows that every geometric fibre functor is a
`CategoryTheory.PreGaloisCategory.FiberFunctor` when `S` is connected, and hence that finite étale
schemes over a connected scheme form a `CategoryTheory.GaloisCategory`. Mathlib's theory of Galois
categories then applies to them: for instance,
`CategoryTheory.PreGaloisCategory.functorToContAction` is an equivalence from finite étale schemes
over `S` to finite continuous sets under the automorphism group of a geometric fibre functor.

The proof of preservation works with lifts of `x`, which are the points of the fibre
(`FiniteEtaleScheme.fiberCompInclIso`). Surjectivity on fibres holds because the quotient map is
an epimorphism and the fibre functor preserves epimorphisms. Injectivity modulo `G` holds because
two points of `Y` with values in a field and the same image in the quotient differ by an element of
`G` (`TauCeti.FiniteEtaleScheme.exists_comp_map_eq_of_comp_quotientπ_eq`).

## Main results

* `PreservesColimitsOfShape (SingleObj G) (FiniteEtaleScheme.fiber x)` for a finite group `G`:
  geometric fibre functors preserve quotients by finite groups.
* `PreservesColimitsOfShape (SingleObj G) (FiniteEtaleScheme.pullback f)` for a finite group `G`:
  base change preserves quotients by finite groups.
* `PreGaloisCategory.FiberFunctor (FiniteEtaleScheme.fiber x)` when `S` is connected.
* `GaloisCategory (FiniteEtaleScheme S)` when `S` is connected.
* `TauCeti.FiniteEtaleScheme.nonempty_fiber_iso`: when `S` is connected, any two geometric fibre
  functors are isomorphic, so any two geometric points are joined by an étale path.
* `TauCeti.FiniteEtaleScheme.exists_isGalois_bijective_comp_hom`: when `S` is connected, there is a
  pointed Galois cover through which all geometric points of a given finite étale scheme over a
  given geometric point of `S` factor uniquely.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §§4–7.
* H. W. Lenstra, *Galois theory for schemes*, Definition 3.1 and Section 5.
* The Stacks Project, Section 58.5 (tag 0BL6), *Finite étale morphisms*.
-/

public section

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

universe u v

namespace TauCeti.FiniteEtaleScheme

variable {S : Scheme.{u}} {G : Type v} [Group G] [Finite G] (F : SingleObj G ⥤ FiniteEtaleScheme S)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The geometric fibre of the quotient of a finite étale `S`-scheme by a finite group, as a type,
is the quotient of the geometric fibre by the group. -/
private noncomputable def isColimitInclMapCoconeFiber (x : Spec (.of Ω) ⟶ S) :
    IsColimit (FintypeCat.incl.mapCocone ((fiber x).mapCocone (quotientCocone F))) := by
  -- The leg of a colimit over `SingleObj G` is an epimorphism.
  have : Epi (quotientπ F) :=
    ⟨fun _ _ h ↦ (isColimitQuotientCocone F).hom_ext fun ⟨⟩ ↦ h⟩
  refine SingleObj.Types.isColimitOf _
    (surjective_of_epi (FintypeCat.incl.map ((fiber x).map (quotientπ F)))) fun y₂ y₁ h ↦ ?_
  -- Pass to lifts of `x`, the points of the fibre.
  let e := (fiberCompInclIso x).hom
  have h₁ := NatTrans.naturality_apply e (quotientπ F) y₁
  have h₂ := NatTrans.naturality_apply e (quotientπ F) y₂
  have hu : e.app _ y₁ ≫ (quotientπ F).hom = e.app _ y₂ ≫ (quotientπ F).hom := by
    simpa using h₁.symm.trans ((congrArg (e.app (quotient F)) h.symm).trans h₂)
  obtain ⟨g, hg⟩ := exists_comp_map_eq_of_comp_quotientπ_eq F congr(($hu).left)
  have hg' : e.app _ y₁ ≫ (F.map g).hom = e.app _ y₂ := Over.OverMorphism.ext hg
  refine ⟨g, (mono_iff_injective (e.app _)).mp inferInstance ?_⟩
  have h₃ : e.app _ ((fiber x).map (F.map g) y₁) = e.app _ y₂ := by
    simpa [hg'] using
      NatTrans.naturality_apply e (F.map (X := SingleObj.star G) (Y := SingleObj.star G) g) y₁
  -- The action of `g` on the fibre is, by definition, the fibre of `F.map g`.
  exact h₃

/-- **Geometric fibre functors preserve quotients by finite groups.** The geometric fibre of the
quotient of a finite étale `S`-scheme by a finite group is the set of orbits of the group on the
geometric fibre. -/
instance (x : Spec (.of Ω) ⟶ S) : PreservesColimitsOfShape (SingleObj G) (fiber x) where
  preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone
    (isColimitQuotientCocone F)
    (isColimitOfReflects FintypeCat.incl (isColimitInclMapCoconeFiber F x))

/-- **Base change preserves quotients by finite groups.** The base change of the quotient of a
finite étale `S`-scheme by a finite group is the quotient of its base change. -/
instance {T : Scheme.{u}} (f : T ⟶ S) : PreservesColimitsOfShape (SingleObj G) (pullback f) where
  preservesColimit {F} := by
    -- The comparison morphism is an isomorphism on all geometric fibres.
    have : IsIso (colimit.post F (pullback f)) := by
      refine isIso_of_forall_isIso_pullback_map _ T.fromSpecAlgebraicClosure
        (fun t ↦ ⟨t, default, T.fromSpecAlgebraicClosure_apply t _⟩) fun t ↦ ?_
      let x := T.fromSpecAlgebraicClosure t
      have : PreservesColimit F (pullback f ⋙ fiber x) :=
        preservesColimit_of_natIso F (pullbackCompFiberIso f x).symm
      have h := colimit.post_post F (pullback f) (fiber x)
      have : IsIso ((fiber x).map (colimit.post F (pullback f))) := by
        rw [← isIso_comp_left_iff (colimit.post (F ⋙ pullback f) (fiber x)), h]
        infer_instance
      -- The geometric fibre is base change followed by an equivalence, see `fiber_def`.
      exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (equivOfIsSepClosed _).functor this _
    exact preservesColimit_of_isIso_post (pullback f) F

end TauCeti.FiniteEtaleScheme

namespace TauCeti.FiniteEtaleScheme

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- **Over a connected scheme, every geometric fibre functor is a fibre functor** of the Galois
category of finite étale schemes. -/
instance [PreconnectedSpace S] (x : Spec (.of Ω) ⟶ S) : FiberFunctor (fiber x) where
  preservesQuotientsByFiniteGroups _ := inferInstance

/-- **Finite étale schemes over a connected scheme form a Galois category.** A fibre functor is
the geometric fibre at an algebraic closure of a residue field. -/
instance [ConnectedSpace S] : GaloisCategory (FiniteEtaleScheme S) where
  hasFiberFunctor := by
    obtain ⟨p⟩ : Nonempty S := inferInstance
    exact ⟨fiber (S.fromSpecAlgebraicClosure p), inferInstance⟩

/-- **Any two geometric points of a connected scheme are joined by an étale path**: their
geometric fibre functors on finite étale schemes are isomorphic. The geometric points may have
different separably closed fields. Instance search finds this through
`CategoryTheory.PreGaloisCategory.FiberFunctor.nonempty_iso`. -/
theorem nonempty_fiber_iso [PreconnectedSpace S] {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ S) (y : Spec (.of Ω') ⟶ S) : Nonempty (fiber x ≅ fiber y) :=
  inferInstance

/-- **Galois covers dominating a finite étale scheme.** Let `S` be connected with a geometric point
`x`, and let `Y` be a finite étale `S`-scheme. There is a Galois cover `U` of `S` with a geometric
point `u` over `x` such that every geometric point of `Y` over `x` is the image of `u` under a
unique morphism `U ⟶ Y` over `S`. -/
theorem exists_isGalois_bijective_comp_hom [ConnectedSpace S] (x : Spec (.of Ω) ⟶ S)
    (Y : FiniteEtaleScheme S) :
    ∃ (U : FiniteEtaleScheme S) (u : Over.mk x ⟶ U.obj), IsGalois U ∧
      Function.Bijective fun e : U ⟶ Y ↦ u ≫ e.hom := by
  obtain ⟨U, u, hU, hu⟩ := exists_galois_representative (fiber x) Y
  refine ⟨U, (fiberCompInclIso x).hom.app U u, hU, ?_⟩
  have h := (ConcreteCategory.bijective_of_isIso ((fiberCompInclIso x).hom.app Y)).comp hu
  rwa [show _ ∘ _ = fun e : U ⟶ Y ↦ (fiberCompInclIso x).hom.app U u ≫ e.hom from
    funext fun e ↦ fiberCompInclIso_hom_app_map e u] at h

end TauCeti.FiniteEtaleScheme
