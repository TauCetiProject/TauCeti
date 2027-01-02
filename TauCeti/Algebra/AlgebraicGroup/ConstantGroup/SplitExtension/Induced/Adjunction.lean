/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Induced.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Induced
import TauCeti.CategoryTheory.Adjunction.Restrict

/-!
# Induction from the normal subgroup of a split extension as a left adjoint

Let `L` be a split extension of a finite group `Γ` by an affine group `N` over a commutative ring
`R`, in the sense of `TauCeti.ConstantGroup.IsSplitExtension`, and assume that the coordinate ring
of `L` is flat over `R`. Induction from `N` to `L` is right adjoint to restriction
(`TauCeti.ComoduleCat.inducedAdjunction`, `TauCeti.FGComoduleCat.inducedAdjunction`). Here
it is also left adjoint to restriction, by the trace over `Γ`. This file gives this adjunction for
all representations and for the representations on finitely generated modules. The order of `Γ` is
not assumed to be invertible in `R`.

## Main definitions

The names are in the namespace `TauCeti.ConstantGroup.IsSplitExtension`.

* `inducedCorestrictAdjunction`: induction is left adjoint to restriction.
* `inducedCorestrictFGAdjunction`: the same for representations on finitely generated modules.

In both cases the unit is `TauCeti.Comodule.inducedSingle`, and the counit is the trace
`inducedDesc` of the identity.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3–I.3.4 for induction, and
  I.8.14 for the left adjoint in the case of finite group schemes.
-/

public section

open CategoryTheory WithConv TauCeti.Comodule

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.ConstantGroup.IsSplitExtension

universe u v w x

variable {R : Type u} [CommRing R] {C : Type v} [CommSemiring C] [HopfAlgebra R C]
  [Module.Flat R C] {D : Type w} [CommSemiring D] [Bialgebra R D] {Γ : Type*} [Group Γ] [Fintype Γ]
  {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D}
  (h : IsSplitExtension f s ρ)

/-- **Induction is left adjoint to restriction** for the normal subgroup `N` of a split extension
`L` of a finite group. The bijection is the inverse of `inducedDescEquiv`. -/
noncomputable def inducedCorestrictAdjunction :
    ComoduleCat.inducedFunctor.{u, v, w, max v x} f.toCoalgHom ⊣
      ComoduleCat.corestrict f.toCoalgHom :=
  Adjunction.mkOfHomEquiv
    { homEquiv M V := (h.inducedDescEquiv M V).toEquiv.symm
      homEquiv_naturality_left_symm := by
        intro _ M V u q
        let := Corestrict (M := V) f.toCoalgHom
        -- By definition `corestrict` maps `V` to `V` with the coaction `Corestrict`.
        let q' : Hom R D M V := q
        exact (h.inducedDescEquiv_apply (q'.comp u)).trans <|
          (h.inducedDesc_comp_inducedMap q' u).trans <|
            congrArg (Comodule.Hom.comp · (inducedMap f.toCoalgHom u))
              (h.inducedDescEquiv_apply q').symm
      homEquiv_naturality_right {_ V V'} φ ψ :=
        letI := Corestrict (M := V) f.toCoalgHom
        letI := Corestrict (M := V') f.toCoalgHom
        -- Both sides are the restriction of `ψ ∘ φ` along `inducedSingle`.
        (h.inducedDescEquiv_symm_apply _).trans <| (Comodule.Hom.ext fun _ ↦ by
          simp only [Comodule.Hom.comp_apply, corestrictHom_apply]
          exact ComoduleCat.comp_apply R C φ ψ _).trans <|
          congrArg (Comodule.Hom.comp (corestrictHom f.toCoalgHom ψ))
            (h.inducedDescEquiv_symm_apply φ).symm }

/-- The bijection of `inducedCorestrictAdjunction` is the inverse of `inducedDescEquiv`. -/
@[simp]
theorem inducedCorestrictAdjunction_homEquiv (M : ComoduleCat.{u, w, max v x} R D)
    (V : ComoduleCat.{u, v, max v x} R C) :
    h.inducedCorestrictAdjunction.homEquiv M V = (h.inducedDescEquiv M V).toEquiv.symm := by
  rw [inducedCorestrictAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The unit of `inducedCorestrictAdjunction` is the inclusion `M → Ind M`. -/
@[simp]
theorem inducedCorestrictAdjunction_unit_app (M : ComoduleCat.{u, w, max v x} R D) :
    h.inducedCorestrictAdjunction.unit.app M =
      inducedSingle M h.isRightTransversal (map_one s) := by
  rw [← h.inducedCorestrictAdjunction.homEquiv_id M, inducedCorestrictAdjunction_homEquiv]
  let := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  refine (h.inducedDescEquiv_symm_apply (.id R C (induced f.toCoalgHom M))).trans ?_
  rw [corestrictHom_id, Comodule.Hom.id_comp]

/-- The counit of `inducedCorestrictAdjunction` is the trace of the identity. -/
@[simp]
theorem inducedCorestrictAdjunction_counit_app (V : ComoduleCat.{u, v, max v x} R C) :
    letI := Corestrict (M := V) f.toCoalgHom
    h.inducedCorestrictAdjunction.counit.app V = h.inducedDesc (.id R D V) := by
  rw [← h.inducedCorestrictAdjunction.homEquiv_symm_id V, inducedCorestrictAdjunction_homEquiv]
  exact h.inducedDescEquiv_apply _

/-- **Induction of finitely generated representations is left adjoint to restriction** for the
normal subgroup `N` of a split extension `L` of a finite group. On underlying comodules this is
`inducedCorestrictAdjunction`. -/
noncomputable def inducedCorestrictFGAdjunction :
    FGComoduleCat.inducedFunctor.{u, v, w, max v x} h.isRightTransversal ⊣
      FGComoduleCat.corestrict f.toCoalgHom :=
  -- Both functors are by definition the lifts of the functors on all comodules.
  h.inducedCorestrictAdjunction.fullSubcategory _ _

/-- The comodule morphism underlying the unit of `inducedCorestrictFGAdjunction` is the inclusion
`M → Ind M`. -/
@[simp]
theorem inducedCorestrictFGAdjunction_unit_app_hom (M : FGComoduleCat.{u, w, max v x} R D) :
    (h.inducedCorestrictFGAdjunction.unit.app M).hom =
      inducedSingle M h.isRightTransversal (map_one s) :=
  (Adjunction.fullSubcategory_unit_app_hom ..).trans (h.inducedCorestrictAdjunction_unit_app M.obj)

/-- The comodule morphism underlying the counit of `inducedCorestrictFGAdjunction` is the trace of
the identity. -/
@[simp]
theorem inducedCorestrictFGAdjunction_counit_app_hom (V : FGComoduleCat.{u, v, max v x} R C) :
    letI := Corestrict (M := V) f.toCoalgHom
    (h.inducedCorestrictFGAdjunction.counit.app V).hom = h.inducedDesc (.id R D V) :=
  (Adjunction.fullSubcategory_counit_app_hom ..).trans
    (h.inducedCorestrictAdjunction_counit_app V.obj)

end TauCeti.ConstantGroup.IsSplitExtension
