/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.NormalLift
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Functor.RepresentingPoint
import TauCeti.Algebra.Coalgebra.Comodule.Finite.SumOfUnits

/-!
# The representing point of a split extension

Let `L` be an affine group over `R` with a homomorphism to the constant group of a finite group `Q`,
and let `N → L` be a homomorphism with the image `1` in `Q`. Then `L` acts on the group algebra
`R[Q]`, and the element `1` of `R[Q]` is a morphism `𝟙 ⟶ R[Q]` of representations of `N`. If `L` is
a split extension of `Q` by `N`, this morphism represents the `N`-equivariant maps between
representations of `L`: each map `V ⟶ U` comes from exactly one `L`-equivariant map `V ⊗ R[Q] ⟶ U`.

On coordinate rings the two homomorphisms are maps `p` and `f`. The coaction on `R[Q]` is an
argument, with the hypothesis `TauCeti.ConstantGroup.IsRegularCoaction p`.

## Main definitions

* `TauCeti.ConstantGroup.IsRegularCoaction.point`: the element `1` of `R[Q]`, as a morphism.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.isRepresentingPoint_point`: this morphism is a
  representing point of the restriction to `N`.
* `TauCeti.ConstantGroup.IsRegularCoaction.isCentralPoint_point`: it is a central point.
-/

public section

open CategoryTheory MonoidalCategory WithConv TauCeti.FGComoduleCat CoalgHom
open scoped TensorProduct MonoidAlgebra

universe u

namespace TauCeti.ConstantGroup

variable {R Q C D : Type u} [CommRing R] [Finite Q] [CommSemiring C] [CommSemiring D]
  [Bialgebra R D]

variable (R Q C) [Bialgebra R C] [Comodule R C R[Q]] in
/-- The group algebra `R[Q]` with a coaction of `C`, as a representation on a finite projective
module. -/
noncomputable abbrev groupAlgebraRep : (FGComoduleCat.isProjective.{u, u, u} R C).FullSubcategory :=
  ⟨FGComoduleCat.of (R := R) (C := C) R[Q], (isProjective_iff _).mpr inferInstance⟩

namespace IsRegularCoaction

variable [Monoid Q] [Bialgebra R C] {p : coordinateRing R Q →ₐc[R] C} [Comodule R C R[Q]]
  {f : C →ₐc[R] D}
variable (hC : IsRegularCoaction p) (hn : ∀ x, f (p x) = algebraMap R D (eval R Q 1 x))

/-- The element `1` of the group algebra of `Q`, as a morphism from the unit to the restriction of
the regular representation of `Q` to `N`. The hypothesis `hn` says that `N` has the image `1` in
`Q`. -/
noncomputable def point : 𝟙_ _ ⟶ (corestrictProjective f.toCoalgHom).obj (groupAlgebraRep R Q C) :=
  ObjectProperty.homMk <| FGComoduleCat.ofFixed fixedSubcomodule_tensorUnit_eq_top
    (LinearMap.toSpanSingleton R R[Q] (MonoidAlgebra.single 1 1)) fun r ↦ by
      refine SMulMemClass.smul_mem (s := Comodule.fixedSubcomodule R D
        ((corestrictProjective f.toCoalgHom).obj (groupAlgebraRep R Q C)).obj) r ?_
      have h1 := hC.lTensor_coact_single (g := (f : C →ₐ[R] D)) hn 1
      rw [one_mul] at h1
      exact Comodule.mem_fixedSubcomodule.mpr h1

/-- The morphism `point` sends `1` to the element `1` of the group. -/
-- Not `simp`: `simp` first rewrites the application of `toLinearMap`.
theorem point_apply_one :
    (hC.point hn).hom.hom.toLinearMap (1 : R) = (MonoidAlgebra.single 1 (1 : R) : R[Q]) :=
  (LinearMap.congr_fun (FGComoduleCat.ofFixed_hom_toLinearMap _ _ _) _).trans
    (LinearMap.toSpanSingleton_apply_one R R[Q] _)

/-- The insertion of `point` sends `v` to `v ⊗ 1`. -/
theorem tensorPoint_point_apply (V : (FGComoduleCat.isProjective.{u, u, u} R C).FullSubcategory)
    (v : V.obj) :
    ((corestrictProjective f.toCoalgHom).tensorPoint V (hC.point hn)).hom.hom.toLinearMap v =
      v ⊗ₜ[R] (MonoidAlgebra.single 1 (1 : R) : R[Q]) := by
  rw [Functor.tensorPoint_def]
  exact (BialgHom.corestrictProjective_μ_apply f V _ _).trans <| (congrArg
    ((corestrictProjective f.toCoalgHom).obj V ◁ hC.point hn).hom.hom.toLinearMap
      (rightUnitor_inv_apply (M := ((corestrictProjective f.toCoalgHom).obj V).obj) v)).trans
        (congrArg (v ⊗ₜ[R] ·) (hC.point_apply_one hn))

/-- The element `1` of the group algebra is a central point, for morphisms `e` and `Δ` with the
values of the counit and the comultiplication at `1`. -/
theorem isCentralPoint_point {e : groupAlgebraRep R Q C ⟶ 𝟙_ _}
    {Δ : groupAlgebraRep R Q C ⟶ groupAlgebraRep R Q C ⊗ groupAlgebraRep R Q C}
    (he : e.hom.hom.toLinearMap (MonoidAlgebra.single 1 (1 : R) : R[Q]) = (1 : R))
    (hΔ : Δ.hom.hom.toLinearMap (MonoidAlgebra.single 1 (1 : R) : R[Q]) =
      (MonoidAlgebra.single 1 (1 : R) : R[Q]) ⊗ₜ[R] (MonoidAlgebra.single 1 (1 : R) : R[Q])) :
    (corestrictProjective f.toCoalgHom).IsCentralPoint e Δ (hC.point hn) where
  comp_counit := by
    refine isProjective_hom_ext (LinearMap.ext_ring ?_)
    exact ((congrArg e.hom.hom.toLinearMap (hC.point_apply_one hn)).trans he).trans
      (BialgHom.corestrictProjective_ε_apply f 1).symm
  comp_comul := by
    refine isProjective_hom_ext (LinearMap.ext_ring ?_)
    refine ((congrArg Δ.hom.hom.toLinearMap (hC.point_apply_one hn)).trans hΔ).trans ?_
    refine Eq.trans ?_ (BialgHom.corestrictProjective_μ_apply f _ _ _).symm
    refine Eq.trans ?_ (congrArg (hC.point hn ⊗ₘ hC.point hn).hom.hom.toLinearMap
      (FGComoduleCat.leftUnitor_inv_apply
        (M := (𝟙_ (FGComoduleCat.isProjective.{u, u, u} R D).FullSubcategory).obj) 1)).symm
    have h1 := (hC.point_apply_one hn).symm
    exact congrArg₂ (· ⊗ₜ[R] ·) h1 h1
  comp_braiding Z := by
    refine isProjective_hom_ext (LinearMap.ext fun z ↦ ?_)
    refine Eq.trans ?_ (hC.tensorPoint_point_apply hn Z z).symm
    refine Eq.trans (congrArg (β_ (groupAlgebraRep R Q C) Z).hom.hom.hom.toLinearMap
      ((BialgHom.corestrictProjective_μ_apply f _ _ _).trans
        (?_ : _ = (MonoidAlgebra.single 1 (1 : R) : R[Q]) ⊗ₜ[R] z))) ?_
    · exact (congrArg (hC.point hn ▷
        (corestrictProjective f.toCoalgHom).obj Z).hom.hom.toLinearMap (leftUnitor_inv_apply
          (M := ((corestrictProjective f.toCoalgHom).obj Z).obj) z)).trans
            (congrArg (· ⊗ₜ[R] z) (hC.point_apply_one hn))
    · exact FGComoduleCat.braiding_hom_apply _ _

end IsRegularCoaction

/-- Each `N`-equivariant map `V ⟶ U` between representations of a split extension `L` comes from
exactly one `L`-equivariant map from the tensor product of `V` and the regular representation of
`Q`. -/
theorem IsSplitExtension.isRepresentingPoint_point [Group Q] [HopfAlgebra R C]
    {p : coordinateRing R Q →ₐc[R] C} [Comodule R C R[Q]] {f : C →ₐc[R] D}
    {s : Q →* WithConv (C →ₐ[R] R)} {ρ : Representation R Q D}
    (h : IsSplitExtension f s ρ) (hC : IsRegularCoaction p)
    (hs : ∀ y x, (s y).ofConv (p x) = eval R Q y x)
    (hn : ∀ x, f (p x) = algebraMap R D (eval R Q 1 x)) :
    (corestrictProjective f.toCoalgHom).IsRepresentingPoint (hC.point hn) := by
  refine ⟨fun {V U} a ↦ ?_⟩
  let a₀ : V.obj →ₗ[R] U.obj := a.hom.hom.toLinearMap
  have hb (b : V ⊗ groupAlgebraRep R Q C ⟶ U) (v : V.obj) :
      ((corestrictProjective f.toCoalgHom).tensorPoint V (hC.point hn) ≫
        (corestrictProjective f.toCoalgHom).map b).hom.hom.toLinearMap v =
          b.hom.hom.toLinearMap (v ⊗ₜ[R] (MonoidAlgebra.single 1 (1 : R) : R[Q])) :=
    congrArg b.hom.hom.toLinearMap (hC.tensorPoint_point_apply hn V v)
  let := Comodule.tensor R C V.obj R[Q]
  refine ⟨ObjectProperty.homMk (FGComoduleCat.ofHom ⟨normalLift s a₀,
    h.normalLift_map_coact hs hC hn a.hom.hom.map_coact⟩), ?_, fun b h' ↦ ?_⟩
  · refine isProjective_hom_ext (LinearMap.ext fun v ↦ (hb _ v).trans ?_)
    refine (normalLift_tmul_single a₀ v (1 : Q)).trans ?_
    simp only [inv_one, map_one]
    rfl -- `1` in the ring of endomorphisms is the identity map
  · refine isProjective_hom_ext ((eq_normalLift hs hC b.hom.hom).trans ?_)
    refine congrArg (normalLift s) (LinearMap.ext fun v ↦ (hb b v).symm.trans ?_)
    exact LinearMap.congr_fun (congrArg (fun g ↦ g.hom.hom.toLinearMap) h') v

end TauCeti.ConstantGroup
