/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Induced
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Induced.Adjunction

/-!
# Induction of finitely generated representations for a split extension

Let `L` be a split extension of a finite group `Γ` by an affine group `N` over a commutative ring
`R`, in the sense of `TauCeti.ConstantGroup.IsSplitExtension`, and assume that the coordinate ring
of `L` is flat over `R`. This file states properties of the induction from `N` to `L` for the
categories of representations on finitely generated modules, where it is the functor
`TauCeti.FGComoduleCat.inducedFunctor`. The order of `Γ` is not assumed to be invertible in `R`.

Since `Ind (X ⊗ Y)` is a retract of `Ind X ⊗ Ind Y`, induction maps the thick tensor hull of a
representation `U` of `N` into each linearly split thick class of representations of `L` which is
closed under tensor products and contains `Ind U` and `Ind 𝟙`.

## Main results

The names are in the namespace `TauCeti.ConstantGroup.IsSplitExtension`.

* `exists_inducedFunctor_obj_surjective`: a representation `V` of `L` is a quotient of `Ind W`, if
  its restriction to `N` is a quotient of `W`.
* `nonempty_retract_inducedFunctor_obj_tensorObj`: `Ind (X ⊗ Y)` is a retract of `Ind X ⊗ Ind Y`.
* `tensorThickHull_le_inverseImage_inducedFunctor`: induction and thick tensor hulls.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.
-/

public section

open CategoryTheory CategoryTheory.ObjectProperty MonoidalCategory WithConv TauCeti.Comodule
  TauCeti.FGComoduleCat

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.ConstantGroup.IsSplitExtension

universe u v w x

/-- Let `q : W → V` be a surjective morphism of representations of `N`, where `V` is a
representation of `L`. Then `V` is a quotient of the representation induced from `W`. -/
theorem exists_inducedFunctor_obj_surjective {R : Type u} [CommRing R] {C : Type v}
    [CommSemiring C] [HopfAlgebra R C] [Module.Flat R C] {Γ : Type*} [Group Γ] [Finite Γ]
    {s : Γ →* WithConv (C →ₐ[R] R)} {D : Type w} [CommSemiring D] [Bialgebra R D]
    {f : C →ₐc[R] D} {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)
    {W : FGComoduleCat.{u, w, max v x} R D} {V : FGComoduleCat.{u, v, max v x} R C}
    {q : W ⟶ (corestrict f.toCoalgHom).obj V}
    (hq : Function.Surjective q) :
    ∃ p : (FGComoduleCat.inducedFunctor h.isRightTransversal).obj W ⟶ V,
      Function.Surjective p := by
  let := Fintype.ofFinite Γ
  let adj := h.inducedCorestrictFGAdjunction
  refine ⟨(adj.homEquiv W V).symm q, fun v ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hq v
  refine ⟨adj.unit.app W w, ?_⟩
  -- The morphism which corresponds to `q` restricts to `q` along the unit.
  have hq' := (adj.homEquiv_unit ..).symm.trans ((adj.homEquiv W V).apply_symm_apply q)
  have hw := congr($hq' w)
  rw [ConcreteCategory.comp_apply] at hw
  exact (corestrict_map_apply f.toCoalgHom _ _).symm.trans hw

variable {R : Type u} [CommRing R] {C D : Type u} [CommSemiring C] [HopfAlgebra R C]
  [Module.Flat R C] [CommSemiring D] [Bialgebra R D] {Γ : Type*} [Group Γ] [Finite Γ]
  {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D}
  (h : IsSplitExtension f s ρ)

attribute [local instance] TauCeti.Comodule.tensor in
/-- The representation induced from a tensor product is a retract of the tensor product of the
induced representations. -/
theorem nonempty_retract_inducedFunctor_obj_tensorObj (X Y : FGComoduleCat.{u, u, u} R D) :
    Nonempty (Retract ((FGComoduleCat.inducedFunctor h.isRightTransversal).obj (X ⊗ Y))
      ((FGComoduleCat.inducedFunctor h.isRightTransversal).obj X ⊗
        (FGComoduleCat.inducedFunctor h.isRightTransversal).obj Y)) := by
  obtain ⟨i, r, hr⟩ := h.exists_leftInverse_induced_tensor (M := X) (M' := Y)
  -- The comodule underlying a tensor product in the category is by definition the tensor product
  -- of the comodules, and the one underlying `inducedFunctor` is `induced f.toCoalgHom`.
  exact ⟨⟨ObjectProperty.homMk (ComoduleCat.ofHom (R := R) (C := C) i),
    ObjectProperty.homMk (ComoduleCat.ofHom (R := R) (C := C) r),
    hom_ext_toLinearMap (LinearMap.ext hr)⟩⟩

/-- **Induction and thick tensor hulls.** A linearly split thick class of representations of `L`
which is closed under tensor products contains the representations induced from the thick tensor
hull of `U`, if it contains those induced from `U` and from the trivial representation. -/
theorem tensorThickHull_le_inverseImage_inducedFunctor {U : FGComoduleCat.{u, u, u} R D}
    {P : ObjectProperty (FGComoduleCat.{u, u, u} R C)} [P.IsLinearlySplitThick] [TensorLE P P P]
    (hU : P ((FGComoduleCat.inducedFunctor h.isRightTransversal).obj U))
    (h₁ : P ((FGComoduleCat.inducedFunctor h.isRightTransversal).obj (𝟙_ _))) :
    tensorThickHull U ≤ P.inverseImage (FGComoduleCat.inducedFunctor h.isRightTransversal) := by
  have := IsLinearlySplitThick.inverseImage (Q := P)
    (FGComoduleCat.inducedFunctor.{u, u, u, u} h.isRightTransversal)
    (·.induced h.isRightTransversal)
  refine tensorThickHull_le_iff_forall_tensorPow.mpr fun n ↦ ?_
  induction n with
  | zero => rwa [tensorPow_zero]
  | succ n ih =>
    rw [tensorPow_succ]
    obtain ⟨t⟩ := h.nonempty_retract_inducedFunctor_obj_tensorObj U (tensorPow U n)
    exact P.prop_of_retract t (P.prop_tensor hU ih)

end TauCeti.ConstantGroup.IsSplitExtension
