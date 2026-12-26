/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.TensorIdentity
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Functor
public import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic

/-!
# The derived tensor identity for induction of comodules

Over a field, tensoring with a comodule commutes with derived induction, after restricting
the tensor factor to the subgroup on the induction side. In particular, if `V` is acyclic for
induction then so is `Res M ⊗ V`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.4.8 (tensor identity).
-/

public section

open CategoryTheory Limits TauCeti TauCeti.ComoduleCat
open scoped TensorProduct

namespace BialgHom

universe u v w y

attribute [local instance] Comodule.cofree Comodule.tensor

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [HopfAlgebra R C]
  [Module.Flat R C] {D : Type w} [Semiring D] [Bialgebra R D]
  (f : C →ₐc[R] D) (M : ComoduleCat.{u, v, max u v w y} R C)

/-- The tensor identity is natural in the inducing comodule. -/
noncomputable def inducedTensorLeftIso [Module.Flat R M] :
    ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom ⋙ tensorLeftFunctor M ≅
      tensorLeftFunctor ((corestrict f.toCoalgHom).obj M) ⋙ inducedFunctor f.toCoalgHom :=
  NatIso.ofComponents (fun V ↦ Comodule.tensorInducedIso f M V) (by
    intro V W g
    let : Comodule R D M := Comodule.Corestrict f.toCoalgHom
    apply Comodule.Hom.toLinearMap_injective
    apply TensorProduct.ext'
    intro m t
    apply Subtype.ext
    -- The carrier of the induced comodule is the cotensor subtype.
    change Comodule.induced f.toCoalgHom V at t
    -- Apply the comodule morphisms on a pure tensor before taking subtype values.
    change ((Comodule.tensorInducedIso f M W).hom
      (Comodule.Hom.tensorMap (Comodule.Hom.id R C M) (Comodule.inducedMap f.toCoalgHom g)
        (m ⊗ₜ[R] t)) : (M ⊗[R] W) ⊗[R] C) =
      (Comodule.inducedMap f.toCoalgHom
        (Comodule.Hom.tensorMap (Comodule.Hom.id R D M) g)
          ((Comodule.tensorInducedIso f M V).hom (m ⊗ₜ[R] t))).val
    rw [Comodule.Hom.tensorMap_tmul, Comodule.Hom.id_apply]
    have hW := Comodule.tensorInducedIso_hom_apply (f := f) (M := M) (V := W)
      (m ⊗ₜ[R] Comodule.inducedMap f.toCoalgHom g t)
    have hV := Comodule.tensorInducedIso_hom_apply (f := f) (M := M) (V := V) (m ⊗ₜ[R] t)
    refine (congrArg Subtype.val hW).trans (Eq.trans ?_
      (congrArg (fun z ↦ (Comodule.inducedMap f.toCoalgHom
        (Comodule.Hom.tensorMap (Comodule.Hom.id R D M) g) z).val) hV).symm)
    rw [Comodule.coe_tensorInducedHom_tmul, Comodule.coe_inducedMap_apply,
      Comodule.coe_inducedMap_apply, Comodule.coe_tensorInducedHom_tmul]
    simpa only [LinearMap.comp_apply, TensorProduct.map_id, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.lTensor_def, LinearMap.rTensor_def,
      Comodule.Hom.tensorMap_toLinearMap, Comodule.Hom.id_toLinearMap] using
      (LinearMap.congr_fun (Comodule.tensorCombine_natural
        (LinearMap.id : M →ₗ[R] M) (Comodule.Hom.toLinearMap g))
        (Comodule.coact (R := R) (C := C) (M := M) m ⊗ₜ[R] (t : V ⊗[R] C))).symm)

/-- The components of the tensor identity are the tensor-induction isomorphisms. -/
@[simp]
theorem inducedTensorLeftIso_app [Module.Flat R M] (V : ComoduleCat.{u, w, max u v w y} R D) :
    (f.inducedTensorLeftIso M).app V = Comodule.tensorInducedIso f M V := (rfl)

/-- The forward component is the forward tensor-induction map. -/
@[simp]
theorem inducedTensorLeftIso_hom_app [Module.Flat R M]
    (V : ComoduleCat.{u, w, max u v w y} R D) :
    (f.inducedTensorLeftIso M).hom.app V = (Comodule.tensorInducedIso f M V).hom := (rfl)

/-- The inverse component is the inverse tensor-induction map. -/
@[simp]
theorem inducedTensorLeftIso_inv_app [Module.Flat R M]
    (V : ComoduleCat.{u, w, max u v w y} R D) :
    (f.inducedTensorLeftIso M).inv.app V = (Comodule.tensorInducedIso f M V).inv := (rfl)

section Field

variable {k : Type u} [Field k] {G : Type v} [Ring G] [HopfAlgebra k G]
  {B : Type w} [CommRing B] [HopfAlgebra k B]
  (p : G →ₐc[k] B) (X : ComoduleCat.{u, v, max u v w y} k G)

/-- **Derived tensor identity.** Tensoring `Rⁿ Ind(V)` by `X` gives
`Rⁿ Ind(Res X ⊗ V)`, naturally in `V`. -/
noncomputable def rightDerivedInducedTensorLeftIso (n : ℕ) :
    let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} k B
    (ComoduleCat.inducedFunctor.{u, v, w, max u v w y} p.toCoalgHom).rightDerived n ⋙
      tensorLeftFunctor X ≅
        tensorLeftFunctor ((corestrict p.toCoalgHom).obj X) ⋙
          (ComoduleCat.inducedFunctor p.toCoalgHom).rightDerived n :=
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} k B
  letI := ComoduleCat.instPreservesInjectiveObjectsTensorLeftFunctor.{u, w, max u v y}
    ((corestrict p.toCoalgHom).obj X)
  Functor.rightDerivedCompIso _ _ _ _ (p.inducedTensorLeftIso X) n

/-- The derived tensor identity is the derived composition comparison for the tensor identity. -/
theorem rightDerivedInducedTensorLeftIso_def (n : ℕ) :
    let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} k B
    let := ComoduleCat.instPreservesInjectiveObjectsTensorLeftFunctor.{u, w, max u v y}
      ((corestrict p.toCoalgHom).obj X)
    p.rightDerivedInducedTensorLeftIso X n =
      Functor.rightDerivedCompIso _ _ _ _ (p.inducedTensorLeftIso X) n := (rfl)

/-- In degree zero, the derived tensor identity agrees with the tensor identity along the
canonical maps from induction to its zeroth right derived functor. -/
@[reassoc]
theorem map_toRightDerivedZero_app_comp_rightDerivedInducedTensorLeftIso_hom_app
    (V : ComoduleCat.{u, w, max u v w y} k B) :
    let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} k B
    let ind := ComoduleCat.inducedFunctor.{u, v, w, max u v w y} p.toCoalgHom
    (tensorLeftFunctor X).map (ind.toRightDerivedZero.app V) ≫
        (p.rightDerivedInducedTensorLeftIso X 0).hom.app V =
      (p.inducedTensorLeftIso X).hom.app V ≫
        ind.toRightDerivedZero.app
          ((tensorLeftFunctor ((corestrict p.toCoalgHom).obj X)).obj V) := by
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} k B
  let := ComoduleCat.instPreservesInjectiveObjectsTensorLeftFunctor.{u, w, max u v y}
    ((corestrict p.toCoalgHom).obj X)
  exact Functor.map_toRightDerivedZero_app_comp_rightDerivedCompIso_hom_app
    _ _ _ _ (p.inducedTensorLeftIso X) V

/-- If `V` is acyclic for induction, then so is its tensor product with the restriction
of a comodule of the ambient group. -/
theorem rightAcyclic_inducedFunctor_tensorLeft (V : ComoduleCat.{u, w, max u v w y} k B)
    (hV : let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} k B
      (ComoduleCat.inducedFunctor.{u, v, w, max u v w y} p.toCoalgHom).rightAcyclic V) :
    let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} k B
    (ComoduleCat.inducedFunctor.{u, v, w, max u v w y} p.toCoalgHom).rightAcyclic
      ((tensorLeftFunctor ((corestrict p.toCoalgHom).obj X)).obj V) :=
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} k B
  (Functor.rightAcyclic_iff _ _).2 fun n ↦
    (Functor.map_isZero (tensorLeftFunctor X) ((Functor.rightAcyclic_iff _ V).1 hV n)).of_iso
      ((p.rightDerivedInducedTensorLeftIso X (n + 1)).app V).symm

end Field

end BialgHom
