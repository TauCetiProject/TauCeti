/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.HopfModuleCat.Monoidal
public import TauCeti.Algebra.Category.HopfModuleCat.RestrictScalars.Basic
public import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Restriction of scalars along a map of bialgebras is monoidal

Let `k` be a field and `g : H → H'` a map of `k`-bialgebras. Since `g` preserves the coproduct and
the counit, restriction of scalars along `g` is a monoidal functor from the `H'`-modules to the
`H`-modules, for the tensor product over `k`. Its comparison maps are the identity on the underlying
vector spaces.

## Main definitions

* `TauCeti.HopfModuleCat.restrictScalarsMonoidal`: the monoidal structure.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, §III.5, for the
  tensor product of modules over a bialgebra.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti

open BialgebraModule

universe u v v'

namespace HopfModuleCat

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] {H' : Type v'} [Ring H']
  [Bialgebra k H'] (g : H →ₐc[k] H')

local notation "𝓕" => restrictScalars (g : H →ₐ[k] H')
local notation "𝓮" => restrictScalarsEquiv (g : H →ₐ[k] H')

/-- The comparison of tensor products, on the underlying vector spaces. -/
private def tensorComparison (M N : HopfModuleCat k H') :
    (((𝓕).obj M) ⊗ ((𝓕).obj N) : HopfModuleCat k H) ≃ₗ[k] ((𝓕).obj (M ⊗ N)) :=
  (tensorEquiv k H ((𝓕).obj M) ((𝓕).obj N)) ≪≫ₗ TensorProduct.congr (𝓮 M) (𝓮 N) ≪≫ₗ
    (tensorEquiv k H' M N).symm ≪≫ₗ (𝓮 (M ⊗ N)).symm

private theorem tensorComparison_apply (M N : HopfModuleCat k H')
    (x : (((𝓕).obj M) ⊗ ((𝓕).obj N) : HopfModuleCat k H)) :
    tensorComparison g M N x = (𝓮 (M ⊗ N)).symm ((tensorEquiv k H' M N).symm
      (TensorProduct.congr (𝓮 M) (𝓮 N) (tensorEquiv k H ((𝓕).obj M) ((𝓕).obj N) x))) := rfl

private theorem tensorEquiv_tensorComparison (M N : HopfModuleCat k H')
    (x : (((𝓕).obj M) ⊗ ((𝓕).obj N) : HopfModuleCat k H)) :
    tensorEquiv k H' M N (𝓮 (M ⊗ N) (tensorComparison g M N x)) =
      TensorProduct.congr (𝓮 M) (𝓮 N) (tensorEquiv k H ((𝓕).obj M) ((𝓕).obj N) x) := by
  rw [tensorComparison_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem tensorComparison_smul (M N : HopfModuleCat k H') (a : H)
    (x : (((𝓕).obj M) ⊗ ((𝓕).obj N) : HopfModuleCat k H)) :
    tensorComparison g M N (a • x) = a • tensorComparison g M N x := by
  apply (𝓮 (M ⊗ N)).injective
  apply (tensorEquiv k H' M N).injective
  rw [tensorEquiv_tensorComparison, restrictScalarsEquiv_smul, BialgHom.coe_toAlgHom]
  refine (congrArg _ (tensorEquiv_smul k H _ _ a x)).trans
    (Eq.trans ?_ (tensorEquiv_smul k H' M N (g a) _).symm)
  have hg (M : HopfModuleCat k H') (b : H) (m : (𝓕).obj M) :
      (𝓮 M).toLinearMap (b • m) = (g : H →ₗ[k] H') b • (𝓮 M).toLinearMap m := by
    rw [LinearEquiv.coe_toLinearMap, restrictScalarsEquiv_smul, BialgHom.coe_toAlgHom,
      BialgHom.coe_toLinearMap]
  have hc (y : (𝓕).obj M ⊗[k] (𝓕).obj N) : TensorProduct.congr (𝓮 M) (𝓮 N) y =
      TensorProduct.map (𝓮 M).toLinearMap (𝓮 N).toLinearMap y := by
    rw [← TensorProduct.toLinearMap_congr, LinearEquiv.coe_toLinearMap]
  rw [tensorAction_apply, tensorAction_apply, tensorEquiv_tensorComparison, hc, hc,
    ← CoalgHomClass.map_comp_comul_apply]
  exact map_tensorPairAction k (hg M) (hg N) _ _

/-- `tensorComparison` as an `H`-linear equivalence. -/
private def tensorLinearEquiv (M N : HopfModuleCat k H') :
    (((𝓕).obj M) ⊗ ((𝓕).obj N) : HopfModuleCat k H) ≃ₗ[H] ((𝓕).obj (M ⊗ N)) :=
  { tensorComparison g M N with map_smul' := tensorComparison_smul g M N }

private theorem tensorLinearEquiv_apply (M N : HopfModuleCat k H')
    (x : (((𝓕).obj M) ⊗ ((𝓕).obj N) : HopfModuleCat k H)) :
    tensorLinearEquiv g M N x = tensorComparison g M N x := rfl

/-- The comparison isomorphism `Res M ⊗ Res N ≅ Res (M ⊗ N)`. -/
private def tensorIso (M N : HopfModuleCat k H') :
    ((𝓕).obj M) ⊗ ((𝓕).obj N) ≅ ((𝓕).obj (M ⊗ N)) :=
  (tensorLinearEquiv g M N).toModuleIso

private theorem tensorIso_apply (M N : HopfModuleCat k H')
    (x : ((𝓕).obj M ⊗ (𝓕).obj N : HopfModuleCat k H)) :
    (tensorIso g M N).hom.hom x = tensorComparison g M N x := by
  have h := congrArg (fun f => f.hom x) (LinearEquiv.toModuleIso_hom (tensorLinearEquiv g M N))
  exact h.trans (tensorLinearEquiv_apply g M N x)

private theorem tensorIso_tmul (M N : HopfModuleCat k H') (m : ((𝓕).obj M))
    (n : ((𝓕).obj N)) :
    𝓮 (M ⊗ N) ((tensorIso g M N).hom.hom (tmul k H m n)) = tmul k H' (𝓮 M m) (𝓮 N n) := by
  apply (tensorEquiv k H' M N).injective
  refine (congrArg (fun z => tensorEquiv k H' M N (𝓮 (M ⊗ N) z))
    (tensorIso_apply g M N (tmul k H m n))).trans ?_
  refine (tensorEquiv_tensorComparison g M N _).trans ?_
  rw [tensorEquiv_tmul, tensorEquiv_tmul, TensorProduct.congr_tmul]

/-- The comparison of trivial modules, on the underlying vector spaces. -/
private def unitComparison :
    (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H) ≃ₗ[k]
      ((𝓕).obj (𝟙_ (HopfModuleCat k H'))) :=
  (trivialEquiv k H) ≪≫ₗ (trivialEquiv k H').symm ≪≫ₗ (𝓮 (𝟙_ (HopfModuleCat k H'))).symm

private theorem unitComparison_apply (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    unitComparison g y =
      (𝓮 (𝟙_ (HopfModuleCat k H'))).symm ((trivialEquiv k H').symm (trivialEquiv k H y)) := rfl

private theorem trivialEquiv_unitComparison
    (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    trivialEquiv k H' (𝓮 (𝟙_ (HopfModuleCat k H')) (unitComparison g y)) =
      trivialEquiv k H y := by
  rw [unitComparison_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem unitComparison_smul (a : H)
    (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    unitComparison g (a • y) = a • unitComparison g y := by
  apply (𝓮 (𝟙_ (HopfModuleCat k H'))).injective
  apply (trivialEquiv k H').injective
  rw [trivialEquiv_unitComparison, restrictScalarsEquiv_smul, BialgHom.coe_toAlgHom]
  refine (trivialEquiv_smul k H a y).trans (Eq.trans ?_ (trivialEquiv_smul k H' (g a) _).symm)
  rw [trivialEquiv_unitComparison, CoalgHomClass.counit_comp_apply]

/-- `unitComparison` as an `H`-linear equivalence. -/
private def unitLinearEquiv :
    (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H) ≃ₗ[H] ((𝓕).obj (𝟙_ (HopfModuleCat k H'))) :=
  { unitComparison g with map_smul' := unitComparison_smul g }

private theorem unitLinearEquiv_apply
    (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    unitLinearEquiv g y = unitComparison g y := rfl

/-- The comparison isomorphism `𝟙 ≅ Res 𝟙`. -/
private def unitIso : 𝟙_ (HopfModuleCat k H) ≅ ((𝓕).obj (𝟙_ (HopfModuleCat k H'))) :=
  (unitLinearEquiv g).toModuleIso

private theorem trivialEquiv_unitIso
    (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    trivialEquiv k H' (𝓮 (𝟙_ (HopfModuleCat k H')) ((unitIso g).hom.hom y)) =
      trivialEquiv k H y := by
  have h := congrArg (fun f => f.hom y) (LinearEquiv.toModuleIso_hom (unitLinearEquiv g))
  exact (congrArg (fun z => trivialEquiv k H' (𝓮 (𝟙_ (HopfModuleCat k H')) z))
    (h.trans (unitLinearEquiv_apply g y))).trans (trivialEquiv_unitComparison g y)

/-- **Restriction of scalars along a map of bialgebras is a monoidal functor.** -/
@[no_expose]
instance restrictScalarsMonoidal : (restrictScalars (g : H →ₐ[k] H')).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso g
      μIso := tensorIso g
      μIso_hom_natural_left := fun {M N} f P => by
        ext m n
        apply (𝓮 (N ⊗ P)).injective
        simp only [hom_comp, LinearMap.comp_apply, whiskerRight_tmul, tensorIso_tmul,
          restrictScalarsEquiv_map]
      μIso_hom_natural_right := fun {M N} P f => by
        ext m n
        apply (𝓮 (P ⊗ N)).injective
        simp only [hom_comp, LinearMap.comp_apply, whiskerLeft_tmul, tensorIso_tmul,
          restrictScalarsEquiv_map]
      associativity := fun M N P => by
        refine tensor_ext fun x p => ?_
        apply (𝓮 (M ⊗ N ⊗ P)).injective
        simp only [hom_comp, LinearMap.comp_apply]
        induction x using Tensor.inductionOn with
        | hadd x y hx hy => simp only [add_tmul, map_add, hx, hy]
        | htmul m n =>
          -- The right-hand side, whose inner pure tensor is not syntactically of the form to which
          -- `whiskerLeft_tmul` applies.
          have h : 𝓮 (M ⊗ N ⊗ P) ((tensorIso g M (N ⊗ P)).hom.hom
              (((𝓕).obj M ◁ (tensorIso g N P).hom).hom (tmul k H m (tmul k H n p)))) =
                tmul k H' (𝓮 M m) (tmul k H' (𝓮 N n) (𝓮 P p)) :=
            (congrArg (fun z => 𝓮 (M ⊗ N ⊗ P) ((tensorIso g M (N ⊗ P)).hom.hom z))
              (whiskerLeft_tmul (tensorIso g N P).hom m (tmul k H n p))).trans <|
            (tensorIso_tmul g M (N ⊗ P) m _).trans <|
            congrArg (fun z : Tensor k H' N P => tmul k H' (𝓮 M m) z) (tensorIso_tmul g N P n p)
          simp only [whiskerRight_tmul, tensorIso_tmul, restrictScalarsEquiv_map,
            associator_hom_tmul]
          exact h.symm
      left_unitality := fun M => by
        ext x m
        apply (𝓮 M).injective
        simp only [hom_comp, LinearMap.comp_apply, whiskerRight_tmul, tensorIso_tmul,
          restrictScalarsEquiv_map, leftUnitor_hom_tmul, trivialEquiv_unitIso, map_smul]
      right_unitality := fun M => by
        ext m x
        apply (𝓮 M).injective
        simp only [hom_comp, LinearMap.comp_apply, whiskerLeft_tmul, tensorIso_tmul,
          restrictScalarsEquiv_map, rightUnitor_hom_tmul, trivialEquiv_unitIso, map_smul] }

/-- The comparison of tensor products is the identity on pure tensors. -/
@[simp]
theorem restrictScalarsEquiv_μ_tmul (M N : HopfModuleCat k H') (m : (𝓕).obj M)
    (n : (𝓕).obj N) :
    𝓮 (M ⊗ N) ((Functor.LaxMonoidal.μ 𝓕 M N).hom (tmul k H m n)) =
      tmul k H' (𝓮 M m) (𝓮 N n) :=
  tensorIso_tmul g M N m n

/-- The inverse of the comparison of tensor products is the identity on pure tensors. -/
@[simp]
theorem δ_restrictScalarsEquiv_symm_tmul (M N : HopfModuleCat k H') (m : M) (n : N) :
    (Functor.OplaxMonoidal.δ 𝓕 M N).hom ((𝓮 (M ⊗ N)).symm (tmul k H' m n)) =
      tmul k H ((𝓮 M).symm m) ((𝓮 N).symm n) := by
  have h : (𝓮 (M ⊗ N)).symm (tmul k H' m n) =
      (Functor.LaxMonoidal.μ 𝓕 M N).hom (tmul k H ((𝓮 M).symm m) ((𝓮 N).symm n)) := by
    rw [LinearEquiv.symm_apply_eq, restrictScalarsEquiv_μ_tmul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  rw [h, ← LinearMap.comp_apply, ← hom_comp, Functor.Monoidal.μ_δ, hom_id, LinearMap.id_apply]

/-- The comparison of unit objects is the identity of `k`. -/
@[simp]
theorem trivialEquiv_restrictScalarsEquiv_ε
    (y : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    trivialEquiv k H' (𝓮 (𝟙_ (HopfModuleCat k H'))
      ((Functor.LaxMonoidal.ε 𝓕).hom y)) = trivialEquiv k H y :=
  trivialEquiv_unitIso g y

/-- The inverse of the comparison of unit objects is the identity of `k`. -/
@[simp]
theorem trivialEquiv_restrictScalars_η (y : (𝓕).obj (𝟙_ (HopfModuleCat k H'))) :
    trivialEquiv k H ((Functor.OplaxMonoidal.η 𝓕).hom y) =
      trivialEquiv k H' (𝓮 (𝟙_ (HopfModuleCat k H')) y) := by
  rw [← trivialEquiv_restrictScalarsEquiv_ε g, ← LinearMap.comp_apply, ← hom_comp,
    Functor.Monoidal.η_ε, hom_id, LinearMap.id_apply]

end HopfModuleCat

end TauCeti
