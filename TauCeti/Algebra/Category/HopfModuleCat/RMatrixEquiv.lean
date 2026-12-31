/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Algebra.Category.HopfModuleCat.Braided

import TauCeti.CategoryTheory.Monoidal.Ext
import TauCeti.CategoryTheory.Monoidal.Subcategory.Braided
import TauCeti.CategoryTheory.Monoidal.Subcategory.Top

/-!
# Braidings on modules over a bialgebra are R-matrices

Let `H` be a bialgebra over a field `k`. An R-matrix `R = Σ aᵢ ⊗ bᵢ` of `H` defines a braiding
`m ⊗ n ↦ Σ bᵢ • n ⊗ aᵢ • m` on the monoidal category of all `H`-modules
(`TauCeti.HopfModuleCat.braidedCategory`). This file shows that, if `H` is small in the universe of
`k`, every braiding arises in this way from exactly one R-matrix.

The objects of `HopfModuleCat k H` are modules in the universe of `k`, so the smallness assumption
says that this category contains a copy of the regular module `H`. It holds automatically if `H` is
finite-dimensional or lies in the same universe as `k`.

Given a braiding `β`, the R-matrix is the flip of `β (1 ⊗ 1)`, computed on the regular module `H`.
Every pure tensor `m ⊗ n` is the image of `1 ⊗ 1` under the maps `h ↦ h • m` and `h ↦ h • n`, so
naturality determines `β` on all modules. The axioms of an R-matrix are then read off on tensor
powers of the regular module: `H`-linearity of `β` gives `Δᵒᵖ(h) R = R Δ(h)`, and the hexagon
identities give the formulas for `(id ⊗ Δ) R` and `(Δ ⊗ id) R`.

The argument uses only modules built from the regular module. It is therefore carried out for a full
monoidal subcategory, given by a property `P` of modules, that contains a copy of the regular
module. For `H` small in the universe of `k`, the category of all modules is the case where `P`
always holds. The finite-dimensional modules over a finite-dimensional `H` are treated in
`TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.RMatrixEquiv`. For
infinite-dimensional `H` the finite-dimensional modules do not contain the regular module, so the
argument does not apply to them.

## Main definitions

* `TauCeti.HopfModuleCat.rMatrixEquivBraidedCategoryFullSubcategory`: R-matrices of `H` are
  equivalent to braidings on a full monoidal subcategory of modules that contains the regular
  module.
* `TauCeti.HopfModuleCat.rMatrixEquivBraidedCategory`: for `H` small in the universe of `k`,
  R-matrices of `H` are equivalent to braidings on the category of all `H`-modules.

## Main statements

* `TauCeti.HopfModuleCat.tensorEquiv_fullSubcategory_braiding_eq_flipCoord`: naturality determines a
  braiding on a full monoidal subcategory by its value at `1 ⊗ 1` on the regular module.
* `TauCeti.HopfModuleCat.rMatrixEquivBraidedCategoryFullSubcategory_symm_R`,
  `TauCeti.HopfModuleCat.tensorEquiv_fullSubcategory_braiding_eq_rMatrix`: on a full monoidal
  subcategory that contains the regular module, the R-matrix of a braiding `β` is the flip of
  `β (1 ⊗ 1)`, and `β` is the flip after the action of its R-matrix.
* `TauCeti.HopfModuleCat.rMatrixEquivBraidedCategory_symm_R`: for `H` small in the universe of `k`,
  the R-matrix of a braiding `β` on all modules is the flip of `β (1 ⊗ 1)`.
* `TauCeti.HopfModuleCat.tensorEquiv_braiding_eq_rMatrix`: for `H` small in the universe of `k`,
  every braiding on all modules is the flip after the action of its R-matrix.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995,
  Proposition XIII.1.4.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 8.3.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.HopfModuleCat

open BialgebraModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

section FullSubcategory

variable {P : ObjectProperty (HopfModuleCat k H)} [P.IsMonoidal]

/-! The lemmas `ObjectProperty.tensorHom_def`, `HopfModuleCat.tensorHom_hom` and so on rewrite an
identity of morphisms of `P.FullSubcategory` as an identity of composites of `H`-linear maps. In the
proofs below, `LinearMap.congr_fun` then evaluates it at an element. This step uses that, by
definition, the module underlying `M ⊗ N` is `Tensor k H M.obj N.obj`
(`HopfModuleCat.tensorObj_def`) and a composite is applied one map at a time. -/

/-- A braiding on a full monoidal subcategory of modules containing a copy `A` of the regular module
is determined by its value at `1 ⊗ 1`: on all objects of the subcategory it is the flip after the
action of the element `flipCoord k e (β (1 ⊗ 1))` of `H ⊗[k] H`. -/
theorem tensorEquiv_fullSubcategory_braiding_eq_flipCoord {A : P.FullSubcategory}
    (e : H ≃ₗ[H] A.obj) (B : BraidedCategory P.FullSubcategory) (M N : P.FullSubcategory)
    (x : Tensor k H M.obj N.obj) :
    tensorEquiv k H N.obj M.obj ((B.braiding M N).hom.hom.hom x) =
      TensorProduct.comm k M.obj N.obj (tensorPairAction k M.obj N.obj
        (flipCoord k e ((B.braiding A A).hom.hom.hom (tmul k H (e 1) (e 1))))
        (tensorEquiv k H M.obj N.obj x)) := by
  induction x using Tensor.inductionOn with
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | htmul m n =>
    let f : A ⟶ M := ObjectProperty.homMk
      (ModuleCat.ofHom (LinearMap.toSpanSingleton H M.obj m ∘ₗ e.symm.toLinearMap))
    let g : A ⟶ N := ObjectProperty.homMk
      (ModuleCat.ofHom (LinearMap.toSpanSingleton H N.obj n ∘ₗ e.symm.toLinearMap))
    have hf : f.hom.hom (e 1) = m := by simp [f]
    have hg : g.hom.hom (e 1) = n := by simp [g]
    -- Naturality of the braiding along `f ⊗ g`, evaluated at `e 1 ⊗ e 1`.
    have h := congrArg (fun φ => φ.hom.hom) (B.braiding_naturality f g)
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.tensorHom_def,
      ObjectProperty.homMk_hom, HopfModuleCat.hom_comp, tensorHom_hom] at h
    have key : (B.braiding M N).hom.hom.hom (tensorMap k H f.hom.hom g.hom.hom
          (tmul k H (e 1) (e 1))) =
        tensorMap k H g.hom.hom f.hom.hom ((B.braiding A A).hom.hom.hom (tmul k H (e 1) (e 1))) :=
      LinearMap.congr_fun h _
    rw [tensorMap_tmul, hf, hg] at key
    rw [key, tensorEquiv_tensorMap_eq_flipCoord e, hf, hg, tensorEquiv_tmul]

/-- The forward hexagon identity of a braiding on a full monoidal subcategory of modules, on
elements. -/
private theorem hexagon_forward_apply (B : BraidedCategory P.FullSubcategory)
    (L M N : P.FullSubcategory) (x : Tensor k H (Tensor k H L.obj M.obj) N.obj) :
    assoc k H M.obj N.obj L.obj ((B.braiding L (M ⊗ N)).hom.hom.hom
        (assoc k H L.obj M.obj N.obj x)) =
      tensorMap k H LinearMap.id (B.braiding L N).hom.hom.hom
        (assoc k H M.obj L.obj N.obj
          (tensorMap k H (B.braiding L M).hom.hom.hom LinearMap.id x)) := by
  have h := congrArg (fun φ => φ.hom.hom) (B.hexagon_forward L M N)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.associator_def,
    ObjectProperty.isoMk_hom, ObjectProperty.whiskerLeft_def, ObjectProperty.whiskerRight_def,
    ObjectProperty.homMk_hom, HopfModuleCat.hom_comp, associator_hom_hom, whiskerLeft_hom,
    whiskerRight_hom] at h
  exact LinearMap.congr_fun h x

/-- The reverse hexagon identity of a braiding on a full monoidal subcategory of modules, on
elements. -/
private theorem hexagon_reverse_apply (B : BraidedCategory P.FullSubcategory)
    (L M N : P.FullSubcategory) (x : Tensor k H L.obj (Tensor k H M.obj N.obj)) :
    (assoc k H N.obj L.obj M.obj).symm ((B.braiding (L ⊗ M) N).hom.hom.hom
        ((assoc k H L.obj M.obj N.obj).symm x)) =
      tensorMap k H (B.braiding L N).hom.hom.hom LinearMap.id
        ((assoc k H L.obj N.obj M.obj).symm
          (tensorMap k H LinearMap.id (B.braiding M N).hom.hom.hom x)) := by
  have h := congrArg (fun φ => φ.hom.hom) (B.hexagon_reverse L M N)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.associator_def,
    ObjectProperty.isoMk_inv, ObjectProperty.whiskerLeft_def, ObjectProperty.whiskerRight_def,
    ObjectProperty.homMk_hom, HopfModuleCat.hom_comp, associator_inv_hom, whiskerLeft_hom,
    whiskerRight_hom] at h
  exact LinearMap.congr_fun h x

/-- The R-matrix of a braiding `β` on a full monoidal subcategory of modules containing a copy `A`
of the regular module: the flip of `β (1 ⊗ 1)`. -/
private def rMatrixOfFullSubcategory {A : P.FullSubcategory} (e : H ≃ₗ[H] A.obj)
    (B : BraidedCategory P.FullSubcategory) : RMatrix k H :=
  -- The braiding on `A ⊗ A` as an `H`-linear equivalence, with underlying map `β`.
  let c : Tensor k H A.obj A.obj ≃ₗ[H] Tensor k H A.obj A.obj :=
    (P.ι.mapIso (B.braiding A A)).toLinearEquiv
  have hc : c.toLinearMap = (B.braiding A A).hom.hom.hom := by
    rw [Iso.toLinearMap_toLinearEquiv, Functor.mapIso_hom, ObjectProperty.ι_map]
  .ofFlip e (flipCoord k e ((B.braiding A A).hom.hom.hom (tmul k H (e 1) (e 1)))) c
    (B.braiding A (A ⊗ A)).hom.hom.hom (B.braiding (A ⊗ A) A).hom.hom.hom
    (fun x => by
      rw [← LinearEquiv.coe_toLinearMap c, hc,
        tensorEquiv_fullSubcategory_braiding_eq_flipCoord e B A A])
    (tensorEquiv_fullSubcategory_braiding_eq_flipCoord e B A (A ⊗ A))
    (tensorEquiv_fullSubcategory_braiding_eq_flipCoord e B (A ⊗ A) A)
    (fun x => by rw [hc]; exact hexagon_forward_apply B A A A x)
    (fun x => by rw [hc]; exact hexagon_reverse_apply B A A A x)

/-- The underlying element of `rMatrixOfFullSubcategory e B` is the flip of `β (1 ⊗ 1)`. -/
private theorem rMatrixOfFullSubcategory_R {A : P.FullSubcategory} (e : H ≃ₗ[H] A.obj)
    (B : BraidedCategory P.FullSubcategory) :
    ((rMatrixOfFullSubcategory e B).R : H ⊗[k] H) =
      flipCoord k e ((B.braiding A A).hom.hom.hom (tmul k H (e 1) (e 1))) :=
  RMatrix.ofFlip_R ..

/-- R-matrices of a bialgebra `H` are equivalent to braidings on a full monoidal subcategory of
modules that contains a copy `A` of the regular module. An R-matrix `Σ aᵢ ⊗ bᵢ` corresponds to the
braiding `m ⊗ n ↦ Σ bᵢ • n ⊗ aᵢ • m`, and a braiding `β` to the flip of `β (1 ⊗ 1)`. -/
def rMatrixEquivBraidedCategoryFullSubcategory {A : P.FullSubcategory} (e : H ≃ₗ[H] A.obj) :
    RMatrix k H ≃ BraidedCategory P.FullSubcategory where
  toFun r :=
    letI := braidedCategory r
    P.fullBraidedSubcategory
  invFun := rMatrixOfFullSubcategory e
  left_inv r := by
    ext
    rw [rMatrixOfFullSubcategory_R, flipCoord_eq_iff, ← tensorEquiv_tmul k H,
      ObjectProperty.fullBraidedSubcategory_braiding_hom_hom, tensorEquiv_braiding_hom]
  right_inv B := by
    refine BraidedCategory.ext fun M N => ObjectProperty.hom_ext _ <| hom_ext <|
      LinearMap.ext fun x => (tensorEquiv k H N.obj M.obj).injective ?_
    rw [ObjectProperty.fullBraidedSubcategory_braiding_hom_hom, tensorEquiv_braiding_hom,
      tensorEquiv_fullSubcategory_braiding_eq_flipCoord e B, ← rMatrixOfFullSubcategory_R]

/-- The braiding of an R-matrix `r` under `rMatrixEquivBraidedCategoryFullSubcategory` is the
restriction of `braidedCategory r`. -/
@[simp]
theorem rMatrixEquivBraidedCategoryFullSubcategory_apply {A : P.FullSubcategory} (e : H ≃ₗ[H] A.obj)
    (r : RMatrix k H) :
    rMatrixEquivBraidedCategoryFullSubcategory e r =
      letI := braidedCategory r
      P.fullBraidedSubcategory := (rfl)

/-- The R-matrix of a braiding `β` on a full monoidal subcategory of modules is the flip of
`β (1 ⊗ 1)`, computed on any copy `A'` of the regular module in the subcategory. -/
theorem rMatrixEquivBraidedCategoryFullSubcategory_symm_R {A A' : P.FullSubcategory}
    (e : H ≃ₗ[H] A.obj) (B : BraidedCategory P.FullSubcategory) (e' : H ≃ₗ[H] A'.obj) :
    (((rMatrixEquivBraidedCategoryFullSubcategory e).symm B).R : H ⊗[k] H) =
      flipCoord k e' ((B.braiding A' A').hom.hom.hom (tmul k H (e' 1) (e' 1))) := by
  refine (rMatrixOfFullSubcategory_R e B).trans ?_
  rw [eq_comm, flipCoord_eq_iff, tensorEquiv_fullSubcategory_braiding_eq_flipCoord e B,
    tensorEquiv_tmul]

/-- Every braiding on a full monoidal subcategory of modules that contains a copy of the regular
module is the flip after the action of its R-matrix. -/
theorem tensorEquiv_fullSubcategory_braiding_eq_rMatrix {A : P.FullSubcategory}
    (e : H ≃ₗ[H] A.obj) (B : BraidedCategory P.FullSubcategory) (M N : P.FullSubcategory)
    (x : Tensor k H M.obj N.obj) :
    tensorEquiv k H N.obj M.obj ((B.braiding M N).hom.hom.hom x) =
      TensorProduct.comm k M.obj N.obj (tensorPairAction k M.obj N.obj
        (((rMatrixEquivBraidedCategoryFullSubcategory e).symm B).R : H ⊗[k] H)
        (tensorEquiv k H M.obj N.obj x)) := by
  rw [rMatrixEquivBraidedCategoryFullSubcategory_symm_R e B e,
    tensorEquiv_fullSubcategory_braiding_eq_flipCoord e]

end FullSubcategory

/-! ### All modules -/

section All

variable [Small.{u} H]

variable (k H) in
/-- For a bialgebra `H` that is small in the universe of `k`, R-matrices of `H` are equivalent to
braidings on the category of all `H`-modules. The R-matrix `r` corresponds to `braidedCategory r`,
and a braiding `β` to the flip of `β (1 ⊗ 1)`, computed on a copy of the regular module. -/
def rMatrixEquivBraidedCategory : RMatrix k H ≃ BraidedCategory (HopfModuleCat k H) :=
  -- A copy of the regular module, as an object of the full subcategory of all modules.
  let A : (⊤ : ObjectProperty (HopfModuleCat k H)).FullSubcategory :=
    ⟨of (Shrink.{u} H), trivial⟩
  let E := rMatrixEquivBraidedCategoryFullSubcategory (A := A) (Shrink.linearEquiv H H).symm
  -- `fullBraidedSubcategory ⊤` is the restriction of the given braiding, found as an instance.
  { toFun := braidedCategory
    invFun _ := E.symm (ObjectProperty.fullBraidedSubcategory ⊤)
    left_inv := E.symm_apply_apply
    right_inv B := BraidedCategory.ext fun M N => by
      have h := congrArg (fun B' => (B'.braiding ⟨M, trivial⟩ ⟨N, trivial⟩).hom.hom)
        (E.apply_symm_apply (ObjectProperty.fullBraidedSubcategory ⊤))
      rwa [rMatrixEquivBraidedCategoryFullSubcategory_apply,
        ObjectProperty.fullBraidedSubcategory_braiding_hom_hom,
        ObjectProperty.fullBraidedSubcategory_braiding_hom_hom] at h }

/-- The braiding of an R-matrix `r` under `rMatrixEquivBraidedCategory` is `braidedCategory r`. -/
@[simp]
theorem rMatrixEquivBraidedCategory_apply (r : RMatrix k H) :
    rMatrixEquivBraidedCategory k H r = braidedCategory r := (rfl)

/-- For `H` small in the universe of `k`, the R-matrix of a braiding `β` on all modules is the flip
of `β (1 ⊗ 1)`, computed on any copy of the regular module. -/
theorem rMatrixEquivBraidedCategory_symm_R (B : BraidedCategory (HopfModuleCat k H))
    {A : HopfModuleCat k H} (e : H ≃ₗ[H] A) :
    (((rMatrixEquivBraidedCategory k H).symm B).R : H ⊗[k] H) =
      flipCoord k e ((B.braiding A A).hom.hom (tmul k H (e 1) (e 1))) := by
  obtain ⟨r, rfl⟩ := (rMatrixEquivBraidedCategory k H).surjective B
  rw [Equiv.symm_apply_apply, rMatrixEquivBraidedCategory_apply, eq_comm, flipCoord_eq_iff,
    ← tensorEquiv_tmul k H, tensorEquiv_braiding_hom]

/-- For `H` small in the universe of `k`, every braiding on the category of all modules is the flip
after the action of its R-matrix. -/
theorem tensorEquiv_braiding_eq_rMatrix (B : BraidedCategory (HopfModuleCat k H))
    (M N : HopfModuleCat k H) (x : Tensor k H M N) :
    tensorEquiv k H N M ((B.braiding M N).hom.hom x) =
      TensorProduct.comm k M N (tensorPairAction k M N
        (((rMatrixEquivBraidedCategory k H).symm B).R : H ⊗[k] H) (tensorEquiv k H M N x)) := by
  obtain ⟨r, rfl⟩ := (rMatrixEquivBraidedCategory k H).surjective B
  rw [Equiv.symm_apply_apply, rMatrixEquivBraidedCategory_apply, tensorEquiv_braiding_hom]

end All

end TauCeti.HopfModuleCat
