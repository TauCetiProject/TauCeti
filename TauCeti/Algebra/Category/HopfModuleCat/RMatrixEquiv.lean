/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Algebra.Category.HopfModuleCat.Braided

import TauCeti.CategoryTheory.Monoidal.Ext
import TauCeti.CategoryTheory.Monoidal.Subcategory.Top

/-!
# Braidings on modules over a bialgebra are R-matrices

Let `H` be a bialgebra over a field `k`. An R-matrix `R = Σ aᵢ ⊗ bᵢ` of `H` defines a braiding
`m ⊗ n ↦ Σ bᵢ • n ⊗ aᵢ • m` on the monoidal category of all `H`-modules
(`TauCeti.HopfModuleCat.braidedCategory`). This file shows that every braiding arises in this way
from exactly one R-matrix.

Given a braiding `β`, the R-matrix is the flip of `β (1 ⊗ 1)`, computed on the regular module `H`.
Every pure tensor `m ⊗ n` is the image of `1 ⊗ 1` under the maps `h ↦ h • m` and `h ↦ h • n`, so
naturality determines `β` on all modules. The axioms of an R-matrix are then read off on tensor
powers of the regular module: `H`-linearity of `β` gives `Δᵒᵖ(h) R = R Δ(h)`, and the hexagon
identities give the formulas for `(id ⊗ Δ) R` and `(Δ ⊗ id) R`.

The argument uses only modules built from the regular module. It is therefore carried out for a full
monoidal subcategory, given by a property `P` of modules, that contains a copy of the regular
module. The category of all modules is the case where `P` always holds, and the finite-dimensional
modules over a finite-dimensional `H` are treated in
`TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.RMatrixEquiv`. For
infinite-dimensional `H` the finite-dimensional modules do not contain the regular module, so the
argument does not apply to them.

## Main definitions

* `TauCeti.HopfModuleCat.rMatrixEquivFullSubcategory`: R-matrices of `H` are equivalent to braidings
  on a full monoidal subcategory of modules that contains the regular module.
* `TauCeti.HopfModuleCat.rMatrixEquivBraidedCategory`: R-matrices of `H` are equivalent to braidings
  on the category of all `H`-modules.

## Main statements

* `TauCeti.HopfModuleCat.tensorEquiv_braiding_eq_flipCoord`: naturality determines a braiding by its
  value at `1 ⊗ 1` on the regular module.
* `TauCeti.HopfModuleCat.rMatrixEquivBraidedCategory_symm_R`: the R-matrix of a braiding `β` is the
  flip of `β (1 ⊗ 1)`.
* `TauCeti.HopfModuleCat.tensorEquiv_braiding_eq_rMatrix`: every braiding on all modules is the flip
  after the action of its R-matrix.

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

/-- A braiding on a full monoidal subcategory of modules containing a copy `A` of the regular module
is determined by its value at `1 ⊗ 1`: on all modules it is the flip after the action of the element
`flipCoord e (β (1 ⊗ 1))` of `H ⊗[k] H`. -/
theorem tensorEquiv_braiding_eq_flipCoord {A : P.FullSubcategory} (e : H ≃ₗ[H] A.obj)
    (B : BraidedCategory P.FullSubcategory) (M N : P.FullSubcategory) (x : Tensor k H M.obj N.obj) :
    tensorEquiv k H N.obj M.obj ((B.braiding M N).hom.hom.hom x) =
      TensorProduct.comm k M.obj N.obj (tensorPairAction k M.obj N.obj
        (flipCoord e ((B.braiding A A).hom.hom.hom (tmul k H (e 1) (e 1))))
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
    have key : (B.braiding M N).hom.hom.hom (tensorMap k H f.hom.hom g.hom.hom
          (tmul k H (e 1) (e 1))) =
        tensorMap k H g.hom.hom f.hom.hom ((B.braiding A A).hom.hom.hom (tmul k H (e 1) (e 1))) :=
      LinearMap.congr_fun (congrArg (fun φ => φ.hom.hom) (B.braiding_naturality f g)) _
    rw [tensorMap_tmul, hf, hg] at key
    rw [key, tensorEquiv_tensorMap_eq_flipCoord e, hf, hg, tensorEquiv_tmul]

/-- The R-matrix of a braiding `β` on a full monoidal subcategory of modules containing a copy `A`
of the regular module: the flip of `β (1 ⊗ 1)`. -/
private def rMatrixOfFullSubcategory {A : P.FullSubcategory} (e : H ≃ₗ[H] A.obj)
    (B : BraidedCategory P.FullSubcategory) : RMatrix k H :=
  .ofFlip e (flipCoord e ((B.braiding A A).hom.hom.hom (tmul k H (e 1) (e 1))))
    ((P.ι.mapIso (B.braiding A A)).toLinearEquiv)
    (B.braiding A (A ⊗ A)).hom.hom.hom (B.braiding (A ⊗ A) A).hom.hom.hom
    (tensorEquiv_braiding_eq_flipCoord e B A A)
    (tensorEquiv_braiding_eq_flipCoord e B A (A ⊗ A))
    (tensorEquiv_braiding_eq_flipCoord e B (A ⊗ A) A)
    (LinearMap.congr_fun (congrArg (fun φ => φ.hom.hom) (B.hexagon_forward A A A)))
    (LinearMap.congr_fun (congrArg (fun φ => φ.hom.hom) (B.hexagon_reverse A A A)))

/-- The underlying element of `rMatrixOfFullSubcategory e B` is the flip of `β (1 ⊗ 1)`. -/
private theorem rMatrixOfFullSubcategory_R {A : P.FullSubcategory} (e : H ≃ₗ[H] A.obj)
    (B : BraidedCategory P.FullSubcategory) :
    ((rMatrixOfFullSubcategory e B).R : H ⊗[k] H) =
      flipCoord e ((B.braiding A A).hom.hom.hom (tmul k H (e 1) (e 1))) :=
  RMatrix.ofFlip_R ..

/-- R-matrices of a bialgebra `H` are equivalent to braidings on a full monoidal subcategory of
modules that contains a copy `A` of the regular module. An R-matrix `Σ aᵢ ⊗ bᵢ` corresponds to the
braiding `m ⊗ n ↦ Σ bᵢ • n ⊗ aᵢ • m`, and a braiding `β` to the flip of `β (1 ⊗ 1)`. -/
def rMatrixEquivFullSubcategory {A : P.FullSubcategory} (e : H ≃ₗ[H] A.obj) :
    RMatrix k H ≃ BraidedCategory P.FullSubcategory where
  toFun r :=
    letI := braidedCategory r
    P.fullBraidedSubcategory
  invFun := rMatrixOfFullSubcategory e
  left_inv r := by
    ext
    rw [rMatrixOfFullSubcategory_R, flipCoord_eq_iff, ← tensorEquiv_tmul k H]
    exact tensorEquiv_braiding_hom r _
  right_inv B := by
    refine BraidedCategory.ext fun M N => ObjectProperty.hom_ext _ <| hom_ext <|
      LinearMap.ext fun x => (tensorEquiv k H N.obj M.obj).injective ?_
    refine (tensorEquiv_braiding_hom _ x).trans ?_
    rw [tensorEquiv_braiding_eq_flipCoord e B, ← rMatrixOfFullSubcategory_R]

/-- The braiding of an R-matrix `r` under `rMatrixEquivFullSubcategory` is the restriction of
`braidedCategory r`. -/
@[simp]
theorem rMatrixEquivFullSubcategory_apply {A : P.FullSubcategory} (e : H ≃ₗ[H] A.obj)
    (r : RMatrix k H) :
    rMatrixEquivFullSubcategory e r =
      letI := braidedCategory r
      P.fullBraidedSubcategory := (rfl)

/-- The R-matrix of a braiding `β` on a full monoidal subcategory of modules is the flip of
`β (1 ⊗ 1)`. -/
@[simp]
theorem rMatrixEquivFullSubcategory_symm_R {A : P.FullSubcategory} (e : H ≃ₗ[H] A.obj)
    (B : BraidedCategory P.FullSubcategory) :
    (((rMatrixEquivFullSubcategory e).symm B).R : H ⊗[k] H) =
      flipCoord e ((B.braiding A A).hom.hom.hom (tmul k H (e 1) (e 1))) :=
  rMatrixOfFullSubcategory_R e B

end FullSubcategory

/-! ### All modules -/

section All

variable [Small.{u} H]

variable (k H) in
/-- R-matrices of a bialgebra `H` are equivalent to braidings on the category of all `H`-modules.
The R-matrix `r` corresponds to `braidedCategory r`, and a braiding `β` to the flip of
`β (1 ⊗ 1)`, computed on the regular module. -/
def rMatrixEquivBraidedCategory : RMatrix k H ≃ BraidedCategory (HopfModuleCat k H) :=
  -- A copy of the regular module, as an object of the full subcategory of all modules.
  let A : (⊤ : ObjectProperty (HopfModuleCat k H)).FullSubcategory :=
    ⟨of (Shrink.{u} H), trivial⟩
  let E := rMatrixEquivFullSubcategory (A := A) (Shrink.linearEquiv H H).symm
  -- `fullBraidedSubcategory ⊤` is the restriction of the given braiding, found as an instance.
  { toFun := braidedCategory
    invFun _ := E.symm (ObjectProperty.fullBraidedSubcategory ⊤)
    left_inv := E.symm_apply_apply
    right_inv _ := BraidedCategory.ext fun M N =>
      congrArg (fun B' => (B'.braiding ⟨M, trivial⟩ ⟨N, trivial⟩).hom.hom)
        (E.apply_symm_apply (ObjectProperty.fullBraidedSubcategory ⊤)) }

/-- The braiding of an R-matrix `r` under `rMatrixEquivBraidedCategory` is `braidedCategory r`. -/
@[simp]
theorem rMatrixEquivBraidedCategory_apply (r : RMatrix k H) :
    rMatrixEquivBraidedCategory k H r = braidedCategory r := (rfl)

/-- The R-matrix of a braiding `β` on all modules is the flip of `β (1 ⊗ 1)`, computed on any copy
of the regular module. -/
theorem rMatrixEquivBraidedCategory_symm_R (B : BraidedCategory (HopfModuleCat k H))
    {A : HopfModuleCat k H} (e : H ≃ₗ[H] A) :
    (((rMatrixEquivBraidedCategory k H).symm B).R : H ⊗[k] H) =
      flipCoord e ((B.braiding A A).hom.hom (tmul k H (e 1) (e 1))) := by
  obtain ⟨r, rfl⟩ := (rMatrixEquivBraidedCategory k H).surjective B
  rw [Equiv.symm_apply_apply, rMatrixEquivBraidedCategory_apply, eq_comm, flipCoord_eq_iff,
    ← tensorEquiv_tmul k H]
  exact tensorEquiv_braiding_hom r _

/-- Every braiding on the category of all modules is the flip after the action of its R-matrix. -/
theorem tensorEquiv_braiding_eq_rMatrix (B : BraidedCategory (HopfModuleCat k H))
    (M N : HopfModuleCat k H) (x : Tensor k H M N) :
    tensorEquiv k H N M ((B.braiding M N).hom.hom x) =
      TensorProduct.comm k M N (tensorPairAction k M N
        (((rMatrixEquivBraidedCategory k H).symm B).R : H ⊗[k] H) (tensorEquiv k H M N x)) := by
  obtain ⟨r, rfl⟩ := (rMatrixEquivBraidedCategory k H).surjective B
  rw [Equiv.symm_apply_apply, rMatrixEquivBraidedCategory_apply, tensorEquiv_braiding_hom]

end All

end TauCeti.HopfModuleCat
