/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.Algebra.Bialgebra.Module.Braiding
public import TauCeti.Algebra.Category.HopfModuleCat.Monoidal

import TauCeti.CategoryTheory.Monoidal.Ext

/-!
# The braiding on all modules over a quasitriangular bialgebra

An R-matrix `R = Σ aᵢ ⊗ bᵢ` of a bialgebra `H` over a field `k` makes the monoidal category of
all left `H`-modules braided, with braiding `c_{M,N} : M ⊗ N → N ⊗ M`,
`m ⊗ n ↦ Σ bᵢ • n ⊗ aᵢ • m`, the flip after the action of `R`. Its components are the
`H`-linear equivalences `TauCeti.BialgebraModule.braiding`; naturality and the two hexagon
identities are proved there. The braiding is a definition rather than an instance, since a
bialgebra can carry several R-matrices.

The forgetful functor to `k`-modules does not in general send this braiding to the flip of
`ModuleCat k`; its compatibility with the braiding is the formula `tensorEquiv_braiding_hom` for
the underlying map.

The reversed R-matrix `R₂₁⁻¹` gives the reversed braiding `c_{N,M}⁻¹`. A triangular R-matrix,
one with `R₂₁ R = 1`, gives a symmetric braiding. If `H` is small in the universe of `k`, so that
the category contains a copy of the regular module, the converse holds.

## Main definitions

* `TauCeti.HopfModuleCat.braidedCategory r`: the braided structure on `HopfModuleCat k H`
  defined by an R-matrix `r`.
* `TauCeti.HopfModuleCat.symmetricCategory hr`: the symmetric structure defined by a triangular
  R-matrix.

## Main statements

* `TauCeti.HopfModuleCat.braidedCategory_braiding_hom_tmul`: `c_{M,N}(m ⊗ n) = Σ bᵢ • n ⊗ aᵢ • m`.
* `TauCeti.HopfModuleCat.tensorEquiv_braiding_hom`,
  `TauCeti.HopfModuleCat.tensorEquiv_braiding_inv`: on underlying tensor products, the braiding
  is the flip after the action of `R`, and its inverse is the action of `R⁻¹` after the flip.
* `TauCeti.HopfModuleCat.braidedCategory_reverse`: `R₂₁⁻¹` gives the reversed braiding.
* `TauCeti.HopfModuleCat.isTriangular_iff_symmetry`: for `H` small in the universe of `k`, the
  braiding of `r` is symmetric exactly when `r` is triangular.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII
  and Section XIII.1.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 8.3.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.HopfModuleCat

open BialgebraModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] (r : RMatrix k H)

/-- The braiding on all modules over a bialgebra `H` defined by an R-matrix `R = Σ aᵢ ⊗ bᵢ`:
`c_{M,N}(m ⊗ n) = Σ bᵢ • n ⊗ aᵢ • m`. Not an instance, as it depends on the choice of `r`. -/
@[instance_reducible]
def braidedCategory : BraidedCategory (HopfModuleCat k H) where
  braiding M N := (BialgebraModule.braiding r M N).toModuleIso
  braiding_naturality_right _ _ _ g :=
    hom_ext (LinearMap.ext fun x => (braiding_tensorMap r LinearMap.id g.hom x).symm)
  braiding_naturality_left f _ :=
    hom_ext (LinearMap.ext fun x => (braiding_tensorMap r f.hom LinearMap.id x).symm)
  hexagon_forward _ _ _ :=
    hom_ext (LinearMap.ext fun x => braiding_hexagon_forward r x)
  hexagon_reverse _ _ _ :=
    hom_ext (LinearMap.ext fun x => braiding_hexagon_reverse r x)

variable {M N : HopfModuleCat k H}

/-- The braiding of `braidedCategory r` is the equivalence `BialgebraModule.braiding`. -/
theorem braidedCategory_braiding_hom_hom :
    ((braidedCategory r).braiding M N).hom.hom = (BialgebraModule.braiding r M N).toLinearMap :=
  (rfl)

/-- The inverse braiding of `braidedCategory r` is the inverse of `BialgebraModule.braiding`. -/
theorem braidedCategory_braiding_inv_hom :
    ((braidedCategory r).braiding M N).inv.hom =
      (BialgebraModule.braiding r M N).symm.toLinearMap :=
  (rfl)

/-- For `R = Σ aᵢ ⊗ bᵢ`, the braiding sends `m ⊗ n` to `Σ bᵢ • n ⊗ aᵢ • m`. -/
theorem braidedCategory_braiding_hom_tmul (m : M) (n : N) :
    ((braidedCategory r).braiding M N).hom.hom (tmul k H m n) =
      (tensorEquiv k H N M).symm
        (TensorProduct.map ((LinearMap.toSpanSingleton H N n).restrictScalars k)
          ((LinearMap.toSpanSingleton H M m).restrictScalars k)
          (Algebra.TensorProduct.comm k H H r.R)) := by
  rw [braidedCategory_braiding_hom_hom, LinearEquiv.coe_toLinearMap, BialgebraModule.braiding_tmul]

/-- Under the forgetful functor, the braiding is the flip after the action of `R`. -/
@[simp]
theorem tensorEquiv_braiding_hom (x : Tensor k H M N) :
    tensorEquiv k H N M (((braidedCategory r).braiding M N).hom.hom x) =
      TensorProduct.comm k M N
        (tensorPairAction k M N (r.R : H ⊗[k] H) (tensorEquiv k H M N x)) := by
  rw [braidedCategory_braiding_hom_hom, LinearEquiv.coe_toLinearMap,
    BialgebraModule.tensorEquiv_braiding]

/-- Under the forgetful functor, the inverse braiding is the action of `R⁻¹` after the flip. -/
@[simp]
theorem tensorEquiv_braiding_inv (y : Tensor k H N M) :
    tensorEquiv k H M N (((braidedCategory r).braiding M N).inv.hom y) =
      tensorPairAction k M N (↑r.R⁻¹ : H ⊗[k] H)
        (TensorProduct.comm k N M (tensorEquiv k H N M y)) := by
  rw [braidedCategory_braiding_inv_hom, LinearEquiv.coe_toLinearMap,
    BialgebraModule.tensorEquiv_braiding_symm]

/-! ### The reversed braiding and triangular R-matrices -/

/-- The braiding of the reversed R-matrix `R₂₁⁻¹` is the reverse of the braiding of `R`:
`c'_{M,N} = c_{N,M}⁻¹`. -/
theorem braidedCategory_reverse :
    braidedCategory r.reverse =
      letI := braidedCategory r
      reverseBraiding (HopfModuleCat k H) :=
  -- The braiding of `reverseBraiding` is `(β_ N M).symm` by definition, with morphism
  -- `(β_ N M).inv`.
  BraidedCategory.ext fun M N => hom_ext <| by
    rw [braidedCategory_braiding_hom_hom, BialgebraModule.braiding_reverse]
    exact (braidedCategory_braiding_inv_hom r).symm

variable {r} in
/-- The symmetric structure on all modules over a bialgebra `H` defined by a triangular R-matrix
`r`: the braiding `braidedCategory r` is symmetric. Not an instance, as it depends on the choice of
`r`. -/
@[instance_reducible]
def symmetricCategory (hr : r.IsTriangular) : SymmetricCategory (HopfModuleCat k H) where
  __ := braidedCategory r
  symmetry _ _ := hom_ext (LinearMap.ext fun x => hr.braiding_braiding x)

variable {r} in
/-- The braiding of `symmetricCategory hr` is `braidedCategory r`. -/
@[simp]
theorem symmetricCategory_toBraidedCategory (hr : r.IsTriangular) :
    (symmetricCategory hr).toBraidedCategory = braidedCategory r :=
  (rfl)

/-- For a bialgebra `H` that is small in the universe of `k`, the braiding of an R-matrix `r` on all
modules is symmetric exactly when `r` is triangular. -/
theorem isTriangular_iff_symmetry [Small.{u} H] :
    r.IsTriangular ↔ ∀ M N : HopfModuleCat k H,
      ((braidedCategory r).braiding M N).hom ≫ ((braidedCategory r).braiding N M).hom =
        𝟙 (M ⊗ N) := by
  refine ⟨fun hr => (symmetricCategory hr).symmetry, fun h => ?_⟩
  -- Evaluate the double braiding on `1 ⊗ 1` in a copy of the regular module.
  have key (A : HopfModuleCat k H) (e : H ≃ₗ[H] A) : r.IsTriangular :=
    r.isTriangular_of_braiding_braiding_tmul e <| by
      simpa [braidedCategory_braiding_hom_hom] using
        congrArg (fun φ => φ.hom (tmul k H (e 1) (e 1))) (h A A)
  exact key (of (Shrink.{u} H)) (Shrink.linearEquiv H H).symm

end TauCeti.HopfModuleCat
