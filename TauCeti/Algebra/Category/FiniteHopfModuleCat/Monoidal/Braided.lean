/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.HopfModuleCat.Braided

/-!
# The braiding on finite-dimensional modules over a quasitriangular bialgebra

An R-matrix `R = Σ aᵢ ⊗ bᵢ` of a bialgebra `H` over a field `k` braids the monoidal category of all
left `H`-modules (`TauCeti.HopfModuleCat.braidedCategory`). The finite-dimensional modules form a
full monoidal subcategory, which inherits the braiding
`c_{M,N}(m ⊗ n) = Σ bᵢ • n ⊗ aᵢ • m`. As for all modules, this is a definition rather than an
instance, since a bialgebra can carry several R-matrices.

## Main definitions

* `TauCeti.FiniteHopfModuleCat.braidedCategory r`: the braided structure on
  `FiniteHopfModuleCat k H` defined by an R-matrix `r`.

## Main statements

* `TauCeti.FiniteHopfModuleCat.braidedCategory_def`: `braidedCategory r` is the restriction of
  `TauCeti.HopfModuleCat.braidedCategory r`.
* `TauCeti.FiniteHopfModuleCat.braidedCategory_braiding_hom_tmul`:
  `c_{M,N}(m ⊗ n) = Σ bᵢ • n ⊗ aᵢ • m`.
* `TauCeti.FiniteHopfModuleCat.tensorEquiv_braiding_hom`,
  `TauCeti.FiniteHopfModuleCat.tensorEquiv_braiding_inv`: on underlying tensor products, the
  braiding is the flip after the action of `R`, and its inverse is the action of `R⁻¹` after the
  flip.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII
  and Section XIII.1.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 8.3.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FiniteHopfModuleCat

open BialgebraModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] (r : RMatrix k H)

/-- The braiding on finite-dimensional modules over a bialgebra `H` defined by an R-matrix
`R = Σ aᵢ ⊗ bᵢ`, `c_{M,N}(m ⊗ n) = Σ bᵢ • n ⊗ aᵢ • m`: the restriction of
`HopfModuleCat.braidedCategory r` to the full monoidal subcategory of finite-dimensional modules.
Not an instance, as it depends on the choice of `r`. -/
-- Expose the body, so that a structure on the full braided subcategory of finite-dimensional
-- modules of `HopfModuleCat.braidedCategory r`, such as the restriction of a twist, is a structure
-- on this braided category.
@[expose, instance_reducible]
def braidedCategory : BraidedCategory (FiniteHopfModuleCat k H) :=
  letI := HopfModuleCat.braidedCategory r
  ObjectProperty.fullBraidedSubcategory (HopfModuleCat.isFinite k H)

/-- `braidedCategory r` is the restriction of `HopfModuleCat.braidedCategory r` to the full monoidal
subcategory of finite-dimensional modules. -/
theorem braidedCategory_def :
    braidedCategory r =
      letI := HopfModuleCat.braidedCategory r
      ObjectProperty.fullBraidedSubcategory (HopfModuleCat.isFinite k H) :=
  (rfl)

variable {M N : FiniteHopfModuleCat k H}

/-! Mathlib's `ObjectProperty.fullBraidedSubcategory` defines the braiding of a full braided
subcategory as that of the ambient category on underlying objects
(`ObjectProperty.isoMk (β_ M.obj N.obj)`), so each underlying-map lemma below is the corresponding
`HopfModuleCat` lemma. -/

/-- The braiding of `braidedCategory r` is the equivalence `BialgebraModule.braiding`. -/
theorem braidedCategory_braiding_hom_hom :
    ((braidedCategory r).braiding M N).hom.hom.hom =
      (BialgebraModule.braiding r M N).toLinearMap :=
  HopfModuleCat.braidedCategory_braiding_hom_hom r

/-- The inverse braiding of `braidedCategory r` is the inverse of `BialgebraModule.braiding`. -/
theorem braidedCategory_braiding_inv_hom :
    ((braidedCategory r).braiding M N).inv.hom.hom =
      (BialgebraModule.braiding r M N).symm.toLinearMap :=
  HopfModuleCat.braidedCategory_braiding_inv_hom r

/-- For `R = Σ aᵢ ⊗ bᵢ`, the braiding sends `m ⊗ n` to `Σ bᵢ • n ⊗ aᵢ • m`. -/
theorem braidedCategory_braiding_hom_tmul (m : M) (n : N) :
    ((braidedCategory r).braiding M N).hom.hom.hom (tmul k H m n) =
      (tensorEquiv k H N M).symm
        (TensorProduct.map ((LinearMap.toSpanSingleton H N n).restrictScalars k)
          ((LinearMap.toSpanSingleton H M m).restrictScalars k)
          (Algebra.TensorProduct.comm k H H r.R)) := by
  rw [braidedCategory_braiding_hom_hom, LinearEquiv.coe_toLinearMap, BialgebraModule.braiding_tmul]

/-- Under the forgetful functor, the braiding is the flip after the action of `R`. -/
@[simp]
theorem tensorEquiv_braiding_hom (x : Tensor k H M N) :
    tensorEquiv k H N M (((braidedCategory r).braiding M N).hom.hom.hom x) =
      TensorProduct.comm k M N
        (tensorPairAction k M N (r.R : H ⊗[k] H) (tensorEquiv k H M N x)) := by
  rw [braidedCategory_braiding_hom_hom, LinearEquiv.coe_toLinearMap,
    BialgebraModule.tensorEquiv_braiding]

/-- Under the forgetful functor, the inverse braiding is the action of `R⁻¹` after the flip. -/
@[simp]
theorem tensorEquiv_braiding_inv (y : Tensor k H N M) :
    tensorEquiv k H M N (((braidedCategory r).braiding M N).inv.hom.hom y) =
      tensorPairAction k M N (↑r.R⁻¹ : H ⊗[k] H)
        (TensorProduct.comm k N M (tensorEquiv k H N M y)) := by
  rw [braidedCategory_braiding_inv_hom, LinearEquiv.coe_toLinearMap,
    BialgebraModule.tensorEquiv_braiding_symm]

end TauCeti.FiniteHopfModuleCat
