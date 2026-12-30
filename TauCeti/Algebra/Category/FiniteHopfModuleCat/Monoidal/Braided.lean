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

The reversed R-matrix `R₂₁⁻¹` gives the reversed braiding, and a triangular R-matrix, one with
`R₂₁ R = 1`, gives a symmetric braiding. If `H` is finite-dimensional, so that the regular module is
an object of the category, the converse holds.

## Main definitions

* `TauCeti.FiniteHopfModuleCat.braidedCategory r`: the braided structure on
  `FiniteHopfModuleCat k H` defined by an R-matrix `r`.
* `TauCeti.FiniteHopfModuleCat.symmetricCategory hr`: the symmetric structure defined by a
  triangular R-matrix.

## Main statements

* `TauCeti.FiniteHopfModuleCat.braidedCategory_braiding_hom_tmul`:
  `c_{M,N}(m ⊗ n) = Σ bᵢ • n ⊗ aᵢ • m`.
* `TauCeti.FiniteHopfModuleCat.tensorEquiv_braiding_hom`,
  `TauCeti.FiniteHopfModuleCat.tensorEquiv_braiding_inv`: on underlying tensor products, the
  braiding is the flip after the action of `R`, and its inverse is the action of `R⁻¹` after the
  flip.
* `TauCeti.FiniteHopfModuleCat.braidedCategory_reverse`: `R₂₁⁻¹` gives the reversed braiding.
* `TauCeti.FiniteHopfModuleCat.isTriangular_iff_symmetry`: for finite-dimensional `H`, the braiding
  of `r` is symmetric exactly when `r` is triangular.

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
@[instance_reducible]
def braidedCategory : BraidedCategory (FiniteHopfModuleCat k H) :=
  letI := HopfModuleCat.braidedCategory r
  ObjectProperty.fullBraidedSubcategory (HopfModuleCat.isFinite k H)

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

/-! ### The reversed braiding and triangular R-matrices -/

/-- The braiding of the reversed R-matrix `R₂₁⁻¹` is the reverse of the braiding of `R`:
`c'_{M,N} = c_{N,M}⁻¹`. -/
theorem braidedCategory_reverse :
    braidedCategory r.reverse =
      letI := braidedCategory r
      reverseBraiding (FiniteHopfModuleCat k H) :=
  -- Restrict `HopfModuleCat.braidedCategory_reverse` to the full subcategory.
  congrArg (fun B : BraidedCategory (HopfModuleCat k H) =>
    letI := B; ObjectProperty.fullBraidedSubcategory (HopfModuleCat.isFinite k H))
    (HopfModuleCat.braidedCategory_reverse r)

variable {r} in
/-- The symmetric structure on finite-dimensional modules over a bialgebra `H` defined by a
triangular R-matrix `r`: the braiding `braidedCategory r` is symmetric. Not an instance, as it
depends on the choice of `r`. -/
@[instance_reducible]
def symmetricCategory (hr : r.IsTriangular) : SymmetricCategory (FiniteHopfModuleCat k H) :=
  letI := HopfModuleCat.symmetricCategory hr
  ObjectProperty.fullSymmetricSubcategory (HopfModuleCat.isFinite k H)

variable {r} in
/-- The braiding of `symmetricCategory hr` is `braidedCategory r`. -/
@[simp]
theorem symmetricCategory_toBraidedCategory (hr : r.IsTriangular) :
    (symmetricCategory hr).toBraidedCategory = braidedCategory r :=
  congrArg (fun B : BraidedCategory (HopfModuleCat k H) =>
    letI := B; ObjectProperty.fullBraidedSubcategory (HopfModuleCat.isFinite k H))
    (HopfModuleCat.symmetricCategory_toBraidedCategory hr)

/-- For a finite-dimensional bialgebra `H`, the braiding of an R-matrix `r` on finite-dimensional
modules is symmetric exactly when `r` is triangular. For infinite-dimensional `H` only the forward
implication, `symmetricCategory`, is available, since the regular module is not finite-dimensional.
-/
theorem isTriangular_iff_symmetry [Module.Finite k H] :
    r.IsTriangular ↔ ∀ M N : FiniteHopfModuleCat k H,
      ((braidedCategory r).braiding M N).hom ≫ ((braidedCategory r).braiding N M).hom =
        𝟙 (M ⊗ N) := by
  refine ⟨fun hr => symmetricCategory_toBraidedCategory hr ▸ (symmetricCategory hr).symmetry,
    fun h => ?_⟩
  -- Evaluate the double braiding on `1 ⊗ 1` in a copy of the regular module.
  have key (A : FiniteHopfModuleCat k H) (e : H ≃ₗ[H] A) : r.IsTriangular :=
    r.isTriangular_of_braiding_braiding_tmul e <| by
      simpa [braidedCategory_braiding_hom_hom] using
        congrArg (fun φ => φ.hom.hom (tmul k H (e 1) (e 1))) (h A A)
  exact key (ofShrink k H H) (ofShrinkEquiv k H H).symm

end TauCeti.FiniteHopfModuleCat
