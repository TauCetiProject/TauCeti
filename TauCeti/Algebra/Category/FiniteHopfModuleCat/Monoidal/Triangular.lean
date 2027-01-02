/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Braided
public import TauCeti.Algebra.Category.HopfModuleCat.Triangular

import TauCeti.CategoryTheory.Monoidal.Ext

/-!
# Triangular R-matrices and symmetric braidings on finite-dimensional modules

Let `R` be an R-matrix of a bialgebra `H` over a field `k`, and `c` the braiding it defines on the
monoidal category of finite-dimensional left `H`-modules
(`TauCeti.FiniteHopfModuleCat.braidedCategory`). The reverse R-matrix `R₂₁⁻¹` defines the
reversed braiding `c'_{M,N} = c_{N,M}⁻¹`, as in `CategoryTheory.reverseBraiding`.

If `R` is triangular, `R₂₁ R = 1`, then `c` is symmetric, for any bialgebra `H`. When `H` is
finite-dimensional the converse holds, because the regular module is then finite-dimensional and
the double braiding of the regular module sends `1 ⊗ 1` to `R₂₁ R`. For an infinite-dimensional
`H` the regular module is not an object of this category, and only the forward implication is
stated.

## Main definitions

* `TauCeti.FiniteHopfModuleCat.symmetricCategory r hr`: the symmetric structure on
  `FiniteHopfModuleCat k H` defined by a triangular R-matrix `r`.

## Main statements

* `TauCeti.FiniteHopfModuleCat.braidedCategory_reverse_braiding`: the braiding of `R₂₁⁻¹` is
  `c'_{M,N} = c_{N,M}⁻¹`.
* `TauCeti.FiniteHopfModuleCat.braidedCategory_reverse`: the braided structure of `R₂₁⁻¹` is
  `CategoryTheory.reverseBraiding`.
* `TauCeti.FiniteHopfModuleCat.braidedCategory_braiding_hom_comp_braiding_hom_of_isTriangular`:
  the braiding of a triangular R-matrix on finite-dimensional modules is symmetric, for any
  bialgebra `H`.
* `TauCeti.FiniteHopfModuleCat.isTriangular_iff_braiding_hom_comp_braiding_hom`: for
  finite-dimensional `H`, `R` is triangular if and only if its braiding on finite-dimensional
  modules is symmetric.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII
  and Section XIII.1.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 8.3.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.FiniteHopfModuleCat

open BialgebraModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] (r : RMatrix k H)

/-- The braiding of the reverse R-matrix `R₂₁⁻¹` is the inverse of the braiding of `R` with its
factors exchanged: `c'_{M,N} = c_{N,M}⁻¹`. -/
@[simp]
theorem braidedCategory_reverse_braiding (M N : FiniteHopfModuleCat k H) :
    (braidedCategory r.reverse).braiding M N = ((braidedCategory r).braiding N M).symm :=
  Iso.ext (hom_ext (by
    rw [Iso.symm_hom, braidedCategory_braiding_hom_hom, braidedCategory_braiding_inv_hom,
      braiding_reverse]))

/-- The braided structure of the reverse R-matrix `R₂₁⁻¹` is the reversed braided structure of `R`,
`CategoryTheory.reverseBraiding`. -/
theorem braidedCategory_reverse :
    braidedCategory r.reverse =
      letI := braidedCategory r
      reverseBraiding (FiniteHopfModuleCat k H) :=
  BraidedCategory.ext fun M N => congrArg Iso.hom (braidedCategory_reverse_braiding r M N)

/-- The symmetric structure on finite-dimensional modules over a bialgebra `H` defined by a
triangular R-matrix `R = Σ aᵢ ⊗ bᵢ`, with braiding `c_{M,N}(m ⊗ n) = Σ bᵢ • n ⊗ aᵢ • m`: the
restriction of `HopfModuleCat.symmetricCategory r hr` to the full subcategory of
finite-dimensional modules. Not an instance, as it depends on the choice of `r`. -/
@[instance_reducible]
def symmetricCategory (hr : r.IsTriangular) : SymmetricCategory (FiniteHopfModuleCat k H) :=
  letI := HopfModuleCat.symmetricCategory r hr
  ObjectProperty.fullSymmetricSubcategory (HopfModuleCat.isFinite k H)

/-- The braided structure underlying `symmetricCategory r hr` is `braidedCategory r`. -/
@[simp]
theorem symmetricCategory_toBraidedCategory (hr : r.IsTriangular) :
    (symmetricCategory r hr).toBraidedCategory = braidedCategory r := by
  -- Both sides restrict a braiding of `HopfModuleCat k H` to the finite-dimensional modules.
  rw [braidedCategory_def]
  exact congrArg (fun b : BraidedCategory (HopfModuleCat k H) =>
    letI := b; ObjectProperty.fullBraidedSubcategory (HopfModuleCat.isFinite k H))
    (HopfModuleCat.symmetricCategory_toBraidedCategory r hr)

/-- If `R` is triangular, `R₂₁ R = 1`, then its braiding on finite-dimensional modules is
symmetric: `c_{N,M} ∘ c_{M,N} = id` for all finite-dimensional modules `M` and `N`. This holds for
any bialgebra `H`, finite-dimensional or not. -/
@[reassoc]
theorem braidedCategory_braiding_hom_comp_braiding_hom_of_isTriangular (hr : r.IsTriangular)
    (M N : FiniteHopfModuleCat k H) :
    ((braidedCategory r).braiding M N).hom ≫ ((braidedCategory r).braiding N M).hom =
      𝟙 (M ⊗ N) :=
  symmetricCategory_toBraidedCategory r hr ▸ (symmetricCategory r hr).symmetry M N

/-- For a finite-dimensional bialgebra `H`, an R-matrix `R` is triangular, `R₂₁ R = 1`, if and only
if its braiding on finite-dimensional modules is symmetric: `c_{N,M} ∘ c_{M,N} = id` for all
finite-dimensional modules `M` and `N`. -/
theorem isTriangular_iff_braiding_hom_comp_braiding_hom [Module.Finite k H] :
    r.IsTriangular ↔ ∀ M N : FiniteHopfModuleCat k H,
      ((braidedCategory r).braiding M N).hom ≫ ((braidedCategory r).braiding N M).hom =
        𝟙 (M ⊗ N) := by
  refine ⟨braidedCategory_braiding_hom_comp_braiding_hom_of_isTriangular r, fun h => ?_⟩
  let X := ofShrink k H H
  refine isTriangular_of_braiding_braiding r (ofShrinkEquiv k H H) (ofShrinkEquiv k H H)
    fun x => ?_
  have hx := LinearMap.congr_fun (congrArg (fun f => f.hom.hom) (h X X)) x
  rwa [hom_hom_comp, LinearMap.comp_apply, braidedCategory_braiding_hom_hom, hom_hom_id,
    LinearMap.id_apply, LinearEquiv.coe_toLinearMap] at hx

end TauCeti.FiniteHopfModuleCat
