/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.Triangular
public import TauCeti.Algebra.Category.HopfModuleCat.Braided

import TauCeti.CategoryTheory.Monoidal.Ext

/-!
# Triangular R-matrices and symmetric braidings on all modules

Let `R` be an R-matrix of a bialgebra `H` over a field `k`, and `c` the braiding it defines on the
monoidal category of all left `H`-modules (`TauCeti.HopfModuleCat.braidedCategory`). The reverse
R-matrix `R₂₁⁻¹` defines the reversed braiding `c'_{M,N} = c_{N,M}⁻¹`, as in
`CategoryTheory.reverseBraiding`. The R-matrix is triangular,
`R₂₁ R = 1`, if and only if `c` is symmetric, `c_{N,M} ∘ c_{M,N} = id` for all modules `M` and `N`.
The converse direction evaluates the double braiding of the regular module at `1 ⊗ 1`, so it needs
the regular module to be an object, that is, `H` small in the universe of `k`.

## Main definitions

* `TauCeti.HopfModuleCat.symmetricCategory r hr`: the symmetric structure on `HopfModuleCat k H`
  defined by a triangular R-matrix `r`.

## Main statements

* `TauCeti.HopfModuleCat.braidedCategory_reverse_braiding`: the braiding of `R₂₁⁻¹` is
  `c'_{M,N} = c_{N,M}⁻¹`, the braiding of `CategoryTheory.reverseBraiding`.
* `TauCeti.HopfModuleCat.braidedCategory_reverse`: the braided structure of `R₂₁⁻¹` is
  `CategoryTheory.reverseBraiding`.
* `TauCeti.HopfModuleCat.braidedCategory_braiding_hom_comp_braiding_hom_of_isTriangular`: the
  braiding of a triangular R-matrix is symmetric, for any bialgebra `H`.
* `TauCeti.HopfModuleCat.isTriangular_iff_braiding_hom_comp_braiding_hom`: `R` is triangular if
  and only if its braiding on all modules is symmetric.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII
  and Section XIII.1.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 8.3.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.HopfModuleCat

open BialgebraModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] (r : RMatrix k H)

/-- The braiding of the reverse R-matrix `R₂₁⁻¹` is the inverse of the braiding of `R` with its
factors exchanged: `c'_{M,N} = c_{N,M}⁻¹`. -/
@[simp]
theorem braidedCategory_reverse_braiding (M N : HopfModuleCat k H) :
    (braidedCategory r.reverse).braiding M N = ((braidedCategory r).braiding N M).symm :=
  Iso.ext (hom_ext (by
    rw [Iso.symm_hom, braidedCategory_braiding_hom_hom, braidedCategory_braiding_inv_hom,
      braiding_reverse]))

/-- The braided structure of the reverse R-matrix `R₂₁⁻¹` is the reversed braided structure of `R`,
`CategoryTheory.reverseBraiding`. -/
theorem braidedCategory_reverse :
    braidedCategory r.reverse =
      letI := braidedCategory r
      reverseBraiding (HopfModuleCat k H) :=
  BraidedCategory.ext fun M N => congrArg Iso.hom (braidedCategory_reverse_braiding r M N)

/-- The symmetric structure on all modules over a bialgebra `H` defined by a triangular R-matrix
`R = Σ aᵢ ⊗ bᵢ`, with braiding `c_{M,N}(m ⊗ n) = Σ bᵢ • n ⊗ aᵢ • m`. Not an instance, as it
depends on the choice of `r`. -/
@[instance_reducible]
def symmetricCategory (hr : r.IsTriangular) : SymmetricCategory (HopfModuleCat k H) where
  toBraidedCategory := braidedCategory r
  symmetry M N := hom_ext (LinearMap.ext fun x => by
    rw [hom_comp, LinearMap.comp_apply, braidedCategory_braiding_hom_hom,
      braidedCategory_braiding_hom_hom, hom_id, LinearMap.id_apply]
    exact braiding_braiding_of_isTriangular r hr x)

/-- The braided structure underlying `symmetricCategory r hr` is `braidedCategory r`. -/
@[simp]
theorem symmetricCategory_toBraidedCategory (hr : r.IsTriangular) :
    (symmetricCategory r hr).toBraidedCategory = braidedCategory r :=
  (rfl)

/-- If `R` is triangular, `R₂₁ R = 1`, then its braiding on all modules is symmetric:
`c_{N,M} ∘ c_{M,N} = id` for all modules `M` and `N`. -/
@[reassoc]
theorem braidedCategory_braiding_hom_comp_braiding_hom_of_isTriangular (hr : r.IsTriangular)
    (M N : HopfModuleCat k H) :
    ((braidedCategory r).braiding M N).hom ≫ ((braidedCategory r).braiding N M).hom =
      𝟙 (M ⊗ N) :=
  (symmetricCategory r hr).symmetry M N

/-- An R-matrix `R` is triangular, `R₂₁ R = 1`, if and only if its braiding on all modules is
symmetric: `c_{N,M} ∘ c_{M,N} = id` for all modules `M` and `N`. -/
theorem isTriangular_iff_braiding_hom_comp_braiding_hom [Small.{u} H] :
    r.IsTriangular ↔ ∀ M N : HopfModuleCat k H,
      ((braidedCategory r).braiding M N).hom ≫ ((braidedCategory r).braiding N M).hom =
        𝟙 (M ⊗ N) := by
  refine ⟨braidedCategory_braiding_hom_comp_braiding_hom_of_isTriangular r, fun h => ?_⟩
  -- The regular module, as an object in the universe of `k`.
  obtain ⟨X, ⟨e⟩⟩ : ∃ X : HopfModuleCat k H, Nonempty (X ≃ₗ[H] H) :=
    ⟨of (Shrink.{u} H), ⟨Shrink.linearEquiv H H⟩⟩
  refine isTriangular_of_braiding_braiding r e e fun x => ?_
  have hx := LinearMap.congr_fun (congrArg (fun f => f.hom) (h X X)) x
  rwa [hom_comp, LinearMap.comp_apply, braidedCategory_braiding_hom_hom, hom_id,
    LinearMap.id_apply, LinearEquiv.coe_toLinearMap] at hx

end TauCeti.HopfModuleCat
