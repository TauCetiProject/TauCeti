/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.FSymbols
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extraction

/-!
# R-symbols of `Vec^ω_G`

Let `G` be a finite commutative monoid and `(ω, c)` an abelian `3`-cocycle on `G` with values in the
units of a commutative ring `R`. It gives a braiding of `Vec^ω_G`
(`TauCeti.VecTwisted.braidedCategory`), which restricts to the full subcategory of free objects. In
the fusion basis of the lines `δ_g` given by multiplication in `R`
(`TauCeti.VecTwisted.fusionBasis`), the extracted R-symbols are `R^{gh}_{gh} = c(g, h)⁻¹`.

For `G = ℤ/2` and `ω = 1`, the symmetric braiding `c = 1` has `R^{11}_0 = 1`, and the braiding of
super modules, with `c(1, 1) = -1`, has `R^{11}_0 = -1`.

## Main results

* `TauCeti.VecTwisted.braiding_hom_comp_fusionHom`: the braiding of `δ_g` and `δ_h` carries
  multiplication to `c(g, h)` times multiplication.
* `TauCeti.VecTwisted.fusionBasis_rSymbols_R`: the R-symbols of `Vec^ω_G` are `c⁻¹`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.4
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.VecTwisted

variable {R G : Type u} [CommRing R] [CommMonoid G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) R)

/-- The braiding of the lines `δ_g` and `δ_h` given by an abelian `3`-cocycle `σ`, followed by the
multiplication `δ_h ⊗ δ_g ⟶ δ_l`, is `σ.c g h` times the multiplication `δ_g ⊗ δ_h ⟶ δ_l`. -/
theorem braiding_hom_comp_fusionHom {g h l : G} (e : h * g = l) :
    letI := braidedCategory σ
    (β_ (freeDelta (c := σ.toTwistingCocycle) g) (freeDelta h)).hom ≫ fusionHom e =
      (σ.c (.ofMul g) (.ofMul h) : R) • fusionHom ((mul_comm g h).trans e) := by
  let := braidedCategory σ
  subst e
  refine ObjectProperty.hom_ext _ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.smul_hom, fusionHom_hom,
    fusionHom_hom, eqToHom_refl, Category.comp_id]
  -- The braiding of a full braided subcategory is the braiding of the ambient category.
  exact braiding_hom_comp_deltaTensorIso_hom g h

variable [Fintype G]

/-- **The R-symbols of `Vec^ω_G`**: for the braiding given by an abelian `3`-cocycle `σ`, in the
fusion basis of the lines `δ_g` given by multiplication in `R`, the entry of the extracted R-matrix
`R^{gh}_l` is `(σ.c g h)⁻¹`. -/
theorem fusionBasis_rSymbols_R {g h l : G} (i : Fin ((FusionRules.ofMul G).N g h l))
    (j : Fin ((FusionRules.ofMul G).N h g l)) :
    letI := braidedCategory σ
    ((fusionBasis (c := σ.toTwistingCocycle)).rSymbols isSplitSimpleFamily_freeDelta).R g h l i j =
      ((σ.c (.ofMul g) (.ofMul h))⁻¹ : Rˣ) := by
  let := braidedCategory σ
  refine (congr_fun₂ (fusionBasis.eq_rSymbols_R_of_basis_eq isSplitSimpleFamily_freeDelta
    (M := Matrix.of fun _ _ ↦ (((σ.c (.ofMul g) (.ofMul h))⁻¹ : Rˣ) : R)) fun i' ↦ ?_) i j).symm
  rw [Fintype.sum_subsingleton _ j, Matrix.of_apply, fusionBasis_basis, fusionBasis_basis,
    braiding_hom_comp_fusionHom, smul_smul, Units.inv_mul, one_smul]

end TauCeti.VecTwisted
