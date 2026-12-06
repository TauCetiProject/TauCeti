/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.DirectSum.Finsupp

/-!
# Coproducts of modules as direct sums

The categorical coproduct `∐_ι M` of copies of a module `M` in `ModuleCat R` is the module
`ι →₀ M` of finitely supported families: Mathlib identifies the coproduct with the direct sum
(`ModuleCat.coprodIsoDirectSum`), and the direct sum of copies of `M` with `ι →₀ M`
(`finsuppLEquivDirectSum`). The resulting linear equivalence sends the summand inclusion of index
`i` to `Finsupp.single i`.

For an arbitrary family, Mathlib's identification `ModuleCat.coprodIsoDirectSum` of the coproduct
with the direct sum is natural: it carries the coproduct `Sigma.map φ` of a family of morphisms to
the direct sum `DirectSum.lmap` of the underlying linear maps.

## Main declarations

* `ModuleCat.coprodLinearEquivFinsupp`: the linear equivalence `∐_ι M ≃ₗ[R] (ι →₀ M)`.
* `ModuleCat.coprodLinearEquivFinsupp_ι_apply`, `ModuleCat.coprodLinearEquivFinsupp_symm_single`: it
  sends the summand inclusion of index `i` to `Finsupp.single i`.
* `ModuleCat.coprodIsoDirectSum_hom_naturality`: `ModuleCat.coprodIsoDirectSum` carries
  `Sigma.map φ` to `DirectSum.lmap`.
* `ModuleCat.piIsoPi_hom_apply`, `ModuleCat.piIsoPi_hom_naturality`,
  `ModuleCat.piIsoPi_inv_naturality`: dually, the coordinates of `ModuleCat.piIsoPi` are the
  product projections, and it carries `Pi.map φ` to `LinearMap.piMap`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v w

namespace ModuleCat

variable {R : Type u} [Ring R] (M : ModuleCat.{max v w} R) (ι : Type v)

/-- The coproduct `∐_ι M` of copies of a module `M` is the module `ι →₀ M` of finitely supported
families, the summand of index `i` going to the families supported at `i`. -/
def coprodLinearEquivFinsupp : (∐ fun _ : ι ↦ M : ModuleCat.{max v w} R) ≃ₗ[R] (ι →₀ M) :=
  open scoped Classical in
  (coprodIsoDirectSum fun _ : ι ↦ M).toLinearEquiv.trans
    (finsuppLEquivDirectSum R M ι).symm

variable {M ι}

/-- `ModuleCat.coprodLinearEquivFinsupp` sends `x` in the summand of index `i` to the family
supported at `i` with value `x`. -/
@[simp]
theorem coprodLinearEquivFinsupp_ι_apply (i : ι) (x : M) :
    coprodLinearEquivFinsupp M ι (Sigma.ι (fun _ : ι ↦ M) i x) = Finsupp.single i x := by
  classical
  rw [coprodLinearEquivFinsupp, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    ι_coprodIsoDirectSum_hom_apply, finsuppLEquivDirectSum_symm_lof]

/-- The inverse of `ModuleCat.coprodLinearEquivFinsupp` sends the family supported at `i` with
value `x` to `x` in the summand of index `i`. -/
@[simp]
theorem coprodLinearEquivFinsupp_symm_single (i : ι) (x : M) :
    (coprodLinearEquivFinsupp M ι).symm (Finsupp.single i x) = Sigma.ι (fun _ : ι ↦ M) i x := by
  rw [LinearEquiv.symm_apply_eq, coprodLinearEquivFinsupp_ι_apply]

/-- Under `coprodIsoDirectSum`, the coproduct of a family of morphisms is the direct sum
`DirectSum.lmap` of the underlying linear maps. -/
@[reassoc]
theorem coprodIsoDirectSum_hom_naturality [DecidableEq ι] {Z Z' : ι → ModuleCat.{max v w} R}
    (φ : ∀ i, Z i ⟶ Z' i) :
    Limits.Sigma.map φ ≫ (coprodIsoDirectSum Z').hom =
      (coprodIsoDirectSum Z).hom ≫ ofHom (DirectSum.lmap fun i ↦ (φ i).hom) := by
  ext i x : 3
  simp [ι_coprodIsoDirectSum_hom_apply]

section product

/-- The `i`-th coordinate of the image under `ModuleCat.piIsoPi` of an element of the categorical
product is its `i`-th projection. -/
theorem piIsoPi_hom_apply (Z : ι → ModuleCat.{max v w} R) [HasProduct Z] (x : ↑(∏ᶜ Z)) (i : ι) :
    (piIsoPi Z).hom x i = Pi.π Z i x := by
  simpa using piIsoPi_hom_ker_subtype_apply Z i x

/-- Under `piIsoPi`, the product `LinearMap.piMap` of a family of linear maps is the product
`Pi.map φ` of the corresponding morphisms. -/
@[reassoc]
theorem piIsoPi_inv_naturality {Z Z' : ι → ModuleCat.{max v w} R} [HasProduct Z] [HasProduct Z']
    (φ : ∀ i, Z i ⟶ Z' i) :
    (piIsoPi Z).inv ≫ Limits.Pi.map φ =
      ofHom (LinearMap.piMap fun i ↦ (φ i).hom) ≫ (piIsoPi Z').inv := by
  refine Pi.hom_ext _ _ fun i ↦ ?_
  simp only [Category.assoc, Pi.map_π, piIsoPi_inv_kernel_ι, reassoc_of% piIsoPi_inv_kernel_ι]
  ext
  simp

/-- `Pi.map φ` sends the element of the categorical product with coordinates `b i` to the element
with coordinates `φ i (b i)`. -/
theorem piIsoPi_inv_naturality_apply {Z Z' : ι → ModuleCat.{max v w} R} [HasProduct Z]
    [HasProduct Z'] (φ : ∀ i, Z i ⟶ Z' i) (b : ∀ i, Z i) :
    Limits.Pi.map φ ((piIsoPi Z).inv b) = (piIsoPi Z').inv fun i ↦ φ i (b i) :=
  ConcreteCategory.congr_hom (piIsoPi_inv_naturality φ) b

/-- Under `piIsoPi`, the product `Pi.map φ` of a family of morphisms is the product
`LinearMap.piMap` of the underlying linear maps. -/
@[reassoc]
theorem piIsoPi_hom_naturality {Z Z' : ι → ModuleCat.{max v w} R} [HasProduct Z] [HasProduct Z']
    (φ : ∀ i, Z i ⟶ Z' i) :
    Limits.Pi.map φ ≫ (piIsoPi Z').hom =
      (piIsoPi Z).hom ≫ ofHom (LinearMap.piMap fun i ↦ (φ i).hom) := by
  simp [← cancel_epi (piIsoPi Z).inv, piIsoPi_inv_naturality_assoc]

end product

end ModuleCat
