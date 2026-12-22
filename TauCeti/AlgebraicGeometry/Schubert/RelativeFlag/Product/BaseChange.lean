/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.BaseChange
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Pi

/-!
# Base change of the flag bundle in the product of relative Grassmannians

Let `E` be a quasi-coherent module sheaf on a scheme `X`, let `q : Fin n → ℕ` be a list of
quotient ranks, and let `f : Y ⟶ X` be any morphism. The flag bundle of `E` is a closed
subscheme of the product over `X` of the relative Grassmannians of quotients of ranks `q i`.
This file shows that the product, the closed immersion and its ideal sheaf all commute with
base change along `f`. The list may be empty or have repeated ranks.

## Main definitions and results

The following declarations belong to `AlgebraicGeometry.Scheme.Hom`.

* `pullbackGrassmannianProductHom` compares the products of relative Grassmannians of `f^* E`
  and `E`. It is determined by its composites with the structure map and with each projection,
  given by `pullbackGrassmannianProductHom_hom` and
  `pullbackGrassmannianProductHom_grassmannianProductπ`. Its effect on a tuple of morphisms to
  the relative Grassmannians is `grassmannianProductLift_pullbackGrassmannianProductHom`.
* `isPullback_pullbackGrassmannianProductHom` identifies the product for `f^* E` with the fibre
  product of the product for `E` with `Y` over `X`.
* `isPullback_pullbackFlagBundleHom_flagBundleToGrassmannianProduct` identifies the closed
  immersion of the flag bundle of `f^* E` with the base change of that of `E`.
* `comap_ker_flagBundleToGrassmannianProduct_pullbackGrassmannianProductHom` identifies the ideal
  sheaf of the flag bundle of `f^* E` with the inverse image of that of `E`.

The morphism `f` need not be flat. The inverse image of an ideal sheaf is the ideal generated
by the pulled back equations, which for nonflat `f` can differ from its pullback as a module.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971),
  (9.9.3.2) for the incidence conditions in the product and (9.9.4.1) for base change. Here
  the kernels increase along the list, so the quotient ranks run in the opposite order.
* Adapted from `Grassmannians.Refinement.IncidenceBaseChange` in Richard Eager's unpublished
  Lean formalization of Grassmannians.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

open Modules

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
  {n : ℕ} (q : Fin n → ℕ)

/-- The base-change comparison of the products of relative Grassmannians. It lies over `f` and
on each factor is the comparison `pullbackGrassmannianHom`. -/
noncomputable def pullbackGrassmannianProductHom :
    (grassmannianProduct ((Modules.pullback f).obj E) q).left ⟶ (E.grassmannianProduct q).left :=
  E.grassmannianProductLift q ((grassmannianProduct ((Modules.pullback f).obj E) q).hom ≫ f)
    (fun i ↦ grassmannianProductπ ((Modules.pullback f).obj E) q i ≫
      f.pullbackGrassmannianHom E (q i))
    (fun i ↦ by simp)

/-- The comparison of products lies over `f`, even for the empty list. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianProductHom_hom :
    f.pullbackGrassmannianProductHom E q ≫ (E.grassmannianProduct q).hom =
      (grassmannianProduct ((Modules.pullback f).obj E) q).hom ≫ f :=
  E.grassmannianProductLift_hom q _ _ _

/-- Comparing products and then projecting to the `i`th factor equals projecting and then
comparing the relative Grassmannians. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianProductHom_grassmannianProductπ (i : Fin n) :
    f.pullbackGrassmannianProductHom E q ≫ E.grassmannianProductπ q i =
      grassmannianProductπ ((Modules.pullback f).obj E) q i ≫ f.pullbackGrassmannianHom E (q i) :=
  E.grassmannianProductLift_π q _ _ _ i

/-- A tuple of morphisms to the relative Grassmannians of the pullback, composed with the
comparison of products, is the tuple of its composites with the comparisons on each factor. -/
@[reassoc (attr := simp)]
theorem grassmannianProductLift_pullbackGrassmannianProductHom {T : Scheme.{u}} (p : T ⟶ Y)
    (u : ∀ i, T ⟶ grassmannian ((Modules.pullback f).obj E) (q i))
    (hu : ∀ i, u i ≫ grassmannianToBase ((Modules.pullback f).obj E) (q i) = p) :
    grassmannianProductLift ((Modules.pullback f).obj E) q p u hu ≫
        f.pullbackGrassmannianProductHom E q =
      E.grassmannianProductLift q (p ≫ f) (fun i ↦ u i ≫ f.pullbackGrassmannianHom E (q i))
        (fun i ↦ by simp [reassoc_of% hu i]) := by
  apply grassmannianProduct_hom_ext <;> simp

/-- **Arbitrary base change for products of relative Grassmannians.** The product for the
pullback is the fibre product of the product for `E` with `Y` over `X`. -/
theorem isPullback_pullbackGrassmannianProductHom :
    IsPullback (grassmannianProduct ((Modules.pullback f).obj E) q).hom
      (f.pullbackGrassmannianProductHom E q) f (E.grassmannianProduct q).hom :=
  .of_isLimit_fan_over (E.grassmannianProductIsLimit q)
    (grassmannianProductIsLimit ((Modules.pullback f).obj E) q)
    (fun i ↦ f.isPullback_pullbackGrassmannianHom E (q i))
    (f.pullbackGrassmannianProductHom_hom E q)
    (f.pullbackGrassmannianProductHom_grassmannianProductπ E q)

/-- Comparing flag bundles and then recording the steps equals recording the steps and then
comparing the products of relative Grassmannians. -/
@[reassoc (attr := simp)]
theorem pullbackFlagBundleHom_flagBundleToGrassmannianProduct :
    f.pullbackFlagBundleHom E q ≫ E.flagBundleToGrassmannianProduct q =
      flagBundleToGrassmannianProduct ((Modules.pullback f).obj E) q ≫
        f.pullbackGrassmannianProductHom E q := by
  apply grassmannianProduct_hom_ext <;> simp

/-- The closed immersion of the flag bundle of the pullback into the product of relative
Grassmannians is the base change of the closed immersion of the flag bundle of `E`. -/
theorem isPullback_pullbackFlagBundleHom_flagBundleToGrassmannianProduct :
    IsPullback (f.pullbackFlagBundleHom E q)
      (flagBundleToGrassmannianProduct ((Modules.pullback f).obj E) q)
      (E.flagBundleToGrassmannianProduct q) (f.pullbackGrassmannianProductHom E q) := by
  refine IsPullback.of_bot ?_ (f.pullbackFlagBundleHom_flagBundleToGrassmannianProduct E q)
    (f.isPullback_pullbackGrassmannianProductHom E q).flip
  rw [flagBundleToGrassmannianProduct_hom, flagBundleToGrassmannianProduct_hom]
  exact (f.isPullback_pullbackFlagBundleHom E q).flip

/-- The inverse image of the ideal sheaf of the flag bundle in the product of relative
Grassmannians is the ideal sheaf of the flag bundle of the pullback. -/
@[simp]
theorem comap_ker_flagBundleToGrassmannianProduct_pullbackGrassmannianProductHom :
    (E.flagBundleToGrassmannianProduct q).ker.comap (f.pullbackGrassmannianProductHom E q) =
      (flagBundleToGrassmannianProduct ((Modules.pullback f).obj E) q).ker :=
  (IdealSheafData.ker_eq_comap_of_isPullback _
    (f.isPullback_pullbackFlagBundleHom_flagBundleToGrassmannianProduct E q).flip).symm

end AlgebraicGeometry.Scheme.Hom
