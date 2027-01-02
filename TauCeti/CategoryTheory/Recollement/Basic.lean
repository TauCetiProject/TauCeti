/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import TauCeti.CategoryTheory.Adjunction.Full
import TauCeti.CategoryTheory.Adjunction.IsZero
import TauCeti.CategoryTheory.EssentialImage

/-!
# Recollements

A recollement of a category `D` relative to `Z` and `U` consists of functors `i : Z ⥤ D` and
`j : D ⥤ U` with adjoints `iL ⊣ i ⊣ iR` and `jL ⊣ j ⊣ jR`, such that `i` and `jR` are fully
faithful and the objects sent to zero by `j` are those in the essential image of `i`. For sheaves
on a space with a closed subspace and its open complement, these functors are

  `i = i_*`, `iL = i^*`, `iR = i^!`, `j = j^*`, `jL = j_!`, `jR = j_*`.

The functors `i` and `j` are parameters and the adjoints are data. The definition makes sense for
any categories. Krause states it for triangulated categories, with exact functors, and notes that
recollements of abelian categories can be defined in the same way. If the categories are
triangulated and `i` and `j` are triangulated functors, it is equivalent to the definition of
Beilinson, Bernstein and Deligne, in which `j i = 0` and two distinguished triangles replace the
condition on the kernel. See the module
`TauCeti.CategoryTheory.Triangulated.Recollement.Triangle`.

For triangulated categories, if `i` is fully faithful with thick essential image, `j` is the
quotient of `D` by this image, and `j` has both adjoints, then `i` has both adjoints (Remarque 1.4.8
of Beilinson, Bernstein and Deligne). All four are data here, because in examples they are functors
that are already defined, such as `i^*` and `i^!`.

## Main definitions

* `TauCeti.CategoryTheory.Recollement`: a recollement with given functors `i` and `j`.
* `TauCeti.CategoryTheory.Recollement.op`: the opposite recollement, which exchanges `iL` with
  `iR` and `jL` with `jR`.
* `TauCeti.CategoryTheory.Recollement.reflectionIso`,
  `TauCeti.CategoryTheory.Recollement.coreflectionIso`: canonical isomorphisms
  `r₁.iL ⋙ i₁ ≅ r₂.iL ⋙ i₂` and `r₁.iR ⋙ i₁ ≅ r₂.iR ⋙ i₂` for two recollements sharing the same
  restriction functor `j`.

## Main results

* `TauCeti.CategoryTheory.Recollement.isZero_j_obj_iff`: `j X` is zero if and only if `X` is in
  the essential image of `i`.
* `TauCeti.CategoryTheory.Recollement.isZero_iL_obj_jL_obj`,
  `TauCeti.CategoryTheory.Recollement.isZero_iR_obj_jR_obj`: when `Z` has zero morphisms,
  `i^* j_! = 0` and `i^! j_* = 0`.

## References

* A. A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  1.4.3, pp. 44-45, and Remarque 1.4.8, p. 48. Errata 17-19 of the 2018 edition (p. 174) correct
  misprints in 1.4.3, where one of `j_*` and `j^*` is printed for the other. The definition here
  follows the corrected text.
* [H. Krause, *Localization theory for triangulated categories*,
  Sections 4.13 and 4.16](https://arxiv.org/abs/0806.1324v2)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti.CategoryTheory

variable {Z D U : Type*} [Category* Z] [Category* D] [Category* U]

/-- A recollement with functors `i : Z ⥤ D` and `j : D ⥤ U`: left and right adjoints of `i` and
of `j`, such that `i` and the right adjoint of `j` are fully faithful and the kernel of `j` is the
essential image of `i`. The left adjoint of `j` is then fully faithful too. -/
structure Recollement (i : Z ⥤ D) (j : D ⥤ U) where
  /-- The left adjoint of `i`, written `i^*` for sheaves. -/
  iL : D ⥤ Z
  /-- The right adjoint of `i`, written `i^!` for sheaves. -/
  iR : D ⥤ Z
  /-- The left adjoint of `j`, written `j_!` for sheaves. -/
  jL : U ⥤ D
  /-- The right adjoint of `j`, written `j_*` for sheaves. -/
  jR : U ⥤ D
  /-- The adjunctions `iL ⊣ i ⊣ iR`. -/
  adjI : Adjunction.Triple iL i iR
  /-- The adjunctions `jL ⊣ j ⊣ jR`. -/
  adjJ : Adjunction.Triple jL j jR
  full_i : i.Full
  faithful_i : i.Faithful
  full_jR : jR.Full
  faithful_jR : jR.Faithful
  /-- The objects sent to zero by `j` are those in the essential image of `i`. -/
  kernel_eq : j.kernel = i.essImage

namespace Recollement

variable {i : Z ⥤ D} {j : D ⥤ U} (r : Recollement i j)

attribute [instance] full_jR faithful_jR

/-- The left adjoint of `j` is full, because the right adjoint is fully faithful. -/
instance : r.jL.Full :=
  (r.adjJ.fullyFaithfulEquiv.symm (.ofFullyFaithful r.jR)).full

/-- The left adjoint of `j` is faithful, because the right adjoint is fully faithful. -/
instance : r.jL.Faithful :=
  (r.adjJ.fullyFaithfulEquiv.symm (.ofFullyFaithful r.jR)).faithful

include r in
/-- **The kernel of `j`.** The object `j X` is zero if and only if `X` is in the essential image
of `i`. -/
theorem isZero_j_obj_iff (X : D) : IsZero (j.obj X) ↔ i.essImage X :=
  (ObjectProperty.prop_inverseImage_iff IsZero j X).symm.trans
    (iff_of_eq (congrFun r.kernel_eq X))

include r in
/-- The composite `j i` is zero. -/
theorem isZero_j_obj_i_obj (z : Z) : IsZero (j.obj (i.obj z)) :=
  (r.isZero_j_obj_iff _).2 (i.obj_mem_essImage z)

/-- If `Z` has zero morphisms, `iL jL` is zero. For sheaves this is `i^* j_! = 0`. -/
@[simp]
theorem isZero_iL_obj_jL_obj [HasZeroMorphisms Z] (u : U) : IsZero (r.iL.obj (r.jL.obj u)) :=
  r.adjJ.adj₁.isZero_comp_left_obj r.adjI.adj₁ r.isZero_j_obj_i_obj u

/-- If `Z` has zero morphisms, `iR jR` is zero. For sheaves this is `i^! j_* = 0`. -/
@[simp]
theorem isZero_iR_obj_jR_obj [HasZeroMorphisms Z] (u : U) : IsZero (r.iR.obj (r.jR.obj u)) :=
  r.adjJ.adj₂.isZero_comp_right_obj r.adjI.adj₂ r.isZero_j_obj_i_obj u

/-- In a recollement with `[HasZeroMorphisms D]`, `Hom(jL u, i z) = 0`. -/
theorem jL_obj_hom_eq_zero [HasZeroMorphisms D] {u : U} {z : Z}
    (f : r.jL.obj u ⟶ i.obj z) : f = 0 :=
  r.adjJ.adj₁.eq_zero_of_isZero_right_obj (r.isZero_j_obj_i_obj z) f

/-- In a recollement with `[HasZeroMorphisms D]`, `Hom(i z, jR u) = 0`. -/
theorem hom_jR_obj_eq_zero [HasZeroMorphisms D] {u : U} {z : Z}
    (f : i.obj z ⟶ r.jR.obj u) : f = 0 :=
  r.adjJ.adj₂.eq_zero_of_isZero_left_obj (r.isZero_j_obj_i_obj z) f

/-- **The opposite recollement.** It exchanges `iL` with `iR` and `jL` with `jR`. -/
@[expose, simps]
protected def op : Recollement i.op j.op where
  iL := r.iR.op
  iR := r.iL.op
  jL := r.jR.op
  jR := r.jL.op
  adjI := r.adjI.op
  adjJ := r.adjJ.op
  full_i := have := r.full_i; inferInstance
  faithful_i := have := r.faithful_i; inferInstance
  full_jR := inferInstance
  faithful_jR := inferInstance
  kernel_eq := by
    ext X
    rw [Functor.essImage_op, ObjectProperty.op_iff, ← r.isZero_j_obj_iff]
    exact (ObjectProperty.prop_inverseImage_iff IsZero j.op X).trans ⟨IsZero.unop, IsZero.op⟩

section Comparison

variable {Z₁ Z₂ : Type*} [Category* Z₁] [Category* Z₂]
  {i₁ : Z₁ ⥤ D} {i₂ : Z₂ ⥤ D} {j : D ⥤ U}
  (r₁ : Recollement i₁ j) (r₂ : Recollement i₂ j)

/-- Canonical isomorphism `r₁.iL ⋙ i₁ ≅ r₂.iL ⋙ i₂` under `𝟭` between the reflection functors of
two recollements sharing the same restriction functor `j`. -/
noncomputable def reflectionIso : r₁.iL ⋙ i₁ ≅ r₂.iL ⋙ i₂ :=
  have := r₁.full_i
  have := r₂.full_i
  Adjunction.reflectionIsoOfEssImageEq r₁.adjI.adj₁ r₂.adjI.adj₁
    (r₁.kernel_eq.symm.trans r₂.kernel_eq)

/-- The reflection comparison of two recollements with the same `j` is compatible with the units. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_reflectionIso_hom_app (X : D) :
    r₁.adjI.adj₁.unit.app X ≫ (r₁.reflectionIso r₂).hom.app X = r₂.adjI.adj₁.unit.app X :=
  have := r₁.full_i
  have := r₂.full_i
  Adjunction.unit_app_comp_reflectionIsoOfEssImageEq_hom_app r₁.adjI.adj₁ r₂.adjI.adj₁
    (r₁.kernel_eq.symm.trans r₂.kernel_eq) X

/-- The inverse reflection comparison of two recollements with the same `j` is compatible with the
units. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_reflectionIso_inv_app (X : D) :
    r₂.adjI.adj₁.unit.app X ≫ (r₁.reflectionIso r₂).inv.app X = r₁.adjI.adj₁.unit.app X :=
  have := r₁.full_i
  have := r₂.full_i
  Adjunction.unit_app_comp_reflectionIsoOfEssImageEq_inv_app r₁.adjI.adj₁ r₂.adjI.adj₁
    (r₁.kernel_eq.symm.trans r₂.kernel_eq) X

/-- Canonical isomorphism `r₁.iR ⋙ i₁ ≅ r₂.iR ⋙ i₂` over `𝟭` between the coreflection functors of
two recollements sharing the same restriction functor `j`. -/
noncomputable def coreflectionIso : r₁.iR ⋙ i₁ ≅ r₂.iR ⋙ i₂ :=
  have := r₁.full_i
  have := r₂.full_i
  Adjunction.coreflectionIsoOfEssImageEq r₁.adjI.adj₂ r₂.adjI.adj₂
    (r₁.kernel_eq.symm.trans r₂.kernel_eq)

/-- The coreflection comparison of two recollements with the same `j` is compatible with the
counits. -/
@[reassoc (attr := simp)]
theorem coreflectionIso_hom_app_comp_counit_app (X : D) :
    (r₁.coreflectionIso r₂).hom.app X ≫ r₂.adjI.adj₂.counit.app X = r₁.adjI.adj₂.counit.app X :=
  have := r₁.full_i
  have := r₂.full_i
  Adjunction.coreflectionIsoOfEssImageEq_hom_app_comp_counit_app r₁.adjI.adj₂ r₂.adjI.adj₂
    (r₁.kernel_eq.symm.trans r₂.kernel_eq) X

/-- The inverse coreflection comparison of two recollements with the same `j` is compatible with
the counits. -/
@[reassoc (attr := simp)]
theorem coreflectionIso_inv_app_comp_counit_app (X : D) :
    (r₁.coreflectionIso r₂).inv.app X ≫ r₁.adjI.adj₂.counit.app X = r₂.adjI.adj₂.counit.app X :=
  have := r₁.full_i
  have := r₂.full_i
  Adjunction.coreflectionIsoOfEssImageEq_inv_app_comp_counit_app r₁.adjI.adj₂ r₂.adjI.adj₂
    (r₁.kernel_eq.symm.trans r₂.kernel_eq) X

end Comparison

end Recollement

end TauCeti.CategoryTheory
