/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Acyclic
public import TauCeti.Algebra.Homology.DerivedCategory.InternalHom.Adjunction
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Linear
public import TauCeti.CategoryTheory.Functor.OfSequence
public import TauCeti.CategoryTheory.Preadditive.Tower.Difference
import TauCeti.CategoryTheory.Adjunction.Linear
import TauCeti.CategoryTheory.Triangulated.HomotopyLimit

/-!
# Vanishing of the scalar telescope for derived internal Hom

Let `R` be a sheaf of commutative rings on a small site. Let a ring `S` act linearly on
sheaves of `R`-modules, compatibly with the tensor product. The derived category carries
the induced linear structure.

The scalar telescope of an object is the fibre of the product–difference map of its
tower of multiplications by a scalar. Derived internal Hom is linear and preserves products in the
second variable, since it has a linear left adjoint.
By `CategoryTheory.Functor.isZero_of_distTriang_towerDifference_smul`, a zero telescope in the
second variable gives a zero telescope for derived internal Hom.
This is `CategoryTheory.Sheaf.isZero_telescope_derivedInternalHom`. It assumes the countable
products of the two constant families that occur, and no completeness of the first variable.

The sheaf `R` can be the restriction `R.over U` to a slice, with `S` the ring of sections
over `U`. The action of this ring is an input. In the intended application a section acts at an
arrow into `U` by its restriction along that arrow. The object `Z` in the theorem can then be the
restriction of a global derived internal Hom, and its identification with derived internal Hom on
the slice is also an input.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  Lemma 3.4.11.
* `TauCeti.AlgebraicGeometry.Coherent.derivedTensorInternalHomAdj` uses the same flat
  separating family on the small site of a scheme.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated

universe u w

namespace TauCeti.SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

/-- Let `K` and `L` be objects of the derived category of sheaves of modules over `R`. Suppose
the ring `S` acts linearly on sheaves of modules, the tensor product is linear over `S`, and
`Z` is identified with `R𝓗om(K,L)`. Suppose the countable products of copies of `L` and of `Z`
exist. If the telescope of multiplication by `x : S` on `L` vanishes, so does the one on `Z`.
The two distinguished triangles exhibit the telescopes as fibres. -/
theorem _root_.CategoryTheory.Sheaf.isZero_telescope_derivedInternalHom
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (_root_.SheafOfModules.{u} (ringCatSheaf R))]
    {S : Type*} [Ring S] [Linear S (_root_.SheafOfModules.{u} (ringCatSheaf R))]
    [MonoidalLinear S (_root_.SheafOfModules.{u} (ringCatSheaf R))] (x : S)
    (K L Z : DerivedCategory.{w} (_root_.SheafOfModules.{u} (ringCatSheaf R)))
    [HasProduct fun _ : ℕ ↦ L] [HasProduct fun _ : ℕ ↦ Z]
    (e : ((derivedInternalHom (_root_.SheafOfModules.{u} (ringCatSheaf R))).obj (op K)).obj L ≅ Z)
    {A B : DerivedCategory.{w} (_root_.SheafOfModules.{u} (ringCatSheaf R))}
    {a : A ⟶ ∏ᶜ fun _ : ℕ ↦ L} {b : (∏ᶜ fun _ : ℕ ↦ L) ⟶ A⟦(1 : ℤ)⟧}
    {c : B ⟶ ∏ᶜ fun _ : ℕ ↦ Z} {d : (∏ᶜ fun _ : ℕ ↦ Z) ⟶ B⟦(1 : ℤ)⟧}
    (hL : Triangle.mk a (Functor.ofOpSequence (X := fun _ ↦ L)
      (fun _ ↦ x • 𝟙 L)).towerDifference b ∈ distTriang _)
    (hZ : Triangle.mk c (Functor.ofOpSequence (X := fun _ ↦ Z)
      (fun _ ↦ x • 𝟙 Z)).towerDifference d ∈ distTriang _)
    (hA : IsZero A) : IsZero B := by
  let 𝒜 := _root_.SheafOfModules.{u} (ringCatSheaf R)
  let H := (derivedInternalHom 𝒜).obj (op K)
  let P := ObjectProperty.ofObj
    (_root_.SheafOfModules.freeYonedaFunctor (ringCatSheaf R)).obj
  have hP : P.IsSeparating := _root_.SheafOfModules.isSeparating_freeYonedaFunctor _
  let adj := derivedTensorInternalHomAdj (C := 𝒜) hP
    (_root_.SheafOfModules.acyclic_tensorRight_of_ofObj_freeYonedaFunctor_obj R)
    (derivedTensor 𝒜) (derivedTensorCounit 𝒜) K
  have : PreservesLimitsOfSize.{0, 0} H := adj.rightAdjoint_preservesLimits
  have : H.Additive := adj.right_adjoint_additive
  have : H.Linear S := adj.right_adjoint_linear _
  exact H.isZero_of_distTriang_towerDifference_smul x e hL hZ hA

end TauCeti.SheafOfModules
