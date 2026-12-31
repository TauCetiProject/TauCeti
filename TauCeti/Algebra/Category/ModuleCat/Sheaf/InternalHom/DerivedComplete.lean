/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Homology.DerivedCategory.InternalHom.Adjunction
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Linear
public import TauCeti.CategoryTheory.Preadditive.Tower.Difference
import TauCeti.CategoryTheory.Adjunction.Linear
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Vanishing of the scalar telescope for derived internal Hom on a slice

The action of the section ring on sheaves on the slice is an input. In the geometric
application a section acts at an arrow into the slice by its restriction along that arrow.
The derived category carries the induced linear structure.

The scalar telescope of an object is the fibre of the product–difference map of its
tower of multiplications by the scalar. On a slice, a linear left adjoint to derived
internal Hom gives the comparison of the scalar towers and preservation of their products.
Thus a zero telescope in the second variable gives a zero telescope for derived internal Hom.

For the restriction of a global derived internal Hom, the identification with derived
internal Hom on the slice is an input. No completeness assumption on the first variable is
needed. The theorem `TauCeti.SheafOfModules.isZero_telescope_derivedInternalHom` assumes
countable products in the derived category and linearity of the tensor product on sheaves.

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
  (R : Sheaf J CommRingCat.{u}) (U : C)

variable [HasDerivedCategory.{w} (_root_.SheafOfModules.{u} (ringCatSheaf (R.over U)))]
  [HasProductsOfShape ℕ (DerivedCategory.{w} (_root_.SheafOfModules.{u} (ringCatSheaf (R.over U))))]
  [Linear (R.obj.obj (op U)) (_root_.SheafOfModules.{u} (ringCatSheaf (R.over U)))]
  [MonoidalLinear (R.obj.obj (op U)) (_root_.SheafOfModules.{u} (ringCatSheaf (R.over U)))]

/-- Let `K` and `L` be objects of the derived category on the slice over `U`. Suppose
the tensor product on sheaves on this slice is linear over the section ring and
`Z` is identified with `R𝓗om(K,L)`.
If the telescope of multiplication by `x` on `L` vanishes, so does the one on `Z`.
The two distinguished triangles exhibit the telescopes as fibres. -/
theorem isZero_telescope_derivedInternalHom (x : R.obj.obj (op U))
    (K L Z : DerivedCategory.{w} (_root_.SheafOfModules.{u} (ringCatSheaf (R.over U))))
    (e : ((derivedInternalHom (_root_.SheafOfModules.{u} (ringCatSheaf (R.over U)))).obj
      (op K)).obj L ≅ Z)
    {A B : DerivedCategory.{w} (_root_.SheafOfModules.{u} (ringCatSheaf (R.over U)))}
    {a : A ⟶ ∏ᶜ fun _ : ℕ ↦ L} {b : (∏ᶜ fun _ : ℕ ↦ L) ⟶ A⟦(1 : ℤ)⟧}
    {c : B ⟶ ∏ᶜ fun _ : ℕ ↦ Z} {d : (∏ᶜ fun _ : ℕ ↦ Z) ⟶ B⟦(1 : ℤ)⟧}
    (hL : Triangle.mk a (Functor.ofOpSequence (X := fun _ ↦ L)
      (fun _ ↦ x • 𝟙 L)).towerDifference b ∈ distTriang _)
    (hZ : Triangle.mk c (Functor.ofOpSequence (X := fun _ ↦ Z)
      (fun _ ↦ x • 𝟙 Z)).towerDifference d ∈ distTriang _)
    (hA : IsZero A) : IsZero B := by
  let 𝒜 := _root_.SheafOfModules.{u} (ringCatSheaf (R.over U))
  let H := (derivedInternalHom 𝒜).obj (op K)
  let S := ObjectProperty.ofObj
    (_root_.SheafOfModules.freeYonedaFunctor (ringCatSheaf (R.over U))).obj
  have hS : S.IsSeparating := _root_.SheafOfModules.isSeparating_freeYonedaFunctor _
  have hSacyclic (P : 𝒜) (hP : S P) (X : CochainComplex 𝒜 ℤ) (hX : X.Acyclic) :
      (((tensorRight P).mapHomologicalComplex _).obj X).Acyclic := by
    have : PreservesFiniteLimits (tensorLeft P) := by
      obtain ⟨V⟩ := hP
      exact _root_.SheafOfModules.preservesFiniteLimits_tensorLeft_freeYonedaFunctor_obj
        (R := R.over U) V
    exact hX.mapHomologicalComplex_tensorRight P
  let adj := derivedTensorInternalHomAdj (C := 𝒜) hS hSacyclic (derivedTensor 𝒜)
    (derivedTensorCounit 𝒜) K
  have : PreservesLimitsOfSize.{0, 0} H := adj.rightAdjoint_preservesLimits
  have : H.Additive := adj.right_adjoint_additive
  have : H.Linear (R.obj.obj (op U)) := adj.right_adjoint_linear _
  let F := Functor.ofOpSequence (X := fun _ ↦ L) (fun _ ↦ x • 𝟙 L)
  let G := Functor.ofOpSequence (X := fun _ ↦ Z) (fun _ ↦ x • 𝟙 Z)
  let α : F ⋙ H ⟶ G := NatTrans.ofOpSequence (fun _ ↦ e.hom)
    (fun n ↦ by
      -- The successor maps in both towers are scalar multiples of the identity.
      simp only [F, G, Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]
      -- The successor lemma leaves `ofOpSequence.obj` in the implicit endpoints of `H.map`.
      -- Both families are constant, so expose their values for the linearity rewrites.
      change H.map (x • 𝟙 L) ≫ e.hom = e.hom ≫ (x • 𝟙 Z)
      rw [H.map_smul x (𝟙 L), H.map_id]
      rw [Linear.smul_comp _ _ _ x (𝟙 (H.obj L)) e.hom, Linear.comp_smul _ _ _ e.hom x (𝟙 Z),
        Category.id_comp, Category.comp_id])
  have : IsIso α := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro i
    -- At i.unop the component of ofOpSequence reduces to the constant value e.hom.
    change IsIso e.hom
    exact e.isIso_hom
  exact (Triangle.isZero₁_iff_isIso₂ _ hZ).mpr
    (Functor.isIso_towerDifference_of_map H α ((Triangle.isZero₁_iff_isIso₂ _ hL).mp hA))

end TauCeti.SheafOfModules
