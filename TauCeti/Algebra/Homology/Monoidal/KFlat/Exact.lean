/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import TauCeti.Algebra.Homology.CyclesComplex
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor

/-!
# K-flat complexes when the tensor product is exact

Let `C` be an abelian monoidal category whose tensor product is exact in each variable, for
instance vector spaces over a field. If countable coproducts in `C` are exact and commute with
tensoring on the right, then every cochain complex in `C` is K-flat, with no boundedness condition.

When every cochain complex is K-flat and `C` is braided, the quasi-isomorphisms are stable under
tensoring with an arbitrary complex on either side. In other words they form a monoidal class of
morphisms, which is the hypothesis under which Mathlib's `CategoryTheory.LocalizedMonoidal` puts a
monoidal structure on a localization, here the derived category.

## Main results

* `CochainComplex.isKFlat_of_forall_flat`: every cochain complex is K-flat when the tensor product
  is exact in each variable.
* `TauCeti.isMonoidal_quasiIso_of_forall_isKFlat`: if every cochain complex is K-flat, the
  quasi-isomorphisms are a monoidal class of morphisms.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* [Stacks Project, Tag 06XZ](https://stacks.math.columbia.edu/tag/06XZ), K-flat complexes.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- Every cochain complex is K-flat when the tensor product is exact in each variable, and
countable coproducts are exact and commute with tensoring on the right. No boundedness is
required. -/
theorem CochainComplex.isKFlat_of_forall_flat [∀ K L : CochainComplex C ℤ, HasTensor K L]
    [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteLimits (tensorRight X)]
    [∀ X : C, PreservesFiniteColimits (tensorRight X)]
    [HasColimitsOfShape (Discrete ℤ) C] [HasExactColimitsOfShape (Discrete ℤ) C]
    [∀ X : C, PreservesColimitsOfShape (Discrete ℤ) (tensorRight X)]
    (K : CochainComplex C ℤ) : K.IsKFlat := by
  -- the pairs `(p, q)` with `p + q = n` are indexed by `p`
  let e (n : ℤ) : ℤ ≃ (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {n} : Set (ℤ × ℤ)) :=
    { toFun p := ⟨(p, n - p), add_sub_cancel p n⟩
      invFun x := x.val.1
      left_inv _ := rfl
      right_inv x := Subtype.ext (Prod.ext rfl (sub_eq_of_eq_add' (Eq.symm x.property))) }
  have (n : ℤ) := hasColimitsOfShape_of_equivalence (C := C) (Discrete.equivalence (e n))
  have (n : ℤ) := HasExactColimitsOfShape.of_domain_equivalence C (Discrete.equivalence (e n))
  -- `K` is an extension of `K / Z(K)` by the cycles `Z(K)`. Both have zero differentials, and the
  -- extension stays exact after tensoring with any `A` because the terms of `A` are flat.
  have h₁ : IsKFlat K.cyclesComplexShortComplex.X₁ :=
    isKFlat_of_d_eq_zero _ K.cyclesComplexShortComplex_X₁_d
  have h₃ : IsKFlat K.cyclesComplexShortComplex.X₃ :=
    isKFlat_of_d_eq_zero _ K.cyclesComplexShortComplex_X₃_d
  have h₂ : IsKFlat K.cyclesComplexShortComplex.X₂ := ⟨fun A hA ↦
    (shortExact_tensorRightShortComplex_of_preservesFiniteLimits A
      K.cyclesComplexShortComplex_shortExact).acyclic_X₂ (h₁.acyclic_tensor A hA)
        (h₃.acyclic_tensor A hA)⟩
  rwa [cyclesComplexShortComplex_X₂] at h₂

/-- If every cochain complex in a braided category is K-flat, the quasi-isomorphisms of cochain
complexes are a monoidal class of morphisms: the tensor product of a quasi-isomorphism with any
complex, on either side, is a quasi-isomorphism. -/
theorem TauCeti.isMonoidal_quasiIso_of_forall_isKFlat [BraidedCategory C]
    [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
    [∀ X₁ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
    [∀ X₂ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
    [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    [∀ K : CochainComplex C ℤ, K.IsKFlat] :
    MorphismProperty.IsMonoidal (quasiIso C (.up ℤ)) where
  whiskerLeft K _ _ f hf := by
    rw [mem_quasiIso_iff] at hf ⊢
    exact CochainComplex.quasiIso_whiskerLeft K f
  whiskerRight f hf K := by
    rw [mem_quasiIso_iff] at hf ⊢
    exact CochainComplex.quasiIso_whiskerRight K f
