/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.TotalComplex
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Module.Submodule.ISupRange

/-!
# Elements of total complexes of bicomplexes of modules

The term of degree `i₁₂` of the total complex of a bicomplex of modules `K` is the coproduct of the
modules `(K.X i₁).X i₂` over the bidegrees `(i₁, i₂)` of total degree `i₁₂`. So it is spanned by
their images, for bicomplexes of any shape, and additive properties of its elements can be checked
on the elements of each bidegree.

## Main results

* `HomologicalComplex₂.total_induction`: induction on the elements of the total complex.
-/

public section

open CategoryTheory Limits

universe v u

namespace HomologicalComplex₂

variable {R : Type u} [Ring R] {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (K : HomologicalComplex₂ (ModuleCat.{v} R) c₁ c₂) {c₁₂ : ComplexShape I₁₂}
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂]

/-- A property of the elements of degree `i₁₂` of the total complex which is additive holds for all
of them as soon as it holds for the elements of each bidegree `(i₁, i₂)` of total degree `i₁₂`. -/
@[elab_as_elim]
theorem total_induction {i₁₂ : I₁₂} {motive : (K.total c₁₂).X i₁₂ → Prop}
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (ι : ∀ (i₁ : I₁) (i₂ : I₂) (h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = i₁₂) (x : (K.X i₁).X i₂),
      motive ((K.ιTotal c₁₂ i₁ i₂ i₁₂ h).hom x)) (x : (K.total c₁₂).X i₁₂) : motive x :=
  TauCeti.iSup_range_induction _
    (TauCeti.ModuleCat.iSup_range_eq_top_of_isColimit
      (K.toGradedObject.isColimitCofanMapObj (ComplexShape.π c₁ c₂ c₁₂) i₁₂))
    (fun ⟨⟨⟨i₁, i₂⟩, h⟩⟩ x ↦ ι i₁ i₂ h x) zero add x

end HomologicalComplex₂
