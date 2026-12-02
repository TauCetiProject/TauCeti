/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly
public import TauCeti.CategoryTheory.GradedObject.Monoidal

/-!
# Short exact sequences of total complexes under exact coproducts

In degree `n` the total complex of a double complex is the coproduct of its terms on the
antidiagonal `n`. When coproducts of the shape of every antidiagonal are exact, as in a category
of modules, a short complex of double complexes which is short exact in each bidegree therefore
induces a short exact sequence of total complexes
(`HomologicalComplex₂.totalShortComplex_shortExact_of_hasExactColimitsOfShape`).

This complements `HomologicalComplex₂.totalShortComplex_shortExact`, which needs no exactness of
coproducts but asks for a splitting in each bidegree. Exactness of the coproducts cannot be
dropped when antidiagonals are infinite: for double complexes with zero differentials concentrated
on the antidiagonal `0`, the degree `0` map of total complexes is the coproduct of the maps in the
separate bidegrees, and in an abelian category whose countable coproducts are not exact some such
coproduct of monomorphisms is not a monomorphism.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C] {I₁ I₂ I₁₂ : Type*}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] (S : ShortComplex (HomologicalComplex₂ C c₁ c₂))
  [S.X₁.HasTotal c₁₂] [S.X₂.HasTotal c₁₂] [S.X₃.HasTotal c₁₂]

/-- With exact coproducts of the shape of every antidiagonal, a short complex of double complexes
which is short exact in each bidegree induces a short exact sequence of total complexes. -/
lemma totalShortComplex_shortExact_of_hasExactColimitsOfShape
    [∀ n, HasColimitsOfShape (Discrete (ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) C]
    [∀ n, HasExactColimitsOfShape (Discrete (ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) C]
    (hS : ∀ i₁ i₂, ((S.map (HomologicalComplex.eval _ c₁ i₁)).map
      (HomologicalComplex.eval C c₂ i₂)).ShortExact) :
    (totalShortComplex c₁₂ S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  -- the degree `n` part is the coproduct over the antidiagonal `n` of the bidegree sequences
  let T : ShortComplex (GradedObject (I₁ × I₂) C) :=
    ShortComplex.mk (toGradedObjectMap S.f) (toGradedObjectMap S.g) (by
      ext ⟨i₁, i₂⟩
      simp [← HomologicalComplex.comp_f, S.zero])
  -- degree `n` of `total.map φ` is `GradedObject.mapMap (toGradedObjectMap φ) _ n` by definition
  -- (Mathlib's `total.forget_map`)
  exact GradedObject.shortExact_mapMap T (ComplexShape.π c₁ c₂ c₁₂) n fun ⟨i₁, i₂⟩ ↦ hS i₁ i₂

end HomologicalComplex₂
