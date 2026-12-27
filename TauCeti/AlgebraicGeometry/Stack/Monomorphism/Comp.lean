/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Monomorphism
public import TauCeti.AlgebraicGeometry.Stack.Representable.Comp

/-!
# Composites of monomorphisms of stacks in groupoids

A composite of monomorphisms of stacks in groupoids is a monomorphism (Stacks, Lemma 100.8.3
(04ZY)). Full faithfulness on fibres composes, and a composite of morphisms representable by
algebraic spaces is representable by algebraic spaces
(`TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.comp`).

## Main results

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsMonomorphism.comp`: a composite of
  monomorphisms is a monomorphism.

## References

* [Stacks Project, Lemma 100.8.3](https://stacks.math.columbia.edu/tag/04ZY)
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsMonomorphism

universe u

variable {X Y Z : StackInGroupoids.{u}} {f : Hom X Y} {g : Hom Y Z}

/-- **Composites of monomorphisms.** A composite of monomorphisms of stacks in groupoids is a
monomorphism (Stacks, Lemma 100.8.3 (04ZY)). -/
theorem comp (hf : f.IsMonomorphism) (hg : g.IsMonomorphism) :
    IsMonomorphism (Pseudofunctor.StrongTrans.vcomp f g) := by
  rw [Pseudofunctor.StrongTrans.vcomp_eq_comp]
  exact (isMonomorphism_iff _).2
    ⟨hf.isRepresentableBySpaces.comp hg.isRepresentableBySpaces,
      hf.isFiberwiseFullyFaithful.comp hg.isFiberwiseFullyFaithful⟩

end TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsMonomorphism
