/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.FinitePresentation
public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Diagonal
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Fpqc.Local
import TauCeti.AlgebraicGeometry.Stack.Representable.Cancel

/-!
# The diagonal of an algebraic stack is locally of finite type

The diagonal of an algebraic stack `X` is locally of finite type. For a smooth atlas `U ⟶ X`, the
projection `U ×_X U ⟶ U` is smooth, so `U ×_X U ⟶ U × U` is locally of finite type, and this is the
base change of the diagonal of `X` along the smooth cover `U × U ⟶ X × X`.

## Main results

* `TauCeti.AlgebraicGeometry.IsAlgebraicStack.locallyOfFiniteTypeSpace_diagonal`: the diagonal of
  an algebraic stack is locally of finite type.

## References

* [Stacks Project, Lemma 101.3.3](https://stacks.math.columbia.edu/tag/04XS)
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

variable {X : StackInGroupoids.{u}}

/-- **The diagonal of an algebraic stack is locally of finite type** (Stacks, Lemma 101.3.3
(04XS)). -/
@[stacks 04XS "(2), for the absolute diagonal"]
theorem IsAlgebraicStack.locallyOfFiniteTypeSpace_diagonal (hX : IsAlgebraicStack X) :
    RepresentableProperty Spaces.LocallyOfFiniteTypeSpace (StackInGroupoids.diagonal X) := by
  obtain ⟨U, a, ha⟩ := hX.atlas
  -- `U ×_X U ⟶ U × U ⟶ U` is smooth, so its first factor is locally of finite type.
  have h := (StackInGroupoids.representableProperty_fst_prodMap_comp_fst_iff a a).2
    (ha.locallyOfFiniteTypeSpace.baseChange a)
  exact (ha.representableProperty_diagonal_iff hX.diagonal).2
    (.of_postcomp (.ofSheafMap (.yoneda_obj _) (.yoneda_obj _) _) h)

end TauCeti.AlgebraicGeometry
