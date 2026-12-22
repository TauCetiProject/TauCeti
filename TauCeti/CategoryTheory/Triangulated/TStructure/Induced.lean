/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact

/-!
# t-exact functors into a subcategory with an induced t-structure

Let `P` be a triangulated subcategory of a pretriangulated category `C` on which a t-structure `t`
of `C` induces the t-structure `P.tStructure t`. A triangulated functor `F : C' ⥤ C` with values
in `P` factors through `P` as `P.lift F hF`. Since an object of `P` is `≤ n` (resp. `≥ n`) for
the induced t-structure exactly when it is so in `C`, this factorization is left, right or fully
t-exact as soon as `F` is.

## Main results

* `CategoryTheory.ObjectProperty.leftTExact_lift`, `CategoryTheory.ObjectProperty.rightTExact_lift`
  and `CategoryTheory.ObjectProperty.tExact_lift`: the factorization `P.lift F hF` of a left,
  right or fully t-exact functor `F` with values in `P` is left, right or fully t-exact for the
  induced t-structure.
* `CategoryTheory.ObjectProperty.tExact_ι`: the inclusion of `P` is t-exact.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

namespace CategoryTheory.ObjectProperty

variable {C C' : Type*} [Category* C] [Category* C'] [Preadditive C] [Preadditive C']
  [HasZeroObject C] [HasZeroObject C'] [HasShift C ℤ] [HasShift C' ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C] [Pretriangulated C']
  (P : ObjectProperty C) [P.IsTriangulated] (t : TStructure C) [P.HasInducedTStructure t]
  (t' : TStructure C') (F : C' ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] (hF : ∀ X, P (F.obj X))

/-- The factorization through `P` of a left t-exact functor with values in `P` is left t-exact
for the induced t-structure on `P`. -/
instance leftTExact_lift [F.LeftTExact t' t] : (P.lift F hF).LeftTExact t' (P.tStructure t) :=
  .mk _ _ _ fun X _ ↦ (P.tStructure_isGE_iff t _ 0).2 (F.isGE_obj t' t X 0)

/-- The factorization through `P` of a right t-exact functor with values in `P` is right t-exact
for the induced t-structure on `P`. -/
instance rightTExact_lift [F.RightTExact t' t] : (P.lift F hF).RightTExact t' (P.tStructure t) :=
  .mk _ _ _ fun X _ ↦ (P.tStructure_isLE_iff t _ 0).2 (F.isLE_obj t' t X 0)

/-- The factorization through `P` of a t-exact functor with values in `P` is t-exact for the
induced t-structure on `P`. -/
instance tExact_lift [F.TExact t' t] : (P.lift F hF).TExact t' (P.tStructure t) := {}

/-- The inclusion of `P` is t-exact for the induced t-structure on `P`. In particular the
truncations of the induced t-structure are those of `t`, by `CategoryTheory.Functor.truncLECompIso`
and `CategoryTheory.Functor.truncGECompIso`. -/
instance tExact_ι : P.ι.TExact (P.tStructure t) t where
  rightTExact := .mk _ _ _ fun X hX ↦ (P.tStructure_isLE_iff t X 0).1 hX
  leftTExact := .mk _ _ _ fun X hX ↦ (P.tStructure_isGE_iff t X 0).1 hX

end CategoryTheory.ObjectProperty
