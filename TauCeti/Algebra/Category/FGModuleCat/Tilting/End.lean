/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Projectivization
public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Basic
public import TauCeti.CategoryTheory.Preadditive.Projectivization.Resolution
import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Projective
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic

/-!
# A tilting module over its endomorphism ring

For a classical tilting left module `T` over a left Noetherian ring `A`, write
`B = (End T)ᵐᵒᵖ`. The right `B`-module `T` has a resolution by finite projectives
of length at most its projective dimension over `A`. We work with the equivalent
left action of `End T`, without any Noetherian hypothesis on the endomorphism ring.

## References

* Y. Miyashita, *Tilting modules of finite projective dimension*, Mathematische
  Zeitschrift **193** (1986), 113–146, §1.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty Opposite TauCeti

universe u

attribute [local instance] hasExt_of_enoughProjectives

variable {A : Type u} [Ring A] {T : FGModuleCat.{u} A} [IsNoetherianRing A]

/-- A projective dimension bound on a classical tilting module over `A` gives a
resolution of the same length by finitely generated projectives over its endomorphism ring. -/
theorem IsClassicalTilting.hasFiniteResolutionOfLength_overEnd
    (hT : T.IsClassicalTilting) {n : ℕ} (hd : HasProjectiveDimensionLE T n) :
    (finiteProjectiveModules (End T)).hasFiniteResolutionOfLength n T.overEnd := by
  have h := (hT.hasFiniteCoresolutionOfLength_iff n).2 hd
  exact ObjectProperty.prop_of_iso _ T.regularHomIsoOverEnd
    (h.map_preadditiveYonedaObj.{u} hT.selfExt)

/-- The right projective dimension of a tilting bimodule over the opposite
endomorphism ring is at most its left projective dimension. -/
theorem IsClassicalTilting.projectiveDimension_overEnd_le (hT : T.IsClassicalTilting) :
    projectiveDimension T.overEnd ≤ projectiveDimension T := by
  refine projectiveDimension_le_projectiveDimension_iff.2 fun n hn ↦ ?_
  cases n with
  | zero =>
    rw [hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton]
    exact isZero_iff_subsingleton.mp ((hasProjectiveDimensionLT_zero_iff_isZero T).mp hn)
  | succ n =>
    exact (hasFiniteResolutionOfLength.monotone
      (finiteProjectiveModules_le_categoryTheory_isProjective (End T)) _
      (hT.hasFiniteResolutionOfLength_overEnd (n := n) hn)).hasProjectiveDimensionLE

end FGModuleCat
