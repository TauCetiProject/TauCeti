/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import TauCeti.CategoryTheory.Preadditive.Telescope

import Mathlib.Algebra.Category.Grp.AB
import TauCeti.CategoryTheory.Abelian.Telescope
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation

/-!
# Sequential telescopes in module categories

Sequential colimits in the module category are exact pointwise. Hence the general
telescope theorem applies to any colimit cocone in this category.

Dimension shifting along the telescope gives projective dimension `< n + 1` on `c.pt` whenever
`∐ D.obj` has projective dimension `< n`
(`TauCeti.ModCat.hasProjectiveDimensionLT_succ_of_isColimit'`).
When `ModCat.{w} C` has enough projectives and every stage `D.obj i` has projective dimension `< n`,
the exactness of coproducts discharges the coproduct hypothesis
(`TauCeti.ModCat.hasProjectiveDimensionLT_succ_of_isColimit`).

## References

* C. U. Jensen, *On homological dimensions of rings with countably generated ideals*,
  Math. Scand. 18 (1966), 97–105, Lemma 2, pp. 98–100.
* B. L. Osofsky, *Upper bounds on homological dimensions*,
  Nagoya Math. J. 32 (1968), 315–322, §1, Lemma 1.2, p. 316.
-/

public section

universe w v u

open CategoryTheory Category Limits Opposite

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- If the coproduct of the stages of a sequential diagram has projective dimension `< n`, then
the point of any colimit cocone has projective dimension `< n + 1`. -/
theorem hasProjectiveDimensionLT_succ_of_isColimit' (D : ℕ ⥤ ModCat.{w} C) {c : Cocone D}
    (hc : IsColimit c) (n : ℕ) [HasProjectiveDimensionLT (∐ D.obj) n] :
    HasProjectiveDimensionLT c.pt (n + 1) := by
  exact hasProjectiveDimensionLT_succ_of_isColimit_nat_of_coproduct D hc n

/-- The colimit of a sequence of modules of projective dimension `< n` has projective dimension
`< n + 1`. In terms of `HasProjectiveDimensionLE`, a sequential colimit of modules of projective
dimension at most `d` has projective dimension at most `d + 1`. -/
theorem hasProjectiveDimensionLT_succ_of_isColimit [EnoughProjectives (ModCat.{w} C)]
    (D : ℕ ⥤ ModCat.{w} C) {c : Cocone D} (hc : IsColimit c) (n : ℕ)
    (h : ∀ i, HasProjectiveDimensionLT (D.obj i) n) :
    HasProjectiveDimensionLT c.pt (n + 1) := by
  have : HasProjectiveDimensionLT (∐ D.obj) n :=
    hasProjectiveDimensionLT_of_isColimit_cofan (coproductIsCoproduct D.obj) n h
  exact hasProjectiveDimensionLT_succ_of_isColimit' D hc n

end TauCeti.ModCat
