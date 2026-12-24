/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Gerbe

/-!
# Checks for the gerbe of torsors on the big site of a scheme

The objects of the big site `Over S` of a scheme `S : Scheme.{u}` are in `Type (u + 1)`, while the
sheaves `μ_n` and `𝔾ₘ` have values in `Type u`. Torsors under them form a gerbe by
`CategoryTheory.Sheaf.isGerbe_torsorPseudofunctor`, which has no hypothesis on the universe of the
values. For values in a universe above those of the site, the theorem is the one proved by gluing.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe w v u

namespace TauCeti.Examples

variable (S : Scheme.{u})

-- The torsors under the group sheaf `μ_n` on the big fpqc site form a gerbe.
example (n : ℕ) : (Sheaf.torsorPseudofunctor
    ((abelianSheafToGrpSheaf (fpqcTopology.over S)).obj (mu S n))).IsGerbe
      (fpqcTopology.over S) :=
  inferInstance

-- The torsors under the group sheaf `𝔾ₘ` on the big fpqc site form a gerbe.
example : (Sheaf.torsorPseudofunctor
    ((abelianSheafToGrpSheaf (fpqcTopology.over S)).obj (Gm S))).IsGerbe (fpqcTopology.over S) :=
  inferInstance

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

-- For values in `GrpCat.{max u v w}`, the two theorems are those proved by gluing.
example (G : Sheaf J GrpCat.{max u v w}) :
    Sheaf.isGerbe_torsorPseudofunctor G = Sheaf.isGerbe_torsorPseudofunctor_of_large.{w} G :=
  rfl

example (G : Sheaf J GrpCat.{max u v w}) :
    Sheaf.isStack_torsorPseudofunctor G = Sheaf.isStack_torsorPseudofunctor_of_large.{w} G :=
  rfl

end TauCeti.Examples
