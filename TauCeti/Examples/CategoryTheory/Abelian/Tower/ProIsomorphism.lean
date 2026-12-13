/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Replete
public import TauCeti.CategoryTheory.Abelian.Tower.ProIsomorphism

/-!
# Check: the torsion subtower of a pro-torsion tower of abelian groups

For a tower `F` of abelian groups that is pro-`r`-torsion
(`CategoryTheory.Functor.IsProTorsionBy`), the inclusion of the subtower `n ↦ F_n[r]` of
`r`-torsion is a pro-isomorphism (`CategoryTheory.Functor.proIsomorphisms_kernel_ι_smul_id_iff`).
Countable products of abelian groups are exact, so the inclusion induces isomorphisms on `lim` and
on `lim¹`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.Examples.ProIsomorphismTowers

variable (F : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ) (r : ℤ) (hF : F.IsProTorsionBy r)

include hF

/-- The `r`-torsion subtower of a pro-`r`-torsion tower of abelian groups has the same `lim`. -/
example : IsIso (Functor.towerLimMap (kernel.ι (r • 𝟙 F))) :=
  Functor.isIso_towerLimMap_of_proIsomorphisms _
    ((Functor.proIsomorphisms_kernel_ι_smul_id_iff r F).2 hF)

/-- The `r`-torsion subtower of a pro-`r`-torsion tower of abelian groups has the same `lim¹`. -/
example : IsIso (Functor.towerLimOneMap (kernel.ι (r • 𝟙 F))) :=
  Functor.isIso_towerLimOneMap_of_proIsomorphisms _
    ((Functor.proIsomorphisms_kernel_ι_smul_id_iff r F).2 hF)

end TauCeti.Examples.ProIsomorphismTowers
