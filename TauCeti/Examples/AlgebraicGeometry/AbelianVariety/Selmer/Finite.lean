/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Selmer.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero

/-!
# Examples: finiteness of Selmer groups of abelian varieties

* The `2`-torsion of the Tate–Shafarevich group is finite.
* The `0`-torsion of the Tate–Shafarevich group is the whole group, so without the hypothesis
  `n ≠ 0` the statement about the `n`-torsion would say that the whole group is finite.
* On an abelian variety of dimension zero `[0]` is an isogeny, so its Selmer group is finite.
* The Tate–Shafarevich group of an abelian variety isogenous to the trivial one is finite.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

universe u

namespace TauCeti.Examples.AbelianVarietySelmerFinite

variable {K : Type u} [Field K] [NumberField K] (A : AbelianVariety K)

/-- `Sha(A/K)[2]` is finite. -/
example : Finite (AddSubgroup.torsionBy A.classicalSha 2) :=
  A.finite_torsionBy_classicalSha two_ne_zero

/-- The `0`-torsion of the Tate–Shafarevich group is the whole group. -/
example : AddSubgroup.torsionBy A.classicalSha 0 = ⊤ :=
  eq_top_iff.2 fun x _ ↦ (Submodule.mem_torsionBy_iff _ _).2 (zero_smul ℤ x)

/-- In dimension zero the Selmer group of `[0]` is finite. -/
example (hA : A.dim = 0) : Finite (numberFieldSelmerGroup (mulBy A 0)) :=
  ((isIsogeny_mulBy_zero_iff A).2 hA).finite_numberFieldSelmerGroup

/-- An abelian variety isogenous to the trivial one has finite Tate–Shafarevich group. -/
example {φ : A ⟶ trivial K} (hφ : IsIsogeny φ) : Finite A.classicalSha :=
  hφ.finite_classicalSha_iff.2 inferInstance

/-- The same for the group defined with the coefficients `A(Kˢ)` at every place. -/
example {φ : A ⟶ trivial K} (hφ : IsIsogeny φ) : Finite A.sha :=
  hφ.finite_sha_iff.2 inferInstance

end TauCeti.Examples.AbelianVarietySelmerFinite
