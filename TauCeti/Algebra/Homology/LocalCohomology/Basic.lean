/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Vanishing of local cohomology

Mathlib defines the local cohomology module `H^i_I(M) = (localCohomology I i).obj M` of a module
`M` over a commutative ring `R` as the colimit over `n` of the `R`-modules `Extⁱ(R ⧸ Iⁿ, M)`, the
values of the functor `CategoryTheory.Abelian.linearExtFunctor R (ModuleCat R) i`. So `H^i_I(M)`
vanishes as soon as each of these groups does. In particular the local cohomology of the zero
module vanishes in every degree over any commutative ring, Noetherian or not: every
`Extⁱ(R ⧸ Iⁿ, 0)` is an `Ext` group into a zero object.

## Main results

* `localCohomology.isZero_obj_of_forall_subsingleton_ext`: `H^i_I(M) = 0` if every
  `Extⁱ(R ⧸ Iⁿ, M)` vanishes.
* `localCohomology.isZero_obj_of_subsingleton`: `H^i_I(0) = 0` for every `i`.
-/

public section

universe u

open CategoryTheory Limits Abelian

namespace localCohomology

variable {R : Type u} [CommRing R]

/-- `H^i_I(M)` vanishes as soon as every `Extⁱ(R ⧸ Iⁿ, M)` does: by definition it is the colimit
over `n` of these groups. -/
theorem isZero_obj_of_forall_subsingleton_ext (I : Ideal R) (M : ModuleCat.{u} R) {i : ℕ}
    (hExt : ∀ n : ℕ, Subsingleton (Ext.{u} (ModuleCat.of R (R ⧸ I ^ n)) M i)) :
    IsZero ((localCohomology I i).obj M) := by
  -- The `n`-th term of the diagram is the `R`-module `Extⁱ(R ⧸ Iⁿ, M)` by definition of
  -- `localCohomology`, which is zero by `hExt n`.
  refine IsZero.of_iso ?_ (colimitObjIsoColimitCompEvaluation _ M)
  rw [IsZero.iff_id_eq_zero]
  exact colimit.hom_ext fun n ↦
    (ModuleCat.isZero_iff_subsingleton.2 (hExt n.unop.unop)).eq_of_src _ _

/-- **Local cohomology of the zero module vanishes.** For any commutative ring `R`, ideal `I` and
degree `i`, the local cohomology module `H^i_I(M)` of a zero module `M` is zero. -/
theorem isZero_obj_of_subsingleton (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) [Subsingleton M] :
    IsZero ((localCohomology I i).obj M) := by
  have hM : IsZero M := ModuleCat.isZero_iff_subsingleton.2 ‹_›
  -- Every `Extⁱ(R ⧸ Iⁿ, M)` is an `Ext` group into a zero object, hence zero.
  exact isZero_obj_of_forall_subsingleton_ext I M fun _ ↦
    TauCeti.subsingleton_ext_of_isZero_right _ hM i

end localCohomology
