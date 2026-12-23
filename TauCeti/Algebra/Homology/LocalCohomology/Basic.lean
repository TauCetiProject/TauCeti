/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Classes and vanishing of local cohomology

Mathlib defines the local cohomology module `H^i_I(M) = (localCohomology I i).obj M` of a module
`M` over a commutative ring `R` as the colimit over `n` of the `R`-modules `Extⁱ(R ⧸ Iⁿ, M)`, the
values of the functor `CategoryTheory.Abelian.linearExtFunctor R (ModuleCat R) i`. The colimit is
filtered, so every class of `H^i_I(M)` comes from a class of some `Extⁱ(R ⧸ Iⁿ, M)`
(`localCohomology.exists_ι_app_eq`); this reduces identities between maps out of `H^i_I(M)` to
computations with `Ext` classes. Also, `H^i_I(M)` vanishes as soon as each of these groups does.
In particular the local cohomology of the zero module vanishes in every degree over any
commutative ring, Noetherian or not: every `Extⁱ(R ⧸ Iⁿ, 0)` is an `Ext` group into a zero
object.

## Main results

* `localCohomology.exists_ι_app_eq`: every class of `H^i_I(M)` is the image of a class of some
  `Extⁱ(R ⧸ Iⁿ, M)`.
* `localCohomology.isZero_obj_of_forall_subsingleton_ext`: `H^i_I(M) = 0` if every
  `Extⁱ(R ⧸ Iⁿ, M)` vanishes.
* `localCohomology.isZero_obj_of_subsingleton`: `H^i_I(0) = 0` for every `i`.
-/

public section

universe u

open CategoryTheory Limits Abelian

namespace localCohomology

variable {R : Type u} [CommRing R]

/-- Every class of `H^i_I(M)` is the image of a class of `Extⁱ(R ⧸ Iⁿ, M)` for some `n`, under the
leg of the colimit defining `H^i_I(M)`: the colimit over `n` is filtered. -/
theorem exists_ι_app_eq (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R)
    (x : (localCohomology I i).obj M) :
    ∃ (t : ℕᵒᵖᵒᵖ) (e : ((diagram (idealPowersDiagram I) i).obj t).obj M),
      (colimit.ι (diagram (idealPowersDiagram I) i) t).app M e = x := by
  -- The forgetful functor preserves colimits indexed by `ℕᵒᵖᵒᵖ`, which is filtered and lives in
  -- `Type`, below the universe of `R`.
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} R)) :=
    preservesFilteredColimitsOfSize_shrink.{0, u, 0, u} _
  exact Concrete.isColimit_exists_rep _
    (isColimitOfPreserves ((evaluation _ _).obj M) (colimit.isColimit _)) x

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
