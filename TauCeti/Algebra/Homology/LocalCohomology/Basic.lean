/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Classes and vanishing of local cohomology

Mathlib defines the local cohomology module `H^i_I(M) = (localCohomology I i).obj M` of a module
`M` over a commutative ring `R` as the colimit over `n` of the `R`-modules `Extⁱ(R ⧸ Iⁿ, M)`, the
values of the functor `CategoryTheory.Abelian.linearExtFunctor R (ModuleCat R) i`. The colimit is
filtered, so every class of `H^i_I(M)` comes from a class of some `Extⁱ(R ⧸ Iⁿ, M)` under the leg
`localCohomology.ιApp` of the colimit (`localCohomology.exists_ιApp_eq`); this reduces identities
between maps out of `H^i_I(M)` to computations with `Ext` classes. Also, `H^i_I(M)` vanishes as
soon as each of these groups does. In particular the local cohomology of the zero module vanishes
in every degree over any commutative ring, Noetherian or not: every `Extⁱ(R ⧸ Iⁿ, 0)` is an `Ext`
group into a zero object. Every class of `H^i_I(M)` is killed by a power of `I`, because `Iⁿ`
annihilates `R ⧸ Iⁿ` and hence `Extⁱ(R ⧸ Iⁿ, M)`: local cohomology is `I`-power torsion.

## Main definitions

* `localCohomology.ιApp I i t M`: the leg `Extⁱ(R ⧸ Iⁿ, M) ⟶ H^i_I(M)` of the colimit, natural in
  `M` (`localCohomology.ιApp_naturality`).

## Main results

* `localCohomology.exists_ιApp_eq`: every class of `H^i_I(M)` is the image of a class of some
  `Extⁱ(R ⧸ Iⁿ, M)`.
* `localCohomology.isZero_obj_of_forall_subsingleton_ext`: `H^i_I(M) = 0` if every
  `Extⁱ(R ⧸ Iⁿ, M)` vanishes.
* `localCohomology.isZero_obj_of_subsingleton`: `H^i_I(0) = 0` for every `i`.
* `localCohomology.primaryComponent_obj_eq_top`: `H^i_I(M)` is `I`-power torsion, that is, its
  `I`-primary component `Ideal.primaryComponent` is everything.
-/

public section

universe u

open CategoryTheory Limits Abelian

namespace localCohomology

variable {R : Type u} [CommRing R]

/-- The leg `Extⁱ(R ⧸ Iⁿ, M) ⟶ H^i_I(M)` of index `t` (for `t = n`) of the colimit defining local
cohomology: the component at `M` of `colimit.ι (diagram (idealPowersDiagram I) i) t`, with its
target written as `(localCohomology I i).obj M`. Since `localCohomology` is a definition, the
colimit leg itself has the target `(colimit _).obj M`, and statements written with it cannot be
rewritten inside expressions about `(localCohomology I i).obj M`. -/
noncomputable abbrev ιApp (I : Ideal R) (i : ℕ) (t : ℕᵒᵖᵒᵖ) (M : ModuleCat.{u} R) :
    ((diagram (idealPowersDiagram I) i).obj t).obj M ⟶ (localCohomology I i).obj M :=
  (colimit.ι (diagram (idealPowersDiagram I) i) t).app M

/-- The legs `localCohomology.ιApp` are natural in the module. -/
@[reassoc]
theorem ιApp_naturality (I : Ideal R) (i : ℕ) (t : ℕᵒᵖᵒᵖ) {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    ((diagram (idealPowersDiagram I) i).obj t).map f ≫ ιApp I i t N =
      ιApp I i t M ≫ (localCohomology I i).map f :=
  (colimit.ι (diagram (idealPowersDiagram I) i) t).naturality f

/-- The map `H^i_I(f)` sends the class of `e : Extⁱ(R ⧸ Iⁿ, M)` to the class of `e` followed by
`f`. -/
theorem map_ιApp_apply (I : Ideal R) (i : ℕ) (t : ℕᵒᵖᵒᵖ) {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (e : ((diagram (idealPowersDiagram I) i).obj t).obj M) :
    (localCohomology I i).map f (ιApp I i t M e) =
      ιApp I i t N ((e : Ext ((ringModIdeals (idealPowersDiagram I)).obj t.unop) M i).comp
        (Ext.mk₀ f) (add_zero i)) :=
  -- the diagram acts on `Ext` classes by composition (`linearExtFunctorObj_map`)
  (ConcreteCategory.congr_hom (ιApp_naturality I i t f) e).symm

/-- Every class of `H^i_I(M)` is the image of a class of `Extⁱ(R ⧸ Iⁿ, M)` for some `n`, under the
leg `localCohomology.ιApp` of the colimit defining `H^i_I(M)`: the colimit over `n` is filtered. -/
theorem exists_ιApp_eq (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R)
    (x : (localCohomology I i).obj M) :
    ∃ (t : ℕᵒᵖᵒᵖ) (e : ((diagram (idealPowersDiagram I) i).obj t).obj M), ιApp I i t M e = x :=
  IsColimit.exists_ι_apply_eq_of_cocone_objs
    (isColimitOfPreserves ((evaluation _ _).obj M) (colimit.isColimit _))
    IsFilteredOrEmpty.cocone_objs x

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

/-- **Local cohomology is `I`-power torsion.** Every class of `H^i_I(M)` is killed by a power of
`I`: a class coming from `Extⁱ(R ⧸ Iⁿ, M)` is killed by `Iⁿ`, which annihilates `R ⧸ Iⁿ`. -/
@[simp]
theorem primaryComponent_obj_eq_top (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    I.primaryComponent ((localCohomology I i).obj M) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨t, e, rfl⟩ := exists_ιApp_eq I i M x
  refine (Ideal.primaryComponent_mem _ _ _).mpr
    ⟨t.unop.unop, (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ ?_⟩
  have ha : (a : R) ∈ Module.annihilator R (R ⧸ I ^ t.unop.unop) := by
    rw [Ideal.annihilator_quotient]
    exact a.property
  rw [← map_smul, Ext.smul_eq_zero_of_mem_annihilator_left ha, map_zero]

end localCohomology
