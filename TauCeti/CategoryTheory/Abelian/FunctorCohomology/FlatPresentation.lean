/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.Algebra.Category.Grp.FunctorTensor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Flat-valued projective presentations of functors to abelian groups

Every functor `M : C ⥤ AddCommGrpCat` admits a short exact sequence `0 → K → P → M → 0` with `P`
projective and both `P` and `K` having flat values
(`CategoryTheory.Abelian.exists_flat_projective_shortExact`).
The projective functor `P` is constructed as a coproduct of free abelian functors on corepresentable
functors, so its projectivity follows from `CategoryTheory.projective_free` and its flatness from
the fact that free abelian group functors preserve coproducts and take free values.

## References

* `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  files `src/Lib/General/Algebra/LongExactSequences.lean` (`New.Variety.exists_acyclic_cover`) and
  `src/Lib/Cohomology/TorsionTheories.lean` (the flat-kernel step of
  `New.Variety.exists_isTensorClass`). Adapted and generalized from these declarations.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Abelian

/-- Every functor `M : C ⥤ AddCommGrpCat.{max u v w}` admits an epimorphism from a coproduct of
free abelian functors on corepresentable functors `uliftCoyoneda`. -/
lemma exists_epi_coproduct_free_uliftCoyoneda {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    ∃ (ι : Type (max u v w)) (c : ι → C)
      (p : (∐ fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i)) ⋙
        AddCommGrpCat.free) ⟶ M), Epi p := by
  let ι := Σ A : C, M.obj A
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op i.fst)
  let e (i : ι) : (R i).CorepresentableBy i.fst :=
    Functor.corepresentableByUliftFunctorEquiv.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op i.fst))
  let p : (∐ fun i : ι ↦ R i ⋙ AddCommGrpCat.free) ⟶ M :=
    Sigma.desc fun i ↦ ((e i).freeHomAddEquiv M).symm i.snd
  have (c : C) : Epi (p.app c) := (AddCommGrpCat.epi_iff_surjective _).mpr fun x ↦ by
    let i : ι := ⟨c, x⟩
    refine ⟨(Sigma.ι (fun j ↦ R j ⋙ AddCommGrpCat.free) i).app c
      (FreeAddCommGroup.of ((e i).homEquiv (𝟙 c))), ?_⟩
    have hcomp : Sigma.ι (fun j ↦ R j ⋙ AddCommGrpCat.free) i ≫ p =
        ((e i).freeHomAddEquiv M).symm x := Sigma.ι_comp_desc _ i
    have happ := congrArg ((e i).freeHomAddEquiv M) hcomp
    rw [(e i).freeHomAddEquiv_comp, AddEquiv.apply_symm_apply,
      (e i).freeHomAddEquiv_apply] at happ
    exact happ
  exact ⟨ι, Sigma.fst, p, NatTrans.epi_of_epi_app p⟩

/-- Every functor `M : C ⥤ AddCommGrpCat` fits into a short exact sequence `0 → K → P → M → 0`
with `P` projective and both `P` and `K` flat-valued. -/
lemma exists_flat_projective_shortExact {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    ∃ (K P : C ⥤ AddCommGrpCat.{max u v w}) (f : K ⟶ P) (p : P ⟶ M) (hfp : f ≫ p = 0),
      (ShortComplex.mk f p hfp).ShortExact ∧ Projective P ∧ P.HasFlatValues ∧ K.HasFlatValues := by
  obtain ⟨ι, c, p, hp⟩ := exists_epi_coproduct_free_uliftCoyoneda M
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op (c i))
  let P : C ⥤ AddCommGrpCat.{max u v w} := ∐ fun i : ι ↦ R i ⋙ AddCommGrpCat.free
  -- The whiskered free functor preserves colimits, so `sigmaComparison F R` is an isomorphism,
  -- transporting flatness from the free abelian functor `F.obj (∐ R)` to `P`.
  let F := (Functor.whiskeringRight C (Type (max u v w)) AddCommGrpCat.{max u v w}).obj
    AddCommGrpCat.free
  have := (Adjunction.whiskerRight C AddCommGrpCat.adj).leftAdjoint_preservesColimits
  have hfree_flat : (F.obj (∐ R)).HasFlatValues := ⟨fun c ↦
    Module.Flat.of_linearEquiv (FreeAddCommGroup.equivFinsupp ((∐ R).obj c)).toIntLinearEquiv⟩
  have hP_flat : P.HasFlatValues := by
    have hcomp_flat : (∐ fun i ↦ F.obj (R i)).HasFlatValues :=
      Functor.HasFlatValues.of_mono (asIso (sigmaComparison F R)).hom
    simpa only [F, Functor.whiskeringRight_obj_obj] using hcomp_flat
  exact ⟨kernel p, P, kernel.ι p, p, kernel.condition p,
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
      inferInstance hp,
    inferInstance, hP_flat, Functor.HasFlatValues.of_mono (kernel.ι p)⟩

end CategoryTheory.Abelian
