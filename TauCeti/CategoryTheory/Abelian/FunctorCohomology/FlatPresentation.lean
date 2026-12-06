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
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Flat-valued projective presentations of functors to abelian groups

Every functor `M : C ⥤ AddCommGrpCat` admits an epimorphism `∐_i ℤ[h_{c_i}] ⟶ M` from a
coproduct of free abelian functors on corepresentable functors `uliftCoyoneda`
(`CategoryTheory.Abelian.exists_epi_coproduct_free_uliftCoyoneda`). Together with the comparison
isomorphism `∐_i ℤ[h_{c_i}] ≅ ℤ[∐_i h_{c_i}]`
(`CategoryTheory.Abelian.sigmaFreeUliftCoyonedaIso`), this yields both:

* `CategoryTheory.Abelian.exists_free_coproduct_uliftCoyoneda_shortExact`: a short exact sequence
  `0 → K → ℤ[∐_i h_{c_i}] → M → 0`;
* `CategoryTheory.Abelian.exists_flat_projective_shortExact`: a short exact sequence
  `0 → K → P → M → 0` with `P` projective and both `P` and `K` having flat values.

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

/-- The canonical isomorphism `∐_i ℤ[h_{c_i}] ≅ ℤ[∐_i h_{c_i}]` witnessing that whiskering on the
right by `AddCommGrpCat.free` preserves coproducts of corepresentable functors. -/
noncomputable def sigmaFreeUliftCoyonedaIso {C : Type u} [Category.{v} C]
    {ι : Type (max u v w)} (c : ι → C) :
    (∐ fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i)) ⋙ AddCommGrpCat.free) ≅
      (∐ fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i))) ⋙ AddCommGrpCat.free :=
  have := (Adjunction.whiskerRight C AddCommGrpCat.adj).leftAdjoint_preservesColimits
  -- `((Functor.whiskeringRight C _ AddCommGrpCat).obj AddCommGrpCat.free).obj X` is
  -- definitionally `X ⋙ AddCommGrpCat.free`.
  asIso (sigmaComparison
    ((Functor.whiskeringRight C (Type (max u v w)) AddCommGrpCat.{max u v w}).obj
      AddCommGrpCat.free)
    (fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i))))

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

/-- Every functor `M : C ⥤ AddCommGrpCat.{max u v w}` fits into a short exact sequence
`0 ⟶ K ⟶ ℤ[∐_i h_{c_i}] ⟶ M ⟶ 0` from the free abelian functor on a coproduct of corepresentable
functors `uliftCoyoneda`. -/
theorem exists_free_coproduct_uliftCoyoneda_shortExact {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    ∃ (ι : Type (max u v w)) (c : ι → C) (S : ShortComplex (C ⥤ AddCommGrpCat.{max u v w})),
      S.ShortExact ∧ S.X₃ = M ∧
        S.X₂ = (∐ fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i))) ⋙
          AddCommGrpCat.free := by
  obtain ⟨ι, c, pCoprod, hpCoprod⟩ := exists_epi_coproduct_free_uliftCoyoneda M
  let p := (sigmaFreeUliftCoyonedaIso c).inv ≫ pCoprod
  have : Epi p := epi_comp _ _
  exact ⟨ι, c, ShortComplex.kernelSequence p, TauCeti.kernelSequence_shortExact p, rfl, rfl⟩

/-- Every functor `M : C ⥤ AddCommGrpCat` fits into a short exact sequence `0 → K → P → M → 0`
with `P` projective and both `P` and `K` flat-valued. -/
lemma exists_flat_projective_shortExact {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    ∃ (K P : C ⥤ AddCommGrpCat.{max u v w}) (f : K ⟶ P) (p : P ⟶ M) (hfp : f ≫ p = 0),
      (ShortComplex.mk f p hfp).ShortExact ∧ Projective P ∧ P.HasFlatValues ∧ K.HasFlatValues := by
  obtain ⟨ι, c, p, hp⟩ := exists_epi_coproduct_free_uliftCoyoneda M
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op (c i))
  let P : C ⥤ AddCommGrpCat.{max u v w} := ∐ fun i : ι ↦ R i ⋙ AddCommGrpCat.free
  have hfree_flat : ((∐ R) ⋙ AddCommGrpCat.free).HasFlatValues := ⟨fun c ↦
    Module.Flat.of_linearEquiv (FreeAddCommGroup.equivFinsupp ((∐ R).obj c)).toIntLinearEquiv⟩
  have hP_flat : P.HasFlatValues :=
    Functor.HasFlatValues.of_mono (sigmaFreeUliftCoyonedaIso c).hom
  exact ⟨kernel p, P, kernel.ι p, p, kernel.condition p,
    TauCeti.kernelSequence_shortExact p,
    inferInstance, hP_flat, Functor.HasFlatValues.of_mono (kernel.ι p)⟩

end CategoryTheory.Abelian
