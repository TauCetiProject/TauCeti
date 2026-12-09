/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Flat-valued projective presentations of functors to abelian groups

Every functor `M : C ⥤ AddCommGrpCat` admits an epimorphism `∐_i ℤ[h_{c_i}] ⟶ M` from a
coproduct of free abelian functors on corepresentable functors `uliftCoyoneda`
(`CategoryTheory.Abelian.exists_epi_coproduct_free_uliftCoyoneda`). Together with
coproduct preservation of whiskering by `AddCommGrpCat.free`, this yields both:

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

/-- The canonical epimorphism `∐_{(A, x)} ℤ[h_A] ⟶ M` sending the generator of the `(A, x)`
summand to `x ∈ M(A)`. -/
noncomputable def freeCoproductUliftCoyonedaπ {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    (∐ fun i : Σ A : C, M.obj A ↦
      uliftCoyoneda.{max u w}.obj (Opposite.op i.fst) ⋙ AddCommGrpCat.free) ⟶ M :=
  Sigma.desc fun i ↦
    ((Functor.corepresentableByUliftFunctorEquiv.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op i.fst))).freeHomAddEquiv M).symm i.snd

/-- Compatibility of `freeCoproductUliftCoyonedaπ` with coproduct inclusions. -/
@[reassoc (attr := simp)]
lemma ι_freeCoproductUliftCoyonedaπ {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) (i : Σ A : C, M.obj A) :
    Sigma.ι (fun j : Σ A : C, M.obj A ↦
        uliftCoyoneda.{max u w}.obj (Opposite.op j.fst) ⋙ AddCommGrpCat.free) i ≫
      freeCoproductUliftCoyonedaπ M =
    ((Functor.corepresentableByUliftFunctorEquiv.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op i.fst))).freeHomAddEquiv M).symm i.snd :=
  Sigma.ι_comp_desc _ i

instance epi_freeCoproductUliftCoyonedaπ {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    Epi (freeCoproductUliftCoyonedaπ M) := by
  let ι := Σ A : C, M.obj A
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op i.fst)
  let e (i : ι) : (R i).CorepresentableBy i.fst :=
    Functor.corepresentableByUliftFunctorEquiv.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op i.fst))
  have (c : C) : Epi ((freeCoproductUliftCoyonedaπ M).app c) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr fun x ↦ by
      let i : ι := ⟨c, x⟩
      refine ⟨(Sigma.ι (fun j ↦ R j ⋙ AddCommGrpCat.free) i).app c
        (FreeAddCommGroup.of ((e i).homEquiv (𝟙 c))), ?_⟩
      have happ := congrArg ((e i).freeHomAddEquiv M) (ι_freeCoproductUliftCoyonedaπ M i)
      rw [(e i).freeHomAddEquiv_comp, AddEquiv.apply_symm_apply,
        (e i).freeHomAddEquiv_apply] at happ
      exact happ
  exact NatTrans.epi_of_epi_app (freeCoproductUliftCoyonedaπ M)

/-- Every functor `M : C ⥤ AddCommGrpCat.{max u v w}` admits an epimorphism from a coproduct of
free abelian functors on corepresentable functors `uliftCoyoneda`. -/
lemma exists_epi_coproduct_free_uliftCoyoneda {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    ∃ (ι : Type (max u v w)) (c : ι → C)
      (p : (∐ fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i)) ⋙
        AddCommGrpCat.free) ⟶ M), Epi p :=
  ⟨Σ A : C, M.obj A, Sigma.fst, freeCoproductUliftCoyonedaπ M, inferInstance⟩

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
  have := (Adjunction.whiskerRight C AddCommGrpCat.adj).leftAdjoint_preservesColimits
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op (c i))
  let iso := PreservesCoproduct.iso
    ((Functor.whiskeringRight C (Type (max u v w)) AddCommGrpCat.{max u v w}).obj
      AddCommGrpCat.free) R
  let p : (∐ R) ⋙ AddCommGrpCat.free ⟶ M := iso.hom ≫ pCoprod
  have : Epi p := epi_comp _ _
  exact ⟨ι, c, ShortComplex.kernelSequence p, TauCeti.kernelSequence_shortExact p, rfl, rfl⟩

/-- Every functor `M : C ⥤ AddCommGrpCat` fits into a short exact sequence `0 → K → P → M → 0`
with `P` projective and both `P` and `K` flat-valued. -/
lemma exists_flat_projective_shortExact {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    ∃ (K P : C ⥤ AddCommGrpCat.{max u v w}) (f : K ⟶ P) (p : P ⟶ M) (hfp : f ≫ p = 0),
      (ShortComplex.mk f p hfp).ShortExact ∧ Projective P ∧ P.HasFlatValues ∧ K.HasFlatValues := by
  obtain ⟨ι, c, p, hp⟩ := exists_epi_coproduct_free_uliftCoyoneda M
  have := (Adjunction.whiskerRight C AddCommGrpCat.adj).leftAdjoint_preservesColimits
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op (c i))
  let W := (Functor.whiskeringRight C (Type (max u v w)) AddCommGrpCat.{max u v w}).obj
    AddCommGrpCat.free
  let P : C ⥤ AddCommGrpCat.{max u v w} := ∐ fun i : ι ↦ R i ⋙ AddCommGrpCat.free
  have hfree_flat : (W.obj (∐ R)).HasFlatValues := ⟨fun c ↦
    Module.Flat.of_linearEquiv (FreeAddCommGroup.equivFinsupp ((∐ R).obj c)).toIntLinearEquiv⟩
  have hP_flat : P.HasFlatValues :=
    Functor.HasFlatValues.of_mono (PreservesCoproduct.iso W R).inv
  exact ⟨kernel p, P, kernel.ι p, p, kernel.condition p,
    TauCeti.kernelSequence_shortExact p,
    inferInstance, hP_flat, Functor.HasFlatValues.of_mono (kernel.ι p)⟩

end CategoryTheory.Abelian
