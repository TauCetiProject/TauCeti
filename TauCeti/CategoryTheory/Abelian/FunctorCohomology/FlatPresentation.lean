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
(`CategoryTheory.Abelian.exists_epi_coproduct_free_uliftCoyoneda`). Together with
coproduct preservation of whiskering by `AddCommGrpCat.free`, this yields both:

* `CategoryTheory.Abelian.exists_free_coproduct_uliftCoyoneda_shortExact`: a short exact sequence
  `0 → K → ℤ[∐_i h_{c_i}] → M → 0`;
* `CategoryTheory.Abelian.exists_flat_projective_shortExact`: a short exact sequence
  `0 → K → P → M → 0` with `P` projective and both `P` and `K` having flat values.

It also records the instance `CategoryTheory.Functor.hasFlatValues_comp_free`: a free abelian
functor `ℤ[V]` has flat values.

## References

* `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  files `src/Lib/General/Algebra/LongExactSequences.lean` (`New.Variety.exists_acyclic_cover`) and
  `src/Lib/Cohomology/TorsionTheories.lean` (the flat-kernel step of
  `New.Variety.exists_isTensorClass`). Adapted and generalized from these declarations.
-/

public section

open CategoryTheory Limits

universe w v u

/-- The free abelian functor `ℤ[V]` on a functor to types has flat values. -/
instance CategoryTheory.Functor.hasFlatValues_comp_free {C : Type u} [Category.{v} C]
    (V : C ⥤ Type w) : (V ⋙ AddCommGrpCat.free).HasFlatValues :=
  ⟨fun c ↦ Module.Flat.of_linearEquiv (FreeAddCommGroup.equivFinsupp (V.obj c)).toIntLinearEquiv⟩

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
    -- The generator of the identity `c ⟶ c` in the summand indexed by `i` maps to `x`.
    -- The `show` exposes the free functor value as a `FreeAddCommGroup` so the coproduct
    -- injection accepts its generator without unfolding at `implicit` transparency.
    refine ⟨(Sigma.ι (fun j ↦ R j ⋙ AddCommGrpCat.free) i).app c
      (show (R i ⋙ AddCommGrpCat.free).obj c from FreeAddCommGroup.of ((e i).homEquiv (𝟙 c))),
      ?_⟩
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Sigma.ι_comp_desc,
      (e i).freeHomAddEquiv_symm_apply_app_of, Equiv.symm_apply_apply, M.map_id,
      AddCommGrpCat.id_apply]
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
  have hfree_flat : (W.obj (∐ R)).HasFlatValues := Functor.hasFlatValues_comp_free (∐ R)
  have hP_flat : P.HasFlatValues :=
    Functor.HasFlatValues.of_mono (PreservesCoproduct.iso W R).inv
  exact ⟨kernel p, P, kernel.ι p, p, kernel.condition p,
    TauCeti.kernelSequence_shortExact p,
    inferInstance, hP_flat, Functor.HasFlatValues.of_mono (kernel.ι p)⟩

end CategoryTheory.Abelian
