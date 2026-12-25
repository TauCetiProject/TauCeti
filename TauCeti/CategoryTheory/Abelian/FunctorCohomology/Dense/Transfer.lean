/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Transfer
import TauCeti.Algebra.Category.Grp.Preadditive

/-!
# Density for the transfer quotient

Given a family of morphisms `f : J → (V' ⟶ V'')` of functors `C ⥤ Type _` and `p : V' ⟶ V`,
`CategoryTheory.transferQuot f p` is the quotient of `ℤ[V']` by the differences of permuted pairs,
with the descent map `CategoryTheory.transferDescent f p` to `ℤ[V]`. This file proves the density
form of its comparison: if the image of `p` and the permuted pairs are dense for a coefficient
functor `F`, then `transferDescent f p` induces bijections on `Extⁿ(-, F)`. The Zariski form
`CategoryTheory.isExtEquivFor_transferDescent_of_isZariskiLocallyTop` is deduced from it.

## Main results

* `CategoryTheory.mem_denseAnnihilatorSubgroup_cokernel_transferDescent`,
  `CategoryTheory.mem_denseAnnihilatorSubgroup_kernel_transferDescent`: the sections of the
  cokernel and of the kernel of `transferDescent f p` have dense annihilators, if the image of `p`,
  respectively the permuted pairs, are dense.
* `CategoryTheory.isExtEquivFor_transferDescent_of_isDenseFor`: then `transferDescent f p` is an
  equivalence for `F`.

## Provenance

Adapted from the last clause of `New.Variety.exists_transfer_map` (the map `l` is an equivalence
for every `F` for which the image of `p` and `permutedPairs f p` are dense) in
`src/Lib/Cohomology/Etale/RelativeChains.lean` of the community `riemann-hypothesis` repository at
commit `bc0e48a9c6` (Apache 2.0, descended from `grh-lean`). There the kernel and cokernel of `l`
are shown to be locally zero for `F`; here this is phrased through annihilators that are dense for
`F` and `CategoryTheory.isExtEquivFor_of_isDenseFor_annihilatorSubfunctor`.
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  {F : C ⥤ AddCommGrpCat.{max u v w}}

section Transfer

variable {V V' V'' : C ⥤ Type (max u v w)} {J : Type*} (f : J → (V' ⟶ V'')) (p : V' ⟶ V)

/-- If `Subfunctor.range p` is dense for `F`, every section of the cokernel of
`transferDescent f p` is locally zero for `F`. -/
theorem mem_denseAnnihilatorSubgroup_cokernel_transferDescent
    (hsurj : (Subfunctor.range p).IsDenseFor.{t} F) (c : C)
    (s : (cokernel (transferDescent f p)).obj c) :
    s ∈ (cokernel (transferDescent f p)).denseAnnihilatorSubgroup.{t} F c := by
  let π := cokernel.π (transferDescent f p)
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (π.app c)).1 inferInstance s
  refine (AddSubgroup.closure_le _).2 ?_ (AddMonoidHom.mem_closure_range_freeMk (π.app c).hom z)
  rintro _ ⟨y, rfl⟩
  refine Functor.mem_denseAnnihilatorSubgroup_of_isDenseFor hsurj y _ fun d g hg ↦ ?_
  rw [← NatTrans.naturality_apply π, Functor.comp_map, AddCommGrpCat.free_map_apply,
    AddCommGrpCat.freeMk_eq_of]
  obtain ⟨q, hq⟩ := mem_range_transferDescent_of_mem_range f p hg
  rw [← hq]
  exact NatTrans.app_apply_eq_zero_of_comp_eq_zero (cokernel.condition _) d q

/-- If `permutedPairs f p` is dense for `F`, every section of the kernel of
`transferDescent f p` is locally zero for `F`. -/
theorem mem_denseAnnihilatorSubgroup_kernel_transferDescent
    (hperm : (permutedPairs f p).IsDenseFor.{t} F) (c : C)
    (k : (kernel (transferDescent f p)).obj c) :
    k ∈ (kernel (transferDescent f p)).denseAnnihilatorSubgroup.{t} F c := by
  let H := (transferQuot f p).denseAnnihilatorSubgroup.{t} F c
  obtain ⟨ψ, hfac, -⟩ := AddCommGrpCat.exists_freeDesc_mod (p.app c) H ((transferProj f p).app c)
      fun w₀ w₁ hw ↦ by
        rw [← map_sub]
        refine Functor.mem_denseAnnihilatorSubgroup_of_isDenseFor hperm
          (⟨(w₀, w₁), hw⟩ : (fiberPairFunctor p).obj c) _ fun d g hg ↦ ?_
        rw [AddCommGrpCat.freeMk_eq_of, AddCommGrpCat.freeMk_eq_of]
        exact transferProj_sub_map_eq_zero_of_mem_permutedPairs f p ⟨(w₀, w₁), hw⟩ g hg
  refine (Functor.mem_denseAnnihilatorSubgroup_iff k).2 <|
    NatTrans.annihilatorSubfunctor_kernel_of_factor (transferDescent f p)
      (fun U ↦ U.IsDenseFor.{t} F) Functor.mem_denseAnnihilatorSubgroup_iff (ψ := ψ) ?_ k
  refine (cancel_epi ((transferProj f p).app c)).mp ?_
  rw [← Category.assoc, ← NatTrans.comp_app, transferProj_comp_transferDescent]
  -- `(Functor.whiskerRight p AddCommGrpCat.free).app c` is `AddCommGrpCat.free.map (p.app c)`.
  exact hfac

/-- **Density for the transfer.** If `Subfunctor.range p` and `permutedPairs f p` are dense for
`F`, then `transferDescent f p` is an equivalence for `F`. -/
theorem isExtEquivFor_transferDescent_of_isDenseFor
    (hsurj : (Subfunctor.range p).IsDenseFor.{t} F)
    (hperm : (permutedPairs f p).IsDenseFor.{t} F) :
    IsExtEquivFor.{t} F (transferDescent f p) :=
  isExtEquivFor_of_isDenseFor_annihilatorSubfunctor _
    (fun d k ↦ (Functor.mem_denseAnnihilatorSubgroup_iff k).1
      (mem_denseAnnihilatorSubgroup_kernel_transferDescent f p hperm d k))
    (fun d s ↦ (Functor.mem_denseAnnihilatorSubgroup_iff s).1
      (mem_denseAnnihilatorSubgroup_cokernel_transferDescent f p hsurj d s))

end Transfer

end CategoryTheory
