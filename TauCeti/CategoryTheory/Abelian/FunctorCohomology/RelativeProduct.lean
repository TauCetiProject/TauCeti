/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.Grp.FunctorTensor.FreeProd
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.FreeAbelianGroup.Basic

/-!
# Products of relative free abelian functors into objectwise tensor products

For subfunctors `U` of `V` and `W` of `X` (functors `C ⥤ Type w`),
`CategoryTheory.Subfunctor.relFreeProdToTensor U W` is the morphism
`ℤ[V × X] / ℤ[U × X ∪ V × W] ⟶ (ℤ[V] / ℤ[U]) ⊗ (ℤ[X] / ℤ[W])` sending `[(v, x)]` to `[v] ⊗ [x]`,
induced by `CategoryTheory.Functor.freeProdToTensor`, where `⊗` is
`CategoryTheory.objectwiseTensor`. Composed with `CategoryTheory.Abelian.Ext.externalProduct` or
`CategoryTheory.Abelian.TotalExt.externalProduct`, it gives external products of relative
cohomology classes of the pairs `(V, U)` and `(X, W)`.

## Main definitions and results

* `CategoryTheory.Subfunctor.relFreeProdToTensor`, `π_relFreeProdToTensor`,
  `relFreeProdToTensor_app_of`: the induced map and its projection and generator laws. It is well
  defined since generators of points of `U` vanish in `ℤ[V] / ℤ[U]`
  (`CategoryTheory.Subfunctor.cokernel_π_free_app_freeMk_of_mem`).
* `CategoryTheory.Functor.hasFlatValues_cokernel_whiskerRight_free`: relative free abelian
  functors have flat values. This supplies the flatness hypothesis on the first source `M` of
  `CategoryTheory.Abelian.Ext.externalProduct`; the second coefficient must still have flat values.
  The free abelian functors themselves are covered by
  `CategoryTheory.Functor.hasFlatValues_comp_free`
  (`Algebra/Category/Grp/FunctorTensor/FreeProd.lean`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.relFreeAb.prod`); Apache 2.0,
  Copyright 2026 Anthropic, PBC.
* https://github.com/TauCetiProject/TauCeti/pull/50061 (weiwensangsang): the statements and
  proofs here are adapted from it.
-/

public section

open CategoryTheory Limits TensorProduct

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

local notation "T" => objectwiseTensor C

namespace Subfunctor

private lemma freeProdToTensor_comp_cokernel_π_app_of {V X : C ⥤ Type w}
    (U : Subfunctor V) (W : Subfunctor X) (c : C) (p : (V ⨯ X).obj c) :
    (Functor.freeProdToTensor V X ≫
      ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
        (X ⋙ AddCommGrpCat.free) ≫
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
        (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free))).app c
      (FreeAddCommGroup.of p) =
      ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p))) ⊗ₜ[ℤ]
      ((cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))) := by
  rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.free_comp_apply,
    ConcreteCategory.comp_apply, Functor.freeProdToTensor_app_of]
  -- Tensoring with the two projections acts on pure tensors.
  exact (congrArg _ (objectwiseTensor.map_app_app_tmul _ _ c _ _)).trans
    (objectwiseTensor.obj_map_app_tmul _ _ c _ _)

/-- For subfunctors `U` of `V` and `W` of `X`, the induced morphism
`ℤ[V × X] / ℤ[U × X ∪ V × W] ⟶ (ℤ[V] / ℤ[U]) ⊗ (ℤ[X] / ℤ[W])` sending `[(v, x)]` to `[v] ⊗ [x]`. -/
noncomputable def relFreeProdToTensor {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X) :
    cokernel (Functor.whiskerRight
      (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
      AddCommGrpCat.free) ⟶
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).obj
        (cokernel (Functor.whiskerRight W.ι AddCommGrpCat.free)) :=
  cokernel.desc _
    (Functor.freeProdToTensor V X ≫
      ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
        (X ⋙ AddCommGrpCat.free) ≫
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
        (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free))) <| by
    ext c : 2
    refine AddCommGrpCat.free_hom_ext fun ⟨p, hp⟩ ↦ ?_
    rw [AddCommGrpCat.freeMk_eq_of, NatTrans.comp_app, AddCommGrpCat.free_comp_apply]
    have hm : (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free).app c (FreeAddCommGroup.of ⟨p, hp⟩) = FreeAddCommGroup.of p :=
      AddCommGrpCat.whiskerRight_free_app_of
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι c ⟨p, hp⟩
    rw [hm, freeProdToTensor_comp_cokernel_π_app_of, NatTrans.app_zero]
    -- `FreeAddCommGroup (V.obj c)` vs `↑((V ⋙ AddCommGrpCat.free).obj c)` blocks `rw`/`simp`.
    refine Eq.trans ?_ (AddCommGrpCat.zero_apply _ _ _).symm
    rcases hp with hU | hW
    · rw [← AddCommGrpCat.freeMk_eq_of ((prod.fst : V ⨯ X ⟶ V).app c p),
        U.cokernel_π_free_app_freeMk_of_mem hU]
      exact TensorProduct.zero_tmul _ _
    · rw [← AddCommGrpCat.freeMk_eq_of ((prod.snd : V ⨯ X ⟶ X).app c p),
        W.cokernel_π_free_app_freeMk_of_mem hW]
      exact TensorProduct.tmul_zero _ _

/-- Compatibility of `relFreeProdToTensor` with the cokernel projections. -/
@[reassoc (attr := simp)]
lemma π_relFreeProdToTensor {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X) :
    cokernel.π (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free) ≫ relFreeProdToTensor U W =
      Functor.freeProdToTensor V X ≫
        ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
          (X ⋙ AddCommGrpCat.free) ≫
        ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
          (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)) :=
  cokernel.π_desc _ _ _

/-- On generators, `relFreeProdToTensor U W` sends `[p]` to `[fst p] ⊗ [snd p]`. -/
lemma relFreeProdToTensor_app_of {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X)
    (c : C) (p : (V ⨯ X).obj c) :
    (relFreeProdToTensor U W).app c
      ((cokernel.π (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free)).app c (FreeAddCommGroup.of p)) =
      ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p))) ⊗ₜ[ℤ]
      ((cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))) := by
  have h := ConcreteCategory.congr_hom (congr_app (π_relFreeProdToTensor U W) c)
    (FreeAddCommGroup.of p)
  rw [NatTrans.comp_app, AddCommGrpCat.free_comp_apply] at h
  exact h.trans (freeProdToTensor_comp_cokernel_π_app_of U W c p)

end Subfunctor

/-- Relative free abelian functors `ℤ[V] / ℤ[V']`, the cokernels of `ℤ[u]` for `u : V' ⟶ V`, have
flat values: on each object the quotient of `ℤ[V(c)]` by the image of `ℤ[V'(c)]` is torsion-free
(`FreeAddCommGroup.isTorsionFree_quotient_range_map`). For a subfunctor `U` of `V`, this applies
to `ℤ[V] / ℤ[U]` with `u = U.ι`. -/
instance Functor.hasFlatValues_cokernel_whiskerRight_free {V' V : C ⥤ Type w} (u : V' ⟶ V) :
    (cokernel (Functor.whiskerRight u AddCommGrpCat.free)).HasFlatValues := by
  refine ⟨fun c ↦ ?_⟩
  let φ := Functor.whiskerRight u AddCommGrpCat.free
  have hφ : (φ.app c).hom = FreeAddCommGroup.map (u.app c) :=
    FreeAddCommGroup.lift_ext _ _ fun x ↦ AddCommGrpCat.whiskerRight_free_app_of u c x
  let e := PreservesCokernel.iso ((evaluation C AddCommGrpCat.{w}).obj c) φ ≪≫
    AddCommGrpCat.cokernelIsoQuotient (φ.app c)
  have h := FreeAddCommGroup.isTorsionFree_quotient_range_map (u.app c)
  rw [← hφ] at h
  -- The carrier of `AddCommGrpCat.of G` is `G`.
  have : Module.IsTorsionFree ℤ
      (AddCommGrpCat.of (((V ⋙ AddCommGrpCat.free).obj c) ⧸ (φ.app c).hom.range)) := h
  have : Module.IsTorsionFree ℤ ((cokernel φ).obj c) :=
    -- `e` starts at the value at `c` of `cokernel φ`.
    Function.Injective.moduleIsTorsionFree e.hom
      ((AddCommGrpCat.mono_iff_injective e.hom).1 inferInstance)
      fun r x ↦ _root_.map_zsmul e.hom.hom r x
  infer_instance

end CategoryTheory
