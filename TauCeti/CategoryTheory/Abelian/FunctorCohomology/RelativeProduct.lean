/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.Grp.FunctorTensor.FreeProd
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Subfunctor.RelativeFree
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
* `CategoryTheory.Subfunctor.relFreeToTensor`, `π_relFreeToTensor`, `relFreeToTensor_app_freeMk`:
  for maps `a : V' ⟶ V` and `b : V' ⟶ X` carrying `U' ⊆ V'` into `U × X ∪ V × W`, the map
  `ℤ[V'] / ℤ[U'] ⟶ (ℤ[V] / ℤ[U]) ⊗ (ℤ[X] / ℤ[W])` sending `[p]` to `[a p] ⊗ [b p]`, and its
  projection and generator laws.
* `CategoryTheory.Subfunctor.whiskerLeft_relFreeToTensor_comp_whiskerLeftCokernelFreeIso_hom`:
  restricting `relFreeToTensor` along a functor `G` gives the same map for the restricted pairs, up
  to `CategoryTheory.Subfunctor.whiskerLeftCokernelFreeIso`.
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

/-- If `p` lies in `U` along `a` or in `W` along `b`, then `(a p, b p)` lies in `U × X ∪ V × W`. -/
lemma le_preimage_prodLift_of_le_sup {V' V X : C ⥤ Type w} {U' : Subfunctor V'}
    {U : Subfunctor V} {W : Subfunctor X} {a : V' ⟶ V} {b : V' ⟶ X}
    (h : U' ≤ U.preimage a ⊔ W.preimage b) :
    U' ≤ (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).preimage
      (prod.lift a b) := by
  intro c p hp
  rcases h c hp with h₁ | h₂
  · -- `prod.fst` of `(a p, b p)` is `a p`.
    exact Or.inl ((congrArg (· ∈ U.obj c) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (prod.lift_fst a b) c) p)).mpr h₁)
  · -- `prod.snd` of `(a p, b p)` is `b p`.
    exact Or.inr ((congrArg (· ∈ W.obj c) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (prod.lift_snd a b) c) p)).mpr h₂)

/-- For maps `a : V' ⟶ V` and `b : V' ⟶ X` carrying a subfunctor `U'` of `V'` into `U × X ∪ V × W`,
the induced morphism `ℤ[V'] / ℤ[U'] ⟶ (ℤ[V] / ℤ[U]) ⊗ (ℤ[X] / ℤ[W])` sending `[p]` to
`[a p] ⊗ [b p]`. -/
noncomputable def relFreeToTensor {V' V X : C ⥤ Type w} {U' : Subfunctor V'} (U : Subfunctor V)
    (W : Subfunctor X) (a : V' ⟶ V) (b : V' ⟶ X) (h : U' ≤ U.preimage a ⊔ W.preimage b) :
    cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free) ⟶
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).obj
        (cokernel (Functor.whiskerRight W.ι AddCommGrpCat.free)) :=
  U'.relativeFreeMap _ (prod.lift a b) (le_preimage_prodLift_of_le_sup h) ≫
    relFreeProdToTensor U W

/-- Compatibility of `relFreeToTensor` with the cokernel projections. -/
@[reassoc (attr := simp)]
lemma π_relFreeToTensor {V' V X : C ⥤ Type w} {U' : Subfunctor V'} (U : Subfunctor V)
    (W : Subfunctor X) (a : V' ⟶ V) (b : V' ⟶ X) (h : U' ≤ U.preimage a ⊔ W.preimage b) :
    cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≫ relFreeToTensor U W a b h =
      Functor.whiskerRight (prod.lift a b) AddCommGrpCat.free ≫ Functor.freeProdToTensor V X ≫
        ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
          (X ⋙ AddCommGrpCat.free) ≫
        ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
          (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)) := by
  rw [relFreeToTensor, π_comp_relativeFreeMap_assoc, π_relFreeProdToTensor]

/-- On generators, `relFreeToTensor U W a b h` sends `[p]` to `[a p] ⊗ [b p]`. -/
lemma relFreeToTensor_app_freeMk {V' V X : C ⥤ Type w} {U' : Subfunctor V'} (U : Subfunctor V)
    (W : Subfunctor X) (a : V' ⟶ V) (b : V' ⟶ X) (h : U' ≤ U.preimage a ⊔ W.preimage b) (c : C)
    (p : V'.obj c) :
    (relFreeToTensor U W a b h).app c
      ((cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free)).app c
        (AddCommGrpCat.freeMk p)) =
      (show (((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).obj
          (cokernel (Functor.whiskerRight W.ι AddCommGrpCat.free))).obj c from
        (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
          (AddCommGrpCat.freeMk (a.app c p)) ⊗ₜ[ℤ]
        (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
          (AddCommGrpCat.freeMk (b.app c p))) := by
  rw [← NatTrans.comp_app_apply, relFreeToTensor, π_comp_relativeFreeMap_assoc,
    NatTrans.comp_app_apply, Functor.whiskerRight_app, AddCommGrpCat.free_map_apply,
    NatTrans.comp_app_apply, AddCommGrpCat.freeMk_eq_of, relFreeProdToTensor_app_of]
  -- `prod.fst` and `prod.snd` of `(a p, b p)` are `a p` and `b p`.
  rw [← AddCommGrpCat.freeMk_eq_of, ← AddCommGrpCat.freeMk_eq_of,
    ← ConcreteCategory.comp_apply (X := V'.obj c), ← NatTrans.comp_app, prod.lift_fst,
    ← ConcreteCategory.comp_apply (X := V'.obj c), ← NatTrans.comp_app, prod.lift_snd]

/-- Tensoring with `α` on the left and then with `β` on the right sends `m ⊗ n` to `α m ⊗ β n`. -/
private lemma map_app_comp_obj_map_app_tmul {M M' N N' : C ⥤ AddCommGrpCat.{w}} (α : M ⟶ M')
    (β : N ⟶ N') (c : C) (m : M.obj c) (n : N.obj c) :
    (((T).map α).app N ≫ ((T).obj M').map β).app c
        (m ⊗ₜ[ℤ] n : (((T).obj M).obj N).obj c) =
      (α.app c m ⊗ₜ[ℤ] β.app c n : (((T).obj M').obj N').obj c) :=
  (NatTrans.comp_app_apply _ _ c _).trans
    ((congrArg _ (objectwiseTensor.map_app_app_tmul α N c m n)).trans
      (objectwiseTensor.obj_map_app_tmul M' β c _ n))

section WhiskerLeft

variable {D : Type*} [Category* D] (G : D ⥤ C)

/-- Restricting `relFreeToTensor U W a b h` along `G` is `relFreeToTensor` of the restricted
pairs, up to `Subfunctor.whiskerLeftCokernelFreeIso` on each relative chain functor and the
equality `objectwiseTensor.comp_obj_obj`. -/
lemma whiskerLeft_relFreeToTensor_comp_whiskerLeftCokernelFreeIso_hom {V' V X : C ⥤ Type w}
    {U' : Subfunctor V'} (U : Subfunctor V) (W : Subfunctor X) (a : V' ⟶ V) (b : V' ⟶ X)
    (h : U' ≤ U.preimage a ⊔ W.preimage b)
    (h' : U'.whiskerLeft G ≤ (U.whiskerLeft G).preimage (Functor.whiskerLeft G a) ⊔
      (W.whiskerLeft G).preimage (Functor.whiskerLeft G b)) :
    Functor.whiskerLeft G (relFreeToTensor U W a b h) ≫
        eqToHom (objectwiseTensor.comp_obj_obj G _ _) ≫
        ((objectwiseTensor D).map (U.whiskerLeftCokernelFreeIso G).hom).app _ ≫
        ((objectwiseTensor D).obj _).map (W.whiskerLeftCokernelFreeIso G).hom =
      (U'.whiskerLeftCokernelFreeIso G).hom ≫ relFreeToTensor (U.whiskerLeft G)
        (W.whiskerLeft G) (Functor.whiskerLeft G a) (Functor.whiskerLeft G b) h' := by
  -- `objectwiseTensor.comp_obj_obj` holds by `rfl`.
  have he : eqToHom (objectwiseTensor.comp_obj_obj G
      (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))
      (cokernel (Functor.whiskerRight W.ι AddCommGrpCat.free))) = 𝟙 _ :=
    eqToHom_refl _ _
  rw [he]
  refine (congrArg (Functor.whiskerLeft G (relFreeToTensor U W a b h) ≫ ·)
    (Category.id_comp _)).trans ?_
  rw [← cancel_epi (Functor.whiskerLeft G
      (cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free))),
    whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom_assoc]
  refine AddCommGrpCat.free_natTrans_ext (F := G ⋙ V') fun Z p ↦ ?_
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, relFreeToTensor_app_freeMk]
  -- `simp` cannot rewrite the composite on the left, whose intermediate types agree only through
  -- `objectwiseTensor.comp_obj_obj`; so evaluate the two factors one after the other.
  refine (NatTrans.comp_app_apply (Functor.whiskerLeft G (relFreeToTensor U W a b h)) _ Z
    _).trans ((congrArg _ (relFreeToTensor_app_freeMk U W a b h (G.obj Z) p)).trans ?_)
  refine (map_app_comp_obj_map_app_tmul _ _ Z _ _).trans ?_
  rw [whiskerLeftCokernelFreeIso_hom_app_freeMk, whiskerLeftCokernelFreeIso_hom_app_freeMk]
  -- `(G.whiskerLeft a).app Z p` is `a.app (G.obj Z) p`, and likewise for `b`.
  rfl

end WhiskerLeft

end Subfunctor

/-- Relative free abelian functors `ℤ[V] / ℤ[V']`, the cokernels of `ℤ[u]` for `u : V' ⟶ V`, have
flat values: on each object the quotient of `ℤ[V(c)]` by the image of `ℤ[V'(c)]` has unique
division, so it is torsion-free (`FreeAddCommGroup.hasUniqueDiv_quotient_range_map`). For a
subfunctor `U` of `V`, this applies to `ℤ[V] / ℤ[U]` with `u = U.ι`. -/
instance Functor.hasFlatValues_cokernel_whiskerRight_free {V' V : C ⥤ Type w} (u : V' ⟶ V) :
    (cokernel (Functor.whiskerRight u AddCommGrpCat.free)).HasFlatValues := by
  refine ⟨fun c ↦ ?_⟩
  let φ := Functor.whiskerRight u AddCommGrpCat.free
  have hφ : (φ.app c).hom = FreeAddCommGroup.map (u.app c) :=
    FreeAddCommGroup.lift_ext _ _ fun x ↦ AddCommGrpCat.whiskerRight_free_app_of u c x
  let e := PreservesCokernel.iso ((evaluation C AddCommGrpCat.{w}).obj c) φ ≪≫
    AddCommGrpCat.cokernelIsoQuotient (φ.app c)
  have h := FreeAddCommGroup.hasUniqueDiv_quotient_range_map (u.app c)
  rw [← hφ] at h
  -- The carrier of `AddCommGrpCat.of G` is `G`.
  have : HasUniqueDiv
      (AddCommGrpCat.of (((V ⋙ AddCommGrpCat.free).obj c) ⧸ (φ.app c).hom.range)) := h
  have : HasUniqueDiv ((cokernel φ).obj c) :=
    -- `e` starts at the value at `c` of `cokernel φ`.
    ((AddCommGrpCat.mono_iff_injective e.hom).1 inferInstance).hasUniqueDiv e.hom.hom
  infer_instance

end CategoryTheory
