/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.Grp.FunctorTensor.FreeProd
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.FreeAbelianGroup.Basic
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Excision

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
* `CategoryTheory.Subfunctor.relFreeToTensor`, `relFreeToTensor_def`, `relFreeToTensor_app_freeMk`:
  for maps `a : V' ⟶ V` and `b : V' ⟶ X` carrying `U' ⊆ V'` into `U × X ∪ V × W`, the map
  `ℤ[V'] / ℤ[U'] ⟶ (ℤ[V] / ℤ[U]) ⊗ (ℤ[X] / ℤ[W])` sending `[p]` to `[a p] ⊗ [b p]`, and its
  factorization and generator laws.
* `CategoryTheory.Subfunctor.exists_ext_lift_relFreeToTensor_of_isDenseFor`: a pullback along
  `relFreeToTensor` lifts to a relative quotient if the union of the two preimages intersects
  the new subfunctor in a dense subfunctor.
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
* The Ext-lift theorem adapts the support step in
  `New.Variety.IdealFamily.exists_move_kernel_of_eq_imp_eq`
  (`src/Lib/PadicComparison/Duality/LineIntegration.lean`) in
  [riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6),
  Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Limits TensorProduct

universe t w v u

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
  rw [NatTrans.comp_app, AddCommGrpCat.free_comp_apply, Functor.freeProdToTensor_app_of]
  exact objectwiseTensor.map_app_comp_obj_map_app_tmul _ _ c _ _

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

/-- `relFreeToTensor` is the relative map along `(a, b)` followed by `relFreeProdToTensor`. -/
lemma relFreeToTensor_def {V' V X : C ⥤ Type w} {U' : Subfunctor V'} (U : Subfunctor V)
    (W : Subfunctor X) (a : V' ⟶ V) (b : V' ⟶ X) (h : U' ≤ U.preimage a ⊔ W.preimage b) :
    relFreeToTensor U W a b h =
      U'.relativeFreeMap _ (prod.lift a b) (le_preimage_prodLift_of_le_sup h) ≫
        relFreeProdToTensor U W :=
  (rfl)

/-- On generators, `relFreeToTensor U W a b h` sends `[p]` to `[a p] ⊗ [b p]`. -/
lemma relFreeToTensor_app_freeMk {V' V X : C ⥤ Type w} {U' : Subfunctor V'} (U : Subfunctor V)
    (W : Subfunctor X) (a : V' ⟶ V) (b : V' ⟶ X) (h : U' ≤ U.preimage a ⊔ W.preimage b) (c : C)
    (p : V'.obj c) :
    (relFreeToTensor U W a b h).app c
      ((cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free)).app c
        (AddCommGrpCat.freeMk p)) =
      (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
          (AddCommGrpCat.freeMk (a.app c p)) ⊗ₜ[ℤ]
        (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
          (AddCommGrpCat.freeMk (b.app c p)) := by
  rw [← NatTrans.comp_app_apply, relFreeToTensor_def, π_comp_relativeFreeMap_assoc,
    NatTrans.comp_app_apply, Functor.whiskerRight_app, AddCommGrpCat.free_map_apply,
    NatTrans.comp_app_apply, AddCommGrpCat.freeMk_eq_of, relFreeProdToTensor_app_of]
  -- `prod.fst` and `prod.snd` of `(a p, b p)` are `a p` and `b p`.
  rw [← AddCommGrpCat.freeMk_eq_of, ← AddCommGrpCat.freeMk_eq_of,
    ← ConcreteCategory.comp_apply (X := V'.obj c), ← NatTrans.comp_app, prod.lift_fst,
    ← ConcreteCategory.comp_apply (X := V'.obj c), ← NatTrans.comp_app, prod.lift_snd]

section SupportTransport

open Abelian

local notation "Q[" U "]" => cokernel (Functor.whiskerRight (Subfunctor.ι U) AddCommGrpCat.free)
local notation "π[" U "]" =>
  cokernel.π (Functor.whiskerRight (Subfunctor.ι U) AddCommGrpCat.free)

/-- If the intersection of `W` with `U.preimage a ⊔ V.preimage b` is dense in `W` for `F`, a
class from the tensor of the relative quotients for `U` and `V` pulls back along `(a, b)` to a
class that lifts to the relative quotient for `W`. -/
theorem exists_ext_lift_relFreeToTensor_of_isDenseFor
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}} {S X Y : C ⥤ Type (max u v w)}
    (U : Subfunctor X) (V : Subfunctor Y) (W : Subfunctor S) (a : S ⟶ X) (b : S ⟶ Y)
    (hdense : ((W ⊓ (U.preimage a ⊔ V.preimage b)).preimage W.ι).IsDenseFor.{t} F)
    {n : ℕ} (δ : Ext.{t} (((T).obj Q[U]).obj Q[V]) F n) :
    ∃ γ : Ext.{t} Q[W] F n,
      (Ext.mk₀ π[W]).comp γ (zero_add n) =
        (Ext.mk₀ (π[⊥] ≫ relFreeToTensor U V a b bot_le)).comp δ (zero_add n) := by
  let W₀ := W ⊓ (U.preimage a ⊔ V.preimage b)
  have hW₀ : W₀ ≤ W := inf_le_left
  let r := W₀.relativeFreeMap W (𝟙 _) (hW₀.trans W.preimage_id.ge)
  let d := relFreeToTensor (U' := W₀) U V a b inf_le_right
  have hr : IsExtEquivFor.{t} F r := hdense.isExtEquivFor_relativeFreeMap_id hW₀
  obtain ⟨γ, hγ⟩ := (hr.bijective n).surjective ((Ext.mk₀ d).comp δ (zero_add n))
  simp only [Ext.precomp, Ext.bilinearComp_apply_apply] at hγ
  have hπ : π[W₀] ≫ r = π[W] := by
    dsimp only [r]
    rw [π_comp_relativeFreeMap, Functor.whiskerRight_id', Category.id_comp]
  have hprod : π[W₀] ≫ d = π[⊥] ≫ relFreeToTensor U V a b bot_le := by
    simp only [d, relFreeToTensor_def, π_comp_relativeFreeMap_assoc]
  refine ⟨γ, ?_⟩
  calc
    (Ext.mk₀ π[W]).comp γ (zero_add n) =
        (Ext.mk₀ π[W₀]).comp ((Ext.mk₀ r).comp γ (zero_add n)) (zero_add n) := by
      rw [Ext.mk₀_comp_mk₀_assoc, hπ]
    _ = (Ext.mk₀ (π[W₀] ≫ d)).comp δ (zero_add n) := by
      rw [hγ, Ext.mk₀_comp_mk₀_assoc]
    _ = _ := by rw [hprod]

end SupportTransport

section WhiskerLeft

variable {D : Type*} [Category* D] (G : D ⥤ C)

/-- Restricting `relFreeToTensor U W a b h` along `G` is `relFreeToTensor` of the restricted
pairs, up to `Subfunctor.whiskerLeftCokernelFreeIso` on each relative chain functor and the
equality `objectwiseTensor.comp_obj_obj`. -/
lemma whiskerLeft_relFreeToTensor_comp_whiskerLeftCokernelFreeIso_hom {V' V X : C ⥤ Type w}
    {U' : Subfunctor V'} (U : Subfunctor V) (W : Subfunctor X) (a : V' ⟶ V) (b : V' ⟶ X)
    (h : U' ≤ U.preimage a ⊔ W.preimage b) :
    Functor.whiskerLeft G (relFreeToTensor U W a b h) ≫
        eqToHom (objectwiseTensor.comp_obj_obj G _ _) ≫
        ((objectwiseTensor D).map (U.whiskerLeftCokernelFreeIso G).hom).app _ ≫
        ((objectwiseTensor D).obj _).map (W.whiskerLeftCokernelFreeIso G).hom =
      (U'.whiskerLeftCokernelFreeIso G).hom ≫ relFreeToTensor (U.whiskerLeft G)
        (W.whiskerLeft G) (Functor.whiskerLeft G a) (Functor.whiskerLeft G b)
        (whiskerLeft_le_preimage_sup_preimage G h) := by
  -- `objectwiseTensor.comp_obj_obj` holds by `rfl`.
  have he : eqToHom (objectwiseTensor.comp_obj_obj G
      (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))
      (cokernel (Functor.whiskerRight W.ι AddCommGrpCat.free))) = 𝟙 _ :=
    eqToHom_refl _ _
  rw [he]
  refine (congrArg (Functor.whiskerLeft G (relFreeToTensor U W a b h) ≫ ·)
    (Category.id_comp _)).trans ?_
  have : Epi (Functor.whiskerLeft G (cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free))) :=
    ((Functor.whiskeringLeft D C AddCommGrpCat).obj G).map_epi _
  rw [← cancel_epi (Functor.whiskerLeft G
      (cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free))),
    whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom_assoc]
  refine AddCommGrpCat.free_natTrans_ext (F := G ⋙ V') fun Z p ↦ ?_
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, relFreeToTensor_app_freeMk]
  -- `simp` cannot rewrite the composite on the left, whose intermediate types agree only through
  -- `objectwiseTensor.comp_obj_obj`; so evaluate the two factors one after the other.
  refine (NatTrans.comp_app_apply (Functor.whiskerLeft G (relFreeToTensor U W a b h)) _ Z
    _).trans ((congrArg _ (relFreeToTensor_app_freeMk U W a b h (G.obj Z) p)).trans ?_)
  refine (objectwiseTensor.map_app_comp_obj_map_app_tmul _ _ Z _ _).trans ?_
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
