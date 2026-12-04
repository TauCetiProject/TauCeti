/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Subfunctor.MayerVietoris

/-!
# Excision and exact sequences of triples for relative free abelian functors

For a functor `V : C ⥤ Type w` and a subfunctor `U : Subfunctor V`, the relative free abelian
functor `ℤ[V] / ℤ[U]` is `cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)`. A morphism
`u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U` induces a morphism
`Subfunctor.relativeFreeMap u h : ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]`.

## Main results

* `CategoryTheory.Subfunctor.relativeFreeMap`, `CategoryTheory.Subfunctor.π_comp_relativeFreeMap`,
  `CategoryTheory.Subfunctor.relativeFreeMap_id`, `CategoryTheory.Subfunctor.relativeFreeMap_comp`:
  functoriality of `ℤ[V] / ℤ[U]` for maps of pairs `(V', U') ⟶ (V, U)`.
* `CategoryTheory.Subfunctor.relativeFreeExcisionIso`,
  `CategoryTheory.Subfunctor.π_comp_relativeFreeExcisionIso_hom`: for a monomorphism `u : V' ⟶ V`
  and `U : Subfunctor V`, the canonical excision isomorphism
  `ℤ[V'] / ℤ[u⁻¹ U] ≅ ℤ[range u ⊔ U] / ℤ[U]`.
* `CategoryTheory.Subfunctor.relativeFreeTripleShortComplex`,
  `CategoryTheory.Subfunctor.shortExact_relativeFreeTripleShortComplex`: for a monomorphism
  `u : V' ⟶ V` and `U : Subfunctor V`, the sequence
  `0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` is short exact.
* `CategoryTheory.Subfunctor.bijective_precomp_relativeFreeMap_of_le`: if `U' ≤ U` and
  `ℤ[U'] ⟶ ℤ[U]` is an Ext-equivalence for `F`, then `ℤ[V] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` induces
  bijections on `Extⁿ(-, F)` for all `n`.
* `CategoryTheory.Subfunctor.isExtEquivFor_relativeFreeMap_excision`: **excision** — if
  `u : V' ⟶ V` is a monomorphism and `ℤ[range u ⊔ U] ⟶ ℤ[V]` is an Ext-equivalence for `F`, then
  `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U]` is an Ext-equivalence for `F`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.relFreeAb.map`,
`New.Variety.relFreeAb.shortExact_triple`, `New.Variety.relFreeAb.isCohomEquiv_of_le`,
`New.Variety.relFreeAb.excision`), generalized to arbitrary universes `t, w, v, u` and sharpened
to require only Ext-equivalence of the relevant subfunctor inclusion rather than global density.
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- For a morphism `u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U : Subfunctor V`, the
induced morphism `ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` on relative free abelian functors. -/
noncomputable def Subfunctor.relativeFreeMap {V' V : C ⥤ Type w}
    {U' : Subfunctor V'} {U : Subfunctor V} (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free) ⟶
      cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.desc _ (Functor.whiskerRight u AddCommGrpCat.free ≫ cokernel.π _) (by
    have hfac : U'.ι ≫ u = Subfunctor.homOfLe h ≫ U.fromPreimage u ≫ U.ι := by
      rw [Subfunctor.fromPreimage_ι, Subfunctor.homOfLe_ι_assoc]
    rw [← Functor.whiskerRight_comp_assoc, hfac, Functor.whiskerRight_comp_assoc,
      Functor.whiskerRight_comp_assoc, cokernel.condition, comp_zero, comp_zero])

@[reassoc (attr := simp)]
lemma Subfunctor.π_comp_relativeFreeMap {V' V : C ⥤ Type w}
    {U' : Subfunctor V'} {U : Subfunctor V} (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≫ Subfunctor.relativeFreeMap u h =
      Functor.whiskerRight u AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.π_desc _ _ _

@[simp]
lemma Subfunctor.relativeFreeMap_id {V : C ⥤ Type w} (U : Subfunctor V)
    (h : U ≤ U.preimage (𝟙 V) := (U.preimage_id).ge) :
    Subfunctor.relativeFreeMap (U' := U) (U := U) (𝟙 V) h = 𝟙 _ := by
  apply coequalizer.hom_ext; simp

@[simp]
lemma Subfunctor.relativeFreeMap_comp {V'' V' V : C ⥤ Type w}
    {U'' : Subfunctor V''} {U' : Subfunctor V'} {U : Subfunctor V}
    (v : V'' ⟶ V') (u : V' ⟶ V) (h₁ : U'' ≤ U'.preimage v) (h₂ : U' ≤ U.preimage u) :
    Subfunctor.relativeFreeMap v h₁ ≫ Subfunctor.relativeFreeMap u h₂ =
      Subfunctor.relativeFreeMap (v ≫ u) (by
        rw [Subfunctor.preimage_comp]; exact fun c x hx ↦ h₂ c (h₁ c hx)) := by
  apply coequalizer.hom_ext; simp [Functor.whiskerRight_comp]

/-- The canonical excision isomorphism `ℤ[V'] / ℤ[u⁻¹ U] ≅ ℤ[range u ⊔ U] / ℤ[U]` for a
monomorphism `u : V' ⟶ V` and a subfunctor `U : Subfunctor V`. -/
noncomputable def Subfunctor.relativeFreeExcisionIso {V' V : C ⥤ Type w}
    (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) ≅
      cokernel (Functor.whiskerRight
        (Subfunctor.homOfLe (le_sup_right : U ≤ Subfunctor.range u ⊔ U)) AddCommGrpCat.free) := by
  let W : Subfunctor V := Subfunctor.range u
  let a := Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : U ≤ W ⊔ U)) AddCommGrpCat.free
  have : Mono (Subfunctor.toRange u) := mono_of_mono_fac (Subfunctor.toRange_ι u)
  have : ∀ c, IsIso ((Subfunctor.toRange u).app c) := fun _ ↦ isIso_of_mono_of_epi _
  have : IsIso (Subfunctor.toRange u) := NatIso.isIso_of_isIso_app _
  have hpush := W.isPushout_free U
  have hinv_u : inv (Subfunctor.toRange u) ≫ u = W.ι :=
    (IsIso.inv_comp_eq (Subfunctor.toRange u)).mpr (Subfunctor.toRange_ι u).symm
  have hinv_pre :
      Functor.whiskerRight (Subfunctor.homOfLe (inf_le_left : W ⊓ U ≤ W)) AddCommGrpCat.free ≫
        Functor.whiskerRight (inv (Subfunctor.toRange u)) AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) = 0 := by
    have hfac : Subfunctor.homOfLe (inf_le_left : W ⊓ U ≤ W) ≫ inv (Subfunctor.toRange u) =
        Subfunctor.lift (Subfunctor.homOfLe (inf_le_left : W ⊓ U ≤ W) ≫ inv (Subfunctor.toRange u))
          (fun c _ ⟨⟨y, hyW, hyU⟩, hmem⟩ ↦ by
            have happ : u.app c (inv ((Subfunctor.toRange u).app c) ⟨y, hyW⟩) = y := by
              simpa using congrArg (fun f ↦ f.app c ⟨y, hyW⟩) hinv_u
            rw [← hmem]; simpa [Subfunctor.preimage, happ] using hyU) ≫ (U.preimage u).ι :=
      (Subfunctor.lift_ι _ _).symm
    rw [← Functor.whiskerRight_comp_assoc, hfac, Functor.whiskerRight_comp_assoc,
      cokernel.condition, comp_zero]
  let descW := hpush.desc
    (Functor.whiskerRight (inv (Subfunctor.toRange u)) AddCommGrpCat.free ≫ cokernel.π _)
    0 (by simpa [zero_comp] using hinv_pre)
  refine
    { hom := cokernel.desc _
        (Functor.whiskerRight (Subfunctor.lift u (le_sup_left : W ≤ W ⊔ U)) AddCommGrpCat.free ≫
          cokernel.π a) (by
        have hfac : (U.preimage u).ι ≫ Subfunctor.lift u (le_sup_left : W ≤ W ⊔ U) =
            U.fromPreimage u ≫ Subfunctor.homOfLe le_sup_right :=
          (cancel_mono (W ⊔ U).ι).mp (by simp [Subfunctor.lift_ι, Subfunctor.fromPreimage_ι])
        rw [← Functor.whiskerRight_comp_assoc, hfac, Functor.whiskerRight_comp_assoc,
          cokernel.condition, comp_zero])
      inv := cokernel.desc a descW (hpush.inr_desc _ _ _)
      hom_inv_id := by
        apply coequalizer.hom_ext
        have hlift : Subfunctor.lift u (le_sup_left : W ≤ W ⊔ U) =
            Subfunctor.toRange u ≫ Subfunctor.homOfLe le_sup_left :=
          (cancel_mono (W ⊔ U).ι).mp (by
            rw [Category.assoc, Subfunctor.homOfLe_ι, Subfunctor.toRange_ι, Subfunctor.lift_ι])
        rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, Category.comp_id, hlift,
          Functor.whiskerRight_comp_assoc, hpush.inl_desc, ← Functor.whiskerRight_comp_assoc,
          IsIso.hom_inv_id]; simp
      inv_hom_id := by
        apply coequalizer.hom_ext
        rw [cokernel.π_desc_assoc, Category.comp_id]
        refine hpush.hom_ext ?_ (by rw [hpush.inr_desc_assoc, zero_comp, cokernel.condition])
        have hcomp : inv (Subfunctor.toRange u) ≫ Subfunctor.lift u (le_sup_left : W ≤ W ⊔ U) =
            Subfunctor.homOfLe le_sup_left :=
          (cancel_mono (W ⊔ U).ι).mp (by rw [Category.assoc, Subfunctor.lift_ι, hinv_u,
            Subfunctor.homOfLe_ι])
        rw [hpush.inl_desc_assoc, Category.assoc, cokernel.π_desc,
          ← Functor.whiskerRight_comp_assoc, hcomp] }

@[reassoc (attr := simp)]
lemma Subfunctor.π_comp_relativeFreeExcisionIso_hom {V' V : C ⥤ Type w}
    (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    cokernel.π (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) ≫
        (Subfunctor.relativeFreeExcisionIso u U).hom =
      Functor.whiskerRight (Subfunctor.lift u (le_sup_left : Subfunctor.range u ≤
        Subfunctor.range u ⊔ U)) AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight
          (Subfunctor.homOfLe (le_sup_right : U ≤ Subfunctor.range u ⊔ U)) AddCommGrpCat.free) :=
  cokernel.π_desc _ _ _

/-- The short complex `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U]` associated to
`u : V' ⟶ V` and `U : Subfunctor V`. -/
@[expose, simps! X₁ X₂ X₃ f g]
noncomputable def Subfunctor.relativeFreeTripleShortComplex {V' V : C ⥤ Type w}
    (u : V' ⟶ V) (U : Subfunctor V) :
    ShortComplex (C ⥤ AddCommGrpCat.{w}) :=
  ShortComplex.mk
    (Subfunctor.relativeFreeMap u (le_rfl : U.preimage u ≤ U.preimage u))
    (Subfunctor.relativeFreeMap (U' := U) (U := Subfunctor.range u ⊔ U) (𝟙 V)
      (by rw [Subfunctor.preimage_id]; exact le_sup_right))
    (by
      apply coequalizer.hom_ext
      have hfac : Functor.whiskerRight u AddCommGrpCat.free =
          Functor.whiskerRight (Subfunctor.lift u
            (le_sup_left : Subfunctor.range u ≤ Subfunctor.range u ⊔ U)) AddCommGrpCat.free ≫
          Functor.whiskerRight (Subfunctor.range u ⊔ U).ι AddCommGrpCat.free := by
        rw [← Functor.whiskerRight_comp, Subfunctor.lift_ι]
      rw [Subfunctor.π_comp_relativeFreeMap_assoc, Subfunctor.π_comp_relativeFreeMap,
        comp_zero, ← Functor.whiskerRight_comp_assoc, Category.comp_id, hfac, Category.assoc,
        cokernel.condition, comp_zero])

/-- For a monomorphism `u : V' ⟶ V` and a subfunctor `U : Subfunctor V`, the sequence of triples
`0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` is short exact. -/
theorem Subfunctor.shortExact_relativeFreeTripleShortComplex {V' V : C ⥤ Type w}
    (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    (Subfunctor.relativeFreeTripleShortComplex u U).ShortExact := by
  let W : Subfunctor V := Subfunctor.range u
  let a := Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : U ≤ W ⊔ U)) AddCommGrpCat.free
  let b := Functor.whiskerRight (W ⊔ U).ι AddCommGrpCat.free
  have hab : a ≫ b = Functor.whiskerRight U.ι AddCommGrpCat.free := by
    rw [← Functor.whiskerRight_comp, Subfunctor.homOfLe_ι]
  let e₂ : cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) ≅ cokernel (a ≫ b) :=
    cokernel.mapIso _ _ (Iso.refl _) (Iso.refl _) (by simp [hab])
  have h2 : cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) ≫ e₂.hom =
      cokernel.π (a ≫ b) := by simp [e₂]
  let e : Subfunctor.relativeFreeTripleShortComplex u U ≅ TauCeti.cokernelCompSequence a b :=
    ShortComplex.isoMk (Subfunctor.relativeFreeExcisionIso u U) e₂ (Iso.refl _)
      (by
        dsimp [Subfunctor.relativeFreeTripleShortComplex]
        refine (cancel_epi (cokernel.π (Functor.whiskerRight (U.preimage u).ι
          AddCommGrpCat.free))).mp ?_
        rw [Subfunctor.π_comp_relativeFreeExcisionIso_hom_assoc,
          Subfunctor.π_comp_relativeFreeMap_assoc, h2, cokernel.π_desc,
          ← Functor.whiskerRight_comp_assoc, Subfunctor.lift_ι])
      (by
        dsimp [Subfunctor.relativeFreeTripleShortComplex]
        refine (cancel_epi (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).mp ?_
        rw [reassoc_of% h2, cokernel.π_desc, Category.comp_id, Subfunctor.π_comp_relativeFreeMap]
        simp [b, W])
  exact ShortComplex.shortExact_of_iso e.symm (TauCeti.cokernelCompSequence_shortExact a b)

/-- If `U' ≤ U` are subfunctors of `V` and `ℤ[U'] ⟶ ℤ[U]` is an Ext-equivalence for `F`, then
`ℤ[V] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` induces bijections on `Extⁿ(-, F)` for every `n`. -/
theorem Subfunctor.bijective_precomp_relativeFreeMap_of_le [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {V : C ⥤ Type w} {U' U : Subfunctor V} (h_le : U' ≤ U)
    (h_eq : IsExtEquivFor.{t} F
      (Functor.whiskerRight (U'.preimage U.ι).ι AddCommGrpCat.free)) (n : ℕ) :
    Function.Bijective
      ((Ext.mk₀ (Subfunctor.relativeFreeMap (U' := U') (U := U) (𝟙 V)
        (by rw [Subfunctor.preimage_id]; exact h_le))).precomp F (zero_add n)) := by
  have hS := Subfunctor.shortExact_relativeFreeTripleShortComplex U.ι U'
  have h₁ : ∀ m, Subsingleton (Ext.{t} (Subfunctor.relativeFreeTripleShortComplex U.ι U').X₁ F m) :=
    (isExtEquivFor_iff_of_shortExact (U'.preimage U.ι).shortExact_free).mp h_eq
  have hU : Subfunctor.range U.ι ⊔ U' = U := by rw [Subfunctor.range_ι, sup_eq_left]; exact h_le
  have hg : Function.Bijective
      ((Ext.mk₀ (Subfunctor.relativeFreeTripleShortComplex U.ι U').g).precomp F (zero_add n)) :=
    ⟨hS.precomp_mk₀_g_injective F fun m _ y ↦ ⟨0, @Subsingleton.elim _ (h₁ m) _ _⟩,
      fun x ↦ Ext.contravariant_sequence_exact₂ hS F x (@Subsingleton.elim _ (h₁ n) _ _)⟩
  have hstep : ∀ (W : Subfunctor V) (hW : U' ≤ W), Subfunctor.range U.ι ⊔ U' = W →
      Function.Bijective ((Ext.mk₀ (Subfunctor.relativeFreeMap (U' := U') (U := W) (𝟙 V)
        (by rw [Subfunctor.preimage_id]; exact hW))).precomp F (zero_add n)) := by
    rintro _ _ rfl; exact hg
  exact hstep U h_le hU

/-- **Excision** for relative free abelian functors: if `u : V' ⟶ V` is a monomorphism and
`ℤ[range u ⊔ U] ⟶ ℤ[V]` is an Ext-equivalence for `F`, then `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U]`
is an Ext-equivalence for `F`. -/
theorem Subfunctor.isExtEquivFor_relativeFreeMap_excision [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V)
    (h_eq : IsExtEquivFor.{t} F
      (Functor.whiskerRight (Subfunctor.range u ⊔ U).ι AddCommGrpCat.free)) :
    IsExtEquivFor.{t} F (Subfunctor.relativeFreeMap u (le_rfl : U.preimage u ≤ U.preimage u)) :=
  (isExtEquivFor_iff_of_shortExact (Subfunctor.shortExact_relativeFreeTripleShortComplex u U)).mpr
    ((isExtEquivFor_iff_of_shortExact (Subfunctor.range u ⊔ U).shortExact_free).mp h_eq)

end CategoryTheory
