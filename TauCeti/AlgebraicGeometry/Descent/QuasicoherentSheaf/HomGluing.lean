/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Directed
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# Gluing morphisms of quasi-coherent modules along a covering family

Morphisms of quasi-coherent modules descend along fpqc coverings
(`TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_isPrestack_fpqcTopology`). This file states
the descent in the form used to glue morphisms from local data: for an fpqc covering family
`gᵢ : Uᵢ ⟶ X` and quasi-coherent modules `M`, `N` on `X`, morphisms `φᵢ : gᵢ^* M ⟶ gᵢ^* N` which
agree on the fibre products `Uᵢ ×_X Uⱼ` are the pullbacks of a unique morphism `M ⟶ N`
(`TauCeti.AlgebraicGeometry.Descent.existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology`).

For a locally directed open cover `𝒰` of `X` (Mathlib's `Scheme.Cover.LocallyDirected`), such as
the cover of a scheme by its affine opens, the agreement on the fibre products follows from the
agreement along the transition maps `𝒰.X i ⟶ 𝒰.X j`, `i ⟶ j`: the fibre product `Uᵢ ×_X Uⱼ` is
covered by the `Uₖ` mapping to both `Uᵢ` and `Uⱼ`, on which both restrictions are `φₖ`
(`TauCeti.AlgebraicGeometry.Descent.existsUnique_pullback_map_eq_of_locallyDirected`).

## Main results

* `TauCeti.AlgebraicGeometry.Descent.existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology`:
  morphisms of quasi-coherent modules glue along an fpqc covering family from local morphisms
  agreeing on the pairwise fibre products.
* `TauCeti.AlgebraicGeometry.Descent.existsUnique_pullback_map_eq_of_locallyDirected`: morphisms
  of quasi-coherent modules glue along a locally directed open cover from local morphisms
  compatible with the transition maps.

## References

* The Stacks Project, Proposition 35.5.2 (023T), descent of quasi-coherent modules along fpqc
  coverings, and Section 6.33, *Glueing sheaves*.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Scheme.Modules

universe u v

namespace TauCeti.AlgebraicGeometry.Descent

variable {X : Scheme.{u}} {M N : X.Modules}

/-- The family `φ` is a morphism of the canonical descent data of `M` and `N` along `g`, once it
agrees on the pairwise fibre products. -/
private noncomputable def descentHom [M.IsQuasicoherent] [N.IsQuasicoherent] {ι : Type v}
    {U : ι → Scheme.{u}} (g : ∀ i, U i ⟶ X)
    (φ : ∀ i, (Scheme.Modules.pullback (g i)).obj M ⟶ (Scheme.Modules.pullback (g i)).obj N)
    (hφ : ∀ i j, (Scheme.Modules.pullback (pullback.fst (g i) (g j))).map (φ i) ≫
        (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app N =
      (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app M ≫
        (Scheme.Modules.pullback (pullback.snd (g i) (g j))).map (φ j)) :
    (qcohPseudofunctor.toDescentData g).obj (⟨M, inferInstance⟩ : QuasicoherentSheaf X) ⟶
      (qcohPseudofunctor.toDescentData g).obj (⟨N, inferInstance⟩ : QuasicoherentSheaf X) :=
  Pseudofunctor.DescentData.homMkOfIsPullback (fun i ↦ ObjectProperty.homMk (φ i))
    (fun i j ↦ IsPullback.of_hasPullback (g i) (g j)) fun i j ↦ by
      refine (qcohPseudofunctor_toDescentData_obj_hom_comp_iff g
        (IsPullback.of_hasPullback (g i) (g j)).toCommSq _ _ _ _).2 ?_
      rw [qcohPseudofunctor_toDescentData_obj_hom]
      exact hφ i j

/-- **Morphisms of quasi-coherent modules glue along fpqc covering families.** Let
`gᵢ : Uᵢ ⟶ X` be a family generating an fpqc covering sieve and `M`, `N` quasi-coherent modules on
`X`. Morphisms `φᵢ : gᵢ^* M ⟶ gᵢ^* N` whose pullbacks to every fibre product `Uᵢ ×_X Uⱼ` agree,
through the comparison of the two composite pullbacks, are the pullbacks of a unique morphism
`M ⟶ N`. -/
theorem existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology [M.IsQuasicoherent]
    [N.IsQuasicoherent] {ι : Type v}
    {U : ι → Scheme.{u}} (g : ∀ i, U i ⟶ X) (hg : Sieve.ofArrows U g ∈ Scheme.fpqcTopology X)
    (φ : ∀ i, (Scheme.Modules.pullback (g i)).obj M ⟶ (Scheme.Modules.pullback (g i)).obj N)
    (hφ : ∀ i j, (Scheme.Modules.pullback (pullback.fst (g i) (g j))).map (φ i) ≫
        (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app N =
      (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app M ≫
        (Scheme.Modules.pullback (pullback.snd (g i) (g j))).map (φ j)) :
    ∃! ψ : M ⟶ N, ∀ i, (Scheme.Modules.pullback (g i)).map ψ = φ i := by
  have hF := qcohPseudofunctor.fullyFaithfulToDescentData g hg
  have key (i : ι) : (Scheme.Modules.pullback (g i)).map (hF.preimage (descentHom g φ hφ)).hom =
      φ i :=
    (qcohPseudofunctor_map_toFunctor_map_hom (g i).op.toLoc _).symm.trans
      ((congrArg InducedCategory.Hom.hom
        (Pseudofunctor.DescentData.toDescentData_preimage_hom hF _ i)).trans
        (congrArg InducedCategory.Hom.hom
          (Pseudofunctor.DescentData.homMkOfIsPullback_hom _ _ _ i)))
  exact ⟨_, key, fun ψ hψ ↦ pullback_hom_ext_of_mem_fpqcTopology (M := ⟨M, inferInstance⟩)
    (N := ⟨N, inferInstance⟩) g hg fun i ↦ (hψ i).trans (key i).symm⟩

section LocallyDirected

variable (𝒰 : X.OpenCover)
  (φ : ∀ i, (Scheme.Modules.pullback (𝒰.f i)).obj M ⟶ (Scheme.Modules.pullback (𝒰.f i)).obj N)

/-- The restriction of `φ i` along `a : Y ⟶ 𝒰.X i`, read as a morphism `q^* M ⟶ q^* N` for
`q = a ≫ 𝒰.f i`. -/
private noncomputable def restr {Y : Scheme.{u}} (q : Y ⟶ X) {i : 𝒰.I₀} (a : Y ⟶ 𝒰.X i)
    (ha : a ≫ 𝒰.f i = q) :
    (Scheme.Modules.pullback q).obj M ⟶ (Scheme.Modules.pullback q).obj N :=
  (pullbackCongr ha).inv.app M ≫ (pullbackComp a (𝒰.f i)).inv.app M ≫
    (Scheme.Modules.pullback a).map (φ i) ≫ (pullbackComp a (𝒰.f i)).hom.app N ≫
      (pullbackCongr ha).hom.app N

/-- `restr` depends on the morphism `a` only through its value. -/
private lemma restr_congr {Y : Scheme.{u}} (q : Y ⟶ X) {i : 𝒰.I₀} {a a' : Y ⟶ 𝒰.X i}
    (e : a = a') (ha : a ≫ 𝒰.f i = q) :
    restr 𝒰 φ q a ha = restr 𝒰 φ q a' (e ▸ ha) := by
  subst e
  rfl

/-- Restricting along a further morphism `r` is pulling back along `r`. -/
private lemma pullback_map_restr {Y Y' : Scheme.{u}} (r : Y' ⟶ Y) (q : Y ⟶ X) {i : 𝒰.I₀}
    (a : Y ⟶ 𝒰.X i) (ha : a ≫ 𝒰.f i = q) :
    (Scheme.Modules.pullback r).map (restr 𝒰 φ q a ha) =
      (pullbackComp r q).hom.app M ≫
        restr 𝒰 φ (r ≫ q) (r ≫ a) (by rw [Category.assoc, ha]) ≫
          (pullbackComp r q).inv.app N := by
  subst ha
  have hM : (pullbackComp r (a ≫ 𝒰.f i)).hom.app M ≫
      (pullbackCongr (Category.assoc r a (𝒰.f i))).inv.app M ≫
        (pullbackComp (r ≫ a) (𝒰.f i)).inv.app M =
      (Scheme.Modules.pullback r).map ((pullbackComp a (𝒰.f i)).inv.app M) ≫
        (pullbackComp r a).hom.app _ := by
    rw [← cancel_epi ((Scheme.Modules.pullback r).map ((pullbackComp a (𝒰.f i)).hom.app M)),
      pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc,
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
    simp [pullbackCongr]
  have hN : (pullbackComp r a).hom.app _ ≫ (pullbackComp (r ≫ a) (𝒰.f i)).hom.app N ≫
      (pullbackCongr (Category.assoc r a (𝒰.f i))).hom.app N ≫
        (pullbackComp r (a ≫ 𝒰.f i)).inv.app N =
      (Scheme.Modules.pullback r).map ((pullbackComp a (𝒰.f i)).hom.app N) := by
    rw [← cancel_epi ((pullbackComp r a).inv.app _), Iso.inv_hom_id_app_assoc,
      pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app]
    simp [pullbackCongr]
  simp only [restr, pullbackCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hM, ← NatTrans.naturality_assoc, hN, CategoryTheory.Functor.comp_map]

/-- Along a transition map, the restriction of `φ j` is `φ i`. -/
private lemma restr_trans [Category* 𝒰.I₀] [𝒰.LocallyDirected]
    (hφ : ∀ {i j : 𝒰.I₀} (h : i ⟶ j),
      (Scheme.Modules.pullback (𝒰.trans h)).map (φ j) ≫
          (pullbackComp (𝒰.trans h) (𝒰.f j)).hom.app N ≫
            (pullbackCongr (𝒰.trans_map h)).hom.app N =
        (pullbackComp (𝒰.trans h) (𝒰.f j)).hom.app M ≫
          (pullbackCongr (𝒰.trans_map h)).hom.app M ≫ φ i)
    {i j : 𝒰.I₀} (h : i ⟶ j) (q : 𝒰.X i ⟶ X) (e : 𝒰.f i = q)
    (ha : 𝒰.trans h ≫ 𝒰.f j = q) :
    restr 𝒰 φ q (𝒰.trans h) ha =
      (pullbackCongr e).inv.app M ≫ φ i ≫ (pullbackCongr e).hom.app N := by
  subst e
  simp only [restr, pullbackCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  rw [hφ h]
  simp [pullbackCongr]

/-- **Morphisms of quasi-coherent modules glue along a locally directed open cover.** Let `𝒰` be
a locally directed open cover of `X` and `M`, `N` quasi-coherent modules on `X`. Morphisms
`φᵢ : (𝒰.f i)^* M ⟶ (𝒰.f i)^* N` such that for every `h : i ⟶ j` the pullback of `φⱼ` along the
transition map `𝒰.X i ⟶ 𝒰.X j` is `φᵢ`, through the identification of the two pullbacks of `M` and
of `N` to `𝒰.X i`, are the pullbacks of a unique morphism `M ⟶ N`. -/
theorem existsUnique_pullback_map_eq_of_locallyDirected [M.IsQuasicoherent] [N.IsQuasicoherent]
    [Category* 𝒰.I₀] [𝒰.LocallyDirected]
    (hφ : ∀ {i j : 𝒰.I₀} (h : i ⟶ j),
      (Scheme.Modules.pullback (𝒰.trans h)).map (φ j) ≫
          (pullbackComp (𝒰.trans h) (𝒰.f j)).hom.app N ≫
            (pullbackCongr (𝒰.trans_map h)).hom.app N =
        (pullbackComp (𝒰.trans h) (𝒰.f j)).hom.app M ≫
          (pullbackCongr (𝒰.trans_map h)).hom.app M ≫ φ i) :
    ∃! ψ : M ⟶ N, ∀ i, (Scheme.Modules.pullback (𝒰.f i)).map ψ = φ i := by
  refine existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology 𝒰.f
    (Scheme.zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology) φ fun i j ↦ ?_
  -- The restrictions of `φ i` and `φ j` to `𝒰.X i ×_X 𝒰.X j` agree on its cover by the `𝒰.X k`
  -- mapping to both, where both are `φ k`.
  have key : restr 𝒰 φ (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) (pullback.fst _ _) rfl =
      restr 𝒰 φ _ (pullback.snd (𝒰.f i) (𝒰.f j)) pullback.condition.symm := by
    -- The cover `Scheme.Cover.intersectionOfLocallyDirected` of the fibre product by the `𝒰.X l`
    -- mapping to both `𝒰.X i` and `𝒰.X j`, written with its maps unfolded.
    let c (k : Σ l : 𝒰.I₀, (l ⟶ i) × (l ⟶ j)) : 𝒰.X k.1 ⟶ pullback (𝒰.f i) (𝒰.f j) :=
      pullback.lift (𝒰.trans k.2.1) (𝒰.trans k.2.2) (by simp)
    have (k : Σ l : 𝒰.I₀, (l ⟶ i) × (l ⟶ j)) : IsOpenImmersion (c k) :=
      (𝒰.intersectionOfLocallyDirected i j).map_prop k
    refine (jointlyFaithful_pullback_of_isOpenCover_opensRange c
      (Scheme.OpenCover.isOpenCover_opensRange
        (𝒰.intersectionOfLocallyDirected i j))).map_injective fun k ↦ ?_
    have e : 𝒰.f k.1 = c k ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i := by
      rw [pullback.lift_fst_assoc, 𝒰.trans_map]
    rw [pullback_map_restr, pullback_map_restr, restr_congr 𝒰 φ _ (pullback.lift_fst _ _ _),
      restr_congr 𝒰 φ _ (pullback.lift_snd _ _ _), restr_trans 𝒰 φ hφ k.2.1 _ e,
      restr_trans 𝒰 φ hφ k.2.2 _ e]
  simp only [restr, pullbackCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id] at key
  rw [pullbackCompIsoOfCommSq_hom_app, pullbackCompIsoOfCommSq_hom_app,
    ← cancel_epi ((pullbackComp (pullback.fst (𝒰.f i) (𝒰.f j)) (𝒰.f i)).inv.app M)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% key]
  simp [pullbackCongr]

end LocallyDirected

end TauCeti.AlgebraicGeometry.Descent
