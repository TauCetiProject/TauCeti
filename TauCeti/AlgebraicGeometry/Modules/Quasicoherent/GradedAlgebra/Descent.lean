/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.HomGluing
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc

/-!
# Descent of morphisms of graded quasicoherent algebras along fpqc coverings

Morphisms of quasi-coherent modules descend along fpqc coverings
(`TauCeti.AlgebraicGeometry.Descent.existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology`).
This file deduces the same for graded quasicoherent algebras. Let `gᵢ : Uᵢ ⟶ X` generate an fpqc
covering sieve and let `B`, `C` be graded quasicoherent algebras on `X`. Morphisms of graded
algebras `φᵢ : gᵢ^* B ⟶ gᵢ^* C` which agree on chosen fibre products `Uᵢ ×_X Uⱼ`, through the
comparisons `pullbackCompIsoOfCommSq` of the two composite pullbacks, are the pullbacks of a
unique morphism of graded algebras `B ⟶ C`
(`existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology`, in
`TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra`).

The homogeneous components of the `φᵢ` are compatible families of morphisms of quasi-coherent
modules `gᵢ^* Bₙ ⟶ gᵢ^* Cₙ`, so they descend to morphisms `Bₙ ⟶ Cₙ`. These preserve the unit and
the homogeneous multiplications because they do so after pullback along every `gᵢ`: pullback is
strong monoidal, the pullback of a graded algebra carries the pulled-back unit and
multiplications (`pullback_obj_one`, `pullback_obj_mul`), the `φᵢ` preserve them, and pullback
along an fpqc covering family is jointly faithful on modules
(`AlgebraicGeometry.Scheme.Modules.Hom.ext_of_fpqc`). For the same reason, pullback along an fpqc
covering family is jointly faithful on graded algebras (`hom_ext_of_fpqc`) and jointly reflects
isomorphisms (`isIso_of_fpqc`).

For isomorphisms this is the uniqueness half of fpqc descent of graded quasicoherent algebras
(`existsUnique_iso_pullback_map_hom_eq_of_ofArrows_mem_fpqcTopology`). Let `p : S' ⟶ S` generate
an fpqc covering sieve, with kernel pair `r₁, r₂ : S' ×_S S' ⟶ S'`. A graded algebra `A` on `S'`
with a gluing `ψ : r₁^* A ⟶ r₂^* A` descends to at most one graded algebra on `S` up to unique
isomorphism: if `Ψ : p^* B ≅ A` and `Ψ' : p^* B' ≅ A` both carry `ψ` to the canonical gluing of
the pullback, there is a unique isomorphism `e : B ≅ B'` with `p^* e ≫ Ψ' = Ψ`
(`existsUnique_iso_pullback_map_hom_comp_eq`). In polarised descent (SGA 1, Exposé VIII, §7) this
applies to the section algebra of a polarisation with the gluing induced by its descent datum:
the section algebra of the descended polarisation is its only descent, up to unique
isomorphism.

## Main declarations

All in the namespace `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra`:

* `hom_ext_of_fpqc` and `isIso_of_fpqc`: pullback along an fpqc covering family is jointly
  faithful on graded quasicoherent algebras and jointly reflects isomorphisms.
* `existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology`: **descent of morphisms of graded
  quasicoherent algebras** along an fpqc covering family.
* `existsUnique_iso_pullback_map_hom_eq_of_ofArrows_mem_fpqcTopology`: the same for isomorphisms.
* `existsUnique_iso_pullback_map_hom_comp_eq`: **uniqueness of the descended graded algebra** of
  a gluing along a single fpqc covering.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1 and §7.
* The Stacks Project, Proposition 35.5.2 (023T), descent of quasi-coherent modules along fpqc
  coverings.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open Functor.OplaxMonoidal

universe u v

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

variable {X Y : Scheme.{u}} {B C : GradedQuasicoherentAlgebra X}

/-! ### Descent of morphisms -/

variable {ι : Type v} {U : ι → Scheme.{u}} (g : ∀ i, U i ⟶ X)
  (hg : Sieve.ofArrows U g ∈ Scheme.fpqcTopology X)

include hg in
/-- **Pullback along an fpqc covering family is jointly faithful on graded quasicoherent
algebras.** Two morphisms of graded algebras whose pullbacks along every member of a family
generating an fpqc covering sieve agree are equal. -/
theorem hom_ext_of_fpqc {φ φ' : B ⟶ C}
    (h : ∀ i, (pullback (g i)).map φ = (pullback (g i)).map φ') : φ = φ' := by
  refine hom_ext _ _ fun n ↦ Scheme.Modules.Hom.ext_of_fpqc _ _ g hg fun i ↦ ?_
  rw [← pullbackHomComponent_pullback_map, ← pullbackHomComponent_pullback_map, h i]

include hg in
/-- **Pullback along an fpqc covering family reflects isomorphisms of graded quasicoherent
algebras.** A morphism of graded algebras whose pullbacks along every member of a family
generating an fpqc covering sieve are isomorphisms is an isomorphism. -/
theorem isIso_of_fpqc (φ : B ⟶ C) (h : ∀ i, IsIso ((pullback (g i)).map φ)) : IsIso φ := by
  refine isIso_of_isIso_hom_hom_hom φ fun n ↦ Scheme.Modules.Hom.isIso_of_fpqc _ g hg fun i ↦ ?_
  rw [← pullbackHomComponent_pullback_map, pullbackHomComponent_def]
  infer_instance

include hg in
/-- **Morphisms of graded quasicoherent algebras descend along fpqc covering families.** Let
`gᵢ : Uᵢ ⟶ X` be a family generating an fpqc covering sieve and `B`, `C` graded quasicoherent
algebras on `X`. Morphisms of graded algebras `φᵢ : gᵢ^* B ⟶ gᵢ^* C` whose pullbacks to a chosen
fibre product `Uᵢ ×_X Uⱼ` agree for every pair, through the comparisons of the two composite
pullbacks, are the pullbacks of a unique morphism of graded algebras `B ⟶ C`. -/
theorem existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology
    (φ : ∀ i, (pullback (g i)).obj B ⟶ (pullback (g i)).obj C)
    {P : ι → ι → Scheme.{u}} {a : ∀ i j, P i j ⟶ U i} {b : ∀ i j, P i j ⟶ U j}
    (h : ∀ i j, IsPullback (a i j) (b i j) (g i) (g j))
    (hφ : ∀ i j, (pullback (a i j)).map (φ i) ≫
        (pullbackCompIsoOfCommSq (h i j).toCommSq).hom.app C =
      (pullbackCompIsoOfCommSq (h i j).toCommSq).hom.app B ≫ (pullback (b i j)).map (φ j)) :
    ∃! ψ : B ⟶ C, ∀ i, (pullback (g i)).map ψ = φ i := by
  -- Descend the homogeneous components as morphisms of quasi-coherent modules.
  have hB (n : ℕ) : (B.obj.toMon.X n).IsQuasicoherent :=
    (isGradedQuasicoherentAlgebra_iff _).1 B.property n
  have hC (n : ℕ) : (C.obj.toMon.X n).IsQuasicoherent :=
    (isGradedQuasicoherentAlgebra_iff _).1 C.property n
  choose ψ hψ _ using fun n ↦ Descent.existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology
    (M := B.obj.toMon.X n) (N := C.obj.toMon.X n) g hg
    (fun i ↦ pullbackHomComponent (g i) (φ i) n) h
    fun i j ↦ pullback_map_pullbackHomComponent_comp (h i j).toCommSq (hφ i j) n
  beta_reduce at hψ
  -- The descended components preserve the unit and the multiplications, as they do after
  -- pullback along every member of the covering.
  have one_ψ : B.obj.toMon.one ≫ ψ 0 = C.obj.toMon.one :=
    Scheme.Modules.Hom.ext_of_fpqc _ _ g hg fun i ↦ by
      rw [Functor.map_comp, hψ, pullback_map_one_comp_pullbackHomComponent]
  have mul_ψ (k l : ℕ) :
      (ψ k ⊗ₘ ψ l) ≫ C.obj.toMon.mul k l = B.obj.toMon.mul k l ≫ ψ (k + l) :=
    Scheme.Modules.Hom.ext_of_fpqc _ _ g hg fun i ↦ by
      rw [Functor.map_comp, Functor.map_comp, ← cancel_epi
        (inv (δ (Scheme.Modules.pullback (g i)) (B.obj.toMon.X k) (B.obj.toMon.X l))), hψ,
        pullback_map_mul_comp_pullbackHomComponent, IsIso.inv_comp_eq, ← hψ k i, ← hψ l i,
        δ_natural_assoc, IsIso.hom_inv_id_assoc]
  refine ⟨homMk ψ one_ψ mul_ψ, fun i ↦ eq_of_pullbackHomComponent_eq fun n ↦ ?_,
    fun ψ' hψ' ↦ hom_ext_of_fpqc g hg fun i ↦ (hψ' i).trans ?_⟩
  · rw [pullbackHomComponent_pullback_map, congrFun (homMk_hom_hom_hom ψ one_ψ mul_ψ) n, hψ]
  · exact (eq_of_pullbackHomComponent_eq fun n ↦ by
      rw [pullbackHomComponent_pullback_map, congrFun (homMk_hom_hom_hom ψ one_ψ mul_ψ) n,
        hψ]).symm

include hg in
/-- **Isomorphisms of graded quasicoherent algebras descend along fpqc covering families.** In the
situation of `existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology`, isomorphisms of graded
algebras `eᵢ : gᵢ^* B ≅ gᵢ^* C` which agree on the chosen fibre products are the pullbacks of a
unique isomorphism `B ≅ C`. -/
theorem existsUnique_iso_pullback_map_hom_eq_of_ofArrows_mem_fpqcTopology
    (e : ∀ i, (pullback (g i)).obj B ≅ (pullback (g i)).obj C)
    {P : ι → ι → Scheme.{u}} {a : ∀ i j, P i j ⟶ U i} {b : ∀ i j, P i j ⟶ U j}
    (h : ∀ i j, IsPullback (a i j) (b i j) (g i) (g j))
    (he : ∀ i j, (pullback (a i j)).map (e i).hom ≫
        (pullbackCompIsoOfCommSq (h i j).toCommSq).hom.app C =
      (pullbackCompIsoOfCommSq (h i j).toCommSq).hom.app B ≫ (pullback (b i j)).map (e j).hom) :
    ∃! ψ : B ≅ C, ∀ i, (pullback (g i)).map ψ.hom = (e i).hom := by
  obtain ⟨ψ, hψ, huniq⟩ :=
    existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology g hg (fun i ↦ (e i).hom) h he
  have : IsIso ψ := isIso_of_fpqc g hg ψ fun i ↦ by rw [hψ]; infer_instance
  exact ⟨asIso ψ, hψ, fun ψ' hψ' ↦ Iso.ext (huniq ψ'.hom hψ')⟩

/-! ### Uniqueness of the descended graded algebra -/

variable {S S' K : Scheme.{u}} {p : S' ⟶ S} {r₁ r₂ : K ⟶ S'} (hK : IsPullback r₁ r₂ p p)
  (hp : Sieve.ofArrows (fun _ : Unit ↦ S') (fun _ ↦ p) ∈ Scheme.fpqcTopology S)
  {B B' : GradedQuasicoherentAlgebra S} {A : GradedQuasicoherentAlgebra S'}
  {ψ : (pullback r₁).obj A ⟶ (pullback r₂).obj A}

include hK hp in
/-- **Uniqueness of the descended graded algebra.** Let `p : S' ⟶ S` generate an fpqc covering
sieve, with kernel pair `r₁, r₂ : K ⟶ S'`, and let `ψ : r₁^* A ⟶ r₂^* A` be a gluing of a graded
quasicoherent algebra `A` on `S'`. If the isomorphisms `Ψ : p^* B ≅ A` and `Ψ' : p^* B' ≅ A` from
pullbacks of graded algebras on `S` both carry `ψ` to the canonical gluing
`r₁^* p^* ≅ r₂^* p^*` of the pullback, then there is a unique isomorphism `e : B ≅ B'` with
`p^* e ≫ Ψ' = Ψ`. -/
theorem existsUnique_iso_pullback_map_hom_comp_eq (Ψ : (pullback p).obj B ≅ A)
    (Ψ' : (pullback p).obj B' ≅ A)
    (hψ : (pullback r₁).map Ψ.hom ≫ ψ =
      (pullbackCompIsoOfCommSq hK.toCommSq).hom.app B ≫ (pullback r₂).map Ψ.hom)
    (hψ' : (pullback r₁).map Ψ'.hom ≫ ψ =
      (pullbackCompIsoOfCommSq hK.toCommSq).hom.app B' ≫ (pullback r₂).map Ψ'.hom) :
    ∃! e : B ≅ B', (pullback p).map e.hom ≫ Ψ'.hom = Ψ.hom := by
  -- The composite `p^* B ≅ A ≅ p^* B'` is compatible with the canonical gluings.
  have he : (pullback r₁).map (Ψ ≪≫ Ψ'.symm).hom ≫
      (pullbackCompIsoOfCommSq hK.toCommSq).hom.app B' =
      (pullbackCompIsoOfCommSq hK.toCommSq).hom.app B ≫ (pullback r₂).map (Ψ ≪≫ Ψ'.symm).hom := by
    have hψ'' : (pullback r₁).map Ψ'.inv ≫ (pullbackCompIsoOfCommSq hK.toCommSq).hom.app B' =
        ψ ≫ (pullback r₂).map Ψ'.inv := by
      rw [← cancel_epi ((pullback r₁).map Ψ'.hom), ← Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% hψ', ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rw [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Functor.map_comp, Category.assoc, hψ'',
      reassoc_of% hψ]
  refine (existsUnique_congr fun e ↦ ?_).mp
    (existsUnique_iso_pullback_map_hom_eq_of_ofArrows_mem_fpqcTopology (fun _ : Unit ↦ p) hp
      (fun _ ↦ Ψ ≪≫ Ψ'.symm) (fun _ _ ↦ hK) fun _ _ ↦ he)
  simp only [Iso.trans_hom, Iso.symm_hom, forall_const, Iso.eq_comp_inv]

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
