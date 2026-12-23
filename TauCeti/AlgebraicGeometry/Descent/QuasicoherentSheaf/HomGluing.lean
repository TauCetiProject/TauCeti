/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Directed
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Separated
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# Gluing morphisms into a quasi-coherent module along a covering family

Morphisms of `𝒪_X`-modules into a quasi-coherent module descend along fpqc coverings
(`TauCeti.AlgebraicGeometry.Descent.existsUnique_pullback_map_eq_of_mem_fpqcTopology`). This file
states the descent in the form used to glue morphisms from local data: for an fpqc covering family
`gᵢ : Uᵢ ⟶ X`, an `𝒪_X`-module `M` and a quasi-coherent `N`, morphisms `φᵢ : gᵢ^* M ⟶ gᵢ^* N` which
agree on the fibre products `Uᵢ ×_X Uⱼ` are the pullbacks of a unique morphism `M ⟶ N`
(`TauCeti.AlgebraicGeometry.Descent.existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology`).

For a locally directed open cover `𝒰` of `X` (Mathlib's `Scheme.Cover.LocallyDirected`), such as
the cover of a scheme by its affine opens, the agreement on the fibre products follows from the
agreement along the transition maps `𝒰.X i ⟶ 𝒰.X j`, `i ⟶ j`: the fibre product `Uᵢ ×_X Uⱼ` is
covered by the `Uₖ` mapping to both `Uᵢ` and `Uⱼ`, on which both restrictions are `φₖ`
(`TauCeti.AlgebraicGeometry.Descent.existsUnique_pullback_map_eq_of_locallyDirected`).

## Main results

* `TauCeti.AlgebraicGeometry.Descent.existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology`:
  morphisms into a quasi-coherent module glue along an fpqc covering family from local morphisms
  agreeing on the pairwise fibre products.
* `TauCeti.AlgebraicGeometry.Descent.existsUnique_pullback_map_eq_of_locallyDirected`: morphisms
  into a quasi-coherent module glue along a locally directed open cover from local morphisms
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

/-- Around a commutative square `a ≫ g₁ = b ≫ g₂`, morphisms `φ₁ : g₁^* M ⟶ g₁^* N` and
`φ₂ : g₂^* M ⟶ g₂^* N` have pullbacks along `a` and `b` that agree through the comparison
`a^* g₁^* ≅ b^* g₂^*` exactly when their restrictions to `Y` over `X` are equal. -/
private lemma pullback_map_comp_eq_iff_modulesPullHom_eq {Y U₁ U₂ : Scheme.{u}} {a : Y ⟶ U₁}
    {b : Y ⟶ U₂} {g₁ : U₁ ⟶ X} {g₂ : U₂ ⟶ X} (sq : CommSq a b g₁ g₂)
    (φ₁ : (Scheme.Modules.pullback g₁).obj M ⟶ (Scheme.Modules.pullback g₁).obj N)
    (φ₂ : (Scheme.Modules.pullback g₂).obj M ⟶ (Scheme.Modules.pullback g₂).obj N) :
    (Scheme.Modules.pullback a).map φ₁ ≫ (pullbackCompIsoOfCommSq sq).hom.app N =
        (pullbackCompIsoOfCommSq sq).hom.app M ≫ (Scheme.Modules.pullback b).map φ₂ ↔
      modulesPullHom φ₁ a _ _ rfl rfl = modulesPullHom φ₂ b _ _ sq.w.symm sq.w.symm := by
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom,
    modulesPseudofunctor_pullHom, pullbackCompIsoOfCommSq_hom_app, pullbackCompIsoOfCommSq_hom_app,
    ← cancel_epi ((pullbackComp a g₁).inv.app M),
    ← cancel_mono ((pullbackComp b g₂).hom.app N ≫ (pullbackCongr sq.w.symm).hom.app N)]
  simp [pullbackCongr]

/-- If the family `φ` agrees on the pairwise fibre products, its restriction to a scheme `Y` over
`X` does not depend on the member of the family through which `Y ⟶ X` factors. -/
private lemma modulesPullHom_eq_of_comp_eq {ι : Type v} {U : ι → Scheme.{u}} (g : ∀ i, U i ⟶ X)
    (φ : ∀ i, (Scheme.Modules.pullback (g i)).obj M ⟶ (Scheme.Modules.pullback (g i)).obj N)
    (hφ : ∀ i j, (Scheme.Modules.pullback (pullback.fst (g i) (g j))).map (φ i) ≫
        (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app N =
      (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app M ≫
        (Scheme.Modules.pullback (pullback.snd (g i) (g j))).map (φ j)) {i j : ι} {Y : Scheme.{u}}
    {q : Y ⟶ X} (a : Y ⟶ U i) (b : Y ⟶ U j) (ha : a ≫ g i = q) (hb : b ≫ g j = q) :
    modulesPullHom (φ i) a q q ha ha = modulesPullHom (φ j) b q q hb hb := by
  have key :=
    (pullback_map_comp_eq_iff_modulesPullHom_eq ⟨pullback.condition⟩ (φ i) (φ j)).mp (hφ i j)
  have h (l : Y ⟶ pullback (g i) (g j)) (hl : l ≫ pullback.fst (g i) (g j) ≫ g i = q) :
      modulesPullHom (φ i) (l ≫ pullback.fst _ _) q q (by rw [Category.assoc, hl])
          (by rw [Category.assoc, hl]) =
        modulesPullHom (φ j) (l ≫ pullback.snd _ _) q q
          (by rw [Category.assoc, ← pullback.condition, hl])
          (by rw [Category.assoc, ← pullback.condition, hl]) := by
    rw [← modulesPullHom_modulesPullHom (φ i) _ _ _ l q q rfl rfl hl hl, key,
      modulesPullHom_modulesPullHom]
  simpa only [pullback.lift_fst, pullback.lift_snd] using
    h (pullback.lift a b (ha.trans hb.symm)) (by rw [pullback.lift_fst_assoc, ha])

/-- **Morphisms into a quasi-coherent module glue along fpqc covering families.** Let
`gᵢ : Uᵢ ⟶ X` be a family generating an fpqc covering sieve, `M` an `𝒪_X`-module and `N` a
quasi-coherent one. Morphisms `φᵢ : gᵢ^* M ⟶ gᵢ^* N` whose pullbacks to every fibre product
`Uᵢ ×_X Uⱼ` agree, through the comparison of the two composite pullbacks, are the pullbacks of a
unique morphism `M ⟶ N`. -/
theorem existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology [N.IsQuasicoherent] {ι : Type v}
    {U : ι → Scheme.{u}} (g : ∀ i, U i ⟶ X) (hg : Sieve.ofArrows U g ∈ Scheme.fpqcTopology X)
    (φ : ∀ i, (Scheme.Modules.pullback (g i)).obj M ⟶ (Scheme.Modules.pullback (g i)).obj N)
    (hφ : ∀ i j, (Scheme.Modules.pullback (pullback.fst (g i) (g j))).map (φ i) ≫
        (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app N =
      (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app M ≫
        (Scheme.Modules.pullback (pullback.snd (g i) (g j))).map (φ j)) :
    ∃! ψ : M ⟶ N, ∀ i, (Scheme.Modules.pullback (g i)).map ψ = φ i := by
  have hR (Z : Over X) (p : Z ⟶ Over.mk (𝟙 X))
      (hp : (Sieve.overEquiv (Over.mk (𝟙 X))).symm (Sieve.ofArrows U g) p) :
      ∃ (i : ι) (a : Z.left ⟶ U i), a ≫ g i = Z.hom := by
    obtain ⟨i, a, ha⟩ :=
      (Sieve.mem_ofArrows_iff U g p.left).mp ((Sieve.overEquiv_symm_iff _ p).mp hp)
    exact ⟨i, a, ha.symm.trans ((Category.comp_id _).symm.trans (Over.w p))⟩
  choose i a ha using hR
  obtain ⟨ψ, hψ, -⟩ := existsUnique_pullback_map_eq_of_mem_fpqcTopology (M := M) (N := N)
    (R := (Sieve.overEquiv (Over.mk (𝟙 X))).symm (Sieve.ofArrows U g))
    (by rwa [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply])
    (fun Z p hp ↦ modulesPullHom (φ (i Z p hp)) (a Z p hp) Z.hom Z.hom (ha Z p hp) (ha Z p hp))
    fun Z Z' f p hp ↦ by
      have hf : (f.left ≫ a Z p hp) ≫ g _ = Z'.hom := by rw [Category.assoc, ha, Over.w f]
      refine (modulesPullHom_eq_of_comp_eq g φ hφ _ (f.left ≫ a Z p hp) _ hf).trans ?_
      rw [← modulesPullHom_modulesPullHom _ _ _ _ _ _ _ (ha Z p hp) (ha Z p hp) (Over.w f)
        (Over.w f), ← modulesPullHom_eq_pullHom]
  have key (j : ι) : (Scheme.Modules.pullback (g j)).map ψ = φ j := by
    refine (hψ (Z := Over.mk (g j)) (Over.homMk (g j)) ((Sieve.overEquiv_symm_iff _ _).mpr
      (Sieve.ofArrows_mk U g j))).trans ((modulesPullHom_eq_of_comp_eq g φ hφ _ (𝟙 _) _
        (Category.id_comp _)).trans (modulesPullHom_id _))
  exact ⟨ψ, key, fun ψ' hψ' ↦ Hom.ext_of_fpqc _ _ g hg fun j ↦ (hψ' j).trans (key j).symm⟩

section LocallyDirected

variable (𝒰 : X.OpenCover)
  (φ : ∀ i, (Scheme.Modules.pullback (𝒰.f i)).obj M ⟶ (Scheme.Modules.pullback (𝒰.f i)).obj N)

/-- If the restriction of `φ j` along every transition map is `φ i`, then restricting `φ j` along
`a` and then along `b` gives `φ k` whenever `b ≫ a` is a transition map `𝒰.X k ⟶ 𝒰.X j`. -/
private lemma modulesPullHom_modulesPullHom_eq [Category* 𝒰.I₀] [𝒰.LocallyDirected]
    (hφ : ∀ {i j : 𝒰.I₀} (h : i ⟶ j),
      modulesPullHom (φ j) (𝒰.trans h) (𝒰.f i) (𝒰.f i) (𝒰.trans_map h) (𝒰.trans_map h) = φ i)
    {j k : 𝒰.I₀} (h : k ⟶ j) {Y : Scheme.{u}} (a : Y ⟶ 𝒰.X j) (b : 𝒰.X k ⟶ Y) (q : Y ⟶ X)
    (ha : a ≫ 𝒰.f j = q) (hb : b ≫ q = 𝒰.f k) (hab : b ≫ a = 𝒰.trans h) :
    modulesPullHom (modulesPullHom (φ j) a q q ha ha) b (𝒰.f k) (𝒰.f k) hb hb = φ k := by
  rw [modulesPullHom_modulesPullHom]
  simpa only [hab] using hφ h

/-- **Morphisms into a quasi-coherent module glue along a locally directed open cover.** Let `𝒰` be
a locally directed open cover of `X`, `M` an `𝒪_X`-module and `N` a quasi-coherent one. Morphisms
`φᵢ : (𝒰.f i)^* M ⟶ (𝒰.f i)^* N` such that for every `h : i ⟶ j` the pullback of `φⱼ` along the
transition map `𝒰.X i ⟶ 𝒰.X j` is `φᵢ`, through the identification of the two pullbacks of `M` and
of `N` to `𝒰.X i`, are the pullbacks of a unique morphism `M ⟶ N`. -/
theorem existsUnique_pullback_map_eq_of_locallyDirected [N.IsQuasicoherent]
    [Category* 𝒰.I₀] [𝒰.LocallyDirected]
    (hφ : ∀ {i j : 𝒰.I₀} (h : i ⟶ j),
      (Scheme.Modules.pullback (𝒰.trans h)).map (φ j) ≫
          (pullbackComp (𝒰.trans h) (𝒰.f j)).hom.app N ≫
            (pullbackCongr (𝒰.trans_map h)).hom.app N =
        (pullbackComp (𝒰.trans h) (𝒰.f j)).hom.app M ≫
          (pullbackCongr (𝒰.trans_map h)).hom.app M ≫ φ i) :
    ∃! ψ : M ⟶ N, ∀ i, (Scheme.Modules.pullback (𝒰.f i)).map ψ = φ i := by
  -- `hφ` says that the restriction `pullHom` of `φ j` along a transition map is `φ i`.
  have hφ' {i j : 𝒰.I₀} (h : i ⟶ j) :
      modulesPullHom (φ j) (𝒰.trans h) (𝒰.f i) (𝒰.f i) (𝒰.trans_map h) (𝒰.trans_map h) = φ i := by
    rw [modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom, hφ h]
    simp
  refine existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology 𝒰.f
    (Scheme.zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology) φ fun i j ↦ ?_
  -- The restrictions of `φ i` and `φ j` to `𝒰.X i ×_X 𝒰.X j` agree on its cover by the `𝒰.X k`
  -- mapping to both, where both are `φ k`.
  have key : modulesPullHom (φ i) (pullback.fst (𝒰.f i) (𝒰.f j)) _ _ rfl rfl =
      modulesPullHom (φ j) (pullback.snd (𝒰.f i) (𝒰.f j)) _ _ pullback.condition.symm
        pullback.condition.symm := by
    -- The cover `Scheme.Cover.intersectionOfLocallyDirected` of the fibre product by the `𝒰.X l`
    -- mapping to both `𝒰.X i` and `𝒰.X j`, written with its maps unfolded.
    let c (k : Σ l : 𝒰.I₀, (l ⟶ i) × (l ⟶ j)) : 𝒰.X k.1 ⟶ pullback (𝒰.f i) (𝒰.f j) :=
      pullback.lift (𝒰.trans k.2.1) (𝒰.trans k.2.2) (by simp)
    have (k : Σ l : 𝒰.I₀, (l ⟶ i) × (l ⟶ j)) : IsOpenImmersion (c k) :=
      (𝒰.intersectionOfLocallyDirected i j).map_prop k
    refine (jointlyFaithful_pullback_of_isOpenCover_opensRange c
      (Scheme.OpenCover.isOpenCover_opensRange
        (𝒰.intersectionOfLocallyDirected i j))).map_injective fun k ↦ ?_
    have e : c k ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i = 𝒰.f k.1 := by
      rw [pullback.lift_fst_assoc, 𝒰.trans_map]
    -- Pulling back along `c k` is the restriction `pullHom` along `c k`, up to isomorphism.
    have hc (ψ : (Scheme.Modules.pullback (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i)).obj M ⟶
        (Scheme.Modules.pullback (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i)).obj N) :
        (Scheme.Modules.pullback (c k)).map ψ =
          (pullbackComp (c k) _).hom.app M ≫ (pullbackCongr e).hom.app M ≫
            modulesPullHom ψ (c k) _ _ e e ≫ (pullbackCongr e).inv.app N ≫
              (pullbackComp (c k) _).inv.app N := by
      rw [modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom]
      simp
    rw [hc, hc,
      modulesPullHom_modulesPullHom_eq 𝒰 φ hφ' k.2.1 _ _ _ rfl e (pullback.lift_fst _ _ _),
      modulesPullHom_modulesPullHom_eq 𝒰 φ hφ' k.2.2 _ _ _ pullback.condition.symm e
        (pullback.lift_snd _ _ _)]
  exact (pullback_map_comp_eq_iff_modulesPullHom_eq ⟨pullback.condition⟩ (φ i) (φ j)).mpr key

end LocallyDirected

end TauCeti.AlgebraicGeometry.Descent
