/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.GoodReduction.AbelianVariety
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.CategoryTheory.Monoidal.Cartesian.Hom
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Points of an abelian variety with good reduction

Let `A` be an abelian variety over a field `K` with good reduction over `R`, so that `A` is
isomorphic to the base change of an abelian scheme `𝒜` over `R`. The points of `A` with values in
a `K`-algebra are then the points of `𝒜` with values in the same algebra, compatibly with the group
laws.

## Main results

* `AbelianVariety.HasGoodModel.exists_mulEquiv_points`: for a commutative `K`-algebra `M`, the
  `M`-valued points of `A` are those of a good model, naturally in `M`.
-/

public section

open scoped CategoryTheory.Obj

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A : AbelianVariety K} {R : Type u} [CommRing R] [Algebra R K]

/-- **The points of a variety with good reduction are the points of the good model.** Let `A` be an
abelian variety over `K` with good reduction over `R`. There are an abelian scheme `𝒜` over `R` and,
for every commutative `K`-algebra `M`, an isomorphism from the group of `M`-valued points of `A` to
that of `𝒜`, natural in `M`. -/
theorem HasGoodModel.exists_mulEquiv_points (h : A.HasGoodModel R) :
    ∃ (𝒜 : AbelianScheme (Spec (.of R)))
      (Φ : ∀ (M : Type u) [CommRing M] [Algebra K M] [Algebra R M] [IsScalarTower R K M],
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M))) ⟶ A.toOver) ≃*
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R M))) ⟶ 𝒜.toOver)),
      ∀ (M M' : Type u) [CommRing M] [Algebra K M] [Algebra R M] [IsScalarTower R K M]
        [CommRing M'] [Algebra K M'] [Algebra R M'] [IsScalarTower R K M'] (σ : M →ₐ[K] M')
        (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M))) ⟶ A.toOver),
        Φ M' (specOverMap σ ≫ p) = specOverMap (σ.restrictScalars R) ≫ Φ M p := by
  obtain ⟨𝒜, ⟨e⟩⟩ := hasGoodModel_iff_exists_baseChange_iso.1 h
  let s := Spec.map (CommRingCat.ofHom (algebraMap R K))
  -- the marking as an isomorphism of group objects over `K`; its source and target are those of
  -- `toOverFunctor.mapIso e.symm` by definition, by `AbelianScheme.ofAbelianVariety_toOver` and
  -- `AbelianScheme.grpMk_baseChange_toOver`
  let g : A.toOver ≅ (Over.pullback s).obj 𝒜.toOver :=
    AbelianScheme.toOverFunctor.mapIso e.symm
  -- the same two lemmas identify the group laws, and `g.hom` is `toOverHom e.inv` by definition of
  -- `Functor.mapIso`
  have : IsMonHom g.hom := inferInstanceAs (IsMonHom (AbelianScheme.toOverHom e.inv))
  let Φ (M : Type u) [CommRing M] [Algebra K M] [Algebra R M] [IsScalarTower R K M] :=
    let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M)))
    let e := ((Over.mapPullbackAdj s).homMulEquivOfMonObj T 𝒜.toOver).symm
    ((Hom.mulEquivCongrRight g T).trans e).trans
      (Hom.mulEquivCongrLeft (overMapObjOverMkIsoOverMk R K M) 𝒜.toOver)
  have hΦ (M : Type u) [CommRing M] [Algebra K M] [Algebra R M] [IsScalarTower R K M]
      (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M))) ⟶ A.toOver) :
      (Φ M p).left = p.left ≫ g.hom.left ≫ Limits.pullback.fst 𝒜.toOver.hom s := by
    simp only [Φ, MulEquiv.trans_apply, Hom.mulEquivCongrRight_apply_eq_comp,
      Hom.mulEquivCongrLeft_apply, Over.comp_left, overMapObjOverMkIsoOverMk_inv_left,
      Adjunction.homMulEquivOfMonObj_symm_apply,
      Over.mapPullbackAdj_homEquiv_symm_left]
    -- The remaining factor is the identity of `Spec M`. Its target is the source of `p.left` only
    -- after unfolding `Over.map` and `Over.mk`, so `simp` does not apply `Category.id_comp`.
    exact (Category.id_comp _).trans (Category.assoc _ _ _)
  refine ⟨𝒜, Φ, fun M M' _ _ _ _ _ _ _ _ σ p ↦ Over.OverMorphism.ext ?_⟩
  rw [hΦ, Over.comp_left, Over.comp_left, hΦ, specOverMap_left, specOverMap_left]
  -- `σ.restrictScalars R` and `σ` have the same underlying ring homomorphism
  exact Category.assoc _ _ _

end TauCeti.AlgebraicGeometry.AbelianVariety
