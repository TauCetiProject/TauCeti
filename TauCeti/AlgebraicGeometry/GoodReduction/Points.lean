/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.GoodReduction.AbelianVariety
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

/-!
# Points of an abelian variety with good reduction

Let `A` be an abelian variety over a field `K` with good reduction over `R`, so that `A` is
isomorphic as a scheme to the generic fibre of an abelian scheme `𝒜` over `R`. The points of `A`
over extensions of `K` are then points of `𝒜`, compatibly with the group laws.

## Main results

* `AbelianVariety.HasGoodModel.exists_injective_monoidHom`: the points of `A` over extensions of
  the ground field embed into the points of a good model.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A : AbelianVariety K} {R : Type u} [CommRing R] [Algebra R K]

/-- **The points of a variety with good reduction as points of the good model.** Let `A` be an
abelian variety over `K` with good reduction over `R`. There is an abelian scheme `𝒜` over `R` such
that, for every extension `M` of `K`, the group of `M`-valued points of `A` embeds into that of `𝒜`,
compatibly with the endomorphisms of `M` over `K`. -/
theorem HasGoodModel.exists_injective_monoidHom (h : A.HasGoodModel R) :
    ∃ 𝒜 : AbelianScheme (Spec (.of R)), ∀ (M : Type u) [Field M] [Algebra K M] [Algebra R M]
      [IsScalarTower R K M],
      ∃ Φ : (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M))) ⟶ A.toOver) →*
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R M))) ⟶ 𝒜.toOver),
        Function.Injective Φ ∧ ∀ (σ : M →ₐ[K] M) p,
          Φ (specOverMap σ ≫ p) = specOverMap (σ.restrictScalars R) ≫ Φ p := by
  obtain ⟨𝒜, ⟨e⟩⟩ := (hasGoodModel_def R A).1 h
  let s := Spec.map (CommRingCat.ofHom (algebraMap R K))
  -- the base change of `𝒜` as a group scheme over `K`
  let G : Grp (Over (Spec (.of K))) := (Over.pullback s).mapGrp.obj (Grp.mk 𝒜.toOver)
  let i : A.toOver ⟶ G.X := e.inv
  have : Mono i := inferInstanceAs (Mono e.inv)
  -- the structure morphism of `G.X` is by definition the second projection of the pullback
  have : IsSeparated G.X.hom :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd 𝒜.toOver.hom s))
  -- the isomorphism `i` of schemes need not respect the group laws, but its translate `g` that
  -- preserves the unit is a homomorphism
  obtain ⟨g, ⟨_, hgi⟩, -⟩ := existsUnique_isMonHom_comp_leftTranslation_hom_eq_of_flat
    (fun V ↦ A.toOver.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral V) i
  have : Mono g := mono_of_mono_fac hgi
  refine ⟨𝒜, fun M _ _ _ _ ↦ ?_⟩
  let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M)))
  let Φ₀ := GroupScheme.baseChangePointMulEquivOfIso s (Grp.mk 𝒜.toOver) (T := T)
    (overMapObjOverMkIsoOverMk R K M).symm
  let Φ : (T ⟶ A.toOver) →* (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R M))) ⟶ 𝒜.toOver) :=
    Φ₀.toMonoidHom.comp (IsMonHom.monoidHom g T)
  have hΦ (p : T ⟶ A.toOver) :
      (Φ p).left = p.left ≫ g.left ≫ Limits.pullback.fst 𝒜.toOver.hom s := by
    -- `Φ p` is `Φ₀ (p ≫ g)` by definition, and the isomorphism of test schemes is the identity on
    -- `Spec M`
    refine (GroupScheme.baseChangePointMulEquivOfIso_apply_left s (Grp.mk 𝒜.toOver)
      (overMapObjOverMkIsoOverMk R K M).symm (p ≫ g)).trans ?_
    rw [Iso.symm_hom, overMapObjOverMkIsoOverMk_inv_left, Over.comp_left]
    exact (Category.id_comp _).trans (Category.assoc _ _ _)
  refine ⟨Φ, fun p q hpq ↦ (cancel_mono g).1 (Φ₀.injective hpq),
    fun σ p ↦ Over.OverMorphism.ext ?_⟩
  rw [hΦ, Over.comp_left, Over.comp_left, hΦ, specOverMap_left, specOverMap_left]
  -- `σ.restrictScalars R` and `σ` have the same underlying ring homomorphism
  exact Category.assoc _ _ _

end TauCeti.AlgebraicGeometry.AbelianVariety
