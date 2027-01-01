/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence

/-!
# The dual of a map into a pullback

Let `g : T ⟶ X` be a morphism of schemes, `M` an `𝒪_X`-module and `i : K ⟶ g^* M` a map of
`𝒪_T`-modules. Write `M^∨` for the internal Hom from `M` to the structure sheaf. The dual of `i`,
read on the pullback of `M^∨`, is the map `g^* M^∨ ⟶ (g^* M)^∨ ⟶ K^∨` that restricts functionals
along `i`. There is no condition on `M` or `K`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.Hom.pullbackDualMap`: the map `g^* M^∨ ⟶ K^∨`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.Hom.pullbackDualMap_comp` and
  `AlgebraicGeometry.Scheme.Modules.Hom.pullbackDualMap_comp_pullback_map`: it is natural in `K` and
  in `M`.
* `AlgebraicGeometry.Scheme.Modules.Hom.exists_pullbackDualMap_comp_eq_of_exists_comp_eq`: if
  `K₁ ≤ K₂` are the kernels of two quotients of `g^* M`, then `g^* M^∨ ⟶ K₁^∨` factors through
  `g^* M^∨ ⟶ K₂^∨`.
* `AlgebraicGeometry.Scheme.Modules.Hom.pullback_map_pullbackDualMap`: it commutes with pullback.
* `AlgebraicGeometry.Scheme.Modules.Hom.comp_map_doubleDualMap_comp_pullbackDualMap`: for a second
  map `j : L ⟶ g^* M^∨`, the composites `K ⟶ g^* M ⟶ g^* M^∨∨ ⟶ L^∨` and `L ⟶ g^* M^∨ ⟶ K^∨` are
  transposes of each other. Both are the pairing of `K` with `L` given by evaluation.
-/

public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X T : Scheme.{u}} {M : X.Modules} {g : T ⟶ X} {K : T.Modules}

/-- **The dual of a map into a pullback.** For a map `i : K ⟶ g^* M` of modules on `T`, the map
`g^* M^∨ ⟶ K^∨` that restricts functionals along `i`: the comparison `g^* M^∨ ⟶ (g^* M)^∨` followed
by the dual of `i`. -/
def pullbackDualMap (i : K ⟶ (pullback g).obj M) :
    (pullback g).obj ((ihom M).obj (𝟙_ X.Modules)) ⟶ (ihom K).obj (𝟙_ T.Modules) :=
  g.pullbackInternalDualComparison M ≫ (pre i).app (𝟙_ T.Modules)

/-- The dual of `i : K ⟶ g^* M` on `g^* M^∨` is the comparison `g^* M^∨ ⟶ (g^* M)^∨` followed by
precomposition with `i`. -/
theorem pullbackDualMap_def (i : K ⟶ (pullback g).obj M) :
    pullbackDualMap i = g.pullbackInternalDualComparison M ≫ (pre i).app (𝟙_ T.Modules) :=
  (rfl)

/-- The dual of the identity of `g^* M`, on `g^* M^∨`, is the comparison `g^* M^∨ ⟶ (g^* M)^∨`. -/
@[simp]
theorem pullbackDualMap_id :
    pullbackDualMap (𝟙 ((pullback g).obj M)) = g.pullbackInternalDualComparison M := by
  rw [pullbackDualMap, pre_id, NatTrans.id_app, Category.comp_id]

/-- The dual of the zero map is zero. -/
@[simp]
theorem pullbackDualMap_zero : pullbackDualMap (0 : K ⟶ (pullback g).obj M) = 0 := by
  rw [pullbackDualMap, pre_app_zero, Limits.comp_zero]

/-- Restriction of functionals along `K' ⟶ K ⟶ g^* M` is restriction to `K` followed by restriction
to `K'`. -/
@[reassoc]
theorem pullbackDualMap_comp {K' : T.Modules} (u : K' ⟶ K) (i : K ⟶ (pullback g).obj M) :
    pullbackDualMap (u ≫ i) = pullbackDualMap i ≫ (pre u).app (𝟙_ T.Modules) := by
  rw [pullbackDualMap, pullbackDualMap, pre_map, NatTrans.comp_app, Category.assoc]

/-- **Duals of nested kernels are nested in the opposite order.** Let `i₁ : K₁ ⟶ g^* M` and
`p₁ : g^* M ⟶ Q₁` compose to zero, and let `i₂ : K₂ ⟶ g^* M` be a kernel of `p₂ : g^* M ⟶ Q₂`. If
`p₂` factors through `p₁`, then `i₁` factors through `i₂`, so restriction of functionals
`g^* M^∨ ⟶ K₁^∨` factors through `g^* M^∨ ⟶ K₂^∨`. -/
theorem exists_pullbackDualMap_comp_eq_of_exists_comp_eq {K₁ K₂ Q₁ Q₂ : T.Modules}
    {i₁ : K₁ ⟶ (pullback g).obj M} {p₁ : (pullback g).obj M ⟶ Q₁} (w₁ : i₁ ≫ p₁ = 0)
    {i₂ : K₂ ⟶ (pullback g).obj M} {p₂ : (pullback g).obj M ⟶ Q₂} {w₂ : i₂ ≫ p₂ = 0}
    (hS₂ : (ShortComplex.mk i₂ p₂ w₂).Exact) [Mono i₂] (h : ∃ r, p₁ ≫ r = p₂) :
    ∃ r, pullbackDualMap i₂ ≫ r = pullbackDualMap i₁ := by
  obtain ⟨r, hr⟩ := h
  -- `i₁` vanishes after `p₂`, so it factors through the kernel `i₂` of `p₂`
  have hi : i₁ ≫ p₂ = 0 := by rw [← hr, reassoc_of% w₁, Limits.zero_comp]
  exact ⟨(pre (hS₂.lift i₁ hi)).app (𝟙_ T.Modules), by
    rw [← pullbackDualMap_comp, hS₂.lift_f]⟩

/-- For `φ : M ⟶ N`, restriction of functionals along `K ⟶ g^* M ⟶ g^* N` is the pullback of the
dual `N^∨ ⟶ M^∨` of `φ` followed by restriction along `K ⟶ g^* M`. -/
@[reassoc]
theorem pullbackDualMap_comp_pullback_map {N : X.Modules} (i : K ⟶ (pullback g).obj M)
    (φ : M ⟶ N) :
    pullbackDualMap (i ≫ (pullback g).map φ) =
      (pullback g).map ((pre φ).app (𝟙_ X.Modules)) ≫ pullbackDualMap i := by
  rw [pullbackDualMap, pullbackDualMap, pre_map, NatTrans.comp_app,
    Scheme.Hom.pullbackInternalDualComparison_naturality_assoc]

/-- **The dual of a map into a pullback commutes with pullback.** For `i : K ⟶ g^* M` on `T` and
`h : T' ⟶ T` with `h ≫ g = g'`, the pullback of `g^* M^∨ ⟶ K^∨` along `h`, followed by the
comparison `h^* K^∨ ⟶ (h^* K)^∨`, is the dual of the pullback `h^* K ⟶ g'^* M` of `i`. -/
@[reassoc]
theorem pullback_map_pullbackDualMap {T' : Scheme.{u}} (i : K ⟶ (pullback g).obj M) (h : T' ⟶ T)
    {g' : T' ⟶ X} (hg : h ≫ g = g') :
    (pullbackCongr hg.symm).hom.app _ ≫ (pullbackComp h g).inv.app _ ≫
        (pullback h).map (pullbackDualMap i) ≫ h.pullbackInternalDualComparison K =
      pullbackDualMap ((pullback h).map i ≫ (pullbackComp h g).hom.app M ≫
        (pullbackCongr hg).hom.app M) := by
  subst hg
  have hc := h.pullbackInternalDualComparison_comp_congr (π := g) rfl M
  simp only [pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp, Iso.trans_hom,
    Iso.app_hom, Category.comp_id] at hc ⊢
  rw [pullbackDualMap, pullbackDualMap, Functor.map_comp, Category.assoc,
    Scheme.Hom.pullbackInternalDualComparison_naturality, reassoc_of% hc,
    Iso.inv_hom_id_app_assoc, pre_map, NatTrans.comp_app]

/-- **Transposition.** For maps `i : K ⟶ g^* M` and `j : L ⟶ g^* M^∨`, the composite
`K ⟶ g^* M ⟶ g^* M^∨∨ ⟶ L^∨` is the transpose of `L ⟶ g^* M^∨ ⟶ K^∨`. Both evaluate the
functionals in `L` on `K`. -/
@[reassoc]
theorem comp_map_doubleDualMap_comp_pullbackDualMap {L : T.Modules} (i : K ⟶ (pullback g).obj M)
    (j : L ⟶ (pullback g).obj ((ihom M).obj (𝟙_ X.Modules))) :
    i ≫ (pullback g).map (doubleDualMap M) ≫ pullbackDualMap j =
      doubleDualMap K ≫ (pre (j ≫ pullbackDualMap i)).app (𝟙_ T.Modules) := by
  have hd := (pullback g).map_doubleDualMap_comp_ihomComparison_app M
  rw [pullback_η, ← Scheme.Hom.pullbackInternalDualComparison_def,
    ← Scheme.Hom.pullbackInternalDualComparison_def] at hd
  simp only [pullbackDualMap, pre_map, NatTrans.comp_app, reassoc_of% hd, ← Category.assoc,
    doubleDualMap_naturality]

end AlgebraicGeometry.Scheme.Modules.Hom
