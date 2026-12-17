/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Extension
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SkewLaurent.Ext.Basic
public import TauCeti.Algebra.Homology.Ext.BaerSum
public import TauCeti.Algebra.Homology.Ext.Realization

/-!
# Extension classes of invertible difference modules via splitting cocycles

Let `R` be a commutative ring equipped with a `Multiplicative ℤ`-action, and let
`σ : R →+* R` be the action of `ofAdd 1`. For a short exact sequence
`S : 0 → M → E → N → 0` of invertible difference modules with an `R`-linear splitting
`s : N →ₗ[R] E`, the identification `extOneAddEquivCokerHom` of `Ext¹(N, M)` with the cokernel of
`homFrobeniusSubOne N M` sends the extension class of `S` to the class of the splitting cocycle
`splittingCocycle hS s hs` (see `TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Extension`).

## Main results

* `TauCeti.FrobeniusModuleCat.extOneAddEquivCokerHom_extClass`: when `S.X₃` is projective over `R`,
  `extOneAddEquivCokerHom S.X₃ S.X₁ hS.extClass = Submodule.Quotient.mk (splittingCocycle hS s hs)`.
* `TauCeti.FrobeniusModuleCat.extOneAddEquivCokerHom_cocycleExtension`: the extension class of
  `cocycleExtensionShortComplex M N c` is the class of `c`.
* `TauCeti.FrobeniusModuleCat.extOneAddEquivCokerHom_extClass_baerSum` and
  `TauCeti.FrobeniusModuleCat.exists_iso_baerSum_cocycleExtension`: the Baer sum of extensions adds
  their splitting cocycles.

Together with `CategoryTheory.ShortComplex.ShortExact.extClass_eq_zero_iff_exists_section`,
`TauCeti.FrobeniusModuleCat.mk_splittingCocycle_eq_zero_iff` shows that the extension class
vanishes exactly when the class of a splitting cocycle does.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Multiplicative SkewMonoidAlgebra

universe w u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section

variable {R : Type u} [CommRing R] [MulSemiringAction (Multiplicative ℤ) R]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ))

section ExtClass

variable [HasExt.{w} (FrobeniusModuleCat
  ((MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ)) : R →+* R)))]

/-- Over `R[Φ, Φ⁻¹; σ]`, the extension class of a short exact sequence with `R`-linear splitting
`s` is the class of the two-term resolution composed with the map induced by the splitting
cocycle. No projectivity is needed. -/
private theorem extAddEquiv_extClass_eq_comp
    {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)
    (s : S.X₃.carrier →ₗ[R] S.X₂.carrier) (hs : S.g.hom.f.hom.comp s = LinearMap.id) :
    (skewLaurentEquivalence R).extAddEquiv.{w, u} S.X₃ S.X₁ 1 hS.extClass =
      (ModuleCat.skewLaurentShortComplex_shortExact
        ((skewLaurentEquivalence R).functor.obj S.X₃)).extClass.comp
        (Ext.mk₀ (ModuleCat.skewLaurentInducedHom
          (homAddEquivRestrictScalarsHom S.X₃ S.X₁ (splittingCocycle hS s hs)))) (add_zero 1) := by
  let F := (skewLaurentEquivalence R).functor
  have hS' : (S.map F).ShortExact := hS.map_of_exact F
  let s' := homAddEquivRestrictScalarsHom S.X₃ S.X₂ s
  have hs' : s' ≫ (ModuleCat.restrictScalars
      (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).map (S.map F).g =
      𝟙 ((ModuleCat.restrictScalars
        (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj (F.obj S.X₃)) := by
    dsimp only [s', ShortComplex.map_g]
    rw [homAddEquivRestrictScalarsHom_comp_map, hs, homAddEquivRestrictScalarsHom_id]
  have hc' : homAddEquivRestrictScalarsHom S.X₃ S.X₁ (splittingCocycle hS s hs) ≫
      (ModuleCat.restrictScalars
        (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).map (S.map F).f =
      ModuleCat.skewLaurentHomDiff (F.obj S.X₃) (F.obj S.X₂) s' := by
    dsimp only [s', ShortComplex.map_f]
    rw [homAddEquivRestrictScalarsHom_comp_map, comp_splittingCocycle,
      homAddEquivRestrictScalarsHom_homFrobeniusSubOne]
  rw [Equivalence.extAddEquiv_apply, Ext.mapExactFunctor_extClass]
  exact ModuleCat.extClass_eq_comp_skewLaurentInducedHom_of_splitting.{u, u, u} hS' s' hs' _ hc'

/-- Under `extOneAddEquivCokerHom`, the extension class `hS.extClass` of a short exact sequence
with `R`-linear splitting `s` is the class of `splittingCocycle hS s hs`. -/
theorem extOneAddEquivCokerHom_extClass
    {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)
    [Module.Projective R S.X₃.carrier]
    (s : S.X₃.carrier →ₗ[R] S.X₂.carrier) (hs : S.g.hom.f.hom.comp s = LinearMap.id) :
    extOneAddEquivCokerHom S.X₃ S.X₁ hS.extClass =
      Submodule.Quotient.mk (splittingCocycle hS s hs) := by
  rw [extOneAddEquivCokerHom_apply, extAddEquiv_extClass_eq_comp hS s hs,
    ← ModuleCat.skewLaurentExtOneAddEquiv_symm_mk.{u, u, u}, AddEquiv.apply_symm_apply,
    cokerSkewLaurentAddEquivCokerHom_mk, AddEquiv.symm_apply_apply]

end ExtClass

/-- Under `extOneAddEquivCokerHom`, the extension class of `cocycleExtensionShortComplex M N c` is
the class of `c`. -/
@[simp]
theorem extOneAddEquivCokerHom_cocycleExtension (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) [Module.Projective R N.carrier]
    [HasExt.{w} (FrobeniusModuleCat
      ((MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ)) : R →+* R)))] :
    extOneAddEquivCokerHom N M (cocycleExtensionShortComplex_shortExact M N c).extClass =
      Submodule.Quotient.mk c := by
  rw [extOneAddEquivCokerHom_extClass (cocycleExtensionShortComplex_shortExact M N c)
    (LinearMap.inr R M.carrier N.carrier) (cocycleExtensionShortComplex_g_comp_inr M N c),
    splittingCocycle_cocycleExtension]

section BaerSum

variable [HasExt.{w} (FrobeniusModuleCat
  ((MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ)) : R →+* R)))]

/-- Pushing out a short exact sequence along `u : S.X₁ ⟶ M'` composes the splitting cocycle with
`u`. -/
theorem extOneAddEquivCokerHom_extClass_push
    {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)
    [Module.Projective R S.X₃.carrier]
    (s : S.X₃.carrier →ₗ[R] S.X₂.carrier) (hs : S.g.hom.f.hom.comp s = LinearMap.id)
    {M' : FrobeniusModuleCat (σ : R →+* R)} (u : S.X₁ ⟶ M') :
    extOneAddEquivCokerHom S.X₃ M' (hS.push u).extClass =
      Submodule.Quotient.mk (u.hom.f.hom.comp (splittingCocycle hS s hs)) := by
  rw [ShortComplex.ShortExact.extClass_push hS u]
  apply (extOneAddEquivCokerHom S.X₃ M').symm.injective
  rw [AddEquiv.symm_apply_apply]
  have h1 := extOneAddEquivCokerHom_extClass hS s hs
  rw [← AddEquiv.eq_symm_apply] at h1
  rw [h1, extOneAddEquivCokerHom_symm_mk_comp_mk₀]

/-- Pulling back a short exact sequence along `v : N' ⟶ S.X₃` precomposes the splitting cocycle with
`v`. -/
theorem extOneAddEquivCokerHom_extClass_pull
    {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)
    [Module.Projective R S.X₃.carrier]
    (s : S.X₃.carrier →ₗ[R] S.X₂.carrier) (hs : S.g.hom.f.hom.comp s = LinearMap.id)
    {N' : FrobeniusModuleCat (σ : R →+* R)} [Module.Projective R N'.carrier] (v : N' ⟶ S.X₃) :
    extOneAddEquivCokerHom N' S.X₁ (hS.pull v).extClass =
      Submodule.Quotient.mk ((splittingCocycle hS s hs).comp v.hom.f.hom) := by
  rw [ShortComplex.ShortExact.extClass_pull hS v]
  apply (extOneAddEquivCokerHom N' S.X₁).symm.injective
  rw [AddEquiv.symm_apply_apply]
  have h1 := extOneAddEquivCokerHom_extClass hS s hs
  rw [← AddEquiv.eq_symm_apply] at h1
  rw [h1, mk₀_comp_extOneAddEquivCokerHom_symm_mk]

/-- The Baer sum of two extensions adds their splitting cocycles modulo coboundaries. -/
theorem extOneAddEquivCokerHom_extClass_baerSum
    {M N : FrobeniusModuleCat (σ : R →+* R)} [Module.Projective R N.carrier]
    {E₁ E₂ : FrobeniusModuleCat (σ : R →+* R)}
    {i₁ : M ⟶ E₁} {p₁ : E₁ ⟶ N} {w₁ : i₁ ≫ p₁ = 0}
    {i₂ : M ⟶ E₂} {p₂ : E₂ ⟶ N} {w₂ : i₂ ≫ p₂ = 0}
    (hS₁ : (ShortComplex.mk i₁ p₁ w₁).ShortExact)
    (hS₂ : (ShortComplex.mk i₂ p₂ w₂).ShortExact)
    (s₁ : N.carrier →ₗ[R] E₁.carrier) (hs₁ : p₁.hom.f.hom.comp s₁ = LinearMap.id)
    (s₂ : N.carrier →ₗ[R] E₂.carrier) (hs₂ : p₂.hom.f.hom.comp s₂ = LinearMap.id) :
    extOneAddEquivCokerHom N M (hS₁.baerSum hS₂).extClass =
      Submodule.Quotient.mk
        (splittingCocycle hS₁ s₁ hs₁ + splittingCocycle hS₂ s₂ hs₂) := by
  rw [ShortComplex.ShortExact.extClass_baerSum hS₁ hS₂, map_add,
    extOneAddEquivCokerHom_extClass hS₁ s₁ hs₁,
    extOneAddEquivCokerHom_extClass hS₂ s₂ hs₂, Submodule.Quotient.mk_add]

end BaerSum

/-- The Baer sum of `cocycleExtensionShortComplex M N c₁` and `cocycleExtensionShortComplex M N c₂`
is isomorphic (fixing endpoints) to `cocycleExtensionShortComplex M N (c₁ + c₂)`. -/
theorem exists_iso_baerSum_cocycleExtension {M N : FrobeniusModuleCat (σ : R →+* R)}
    (c₁ c₂ : N.carrier →ₗ[R] M.carrier) :
    ∃ e : (cocycleExtensionShortComplex M N c₁).baerSum
          (cocycleExtensionInl M N c₂) (cocycleExtensionSnd M N c₂)
          (cocycleExtensionShortComplex M N c₂).zero ≅
        cocycleExtensionShortComplex M N (c₁ + c₂),
      e.hom.τ₁ = 𝟙 M ∧ e.hom.τ₃ = 𝟙 N := by
  let _ : HasExt.{u} (FrobeniusModuleCat (σ : R →+* R)) := hasExt_skewLaurent
  have hS₁ := cocycleExtensionShortComplex_shortExact M N c₁
  have hS₂ := cocycleExtensionShortComplex_shortExact M N c₂
  have hS := cocycleExtensionShortComplex_shortExact M N (c₁ + c₂)
  refine ((hS₁.baerSum hS₂).exists_iso_iff_extClass_comp_eq hS (Iso.refl M) (Iso.refl N)).mpr ?_
  dsimp only [Iso.refl_hom]
  -- The endpoints of the Baer sum are `M` and `N` only up to unfolding its construction.
  erw [Ext.comp_mk₀_id, Ext.mk₀_id_comp]
  apply ((skewLaurentEquivalence R).extAddEquiv.{u, u} N M 1).injective
  rw [ShortComplex.ShortExact.extClass_baerSum hS₁ hS₂, map_add,
    extAddEquiv_extClass_eq_comp hS₁ _ (cocycleExtensionShortComplex_g_comp_inr M N c₁),
    extAddEquiv_extClass_eq_comp hS₂ _ (cocycleExtensionShortComplex_g_comp_inr M N c₂),
    extAddEquiv_extClass_eq_comp hS _ (cocycleExtensionShortComplex_g_comp_inr M N (c₁ + c₂)),
    splittingCocycle_cocycleExtension, splittingCocycle_cocycleExtension,
    splittingCocycle_cocycleExtension, map_add, ModuleCat.skewLaurentInducedHom_add, Ext.mk₀_add,
    Ext.comp_add]
end

end TauCeti.FrobeniusModuleCat
