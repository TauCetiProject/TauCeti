/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import Mathlib.AlgebraicGeometry.Limits

/-!
# Rank of a coproduct over a fixed base

The rank of a coproduct of finite flat morphisms is the sum of their ranks.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

private theorem finrank_ringHom_prod {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : R →+* B) (hfin : f.Finite) (hgfin : g.Finite)
    (hf : f.Flat) (hg : g.Flat) (s : PrimeSpectrum R) :
    (f.prod g).finrank s = f.finrank s + g.finrank s := by
  algebraize [f, g]
  have h : algebraMap R (A × B) = f.prod g := rfl
  rw [← h, RingHom.finrank_algebraMap, Module.rankAtStalk_prod]
  rfl

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{u}}

/-- The coproduct over the base of two flat morphisms is flat. -/
theorem flat_coprod_desc (f : X ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g] :
    Flat (coprod.desc f g) := by
  let p := coprod.desc f g
  have h {W : Scheme.{u}} (i : W ⟶ X ⨿ Y) [IsOpenImmersion i] (x : W)
      (hi : Flat (i ≫ p)) : (p.stalkMap (i x)).hom.Flat := by
    have hflat := Flat.stalkMap (i ≫ p) x
    rw [Scheme.Hom.stalkMap_comp] at hflat
    exact (RingHom.Flat.comp_iff_of_bijective_left
      (ConcreteCategory.bijective_of_isIso (i.stalkMap x))).mp hflat
  refine Flat.of_stalkMap p fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (coprodMk X Y).surjective x
  rcases y with y | y
  · rw [coprodMk_inl]
    exact h coprod.inl y (by simpa [p] using (inferInstance : Flat f))
  · rw [coprodMk_inr]
    exact h coprod.inr y (by simpa [p] using (inferInstance : Flat g))

private theorem finrank_app_of_isAffineOpen (f : X ⟶ S) [IsFinite f] [Flat f]
    {U : S.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)) :
    f.finrank (hU.fromSpec p) = (f.app U).hom.finrank p := by
  rw [f.finrank_fromSpec_eq_finrank_SpecMap_appLE hU, Scheme.Hom.appLE_eq_app,
    finrank_SpecMap_eq_finrank (f.finite_app U hU)]
  simpa only [Scheme.Hom.appLE_eq_app] using f.flat_appLE hU (hU.preimage f) le_rfl

/-- The rank of a coproduct of two finite flat morphisms is the sum of the summand ranks. -/
theorem finrank_coprod_desc (f : X ⟶ S) (g : Y ⟶ S)
    [IsFinite f] [Flat f] [IsFinite g] [Flat g] (s : S) :
    (coprod.desc f g).finrank s = f.finrank s + g.finrank s := by
  have := flat_coprod_desc f g
  obtain ⟨U, hU, hs, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top s)
  obtain ⟨p, rfl⟩ : s ∈ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hs
  rw [finrank_app_of_isAffineOpen _ hU p, finrank_app_of_isAffineOpen f hU p,
    finrank_app_of_isAffineOpen g hU p]
  let a := coprod.desc f g
  let e : Γ(X ⨿ Y, a ⁻¹ᵁ U) ≅ Γ(X, f ⁻¹ᵁ U) ⨯ Γ(Y, g ⁻¹ᵁ U) :=
    Scheme.coprodPresheafObjIso _ ≪≫ Limits.prod.mapIso
      (X.presheaf.mapIso (eqToIso (by simp [a, ← Scheme.Hom.comp_preimage])).op)
      (Y.presheaf.mapIso (eqToIso (by simp [a, ← Scheme.Hom.comp_preimage])).op)
  let productLimit := Limits.limit.isLimit (pair Γ(X, f ⁻¹ᵁ U) Γ(Y, g ⁻¹ᵁ U))
  let cartesianLimit := CommRingCat.prodFanIsLimit Γ(X, f ⁻¹ᵁ U) Γ(Y, g ⁻¹ᵁ U)
  let e' := productLimit.conePointUniqueUpToIso cartesianLimit
  have hfst : a.app U ≫ e.hom ≫ Limits.prod.fst = f.app U := by
    simp [a, e, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have hsnd : a.app U ≫ e.hom ≫ Limits.prod.snd = g.app U := by
    simp [a, e, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have hleft : e'.hom ≫ (CommRingCat.prodFan Γ(X, f ⁻¹ᵁ U) Γ(Y, g ⁻¹ᵁ U)).fst =
      Limits.prod.fst :=
    productLimit.conePointUniqueUpToIso_hom_comp cartesianLimit ⟨WalkingPair.left⟩
  have hright : e'.hom ≫ (CommRingCat.prodFan Γ(X, f ⁻¹ᵁ U) Γ(Y, g ⁻¹ᵁ U)).snd =
      Limits.prod.snd :=
    productLimit.conePointUniqueUpToIso_hom_comp cartesianLimit ⟨WalkingPair.right⟩
  have hprod : (e ≪≫ e').hom.hom.comp (a.app U).hom =
      (f.app U).hom.prod (g.app U).hom := by
    apply RingHom.ext
    intro x
    apply Prod.ext
    · have h := congrArg (a.app U ≫ e.hom ≫ ·) hleft
      rw [hfst] at h
      exact congr($(h) x)
    · have h := congrArg (a.app U ≫ e.hom ≫ ·) hright
      rw [hsnd] at h
      exact congr($(h) x)
  have hF : (f.app U).hom.Flat := by
    simpa only [Scheme.Hom.appLE_eq_app] using f.flat_appLE hU (hU.preimage f) le_rfl
  have hG : (g.app U).hom.Flat := by
    simpa only [Scheme.Hom.appLE_eq_app] using g.flat_appLE hU (hU.preimage g) le_rfl
  have hA : (a.app U).hom.Flat := by
    simpa only [Scheme.Hom.appLE_eq_app] using a.flat_appLE hU (hU.preimage a) le_rfl
  let q : PrimeSpectrum Γ(S, U) := p
  exact (RingHom.finrank_comp_left_of_bijective _ _ (ConcreteCategory.bijective_of_isIso
    (e ≪≫ e').hom) (a.finite_app U hU) hA q).symm.trans <|
    (congrArg (fun k ↦ k.finrank q) hprod).trans <|
      finrank_ringHom_prod _ _ (f.finite_app U hU) (g.finite_app U hU) hF hG q

end AlgebraicGeometry.Scheme.Hom
