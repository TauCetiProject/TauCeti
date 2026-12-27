/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.RingTheory.Smooth.FlatDescent

/-!
# The smooth locus under flat base change

Let `f : X ⟶ S` be locally of finite presentation, `g : T ⟶ S` a flat morphism and
`f' : X' ⟶ T` the base change of `f`. Then `X'` is smooth over `T` exactly at the points over the
smooth locus of `f`. One inclusion holds for every `g`
(`AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd`). The other is the
descent of smoothness at a point (`Algebra.IsSmoothAt.of_isPushout`). It needs flatness:
for a field `k` the closed immersion `Spec k ⟶ Spec k[ε]` into the dual numbers is nowhere smooth,
and its base change along itself is the identity of `Spec k`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_eq_of_isPullback_of_flat`.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X' X T S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

/-- **The smooth locus commutes with flat base change.** For `f : X ⟶ S` locally of finite
presentation and a flat morphism `g : T ⟶ S`, the smooth locus of the base change `f' : X' ⟶ T` of
`f` is the inverse image of the smooth locus of `f`. -/
theorem preimage_smoothLocus_eq_of_isPullback_of_flat (H : IsPullback g' f' f g) [Flat g]
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation f'] :
    g' ⁻¹ᵁ f.smoothLocus = f'.smoothLocus := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have h : H.isoPullback.hom x ∈ (pullback.snd f g).smoothLocus :=
      preimage_smoothLocus_le_smoothLocus_pullback_snd f g (by
        rwa [mem_preimage, ← comp_apply, H.isoPullback_hom_fst])
    rw [← mem_preimage, preimage_smoothLocus_eq] at h
    simpa only [H.isoPullback_hom_snd] using h
  · -- Choose affine opens `U`, `W`, `V` of `S`, `T`, `X` around the images of `x`.
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (g' x))) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.isOpen.preimage f.continuous)
    have hxW : f' x ∈ g ⁻¹ᵁ U := by
      rw [mem_preimage, ← comp_apply, ← H.w, comp_apply]
      exact hxU
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open hxW (g ⁻¹ᵁ U).isOpen
    -- The sections over the inverse image `P` of `V` and `W` are a tensor product.
    let P := g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ W
    have hP : IsAffineOpen P := by
      have : IsAffine _ := hU
      have : IsAffine _ := hV
      have : IsAffine _ := hW
      exact .of_isIso (Scheme.Hom.isPullback_resLE H hWU hVU rfl).isoPullback.hom
    have hpush : IsPushout (g.appLE U W hWU) (f.appLE U V hVU) (f'.appLE W P inf_le_right)
        (g'.appLE V P inf_le_left) :=
      ((isIso_pushoutSection_iff H hWU hVU rfl).mp
        (isIso_pushoutSection_of_isAffineOpen H hWU hVU rfl hU hW hV)).flip
    have hflat := g.flat_appLE hU hW hWU
    have hfp := f.finitePresentation_appLE hU hV hVU
    rw [mem_smoothLocus, formallySmooth_stalkMap_iff W hW P hP inf_le_right ⟨hxV, hxW⟩] at hx
    rw [mem_preimage, mem_smoothLocus, formallySmooth_stalkMap_iff U hU V hV hVU hxV]
    algebraize [(g.appLE U W hWU).hom, (f.appLE U V hVU).hom, (f'.appLE W P inf_le_right).hom,
      (g'.appLE V P inf_le_left).hom,
      (f'.appLE W P inf_le_right).hom.comp (g.appLE U W hWU).hom]
    have : IsScalarTower Γ(S, U) Γ(X, V) Γ(X', P) := .of_algebraMap_eq' congr($(hpush.w).hom)
    have : Algebra.IsPushout Γ(S, U) Γ(T, W) Γ(X, V) Γ(X', P) :=
      (CommRingCat.isPushout_iff_isPushout).mp hpush
    let q := hP.primeIdealOf ⟨x, hxV, hxW⟩
    have hq := IsAffineOpen.comap_primeIdealOf_appLE V hV P hP inf_le_left ⟨hxV, hxW⟩
    have : q.asIdeal.LiesOver (hV.primeIdealOf ⟨g' x, hxV⟩).asIdeal :=
      ⟨congr($(hq).asIdeal).symm⟩
    simp only [Algebra.smoothLocus, Set.mem_ofPred_eq] at hx ⊢
    exact Algebra.IsSmoothAt.of_isPushout Γ(S, U) Γ(T, W) _ q.asIdeal

end AlgebraicGeometry.Scheme.Hom
