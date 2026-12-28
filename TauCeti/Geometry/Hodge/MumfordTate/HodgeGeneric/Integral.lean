/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.Morphism
public import TauCeti.Geometry.Hodge.MumfordTate.HodgeGeneric

/-!
# Hodge genericity and morphisms of integral Hodge structures

Hodge genericity of a polarized Hodge structure
(`TauCeti.Hodge.Polarization.IsHodgeGeneric`) depends only on the underlying rational Hodge
structure. This file states this for morphisms of integral Hodge structures. A morphism with an
inverse up to multiplication by a nonzero integer, such as the map on `H¹` induced by an isogeny of
abelian varieties, preserves Hodge genericity, whatever the two polarizations are. An endomorphism
of a Hodge-generic integral Hodge structure on a free group is multiplication by an integer.

## Main results

* `TauCeti.Hodge.Polarization.isHodgeGeneric_iff_of_comp_eq_zsmul`: invariance under morphisms that
  are invertible up to a nonzero integer.
* `TauCeti.Hodge.Polarization.IsHodgeGeneric.exists_toIntLinearMap_eq_zsmul`: integral
  endomorphisms are integers.

## References

* D. Masser, U. Zannier, *Abelian varieties isogenous to no Jacobian*, §1, p. 637, the paragraph
  preceding Theorem 1.1.
-/

public section

namespace TauCeti.Hodge.Polarization

variable {Vℤ Vℚ Vℂ V'ℤ V'ℚ V'ℂ : Type*} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ]
  [AddCommGroup V'ℂ] [Module ℂ V'ℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
  {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ} {n : ℤ}
  {hℂ : IsBaseChange ℂ ιℂ} {hs : HodgeStructure hℂ n}
  {h'ℂ : IsBaseChange ℂ ι'ℂ} {hs' : HodgeStructure h'ℂ n}

/-- **Hodge genericity is invariant under integral morphisms invertible up to an integer.** Let `f`
be a morphism of integral Hodge structures and `g` a linear map in the other direction such that
both composites are multiplication by a nonzero integer `m`. Then a polarization of the source is
Hodge generic exactly when one of the target is. In weight one this applies to the map on `H¹` of an
isogeny. -/
theorem isHodgeGeneric_iff_of_comp_eq_zsmul (P : Polarization hℂ hs) (P' : Polarization h'ℂ hs')
    (hℚ : IsBaseChange ℚ ιℚ) (h'ℚ : IsBaseChange ℚ ι'ℚ) (f : HodgeStructure.Hom hs hs')
    (g : V'ℤ →ₗ[ℤ] Vℤ) {m : ℤ} (hm : m ≠ 0) (hgf : g ∘ₗ f.toIntLinearMap = m • LinearMap.id)
    (hfg : f.toIntLinearMap ∘ₗ g = m • LinearMap.id) :
    P.IsHodgeGeneric hℚ ↔ P'.IsHodgeGeneric h'ℚ := by
  have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  let F : Vℚ →ₗ[ℚ] V'ℚ := hℚ.lift (ι'ℚ ∘ₗ f.toIntLinearMap)
  let G : V'ℚ →ₗ[ℚ] Vℚ := h'ℚ.lift (ιℚ ∘ₗ g)
  have hGF : G ∘ₗ F = (m : ℚ) • LinearMap.id := hℚ.algHom_ext _ _ fun x ↦ by
    simpa [F, G, hℚ.lift_eq, h'ℚ.lift_eq, Int.cast_smul_eq_zsmul] using
      congrArg ιℚ (LinearMap.congr_fun hgf x)
  have hFG : F ∘ₗ G = (m : ℚ) • LinearMap.id := h'ℚ.algHom_ext _ _ fun x ↦ by
    simpa [F, G, hℚ.lift_eq, h'ℚ.lift_eq, Int.cast_smul_eq_zsmul] using
      congrArg ι'ℚ (LinearMap.congr_fun hfg x)
  let E : Vℚ ≃ₗ[ℚ] V'ℚ := .ofLinearMap F ((m : ℚ)⁻¹ • G)
    (by rw [LinearMap.comp_smul, hFG, smul_smul, inv_mul_cancel₀ hm', one_smul])
    (by rw [LinearMap.smul_comp, hGF, smul_smul, inv_mul_cancel₀ hm', one_smul])
  refine isHodgeGeneric_iff_of_linearEquiv P P' hℚ h'ℚ E ?_
  have hE : E.toLinearMap = F := LinearEquiv.toLinearMap_ofLinearMap _ _ _ _
  rw [hE, rationalMapToComplex_lift, ← HodgeStructure.Hom.toLinearMap_def]
  exact f.isMorphism

/-- **The endomorphisms of a Hodge-generic integral Hodge structure are the integers**: for a
polarized Hodge structure on a free abelian group, if it is Hodge generic then every integral
endomorphism is multiplication by an integer. -/
theorem IsHodgeGeneric.exists_toIntLinearMap_eq_zsmul [Module.Free ℤ Vℤ]
    {P : Polarization hℂ hs} {hℚ : IsBaseChange ℚ ιℚ} (h : P.IsHodgeGeneric hℚ)
    (f : HodgeStructure.Hom hs hs) : ∃ m : ℤ, f.toIntLinearMap = m • LinearMap.id := by
  obtain ⟨c, hc⟩ := h.exists_eq_smul_id (hℚ.lift (ιℚ ∘ₗ f.toIntLinearMap)) (by
    rw [rationalMapToComplex_lift, ← HodgeStructure.Hom.toLinearMap_def]
    exact f.isMorphism)
  have hc' (x : Vℤ) : ιℚ (f.toIntLinearMap x) = c • ιℚ x := by
    simpa [hℚ.lift_eq] using LinearMap.congr_fun hc (ιℚ x)
  let b := Module.Free.chooseBasis ℤ Vℤ
  have hcoord (x : Vℤ) (i) : (b.repr (f.toIntLinearMap x) i : ℚ) = c * b.repr x i := by
    have h := congrArg (fun y ↦ (hℚ.basis b).repr y i) (hc' x)
    simpa [IsBaseChange.basis_repr_comp_apply] using h
  cases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex ℤ Vℤ) with
  | inl _ => exact ⟨0, b.ext fun i ↦ isEmptyElim i⟩
  | inr hne =>
    obtain ⟨i⟩ := hne
    -- `c` is a coordinate of the image of a basis vector, hence an integer.
    have hi : (b.repr (f.toIntLinearMap (b i)) i : ℚ) = c := by simpa using hcoord (b i) i
    refine ⟨b.repr (f.toIntLinearMap (b i)) i, LinearMap.ext fun x ↦ b.repr.injective <|
      Finsupp.ext fun j ↦ Int.cast_injective (α := ℚ) ?_⟩
    rw [hcoord, LinearMap.smul_apply, LinearMap.id_apply, map_zsmul, smul_apply,
      smul_eq_mul, Int.cast_mul, hi]

end TauCeti.Hodge.Polarization
