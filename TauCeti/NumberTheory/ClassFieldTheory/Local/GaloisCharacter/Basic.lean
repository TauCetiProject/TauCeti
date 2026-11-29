/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.NumberTheory.LocalField.Unramified.Character

/-!
# Unramified characters of `Kˣ` as Galois characters

Under local class field theory normalized so that a uniformizer maps to a geometric Frobenius
(`TauCeti.ClassFieldTheory.geometricArtinMap`), a homomorphism `ψ : G_K^ab →* G` *corresponds* to
a character `δ : Kˣ →* G` when `ψ (geometricArtinMap K x) = δ x` for every `x ∈ Kˣ`. Continuous
realization of `δ` as a Galois character is conditional (for instance, on extending `n ↦ δ(π)^n`
continuously from `ℤ` to `ℤ̂`, or taking values in a profinite target); for the `ℚ_p` extension
criteria, see `TauCeti.NumberTheory.ClassFieldTheory.Local.GaloisCharacter.PadicAbelianization`
and `TauCeti.NumberTheory.ClassFieldTheory.Local.GaloisCharacter.Padic`.

For a nonarchimedean local field `K`, a homomorphism `ψ : G_K^ab →* G` corresponds to the
unramified character `μ_a : x ↦ a ^ v_K(x)` (`TauCeti.unramifiedCharacter`) exactly when `ψ` is
trivial on inertia and sends every geometric Frobenius lift to `a`
(`TauCeti.ClassFieldTheory.comp_geometricArtinMap_eq_unramifiedCharacter_iff`).

## Main results

* `TauCeti.ClassFieldTheory.comp_geometricArtinMap_eq_unramifiedCharacter_iff`: a character
  corresponds to `μ_a` exactly when it is unramified and sends geometric Frobenius to `a`.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010),
  Introduction §1.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti.ClassFieldTheory

section Unramified

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Unramified characters as Galois characters.** A homomorphism `ψ : G_K^ab → G` corresponds,
through the geometric local Artin map, to the unramified character `μ_a : x ↦ a ^ v_K(x)` exactly
when `ψ` is trivial on the image of inertia and sends every geometric Frobenius to `a`. -/
theorem comp_geometricArtinMap_eq_unramifiedCharacter_iff
    {ψ : Field.absoluteGaloisGroupAbelianization K →* G} {a : G} :
    (∀ x : Kˣ, ψ (geometricArtinMap K x) = unramifiedCharacter K a x) ↔
      (∀ σ ∈ inertiaSubgroup K, ψ σ = 1) ∧
        ∀ σ : Field.absoluteGaloisGroup K, IsArithFrobeniusLift K σ⁻¹ → ψ σ = a := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (geometricArtinMap K π)
  have hτF : IsArithFrobeniusLift K τ⁻¹ :=
    isArithFrobeniusLift_inv_of_mk_eq_geometricArtinMap_uniformizer K hπ τ hτ
  refine ⟨fun h ↦ ?_, fun ⟨hI, hF⟩ x ↦ ?_⟩
  · -- The image of inertia consists of the Artin symbols of the units of the valuation ring.
    have hI : ∀ σ ∈ inertiaSubgroup K, ψ σ = 1 := fun σ hσ ↦ by
      obtain ⟨u, hu, hσu⟩ : (σ : Field.absoluteGaloisGroupAbelianization K) ∈
          (unitFiltration K 0).map (artinMap K) := by
        rw [map_artinMap_unitFiltration_zero]
        exact ⟨σ, hσ, rfl⟩
      have hu' : valuation K ((u⁻¹ : Kˣ) : K) = 1 := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, (mem_unitFiltration_zero u).1 hu, inv_one]
      rw [← hσu, ← inv_inv (artinMap K u), ← map_inv, ← geometricArtinMap_apply, h,
        unramifiedCharacter_apply_of_valuation_eq_one a hu']
    refine ⟨hI, fun σ hσ ↦ ?_⟩
    -- Two geometric Frobenius lifts differ by an element of inertia.
    have hστ : σ * τ⁻¹ ∈ inertiaSubgroup K := by
      simpa only [inv_inv] using (hσ.isArithFrobeniusLift_iff_inv_mul_mem).1 hτF
    have hσ' : (σ : Field.absoluteGaloisGroupAbelianization K) =
        ((σ * τ⁻¹ : Field.absoluteGaloisGroup K) : Field.absoluteGaloisGroupAbelianization K) *
          (τ : Field.absoluteGaloisGroupAbelianization K) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_cancel_right]
    rw [hσ', map_mul, hI _ hστ, one_mul, hτ, h, unramifiedCharacter_apply_of_isUniformizer a hπ]
  · -- Both sides are trivial on units and agree at the uniformizer `π`.
    refine apply_eq_unramifiedCharacter_of_isUniformizer (δ := ψ.comp (geometricArtinMap K))
      (fun u hu ↦ ?_) hπ x |>.trans ?_
    · obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (geometricArtinMap K u)
      rw [MonoidHom.comp_apply, ← hσ]
      exact hI σ (mem_inertiaSubgroup_of_mk_eq_geometricArtinMap K u hu σ hσ)
    · rw [MonoidHom.comp_apply, ← hτ, hF τ hτF]

end Unramified

end TauCeti.ClassFieldTheory
