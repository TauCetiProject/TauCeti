/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicIwasawa
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.ResidueField

/-!
# The Iwasawa decomposition with an adapted factor

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity,
`V = (J, x)` and `V₀ = (J₀, x₀)` hermitian spaces with adelic frames of signs `s` and `s₀`, and
`D = (k, l, ι)` a rational isotropic splitting of `J` over `J₀` along `p`. The Iwasawa
decomposition `G(s) = P K_max`
(`TauCeti.IsotropicSplitting.exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi`)
writes every `g ∈ G(s)` as `n(c, z) m(a, g₀) κ` with `κ` in the standard compact subgroup
`K_max`. This file replaces the
compact factor by a point adapted to `D` and `1` (`TauCeti.IsotropicSplitting.IsAdapted`): the
frames of `D` seen from it are orthonormal at the infinite places and integral at the finite
places.

## Main results

* `TauCeti.adelicUnitaryGroup.mem_maxCompact_iff_isOrthoIntegral`: `κ ∈ G(s)` lies in `K_max`
  exactly when its matrix is orthonormal at the infinite places and integral at the finite places
  (`TauCeti.IsOrthoIntegral`).
* `TauCeti.IsotropicSplitting.IsAdapted.mul_of_mem_maxCompact`: adapted points stay adapted under
  right multiplication by `K_max`.
* `TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi_mul_isAdapted`: every
  `g ∈ G(s)` is `n(c, z) m(a, g₀) h` with `h` adapted to `D` and `1`.

## Method

Write `g κ = n m` and `h₁ κ₁ = n₁ m₁` for an adapted point `h₁`
(`TauCeti.IsotropicSplitting.exists_isAdapted`). Then
`g = n (m m₁⁻¹) n₁⁻¹ (m m₁⁻¹)⁻¹ (m m₁⁻¹) h₁ κ₁ κ⁻¹`, and the Levi elements normalize the
unipotent ones. The integral finite adeles `c` with `conj c · c = −1` and `ε` with
`ε + conj ε = 1` that build the adapted point come from the roots of unity: `ε` is the Gauss
period `−(ζ₇ + ζ₇² + ζ₇⁴)`.

## Provenance

`New.Space.Splitting.exists_eq_radicalElement_mul_levi_mul_isAdapted`,
`New.Space.Splitting.IsAdapted.mul_of_mem_maxCompact` and
`New.mem_maxCompact_iff_isOrthoIntegral_adeleMatrix`
(`grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean`, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`) of grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), where the adele ring is a single ring; here the
archimedean and finite components are treated separately.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- An element `κ` of `G(s)` lies in the standard compact subgroup `K_max = K_∞(s) × K₀` exactly
when its matrix is orthonormal at the infinite places and integral at the finite places. -/
theorem adelicUnitaryGroup.mem_maxCompact_iff_isOrthoIntegral {κ : adelicUnitaryGroup E s} :
    κ ∈ adelicUnitaryGroup.maxCompact E s ↔
      IsOrthoIntegral ((κ.val.1 : Matrix n n (InfiniteAdeleRing E)),
        (κ.val.2 : Matrix n n 𝔸ᶠ[E])) := by
  rw [adelicUnitaryGroup.mem_maxCompact_iff, infiniteAdelicUnitaryGroup.mem_maxCompact_iff,
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup, mem_unitaryGroup_iff', star_eq_conjTranspose,
    mem_integralAdelicUnitaryGroup_iff, adelicUnitaryGroup.coe_infinitePart,
    adelicUnitaryGroup.coe_finitePart]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsotropicSplitting

variable {n₀ p : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}

/-- A point adapted to `D` and `t` stays adapted to `D` and `t` after right multiplication by an
element of the standard compact subgroup `K_max`. -/
theorem IsAdapted.mul_of_mem_maxCompact {D : IsotropicSplitting V.gram V₀.gram p}
    {g κ : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (hg : D.IsAdapted g t) (hκ : κ ∈ adelicUnitaryGroup.maxCompact E s) :
    D.IsAdapted (g * κ) t := by
  rw [isAdapted_iff, adelicFramesAt_mul_left]
  exact (adelicUnitaryGroup.mem_maxCompact_iff_isOrthoIntegral.mp (inv_mem hκ)).mul
    (isAdapted_iff.mp hg)

/-- **The Iwasawa decomposition with an adapted factor.** Let `E` contain a primitive fourth and a
primitive seventh root of unity, let `D` be a rational isotropic splitting of `V` over `V₀` along
`p`, and let `j` be a unit of `E` with `star j = -j`. Every `g ∈ G(s)` is a product
`n(c, z) m(a, g₀) h` of an adelic unipotent element, an adelic Levi element and a point `h`
adapted to `D` and `1`. -/
theorem exists_eq_adelicUnipotent_mul_adelicLevi_mul_isAdapted {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ} (hj : star (j : E) = -j)
    (g : adelicUnitaryGroup E s) :
    ∃ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
      (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
      (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀)
      (h : adelicUnitaryGroup E s),
      D.IsAdapted h 1 ∧ g = D.adelicUnipotent hj c z * D.adelicLevi (a, g₀) * h := by
  -- An adapted point `h₁`, from `c` with `conj c · c = −1` and the Gauss period `ε`.
  obtain ⟨u, hu⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  obtain ⟨η, rfl⟩ : ∃ η : 𝓞 E, (η : E) = ζ₇ := ⟨⟨ζ₇, h₇.isIntegral (by norm_num)⟩, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : 𝓞 E, α + ringOfIntegersComplexConj E α = 1 :=
    ⟨_, (add_eq_one_and_mul_eq_two_of_isPrimitiveRoot_seven
      (h₇.of_map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E))).1⟩
  set ε := algebraMap (𝓞 E) (FiniteAdeleRing.integralAdeles (𝓞 E) E) α with hε_def
  have hε : (ε : 𝔸ᶠ[E]) + star (ε : 𝔸ᶠ[E]) = 1 := by
    rw [← coe_star_integralAdeles, hε_def, star_algebraMap_integralAdeles]
    have h : algebraMap (𝓞 E) (FiniteAdeleRing.integralAdeles (𝓞 E) E) α +
        algebraMap (𝓞 E) _ (ringOfIntegersComplexConj E α) = 1 := by
      rw [← map_add, hα, map_one]
    exact congrArg Subtype.val h
  obtain ⟨h₁, hh₁, -⟩ := D.exists_isAdapted (coe_star_mul_self_eq_neg_one hu) hε
    (u : FiniteAdeleRing.integralAdeles (𝓞 E) E).property ε.property 1
  -- Both `g` and `h₁` are unipotent times Levi times compact.
  obtain ⟨κ, hκ, b, -, -, c, z, g₀, hg⟩ :=
    exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi h₄ h₇ D hj (0 : p → ℕ) g
  obtain ⟨κ₁, hκ₁, b₁, -, -, c₁, z₁, g₁, hg₁⟩ :=
    exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi h₄ h₇ D hj (0 : p → ℕ) h₁
  set x := ((b, g₀) * (b₁, g₁)⁻¹ :
    (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
  have key : g = D.adelicUnipotent hj c z *
      (D.adelicLevi x * D.adelicUnipotent hj (-c₁) (-z₁) * (D.adelicLevi x)⁻¹) *
        D.adelicLevi x * (h₁ * (κ₁ * κ⁻¹)) := by
    rw [← adelicUnipotent_inv, map_mul, map_inv, eq_mul_inv_of_mul_eq hg,
      eq_mul_inv_of_mul_eq hg₁]
    group
  rw [adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi, adelicUnipotent_mul_adelicUnipotent]
    at key
  exact ⟨_, _, x.1, x.2, _, hh₁.mul_of_mem_maxCompact (mul_mem hκ₁ (inv_mem hκ)), key⟩

end IsotropicSplitting

end TauCeti
