/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.PadicEmbedding
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FinitePart
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Values

/-!
# `p`-adic absolute values of algebraic Hecke character values

Let `θ` be a character of the finite ideles of a number field `K` with open kernel whose values
on principal finite ideles are `θ(γ) = ∏_τ τ(γ)^{-n_τ}`, and let `ι : ℂ →+* F` be a ring
homomorphism into a normed division ring `F` which is a normed algebra over `ℚ_[p]`. Then for every
finite idele `y`,

`‖ι (θ y)‖ = ∏_τ ‖(ι ∘ τ)_𝔸 y‖ ^ (-n_τ)`,

where `(ι ∘ τ)_𝔸 = (ι.comp τ).finiteAdeleRingExtension p` reads the component of `y` at the prime
induced by the `p`-adic embedding `ι ∘ τ`. In particular, if `y` is a unit at every prime above
`p`, then `ι (θ y)` has norm `1`.

The proof takes the power relation `y ^ N = γ · u` of `MonoidHom.exists_pow_eq_prod_of_isOpen_ker`,
with `u` a unit at every finite place, whose images have norm `1`, and takes `N`-th roots of
nonnegative reals.

## Main results

* `MonoidHom.norm_map_apply_eq_prod_of_isOpen_ker`: the `p`-adic absolute value of `θ(y)`.
* `MonoidHom.norm_map_apply_eq_one_of_isOpen_ker`: `‖ι (θ y)‖ = 1` when `y` is a unit at every
  prime above `p`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.norm_map_finitePart_eq_one`: `‖ι (χ.finitePart y)‖ = 1`
  for a Hecke character `χ` of algebraic infinity type when `y` is a unit above `p`.

## Provenance

The grh-lean counterparts are `New.AlgHeckeChar.norm_padic_eq_prod` and
`New.AlgHeckeChar.norm_padic_eq_one` in grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* A. Weil, *On a certain type of characters of the idèle-class group of an algebraic
  number-field* (1956).
* A. Weil, *Basic Number Theory*, Chapter VII, §3.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField

namespace MonoidHom

variable {K : Type*} [Field K] [NumberField K] {F : Type*} [NormedDivisionRing F]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- **`p`-adic absolute values of algebraic Hecke character values.** Let `θ` be a character of
the finite ideles with open kernel and values `θ(γ) = ∏_τ τ(γ)^{-n_τ}` on principal finite ideles,
and let `ι : ℂ →+* F` be a ring homomorphism into a normed division ring `F` that is a normed
algebra over `ℚ_[p]`. Then the norm of `ι (θ y)` is the product over `τ` of the norms of the images
of `y` under the extensions of `ι ∘ τ` to the finite adeles, to the powers `-n_τ`. -/
theorem norm_map_apply_eq_prod_of_isOpen_ker (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) {n : AlgebraicInfinityType K}
    (hθ : ∀ a : Kˣ, (θ (unitEmbedding (𝓞 K) K a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ))
    (ι : ℂ →+* F) (y : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ‖ι (θ y : ℂ)‖ = ∏ τ : K →+* ℂ,
      ‖(ι.comp τ).finiteAdeleRingExtension p (y : FiniteAdeleRing (𝓞 K) K)‖ ^ (-n τ) := by
  obtain ⟨N, hN, h⟩ := θ.exists_pow_eq_prod_of_isOpen_ker hopen hθ
  obtain ⟨γ, hu, he⟩ := h y
  -- The norm of the extension of `ι ∘ τ`, as a hom on finite ideles.
  let e (τ : K →+* ℂ) : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℝ :=
    (normHom : F →*₀ ℝ).toMonoidHom.comp
      (((ι.comp τ).finiteAdeleRingExtension p : _ →* F).comp (Units.coeHom _))
  have he_apply (τ : K →+* ℂ) (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
      e τ x = ‖(ι.comp τ).finiteAdeleRingExtension p (x : FiniteAdeleRing (𝓞 K) K)‖ := rfl
  -- The unit `y ^ N / γ` has norm `1`, so `y ^ N` and `γ` have equal norms.
  have hγ (τ : K →+* ℂ) : e τ y ^ N = ‖ι (τ (γ : K))‖ := by
    have h1 : e τ (y ^ N / unitEmbedding (𝓞 K) K γ) = 1 :=
      ((ι.comp τ).norm_finiteAdeleRingExtension_eq_one_iff p _).2
        (mem_integralUnits_iff.mp hu _)
    have hfac : e τ (y ^ N) =
        e τ (y ^ N / unitEmbedding (𝓞 K) K γ) * e τ (unitEmbedding (𝓞 K) K γ) := by
      rw [← map_mul, div_mul_cancel]
    have hprin : e τ (unitEmbedding (𝓞 K) K γ) = ‖ι (τ (γ : K))‖ := by
      simp only [he_apply, unitEmbedding_apply, RingHom.finiteAdeleRingExtension_algebraMap,
        RingHom.comp_apply]
    simpa only [map_pow, h1, one_mul, hprin] using hfac
  -- The norm of `ι`, as a multiplicative map on `ℂ`.
  let g : ℂ →*₀ ℝ := (normHom : F →*₀ ℝ).comp (ι : ℂ →*₀ F)
  have hg (z : ℂ) : g z = ‖ι z‖ := rfl
  have hz (x : ℝ) (m : ℤ) : (x ^ m) ^ N = (x ^ N) ^ m := by
    simpa only [zpow_natCast] using zpow_comm x m (N : ℤ)
  have hpow : ‖ι (θ y : ℂ)‖ ^ N = (∏ τ : K →+* ℂ, e τ y ^ (-n τ)) ^ N := by
    have hmap := congrArg g he
    simp only [map_pow, map_prod, map_zpow₀] at hmap
    simpa only [hg, ← Finset.prod_pow, hz, hγ] using hmap
  have hnn : 0 ≤ ∏ τ : K →+* ℂ, e τ y ^ (-n τ) :=
    Finset.prod_nonneg fun τ _ ↦ zpow_nonneg (he_apply τ y ▸ norm_nonneg _) _
  exact (pow_left_inj₀ (norm_nonneg _) hnn hN.ne').mp hpow

/-- **Values at ideles that are units above `p`.** Let `θ` satisfy the hypotheses of
`norm_map_apply_eq_prod_of_isOpen_ker`: its kernel is open and its values on principal finite
ideles are `θ(γ) = ∏_τ τ(γ)^{-n_τ}`. Let `ι : ℂ →+* F` be a ring homomorphism into a normed division
ring `F` that is a normed algebra over `ℚ_[p]`. If the finite idele `y` is a unit at every prime
above `p`, then `ι (θ y)` has norm `1`. -/
theorem norm_map_apply_eq_one_of_isOpen_ker (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) {n : AlgebraicInfinityType K}
    (hθ : ∀ a : Kˣ, (θ (unitEmbedding (𝓞 K) K a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ))
    (ι : ℂ →+* F) {y : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hy : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
      Valued.v ((y : FiniteAdeleRing (𝓞 K) K) v) = 1) :
    ‖ι (θ y : ℂ)‖ = 1 := by
  have h_unit (τ : K →+* ℂ) :
      ‖(ι.comp τ).finiteAdeleRingExtension p (y : FiniteAdeleRing (𝓞 K) K)‖ = 1 :=
    ((ι.comp τ).norm_finiteAdeleRingExtension_eq_one_iff p _).2
      (hy _ ((ι.comp τ).natCast_p_mem_padicPrime p))
  rw [norm_map_apply_eq_prod_of_isOpen_ker p θ hopen hθ ι y]
  simp only [h_unit, one_zpow, Finset.prod_const_one]

end MonoidHom

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {F : Type*} [NormedDivisionRing F]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- If a Hecke character `χ` has algebraic infinity type and a finite idele `y` is a unit at every
prime above `p`, then `‖ι (χ.finitePart y)‖ = 1` for every ring homomorphism `ι : ℂ →+* F` into a
normed `ℚ_[p]`-algebra division ring `F`. -/
theorem norm_map_finitePart_eq_one (χ : HeckeCharacter K) {n : AlgebraicInfinityType K}
    (hn : χ.infinityType = n.toContinuous) (ι : ℂ →+* F) {y : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hy : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
      Valued.v ((y : FiniteAdeleRing (𝓞 K) K) v) = 1) :
    ‖ι (χ.finitePart y : ℂ)‖ = 1 :=
  MonoidHom.norm_map_apply_eq_one_of_isOpen_ker p χ.finitePart.toMonoidHom
    (isOpen_ker_finitePart χ) (coe_finitePart_unitEmbedding_of_infinityType_eq χ hn) ι hy

end TauCeti.GlobalNumberFields.HeckeCharacter
