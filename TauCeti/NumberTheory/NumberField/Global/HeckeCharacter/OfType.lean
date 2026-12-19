/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealCharacter
import TauCeti.NumberTheory.NumberField.Global.Ideles.PrincipalPower

/-!
# Hecke characters of type `n` on the finite ideles

Let `K` be a number field. A character `ψ` of the finite ideles `𝔸_{K,f}ˣ` is a *Hecke character
of type `n`* (`MonoidHom.IsHeckeOfType`), for integers `n_w` indexed by the infinite places `w` of
`K`, if its kernel is open and `ψ(x) ∏_w (Φ_w(x) / |Φ_w(x)|) ^ n_w = 1` for every `x ∈ Kˣ`, where
`Φ_w : K → ℂ` is an embedding inducing `w`: on the principal ideles, `ψ` is inverse to the angular
character `∏_w (Φ_w / |Φ_w|) ^ n_w` at the infinite places.

Such a character is unitary (`MonoidHom.IsHeckeOfType.norm_eq_one`): `|ψ|` is trivial on `Kˣ`, and
as the kernel of `ψ` is open, some power of every finite idele has the value of `ψ` at a principal
one. In particular its Euler coefficients have modulus one
(`MonoidHom.IsHeckeOfType.norm_heckeCoeff`), which is the bound under which the Dirichlet series of
its ideal character converges for `Re s > 1`.

## Main definitions

* `MonoidHom.IsHeckeOfType`: Hecke characters of type `n` on the finite ideles.

## Main results

* `MonoidHom.IsHeckeOfType.norm_eq_one`: a Hecke character of type `n` is unitary.
* `MonoidHom.IsHeckeOfType.norm_heckeCoeff`: its Euler coefficients have modulus one.

## Provenance

The definition `MonoidHom.IsHeckeOfType` corresponds to `New.IsHeckeOfType` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), file
`src/Lib/ClassField/HeckeL/EulerProduct.lean`. The unitarity of Hecke characters of type `n`
corresponds to `New.IsHeckeOfType.norm_eq_one` and `New.IsHeckeOfType.norm_heckeCoeff_le` of
grh-lean, file `src/Lib/ClassField/HeckeL/ContinuationAtOne.lean`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter XV.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace MonoidHom

section HeckeType

variable {K : Type*} [Field K] [NumberField K]

/-- A character `ψ` of the finite ideles of a number field `K` is a **Hecke character of type `n`**,
for integers `n w` indexed by the infinite places `w` of `K`, when its kernel is open and
`ψ(x) ∏_w (Φ_w(x) / |Φ_w(x)|) ^ n_w = 1` for every `x ∈ Kˣ`, where `Φ_w = w.embedding` is the
embedding `K → ℂ` inducing `w` chosen by Mathlib. Replacing `Φ_w` by its complex conjugate replaces
`n_w` by `-n_w`. -/
structure IsHeckeOfType (ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ) (n : InfinitePlace K → ℤ) :
    Prop where
  /-- The kernel of `ψ` is open. -/
  isOpen_ker : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)
  /-- On the principal finite ideles, `ψ` inverts the angular character of type `n`. -/
  map_unitEmbedding_mul_prod_eq_one (x : Kˣ) :
    (ψ (unitEmbedding (𝓞 K) K x) : ℂ) *
      ∏ w, (w.embedding (x : K) / (‖w.embedding (x : K)‖ : ℂ)) ^ n w = 1

variable {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ} {n : InfinitePlace K → ℤ}

/-- **A Hecke character of type `n` is unitary**: `|ψ(x)| = 1` for every finite idele `x`. As the
kernel of `ψ` is open, some power `x ^ N` with `N > 0` has the value of `ψ` at a principal finite
idele `γ` (`MonoidHom.exists_pow_eq_apply_unitEmbedding_of_isOpen_ker`), where `ψ` is a product of
complex numbers of modulus one. -/
theorem IsHeckeOfType.norm_eq_one (hψ : ψ.IsHeckeOfType n) (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ‖(ψ x : ℂ)‖ = 1 := by
  obtain ⟨N, hN, h⟩ := ψ.exists_pow_eq_apply_unitEmbedding_of_isOpen_ker hψ.isOpen_ker
  obtain ⟨γ, -, he⟩ := h x
  -- every factor `Φ_w(γ) / |Φ_w(γ)|` of the angular character has modulus one
  have hprod : ‖∏ w, (w.embedding (γ : K) / (‖w.embedding (γ : K)‖ : ℂ)) ^ n w‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    have hne : ‖w.embedding (γ : K)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero _).mpr γ.ne_zero)
    rw [norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self hne, one_zpow]
  have hγ := congrArg norm (hψ.map_unitEmbedding_mul_prod_eq_one γ)
  rw [norm_mul, hprod, mul_one, norm_one, ← he, Units.val_pow_eq_pow_val, norm_pow] at hγ
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp hγ

/-- The Euler coefficients of a Hecke character of type `n` have modulus one. -/
theorem IsHeckeOfType.norm_heckeCoeff (hψ : ψ.IsHeckeOfType n)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    ‖ψ.heckeCoeff ϖ v‖ = 1 := by
  rw [heckeCoeff_def]
  exact hψ.norm_eq_one _

end HeckeType

end MonoidHom
