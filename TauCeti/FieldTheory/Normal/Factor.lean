/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.Localization.AlgHom

/-!
# Factoring algebra homomorphisms through normal extensions of fraction fields

For a normal extension `K` of the fraction field `F` of a domain `R₀` inside a field `L`, every
`R₀`-algebra homomorphism `K →ₐ[R₀] L` extends uniquely to an `F`-algebra homomorphism and hence
arises from a unique `F`-automorphism of `K`:

* `TauCeti.Normal.algEquivEquivAlgHom`: canonical bijection `(K ≃ₐ[F] K) ≃ (K →ₐ[R₀] L)`.
* `TauCeti.Normal.existsUnique_algEquiv_apply_eq`: every `γ : K →ₐ[R₀] L` agrees with
  `algebraMap K L ∘ s` for a unique `s : K ≃ₐ[F] K`.

## References

* Adapted from `src/Lib/PadicHodge/Crystalline/Basic.lean` (`New.Period.exists_gp_eq_algHom`) of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

section NormalFractionRing

variable (R₀ F K L : Type*) [CommRing R₀] [Field F] [Algebra R₀ F] [IsFractionRing R₀ F]
  [Field K] [Algebra R₀ K] [Algebra F K] [IsScalarTower R₀ F K] [Normal F K]
  [Field L] [Algebra R₀ L] [Algebra F L] [Algebra K L]
  [IsScalarTower R₀ F L] [IsScalarTower F K L]

/-- For a normal extension `K` of the fraction field `F` of `R₀` inside a field `L`, every
`R₀`-algebra homomorphism `K →ₐ[R₀] L` comes from a unique `F`-automorphism of `K`. -/
noncomputable def Normal.algEquivEquivAlgHom : (K ≃ₐ[F] K) ≃ (K →ₐ[R₀] L) :=
  (Normal.algHomEquivAut F L K).symm.trans
    (AlgHom.extendScalarsOfIsLocalizationEquiv (nonZeroDivisors R₀) F).symm

@[simp]
theorem Normal.algEquivEquivAlgHom_apply (s : K ≃ₐ[F] K) (x : K) :
    Normal.algEquivEquivAlgHom R₀ F K L s x = algebraMap K L (s x) := by
  simp [algEquivEquivAlgHom]

@[simp]
theorem Normal.algebraMap_algEquivEquivAlgHom_symm_apply (γ : K →ₐ[R₀] L) (x : K) :
    algebraMap K L ((Normal.algEquivEquivAlgHom R₀ F K L).symm γ x) = γ x := by
  rw [← algEquivEquivAlgHom_apply R₀ F K L]
  exact DFunLike.congr_fun ((Normal.algEquivEquivAlgHom R₀ F K L).apply_symm_apply γ) x

/-- Every `R₀`-algebra homomorphism `γ : K →ₐ[R₀] L` from a normal extension `K` of `Frac(R₀)`
into a field `L` containing `K` agrees with `algebraMap K L ∘ s` for a unique `s : K ≃ₐ[F] K`. -/
theorem Normal.existsUnique_algEquiv_apply_eq (γ : K →ₐ[R₀] L) :
    ∃! s : K ≃ₐ[F] K, ∀ x : K, γ x = algebraMap K L (s x) := by
  obtain ⟨s, hs, huniq⟩ := (Normal.algEquivEquivAlgHom R₀ F K L).bijective.existsUnique γ
  refine ⟨s, fun x ↦ ?_, fun s' hs' ↦ huniq s' (AlgHom.ext fun x ↦ ?_)⟩
  · simpa [algEquivEquivAlgHom_apply] using (DFunLike.congr_fun hs x).symm
  · simpa [algEquivEquivAlgHom_apply] using (hs' x).symm

end NormalFractionRing

end TauCeti
