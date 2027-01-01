/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NearEquivalence
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Near equivalence is weaker than equivalence

Let `G` be an affine group of finite type over a number field `K`. If a character `χ` of
`G(𝔸_{K,f})` is multiplied by a nontrivial character `ψ` of `G(K_v)` for a single finite
place `v`, then the result is nearly equivalent to `χ`, but not equivalent to it. So a near
equivalence class may contain representations which are not equivalent.
-/

public section

open Filter IsDedekindDomain NumberField Representation TauCeti TauCeti.AdelicPoints

universe u

variable {K H : Type u} [Field K] [NumberField K] [DecidableEq (HeightOneSpectrum (𝓞 K))]
  [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  {χ : FiniteAdelicPoints (𝓞 K) K H →* ℂˣ} {v : HeightOneSpectrum (𝓞 K)}
  {ψ : LocalPoints (𝓞 K) K H v →* ℂˣ}

-- Changing a character at one place does not change its near equivalence class.
example : IsNearlyEquivalent (ofLinearCharacter χ)
    (ofLinearCharacter (χ * ψ.comp (finiteLocalProjection (𝓞 K) K H v))) := by
  refine isNearlyEquivalent_ofLinearCharacter_iff.2 ?_
  filter_upwards [(Set.finite_singleton v).eventually_cofinite_notMem] with w hw x hx
  simp [hx v (Ne.symm hw)]

-- It changes the equivalence class, if the new factor is nontrivial.
example (hψ : ψ ≠ 1) : ¬ Nonempty ((ofLinearCharacter χ).Equiv
    (ofLinearCharacter (χ * ψ.comp (finiteLocalProjection (𝓞 K) K H v)))) := by
  rw [nonempty_equiv_ofLinearCharacter_iff]
  refine fun h ↦ hψ (MonoidHom.ext fun g ↦ ?_)
  obtain ⟨M⟩ := IntegralModel.SIntegerModel.nonempty (R := 𝓞 K) (K := K) (H := H) ∅
  simpa using DFunLike.congr_fun h ((M.restrictedProductContinuousMulEquiv Set.finite_empty).symm
    (RestrictedProduct.mulSingle M.level v g))
