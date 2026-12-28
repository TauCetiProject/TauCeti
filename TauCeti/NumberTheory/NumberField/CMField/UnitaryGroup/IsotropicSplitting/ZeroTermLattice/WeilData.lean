/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ZeroTermLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data

/-!
# Self-duality of the zero-term lattice for a Weil-data additive character

Let `E` be a CM field, `D` a rational isotropic splitting of a framed hermitian space `V` over
`V₀`, and `W` Weil data for a CM type of `E`. Since `D.zeroTermLattice` is its own hermitian dual
(`TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff_forall_star_dotProduct_mem`) and is stable
under scalar multiplication by `Ô`, it is also self-dual for the self-dual additive character
`W.selfDualAddChar`.

## Main results

* `TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff_selfDualAddChar`: `D.zeroTermLattice` is
  self-dual for `W.selfDualAddChar`.

## Provenance

Adapted from `New.Seesaw.mem_zeroTermLattice_iff_selfDualAddChar` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(Apache 2.0, Copyright 2026 Anthropic, PBC, and
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} {W : WeilData Φ}

/-- `D.zeroTermLattice` is self-dual for `W.selfDualAddChar`. -/
theorem mem_zeroTermLattice_iff_selfDualAddChar {w : n₀ → 𝔸ᶠ[E]} :
    w ∈ D.zeroTermLattice ↔
      ∀ x ∈ D.zeroTermLattice, W.selfDualAddChar (star x ⬝ᵥ w) = 1 := by
  rw [mem_zeroTermLattice_iff_forall_star_dotProduct_mem]
  refine ⟨fun h x hx ↦ W.selfDualAddChar_eq_one_of_mem (h x hx), fun h x hx ↦
    (W.forall_selfDualAddChar_mul_eq_one_iff _).1 fun u hu ↦ ?_⟩
  -- The lattice is stable under `Ô`: test against `star u • x`.
  obtain ⟨b, hb⟩ := D.mem_zeroTermLattice.1 hx
  have hux : star u • x ∈ D.zeroTermLattice := by
    refine D.mem_zeroTermLattice.2 ⟨star u • b, mem_piIntegralAdeles.2 fun i ↦ ?_⟩
    rw [mulVec_smul, mulVec_smul, ← smul_add]
    exact mul_mem (star_mem_integralAdeles_iff.2 hu) (mem_piIntegralAdeles.1 hb i)
  simpa only [star_smul, star_star, smul_dotProduct, smul_eq_mul, mul_comm u] using h _ hux

end TauCeti.IsotropicSplitting
