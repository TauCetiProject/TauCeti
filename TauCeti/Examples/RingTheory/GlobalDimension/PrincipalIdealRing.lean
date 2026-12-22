/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.OreExtension.PrincipalIdeal
import TauCeti.RingTheory.GlobalDimension.PrincipalIdealRing

/-!
# Tests: global dimension of Ore extensions of division rings

Let `K` be a division ring, `σ` an endomorphism of `K` and `δ` a `σ`-derivation. The Ore
extension `K[X; σ, δ]` is a domain whose left ideals are all principal, and the variable `X` is
not a unit since degrees add. So `K[X; σ, δ]` is a principal left ideal domain that is not a
division ring, and its left global dimension and its weak global dimension are both `1`
(`TauCeti.globalDimension_eq_one_of_isPrincipalIdealRing`,
`TauCeti.weakGlobalDimension_eq_one_of_isPrincipalIdealRing`); its right global dimension is at
least `1`. With `δ = 0` these are the left twisted polynomial extensions `K[x, σ]` of
Jategaonkar's §2.

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, §2, for twisted polynomial extensions `D[x, ρ]`, and the proof of
  Theorem 4.10, p. 438, for the left global dimension of principal left ideal domains.
-/

namespace TauCeti.OreExtensionGlobalDimensionChecks

open OreExtension

universe u

variable {k : Type*} {K : Type u} [CommRing k] [DivisionRing K] [Algebra k K] {σ : K →ₐ[k] K}
  {δ : SigmaDerivation σ}

/-- *globalDimension_oreExtension*: an Ore extension `K[X; σ, δ]` of a division ring has left
global dimension `1`, weak global dimension `1`, and right global dimension at least `1`. The
variable `X` is a nonzero nonunit: if `X * v = 1`, the degree `0` of `1` would be `1 + deg v`. -/
example : globalDimension.{u} (OreExtension σ δ) = 1 ∧
    weakGlobalDimension.{u} (OreExtension σ δ) = 1 ∧
    1 ≤ globalDimension.{u} (OreExtension σ δ)ᵐᵒᵖ := by
  have hX : (X : OreExtension σ δ) ≠ 0 := fun h ↦ by
    simpa [h] using natDegree_X (σ := σ) (δ := δ)
  have hXu : ¬ IsUnit (X : OreExtension σ δ) := by
    rintro ⟨⟨_, v, hv, -⟩, rfl⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have h := congr_arg natDegree hv
    rw [natDegree_mul σ.toRingHom.injective hX hv0, natDegree_X, natDegree_one] at h
    omega
  have hw := weakGlobalDimension_eq_one_of_isPrincipalIdealRing.{u} hX hXu
  refine ⟨globalDimension_eq_one_of_isPrincipalIdealRing hX hXu, hw, ?_⟩
  rw [← hw]
  exact weakGlobalDimension_le_globalDimension_mulOpposite _

end TauCeti.OreExtensionGlobalDimensionChecks
