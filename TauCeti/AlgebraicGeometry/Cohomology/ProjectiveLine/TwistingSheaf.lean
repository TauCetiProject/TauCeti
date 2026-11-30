/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.NegativeTwist
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing

/-!
# Complete cohomology of twisting sheaves on the projective line

Packages the complete cohomology table of `𝒪(n)` on `ℙ¹_R = Proj R[X₀, X₁]` for all `n : ℤ` and
`i : ℕ`, together with the Serre-duality isomorphism `H⁰(ℙ¹_R, 𝒪(n)) ≃ₗ[R] H¹(ℙ¹_R, 𝒪(-n - 2))`
and the Euler characteristic `χ(ℙ¹_k, 𝒪(n)) = n + 1`.

## Main results

* `subsingleton_cohomology_zero_twistingSheaf`, `subsingleton_cohomology_one_twistingSheaf`,
  `subsingleton_cohomology_twistingSheaf_of_two_le`,
  `subsingleton_cohomology_twistingSheaf_neg_one`: vanishing of `H⁰` (`n < 0`), `H¹` (`n ≥ -1`),
  `Hⁱ` (`i ≥ 2`), and acyclicity of `𝒪(-1)`.
* `free_cohomology_twistingSheaf`, `finite_cohomology_twistingSheaf`: every `Hⁱ(ℙ¹_R, 𝒪(n))`
  is free and finitely generated over any commutative ring `R`.
* `finrank_cohomology_one_twistingSheaf_eq`: `finrank R H¹(ℙ¹_R, 𝒪(n)) = (-n - 1).toNat`.
* `nonempty_linearEquiv_cohomology_zero_one`: `H⁰(ℙ¹_R, 𝒪(n)) ≃ₗ[R] H¹(ℙ¹_R, 𝒪(-n - 2))`.
* `finrank_cohomology_zero_sub_one_twistingSheaf`, `eulerCharBelow_twistingSheaf`:
  `finrank H⁰ - finrank H¹ = n + 1` and `eulerCharBelow k (projectiveLine k) (𝒪(n)) m = n + 1`
  for `m ≥ 2`.

## Provenance

Original formalization extending `TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine`,
motivated by `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC).

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.5.1.
* [Stacks, Lemma 30.8.1 (01XS)](https://stacks.math.columbia.edu/tag/01XS)
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

section CommRing

variable (R : Type u) [CommRing R]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

/-- For `n < 0`, the twisting sheaf `𝒪(n)` on `ℙ¹_R` has no nonzero global sections. -/
theorem subsingleton_cohomology_zero_twistingSheaf {n : ℤ} (hn : n < 0) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 n) 0) :=
  SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hn (Pi.basisFun R (Fin 2))

/-- For `n ≥ -1`, the first cohomology `H¹(ℙ¹_R, 𝒪(n))` vanishes over any commutative ring `R`. -/
theorem subsingleton_cohomology_one_twistingSheaf {n : ℤ} (hn : -1 ≤ n) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 n) 1) :=
  (Pi.basisFun R (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
    (by simp; omega) Nat.one_pos

/-- For `i ≥ 2`, `Hⁱ(ℙ¹_R, 𝒪(n))` vanishes for every `n : ℤ` over any commutative ring `R`. -/
theorem subsingleton_cohomology_twistingSheaf_of_two_le (n : ℤ) {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 n) i) :=
  (Pi.basisFun R (Fin 2)).subsingleton_cohomology_proj_of_card_le _ i (by simpa using hi)

/-- **Acyclicity of `𝒪(-1)` on `ℙ¹_R`**: `Hⁱ(ℙ¹_R, 𝒪(-1)) = 0` in every degree `i`. -/
theorem subsingleton_cohomology_twistingSheaf_neg_one (i : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-1)) i) := by
  match i with
  | 0 => exact subsingleton_cohomology_zero_twistingSheaf R (by omega)
  | 1 => exact subsingleton_cohomology_one_twistingSheaf R le_rfl
  | i + 2 => exact subsingleton_cohomology_twistingSheaf_of_two_le R (-1) (by omega)

/-- Every cohomology group `Hⁱ(ℙ¹_R, 𝒪(n))` is a free `R`-module for all `n : ℤ` and `i : ℕ`. -/
theorem free_cohomology_twistingSheaf (n : ℤ) (i : ℕ) :
    Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 n) i) := by
  match i with
  | 0 => infer_instance
  | 1 =>
    rcases le_or_gt n (-2) with hn | hn
    · exact free_cohomology_one_twistingSheaf R hn
    · have := subsingleton_cohomology_one_twistingSheaf R (n := n) (by omega)
      infer_instance
  | i + 2 =>
    have := subsingleton_cohomology_twistingSheaf_of_two_le R n (i := i + 2) (by omega)
    infer_instance

/-- Every cohomology group `Hⁱ(ℙ¹_R, 𝒪(n))` is finitely generated over any commutative ring `R`. -/
theorem finite_cohomology_twistingSheaf (n : ℤ) (i : ℕ) :
    Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 n) i) :=
  (Pi.basisFun R (Fin 2)).finite_cohomology_twistingSheaf n i

/-- Over any nontrivial ring `R`, `H¹(ℙ¹_R, 𝒪(n))` has rank `max (-n - 1) 0` for every `n : ℤ`. -/
theorem finrank_cohomology_one_twistingSheaf_eq [Nontrivial R] (n : ℤ) :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 n) 1) = (-n - 1).toNat := by
  rcases le_or_gt n (-2) with hn | hn
  · have h := finrank_cohomology_one_twistingSheaf R hn
    omega
  · have := subsingleton_cohomology_one_twistingSheaf R (n := n) (by omega)
    rw [Module.finrank_zero_of_subsingleton]
    omega

/-- **Serre-duality symmetry on `ℙ¹_R`**: `H⁰(ℙ¹_R, 𝒪(n)) ≃ₗ[R] H¹(ℙ¹_R, 𝒪(-n - 2))` for all
`n : ℤ`, over any commutative ring `R`. -/
theorem nonempty_linearEquiv_cohomology_zero_one (n : ℤ) :
    Nonempty (Cohomology (Proj.twistingSheaf 𝒜 n) 0 ≃ₗ[R]
      Cohomology (Proj.twistingSheaf 𝒜 (-n - 2)) 1) := by
  rcases lt_or_ge n 0 with hn | hn
  · have := subsingleton_cohomology_zero_twistingSheaf R hn
    have := subsingleton_cohomology_one_twistingSheaf R (n := -n - 2) (by omega)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · lift n to ℕ using hn
    have hdeg : -(n : ℤ) - 2 = -((n : ℤ) + 2) := by ring
    rw [hdeg]
    exact ⟨(SymmetricAlgebra.cohomologyZeroTwistingSheafLinearEquiv n
      (Pi.basisFun R (Fin 2))).trans (cohomologyOneTwistingSheafLinearEquiv R n).symm⟩

/-- Over any nontrivial ring `R`, `finrank H⁰(ℙ¹_R, 𝒪(n)) - finrank H¹(ℙ¹_R, 𝒪(n)) = n + 1`. -/
theorem finrank_cohomology_zero_sub_one_twistingSheaf [Nontrivial R] (n : ℤ) :
    (Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 n) 0) : ℤ) -
      (Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 n) 1) : ℤ) = n + 1 := by
  rw [finrank_cohomology_zero_twistingSheaf R n, finrank_cohomology_one_twistingSheaf_eq R n]
  omega

end CommRing

/-- **Riemann–Roch for twisting sheaves on `ℙ¹_k`**: for every `n : ℤ` and `m ≥ 2`,
`eulerCharBelow k (projectiveLine k) (𝒪(n)) m = n + 1`. -/
theorem eulerCharBelow_twistingSheaf (k : Type u) [Field k] (n : ℤ) {m : ℕ} (hm : 2 ≤ m) :
    eulerCharBelow k (projectiveLine k)
      (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) n) m = n + 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction r with
  | zero =>
    rw [zero_add, eulerCharBelow_two]
    exact finrank_cohomology_zero_sub_one_twistingSheaf k n
  | succ r ih =>
    have hidx : r + 1 + 2 = (r + 2) + 1 := by omega
    rw [hidx, eulerCharBelow_succ, ih]
    have := subsingleton_cohomology_twistingSheaf_of_two_le k n (i := r + 2) (by omega)
    simp [Module.finrank_zero_of_subsingleton]

end TauCeti.AlgebraicGeometry.projectiveLine
