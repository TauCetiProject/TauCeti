/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Bianchi.Cohomology.Rotation

/-!
# The cusps `∞` and `0` of a component group are rotating

Let `A` be an integrally closed domain with fraction field `K` of characteristic zero. In every
component group `Γ₀(𝔫, 𝔞)` the diagonal matrix `diag(-1, 1)` lies in the stabilizer of the cusps
`∞ = [1 : 0]` and `0 = [0 : 1]` and acts there by the rotation `x ↦ -x`, i.e. by the diagonal
ratio `-1 ≠ 1`. Consequently `∞` and `0` are rotating cusps. When the unit group `Aˣ` is finite
(for instance for the ring of integers of an imaginary quadratic field or of `ℚ`), the first
cohomology of the stabilizers of `∞` and `0` vanishes for every torsion-free trivial
representation, so these two cusps never contribute to Eisenstein cohomology.

## Main results

* `TauCeti.Gamma0Component.exists_cuspDiagRatio_ne_one_infty` and
  `exists_cuspDiagRatio_ne_one_zero`: there is an element of the stabilizer of `∞`, respectively
  `0`, with diagonal ratio `≠ 1`.
* `TauCeti.Gamma0Component.subsingleton_H1_stabilizer_infty` and
  `subsingleton_H1_stabilizer_zero`: when `Aˣ` is finite, the `H¹` of these stabilizers with
  torsion-free trivial coefficients is a subsingleton.
-/

public section

universe u

open Matrix MulAction FractionalIdeal Projectivization
open scoped LinearAlgebra.Projectivization nonZeroDivisors Pointwise
open groupCohomology CategoryTheory

namespace TauCeti.Gamma0Component

variable {A : Type*} {K : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K]
  {𝔫 : Ideal A} {𝔞 : FractionalIdeal A⁰ K}

/-- The diagonal ratio `-1` is realized at any cusp whose diagonal-ratio range is the image of
`Aˣ`. -/
private theorem exists_cuspDiagRatio_ne_one_of_range {c : ℙ K (Fin 2 → K)}
    (hrange : ((Gamma0Component 𝔫 𝔞).cuspDiagRatio c).range =
      (Units.map (algebraMap A K).toMonoidHom).range) [CharZero A] :
    ∃ γ₀ : stabilizer (Gamma0Component 𝔫 𝔞) c,
      (Gamma0Component 𝔫 𝔞).cuspDiagRatio c γ₀ ≠ 1 := by
  let u : Aˣ := ⟨-1, -1, by ring, by ring⟩
  have hne : (-1 : A) ≠ 1 := by
    intro h
    have h2 : (2 : A) = 0 := by
      have h' := congrArg (fun x : A ↦ x + 1) h
      have hsum : (1 : A) + 1 = 2 := by ring
      simpa [hsum] using h'.symm
    exact two_ne_zero h2
  have huK : Units.map (algebraMap A K).toMonoidHom u ≠ 1 := by
    intro h
    have hval : algebraMap A K (-1) = 1 := by
      have := congrArg Units.val h
      simpa [u] using this
    exact hne (IsFractionRing.injective A K (by simpa using hval))
  have hmem : Units.map (algebraMap A K).toMonoidHom u ∈
      ((Gamma0Component 𝔫 𝔞).cuspDiagRatio c).range := by
    rw [hrange]
    exact ⟨u, rfl⟩
  obtain ⟨γ₀, hγ₀⟩ := hmem
  exact ⟨γ₀, by rw [hγ₀]; exact huK⟩

/-- At the cusp `∞ = [1 : 0]` of `Γ₀(𝔫, 𝔞)`, some stabilizer element has diagonal ratio
`-1 ≠ 1`. -/
theorem exists_cuspDiagRatio_ne_one_infty [CharZero A] :
    ∃ γ₀ : stabilizer (Gamma0Component 𝔫 𝔞) (mk K ![(1 : K), 0] (by simp)),
      (Gamma0Component 𝔫 𝔞).cuspDiagRatio (mk K ![(1 : K), 0] (by simp)) γ₀ ≠ 1 :=
  exists_cuspDiagRatio_ne_one_of_range range_cuspDiagRatio_infty

/-- At the cusp `0 = [0 : 1]` of `Γ₀(𝔫, 𝔞)`, some stabilizer element has diagonal ratio
`-1 ≠ 1`. -/
theorem exists_cuspDiagRatio_ne_one_zero [CharZero A] :
    ∃ γ₀ : stabilizer (Gamma0Component 𝔫 𝔞) (mk K ![(0 : K), 1] (by simp)),
      (Gamma0Component 𝔫 𝔞).cuspDiagRatio (mk K ![(0 : K), 1] (by simp)) γ₀ ≠ 1 :=
  exists_cuspDiagRatio_ne_one_of_range range_cuspDiagRatio_zero

/-- At the cusp `∞` of `Γ₀(𝔫, 𝔞)` the stabilizer has vanishing `H¹` for every torsion-free
trivial representation when `Aˣ` is finite. -/
theorem subsingleton_H1_stabilizer_infty [IsIntegrallyClosed A] [CharZero A] [Finite Aˣ]
    {k : Type u} [CommRing k] (M : Rep k (Gamma0Component 𝔫 𝔞)) [M.IsTrivial]
    [IsAddTorsionFree M] :
    Subsingleton (H1 (Rep.res
      (stabilizer (Gamma0Component 𝔫 𝔞) (mk K ![(1 : K), 0] (by simp))).subtype M)) := by
  obtain ⟨γ₀, hγ₀⟩ := exists_cuspDiagRatio_ne_one_infty (𝔫 := 𝔫) (𝔞 := 𝔞) (K := K)
  exact TauCeti.Bianchi.subsingleton_H1_of_cuspDiagRatio_ne_one
    (Γ := Gamma0Component 𝔫 𝔞) le_rfl hγ₀ M

/-- At the cusp `0` of `Γ₀(𝔫, 𝔞)` the stabilizer has vanishing `H¹` for every torsion-free
trivial representation when `Aˣ` is finite. -/
theorem subsingleton_H1_stabilizer_zero [IsIntegrallyClosed A] [CharZero A] [Finite Aˣ]
    {k : Type u} [CommRing k] (M : Rep k (Gamma0Component 𝔫 𝔞)) [M.IsTrivial]
    [IsAddTorsionFree M] :
    Subsingleton (H1 (Rep.res
      (stabilizer (Gamma0Component 𝔫 𝔞) (mk K ![(0 : K), 1] (by simp))).subtype M)) := by
  obtain ⟨γ₀, hγ₀⟩ := exists_cuspDiagRatio_ne_one_zero (𝔫 := 𝔫) (𝔞 := 𝔞) (K := K)
  exact TauCeti.Bianchi.subsingleton_H1_of_cuspDiagRatio_ne_one
    (Γ := Gamma0Component 𝔫 𝔞) le_rfl hγ₀ M

end TauCeti.Gamma0Component

end
