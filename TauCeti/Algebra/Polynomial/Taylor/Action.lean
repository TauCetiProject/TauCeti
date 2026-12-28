/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Polynomials dividing their semilinear translates

Let `G` act on a field `B` of characteristic zero, and let `c : G → B`. An element `g` of `G`
transforms a polynomial over `B` by acting on its coefficients and then translating the variable by
`X ↦ X + c g`. If `c` is not a coboundary, that is, not of the form `g ↦ g b - b`, then a nonzero
polynomial dividing all its transforms is constant: the two top coefficients of a nonconstant one
would exhibit `c` as a coboundary.

If `ℓ` is an element of a `B`-algebra `A` with `g ℓ = ℓ + c g`, and `A = B[ℓ]` is a polynomial ring,
these transforms describe the action of `G` on `A` (`Polynomial.smul_aeval_eq_aeval_taylor`), so a
nonzero element of `A` dividing all its translates lies in `B`.

## Main results

* `Polynomial.natDegree_eq_zero_of_forall_dvd_taylor_smul`: a nonzero polynomial dividing all its
  semilinear translates is constant.
* `Polynomial.exists_algebraMap_eq_of_forall_dvd_smul`: a nonzero element of `B[ℓ]` dividing all its
  translates is a nonzero constant.
-/

public section

namespace Polynomial

variable {G B : Type*} [Monoid G] [Field B] [CharZero B] [MulSemiringAction G B] {c : G → B}

/-- If `c` is not a coboundary, a nonzero polynomial dividing all its transforms under the action of
`g` on coefficients followed by the translation `X ↦ X + c g` is constant. -/
theorem natDegree_eq_zero_of_forall_dvd_taylor_smul (hc : ∀ b : B, ¬∀ g, g • b - b = c g)
    {f : B[X]} (hf : f ≠ 0) (h : ∀ g, f ∣ taylor (c g) (g • f)) : f.natDegree = 0 := by
  by_contra hdeg
  have hn : (f.natDegree : B) ≠ 0 := Nat.cast_ne_zero.mpr hdeg
  have hlead : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  -- The two top coefficients exhibit `c` as the coboundary of `-aₙ₋₁ / (n aₙ)`.
  refine hc (-(f.nextCoeff / (f.natDegree * f.leadingCoeff))) fun g ↦ ?_
  have hdvd := h g
  rw [smul_eq_map] at hdvd
  -- Both polynomials have the same degree, so they differ by a nonzero constant `r`.
  obtain ⟨u, hu⟩ := associated_of_dvd_of_natDegree_le hdvd
    (by rwa [Ne, taylor_eq_zero, Polynomial.map_eq_zero]) (by rw [natDegree_taylor, natDegree_map])
  obtain ⟨r, hr, hru⟩ := isUnit_iff.mp u.isUnit
  rw [← hru] at hu
  have hr0 : r ≠ 0 := hr.ne_zero
  have htop : f.leadingCoeff * r = g • f.leadingCoeff := by
    simpa [leadingCoeff_taylor, leadingCoeff_map] using congrArg leadingCoeff hu
  have hnext : f.nextCoeff * r = g • f.nextCoeff + f.natDegree * (f.leadingCoeff * r) * c g := by
    have := congrArg nextCoeff hu
    rwa [nextCoeff_mul_C, nextCoeff_taylor, nextCoeff_map_eq, natDegree_map, leadingCoeff_map,
      MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply, ← htop] at this
  have hquot : g • (f.nextCoeff / (f.natDegree * f.leadingCoeff)) =
      g • f.nextCoeff / (f.natDegree * (f.leadingCoeff * r)) := by
    rw [htop]
    simp only [← MulSemiringAction.toRingHom_apply, map_div₀, map_mul, map_natCast]
  rw [smul_neg, hquot]
  field_simp
  linear_combination hnext

variable {A : Type*} [Semiring A] [Algebra B A] [MulSemiringAction G A] [SMulDistribClass G B A]

/-- If `c` is not a coboundary, a nonzero element of `A = B[ℓ]` dividing all its translates lies
in `B`. -/
theorem exists_algebraMap_eq_of_forall_dvd_smul {ℓ : A}
    (hℓ : Function.Bijective (aeval ℓ : B[X] →ₐ[B] A))
    (hsmul : ∀ g : G, g • ℓ = ℓ + algebraMap B A (c g)) (hc : ∀ b : B, ¬∀ g, g • b - b = c g)
    {a : A} (ha : a ≠ 0) (hdvd : ∀ g : G, a ∣ g • a) : ∃ b : B, b ≠ 0 ∧ algebraMap B A b = a := by
  obtain ⟨f, rfl⟩ := hℓ.2 a
  have hf : f ≠ 0 := by rintro rfl; exact ha (map_zero _)
  have hdeg := natDegree_eq_zero_of_forall_dvd_taylor_smul hc hf fun g ↦ by
    have := hdvd g
    rw [smul_aeval_eq_aeval_taylor (hsmul g)] at this
    exact (map_dvd_iff (AlgEquiv.ofBijective _ hℓ)).mp this
  obtain ⟨b, rfl⟩ := natDegree_eq_zero.mp hdeg
  exact ⟨b, fun h0 ↦ hf (by rw [h0, C_0]), (aeval_C ℓ b).symm⟩

end Polynomial
