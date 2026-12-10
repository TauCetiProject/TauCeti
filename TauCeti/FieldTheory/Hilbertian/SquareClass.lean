/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.FieldTheory.Hilbertian.Basic
public import TauCeti.FieldTheory.SquareClassGroup.Basic
public import TauCeti.Topology.Algebra.Group.Generation.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.TopologicallyFinitelyGenerated

/-!
# Independent square classes of Hilbertian fields

Let `F` be a Hilbertian field in which `2 ≠ 0`. For every unit `b` of `F` the polynomial
`Y ^ 2 - b T` is irreducible and separable over `F(T)`, and its specialization `Y ^ 2 - b t` is
irreducible exactly when `b t` is not a square. Specializing the finitely many polynomials
`Y ^ 2 - b T`, one for each `b` in a finite set of units, at a common parameter `t` produces a unit
`t` whose square class differs from the class of every such `b`. Hence the square-class group
`Fˣ ⧸ (Fˣ)²` is infinite, and as an `𝔽₂`-vector space it contains `r` linearly independent classes
for every `r`: no nonempty subproduct of the corresponding units is a square.

By Kummer theory the square-class group is `H¹(Γ_F, 𝔽₂)`, the group of continuous homomorphisms
`Γ_F → 𝔽₂`. A topologically finitely generated group has only finitely many of these, since a
continuous homomorphism is determined by its values on a finite topological generating set. So the
absolute Galois group of `F` is not topologically finitely generated. This is the input on the
absolute Galois group of a Hilbertian field used to show that its topologically finitely generated
closed normal subgroups are trivial.

## Main results

* `TauCeti.IsHilbertian.infinite_squareClassGroup`: a Hilbertian field with `2 ≠ 0` has
  infinitely many square classes.
* `TauCeti.IsHilbertian.exists_linearIndependent_squareClass`: it has `r` independent square
  classes for every `r`.
* `TauCeti.IsHilbertian.not_isTopologicallyFinitelyGenerated`: its absolute Galois group is not
  topologically finitely generated.

## References

* M. Fried, M. Jarden, *Field Arithmetic*, 3rd ed., Chapter 13 and Proposition 16.11.6.
-/

public section

open Polynomial

namespace TauCeti

namespace IsHilbertian

open RationalSpecialization

variable {F : Type*} [Field F]

/-- **A Hilbertian field has infinitely many square classes.** If `2 ≠ 0` in a Hilbertian field
`F`, then the square-class group `Fˣ ⧸ (Fˣ)²` is infinite: a common parameter `t` at which every
`Y ^ 2 - b T` specializes irreducibly, for `b` running over representatives of finitely many
classes, has a class different from all of them. -/
theorem infinite_squareClassGroup (hF : IsHilbertian F) (h2 : (2 : F) ≠ 0) :
    Infinite (SquareClassGroup F) := by
  classical
  by_contra hfin
  have := not_infinite_iff_finite.mp hfin
  have := Fintype.ofFinite (SquareClassGroup F)
  -- One representative unit in each square class, and the polynomial `Y ^ 2 - b T` for it.
  let rep (x : SquareClassGroup F) : Fˣ := Additive.toMul (Quotient.out x)
  let g (x : SquareClassGroup F) : F[X] := C (rep x : F) * X
  let P (x : SquareClassGroup F) : (RatFunc F)[X] := X ^ 2 - C (algebraMap F[X] (RatFunc F) (g x))
  have hP (x : SquareClassGroup F) : Irreducible (P x) ∧ (P x).Separable := by
    have hg : algebraMap F[X] (RatFunc F) (g x) ≠ 0 := by
      simp [g, RatFunc.X_ne_zero]
    refine ⟨(irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun a ha ↦ ?_,
      separable_X_pow_sub_C _ ?_ hg⟩
    · -- `b T` has odd degree `1`, while a square in `F(T)` has even degree.
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hg (by rw [← ha, zero_pow two_ne_zero])
      have hdeg := congrArg RatFunc.intDegree ha
      rw [sq, RatFunc.intDegree_mul ha0 ha0, RatFunc.intDegree_polynomial,
        natDegree_C_mul_X _ (Units.ne_zero _)] at hdeg
      omega
    · rw [Nat.cast_ofNat, ← map_ofNat (algebraMap F (RatFunc F)) 2]
      exact (_root_.map_ne_zero _).mpr h2
  obtain ⟨t, ht⟩ := isHilbertian_iff.mp hF (Finset.univ.image P) fun p hp ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
    exact hP x
  -- Every specialization `Y ^ 2 - b t` is irreducible, so no `b t` is a square.
  have hirr (x : SquareClassGroup F) : Irreducible (X ^ 2 - C ((rep x : F) * t)) := by
    have hx : t ∈ hilbertSet {P x} :=
      hilbertSet_antitone (by simp) ht
    rw [mem_hilbertSet_singleton_X_pow_sub_C_algebraMap_iff] at hx
    simpa [g] using hx
  have hsq (x : SquareClassGroup F) (b : F) : b ^ 2 ≠ (rep x : F) * t :=
    pow_ne_of_irreducible_X_pow_sub_C (hirr x) dvd_rfl (by norm_num) b
  have ht0 : t ≠ 0 := fun h ↦ hsq 0 0 (by simp [h])
  -- The class of `t` itself is one of the finitely many classes, which is a contradiction.
  obtain ⟨r, hr⟩ := (squareClass_eq_iff_isSquare_mul _ (Units.mk0 t ht0)).mp
    (squareClass_toMul_out (squareClass (Units.mk0 t ht0)))
  exact hsq (squareClass (Units.mk0 t ht0)) r (by
    rw [sq, ← Units.val_mul, ← hr]
    simp [rep])

/-- **A Hilbertian field has `r` independent square classes for every `r`.** If `2 ≠ 0` in a
Hilbertian field `F`, then for every `r` there are units `a₀, …, a_{r-1}` whose square classes are
linearly independent over `𝔽₂`, that is, no nonempty subproduct of them is a square
(`TauCeti.linearIndependent_squareClass_iff`). -/
theorem exists_linearIndependent_squareClass (hF : IsHilbertian F) (h2 : (2 : F) ≠ 0) (r : ℕ) :
    ∃ a : Fin r → Fˣ, LinearIndependent (ZMod 2) fun i ↦ squareClass (a i) :=
  have := hF.infinite_squareClassGroup h2
  TauCeti.exists_linearIndependent_squareClass r

/-- **The absolute Galois group of a Hilbertian field is not topologically finitely generated**,
provided `2 ≠ 0` in the field. By Kummer theory its continuous homomorphisms to `𝔽₂` are the
square classes of the field, of which there are infinitely many, whereas a topologically finitely
generated group has only finitely many. -/
theorem not_isTopologicallyFinitelyGenerated (hF : IsHilbertian F) (h2 : (2 : F) ≠ 0) :
    ¬ IsTopologicallyFinitelyGenerated (Field.absoluteGaloisGroup F) := fun hfg ↦ by
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  have hG : IsTopologicallyFinitelyGenerated (AbsoluteGaloisGroup F) :=
    (isTopologicallyFinitelyGenerated_congr (absoluteGaloisGroupRestrictEquiv F)).mp hfg
  -- `H¹(Γ_F, 𝔽₂)` is finite, and Kummer theory identifies it with the square classes.
  have : Finite (trivialF2 (AbsoluteGaloisGroup F)).V :=
    Finite.of_equiv _ (trivialF2Equiv _).toEquiv.symm
  have := hG.finite_H1 (M := (trivialF2 (AbsoluteGaloisGroup F)).V)
  have e := ContCohomology.explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
    (trivialF2 (AbsoluteGaloisGroup F)).V
  rw [ofDiscreteModule_trivialF2] at e
  have := Finite.of_equiv _ ((kummerSquareClassEquiv F).trans e.symm).toEquiv.symm
  exact not_finite_iff_infinite.mpr (hF.infinite_squareClassGroup h2) this

end IsHilbertian

end TauCeti
