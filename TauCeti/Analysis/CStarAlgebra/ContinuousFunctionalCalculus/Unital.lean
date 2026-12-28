/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

/-!
# Unital continuous functional calculus: scalar star and products

In an algebra `A` carrying a continuous functional calculus over a scalar semiring `R`, any unital
`⋆`-homomorphism `C(spectrum R 0, R) →⋆ₐ[R] A` forces
`star (algebraMap R A r) = algebraMap R A (star r)`, hence `StarModule R A`
(`TauCeti.starModule_of_cfc`).

For an element `a` satisfying the predicate of a continuous functional calculus and a function `f`
continuous on its spectrum, multiplying `cfc f a` by `a` on either side is the functional calculus
of `f` multiplied by the identity on the same side. These are the cases `g = id` of Mathlib's
`cfc_mul`, stated in the form of `cfc_pow_id` and `cfc_smul_id`. Multiplying by `cfc f a` on both
sides gives the functional calculus of `x ↦ f x * x * f x`.

At a nonnegative element of an algebra with nonnegative spectrum, the functional calculus only
sees the values of `f` at `0` and on the positive scalars (`TauCeti.cfc_congr_of_nonneg`).

## Main results

* `TauCeti.starModule_of_cfc`: an algebra carrying a continuous functional calculus over a
  star scalar semiring `R` is a `StarModule R A`.
* `TauCeti.cfc_id_mul`: `cfc (fun x ↦ x * f x) a = a * cfc f a`.
* `TauCeti.cfc_mul_id`: `cfc (fun x ↦ f x * x) a = cfc f a * a`.
* `TauCeti.cfc_mul_id_mul`: `cfc (fun x ↦ f x * x * f x) a = cfc f a * a * cfc f a`.
* `TauCeti.cfc_congr_of_nonneg`: `cfc f a = cfc g a` for `0 ≤ a` when `f` and `g` agree at `0`
  and on the positive scalars.
-/

public section

namespace TauCeti

section StarModule

variable {R A : Type*} [CommSemiring R] [StarRing R] [MetricSpace R]
  [IsTopologicalSemiring R] [ContinuousStar R] [Ring A] [StarRing A] [TopologicalSpace A]
  [Algebra R A]

/-- In an algebra carrying a continuous functional calculus over a scalar semiring `R`, the scalar
action satisfies `StarModule R A`. -/
theorem starModule_of_cfc {p : A → Prop} [ContinuousFunctionalCalculus R A p] :
    StarModule R A := by
  obtain ⟨φ, -⟩ :=
    ContinuousFunctionalCalculus.exists_cfc_of_predicate (R := R) (0 : A) (cfc_predicate_zero R)
  have hstar (r : R) : star (algebraMap R A r) = algebraMap R A (star r) := by
    have h := map_star φ (algebraMap R C(spectrum R (0 : A), R) r)
    simpa only [AlgHomClass.commutes, ← algebraMap_star_comm] using h.symm
  exact ⟨fun r a ↦ by
    rw [Algebra.smul_def, star_mul, hstar, ← Algebra.commutes, ← Algebra.smul_def]⟩

end StarModule

section Mul

variable {R A : Type*} {p : A → Prop} [CommSemiring R] [StarRing R] [MetricSpace R]
  [IsTopologicalSemiring R] [ContinuousStar R] [Ring A] [StarRing A] [TopologicalSpace A]
  [Algebra R A] [ContinuousFunctionalCalculus R A p]

/-- The functional calculus of `x ↦ x * f x` at `a` is `a * cfc f a`. -/
theorem cfc_id_mul (f : R → R) (a : A) (hf : ContinuousOn f (spectrum R a) := by cfc_cont_tac)
    (ha : p a := by cfc_tac) : cfc (fun x ↦ x * f x) a = a * cfc f a := by
  rw [cfc_mul (fun x ↦ x) f a, cfc_id' R a]

/-- The functional calculus of `x ↦ f x * x` at `a` is `cfc f a * a`. -/
theorem cfc_mul_id (f : R → R) (a : A) (hf : ContinuousOn f (spectrum R a) := by cfc_cont_tac)
    (ha : p a := by cfc_tac) : cfc (fun x ↦ f x * x) a = cfc f a * a := by
  rw [cfc_mul f (fun x ↦ x) a, cfc_id' R a]

/-- The functional calculus of `x ↦ f x * x * f x` at `a` is `cfc f a * a * cfc f a`. -/
theorem cfc_mul_id_mul (f : R → R) (a : A)
    (hf : ContinuousOn f (spectrum R a) := by cfc_cont_tac) (ha : p a := by cfc_tac) :
    cfc (fun x ↦ f x * x * f x) a = cfc f a * a * cfc f a := by
  rw [cfc_mul (fun x ↦ f x * x) f a (hf.mul continuousOn_id), cfc_mul_id f a]

end Mul

section Nonneg

variable {R A : Type*} {p : A → Prop} [CommSemiring R] [PartialOrder R] [StarRing R]
  [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R] [Ring A] [PartialOrder A]
  [StarRing A] [TopologicalSpace A] [Algebra R A] [ContinuousFunctionalCalculus R A p]
  [NonnegSpectrumClass R A]

/-- Two functions have the same functional calculus at a nonnegative element `a` when they agree
at `0` and on the positive scalars, since the spectrum of `a` is nonnegative. -/
theorem cfc_congr_of_nonneg {f g : R → R} {a : A} (ha : 0 ≤ a) (h0 : f 0 = g 0)
    (hpos : ∀ t, 0 < t → f t = g t) : cfc f a = cfc g a :=
  cfc_congr fun t ht ↦ by
    obtain rfl | ht := (spectrum_nonneg_of_nonneg ha ht).eq_or_lt
    exacts [h0, hpos t ht]

end Nonneg

end TauCeti
