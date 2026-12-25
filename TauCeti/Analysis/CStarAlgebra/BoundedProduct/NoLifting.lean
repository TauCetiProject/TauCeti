/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.CStarAlgebra.BoundedProduct
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear.Commutative
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import TauCeti.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.Normed.Lp.C0Ideal.NotComplemented

/-!
# The identity of `ℓ^∞/c₀` does not lift to `ℓ^∞`

The quotient map `ℓ^∞ → ℓ^∞/c₀` of C⋆-algebras has no bounded linear right inverse, since `c₀` is
not complemented in `ℓ^∞`. Completely positive maps are bounded, so the identity of `ℓ^∞/c₀` has no
completely positive lifting to `ℓ^∞`. But `ℓ^∞/c₀` is commutative, hence nuclear, so its identity is
a nuclear contraction. Therefore separability of the domain cannot be dropped in the Choi–Effros
lifting theorem, `CompletelyPositiveMap.IsNuclearContraction.exists_lift`.

## Main statements

* `lp.QuotientC0.not_exists_rightInverse_mk`: the quotient map has no bounded linear right inverse.
* `lp.QuotientC0.not_exists_completelyPositiveMap_rightInverse_mk`: the quotient map has no
  completely positive right inverse.
* `lp.QuotientC0.isNuclear`: for commutative factors, `lp.QuotientC0 A` is nuclear.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences 122, Springer (2006), IV.3.2.9.
-/

public section

open scoped CStarAlgebra ENNReal

namespace lp

/-- The quotient map `ℓ^∞ → ℓ^∞/c₀` has no bounded linear right inverse. -/
theorem QuotientC0.not_exists_rightInverse_mk :
    ¬ ∃ ψ : QuotientC0 (fun _ : ℕ => ℂ) →L[ℂ] lp (fun _ : ℕ => ℂ) ∞,
      ∀ x, QuotientC0.mk (fun _ : ℕ => ℂ) (ψ x) = x := by
  rintro ⟨ψ, hψ⟩
  let q : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] QuotientC0 fun _ : ℕ => ℂ :=
    (QuotientC0.mk fun _ : ℕ => ℂ).toNonUnitalStarAlgHom.toContinuousLinearMap
  have hq (a) : q a = QuotientC0.mk _ a :=
    congrFun (NonUnitalStarAlgHom.coe_toContinuousLinearMap _) a
  let P := .id ℂ _ - ψ ∘L q
  have hP (a) : P a = a - ψ (QuotientC0.mk _ a) := by simp [P, hq]
  refine not_exists_projection_c0Ideal ℂ ⟨P, fun a => ?_, fun a ha => ?_⟩
  · rw [hP, ← QuotientC0.mk_eq_zero_iff, map_sub, hψ, sub_self]
  · rw [hP, QuotientC0.mk_eq_zero_iff.mpr ha, map_zero, sub_zero]

/-- The quotient map `ℓ^∞ → ℓ^∞/c₀` has no completely positive right inverse, contractive or not:
the identity of `ℓ^∞/c₀` has no completely positive lifting to `ℓ^∞`. -/
theorem QuotientC0.not_exists_completelyPositiveMap_rightInverse_mk
    [PartialOrder (QuotientC0 fun _ : ℕ => ℂ)] [StarOrderedRing (QuotientC0 fun _ : ℕ => ℂ)]
    [PartialOrder (lp (fun _ : ℕ => ℂ) ∞)] [StarOrderedRing (lp (fun _ : ℕ => ℂ) ∞)] :
    ¬ ∃ ψ : QuotientC0 (fun _ : ℕ => ℂ) →CP lp (fun _ : ℕ => ℂ) ∞,
      Function.RightInverse ψ (QuotientC0.mk fun _ : ℕ => ℂ) :=
  fun ⟨ψ, hψ⟩ => not_exists_rightInverse_mk ⟨ψ.toContinuousLinearMap, fun x => by simpa using hψ x⟩

/-- The quotient of a bounded product of commutative C⋆-algebras by its `c₀` ideal is nuclear. In
particular `ℓ^∞/c₀` is nuclear. -/
instance QuotientC0.isNuclear {ι : Type*} (A : ι → Type*) [∀ i, CommCStarAlgebra (A i)]
    [∀ i, Nontrivial (A i)] [PartialOrder (QuotientC0 A)] [StarOrderedRing (QuotientC0 A)] :
    TauCeti.CStarAlgebra.IsNuclear (QuotientC0 A) :=
  let _ : CommCStarAlgebra (QuotientC0 A) :=
    { instCStarAlgebra A with
      mul_comm x y := by
        obtain ⟨a, rfl⟩ := mk_surjective A x
        obtain ⟨b, rfl⟩ := mk_surjective A y
        rw [← map_mul, ← map_mul, mul_comm] }
  inferInstance

end lp
