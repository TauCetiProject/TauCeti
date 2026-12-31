/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.Algebra.TotalMonoidAlgebra.NovikovSeries
public import TauCeti.Algebra.TotalMonoidAlgebra.Twist.Basic
public import TauCeti.RingTheory.NovikovSeries.BaseChange

/-!
# Character twists on finite sums and Novikov series

The twist of a formal series restricts to the usual character twist on the monoid algebra.
For a period with finite sublevel sets, the same coordinate change on Novikov series
factors into a character twist and a pushforward. The phase must be transported to the
target exponents if it is applied after the pushforward.
-/

public section

open Finset TauCeti

namespace TotalAddMonoidAlgebra

variable {R S P Q N : Type*} [CommSemiring R] [CommSemiring S]
  [AddMonoid P] [HasAntidiagonal P] [DecidableEq P]
  [AddMonoid Q] [HasAntidiagonal Q] [DecidableEq Q]

/-- On finitely supported series a pure phase change is the character twist of the
additive monoid algebra. -/
theorem twistAlgEquiv_ofAddMonoidAlgebraRingHom (φ : Multiplicative P →* Rˣ)
    (x : AddMonoidAlgebra R P) :
    twistAlgEquiv (.refl P) φ (ofAddMonoidAlgebraRingHom x) =
      ofAddMonoidAlgebraRingHom (AddMonoidAlgebra.charTwist φ x) := by
  ext; simp [AddMonoidAlgebra.coeff_charTwist]

variable {ℓ : P →+ ℝ} (hℓ : ∀ c : ℝ, {p | ℓ p ≤ c}.Finite)

/-- On series with a finite-sublevel period, a pure character twist agrees with
the Novikov twist by the underlying semiring-valued character. -/
theorem toNovikovSeries_twistAlgEquiv_refl (φ : Multiplicative P →* Rˣ) (x : R⟦P⟧) :
    toNovikovSeries R hℓ (twistAlgEquiv (.refl P) φ x) =
      NovikovSeries.twist ((Units.coeHom R).comp φ) (toNovikovSeries R hℓ x) := by
  ext; simp

/-- For the pulled-back period on the source, the full
semilinear twist is Novikov pushforward followed by the transported phase. -/
theorem toNovikovSeries_twist {L : Q →+ ℝ} (hL : ∀ c : ℝ, {q | L q ≤ c}.Finite)
    (σ : R ≃+* S) (α : P ≃+ Q) (φ : Multiplicative P →* Sˣ)
    (x : R⟦P⟧) :
    toNovikovSeries S hL (twist σ α φ x) =
      NovikovSeries.twist ((Units.coeHom S).comp (φ.comp α.symm.toMultiplicative.toMonoidHom))
        (NovikovSeries.mapRingHom σ.toRingHom (α : P →+ Q)
          (N := L.comp (α : P →+ Q)) (N' := L) ⟨1, one_pos, fun p ↦ by simp⟩
          (toNovikovSeries R (fun c ↦ (hL c).preimage α.injective.injOn) x)) := by
  ext q
  obtain ⟨p, rfl⟩ := α.surjective q
  rw [NovikovSeries.coeff_twist, NovikovSeries.mapRingHom_apply]
  simpa using congrArg (fun s : S ↦ (φ (.ofAdd p) : S) * s)
    (NovikovSeries.coeff_map_of_injective (σ.toRingHom : R →+ S) (α : P →+ Q)
      (N := L.comp (α : P →+ Q)) (N' := L) ⟨1, one_pos, fun p ↦ by simp⟩ α.injective
      (toNovikovSeries R (fun c ↦ (hL c).preimage α.injective.injOn) x) p).symm

/-- The Novikov module action agrees with convolution on the coefficient family.
For scalar coefficients, use `NovikovSeries.smul_eq_convolution` followed by
`NovikovSeries.convolution_smulAddHom_eq_mul` to read the left side as a product. -/
theorem coeff_toNovikovSeries_smul [AddCommMonoid N] [Module R N]
    (x : R⟦P⟧) (v : NovikovSeries N P ℓ) :
    letI := NovikovSeries.module R N ℓ
    (toNovikovSeries R hℓ x • v).coeff = convolution x v.coeff := by
  funext p
  rw [NovikovSeries.coeff_smul_eq_sum (s := antidiagonal p)
    (fun a ha ↦ mem_antidiagonal.mp ha) fun _ _ h _ _ ↦ mem_antidiagonal.mpr h]
  simp [convolution_apply]

end TotalAddMonoidAlgebra
