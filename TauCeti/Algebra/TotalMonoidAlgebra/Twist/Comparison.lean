/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.Algebra.TotalMonoidAlgebra.NovikovSeries
public import TauCeti.Algebra.TotalMonoidAlgebra.Twist.Basic
public import TauCeti.RingTheory.NovikovSeries.Equiv

/-!
# Character twists on finite sums and Novikov series

With the coefficient and exponent maps fixed to the identity, a pure phase change on
formal series restricts to the usual character twist on the monoid algebra.
For a period with finite sublevel sets, the general semilinear twist on Novikov series
factors into a pushforward followed by a character twist. The character is transported
to the target exponents by the inverse equivalence. With trivial phase this gives
`NovikovSeries.mapRingHom`, or `NovikovSeries.domCongr` for pure reindexing.
-/

public section

open Finset TauCeti

namespace TotalAddMonoidAlgebra

variable {R S P Q : Type*} [CommSemiring R] [CommSemiring S]
  [AddMonoid P] [HasAntidiagonal P] [DecidableEq P]
  [AddMonoid Q] [HasAntidiagonal Q] [DecidableEq Q]

/-- On finitely supported series a pure phase change is the character twist of the
additive monoid algebra. -/
@[simp]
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

variable {L : Q →+ ℝ} (hL : ∀ c : ℝ, {q | L q ≤ c}.Finite)

/-- For the pulled-back period on the source, the full
semilinear twist is Novikov pushforward followed by the transported phase. -/
theorem toNovikovSeries_twist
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

/-- With trivial phase the semilinear twist is Novikov pushforward along `σ` and `α`
from the pulled-back period. -/
theorem toNovikovSeries_twist_one (σ : R ≃+* S) (α : P ≃+ Q) (x : R⟦P⟧) :
    toNovikovSeries S hL (twist σ α 1 x) =
      NovikovSeries.mapRingHom σ.toRingHom (α : P →+ Q)
        (N := L.comp (α : P →+ Q)) (N' := L) ⟨1, one_pos, fun p ↦ by simp⟩
        (toNovikovSeries R (fun c ↦ (hL c).preimage α.injective.injOn) x) := by
  rw [toNovikovSeries_twist]
  ext; simp

/-- With trivial phase and unchanged scalars the twist reindexes Novikov series
from the pulled-back period along `α`. -/
theorem toNovikovSeries_twistAlgEquiv_one (α : P ≃+ Q) (x : R⟦P⟧) :
    toNovikovSeries R hL (twistAlgEquiv α 1 x) =
      NovikovSeries.domCongr R α
        (N := L.comp (α : P →+ Q)) (N' := L) ⟨1, one_pos, fun p ↦ by simp⟩
        (toNovikovSeries R (fun c ↦ (hL c).preimage α.injective.injOn) x) := by
  ext; simp

end TotalAddMonoidAlgebra
