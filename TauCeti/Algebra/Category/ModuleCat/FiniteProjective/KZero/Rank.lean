/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.SplitK0.Rank
public import TauCeti.RingTheory.LocalRing.Module
public import TauCeti.RingTheory.PrincipalIdealDomain.MulOpposite

import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Projective `K₀` of rings whose right projective modules are stably free

Following the right-module convention of algebraic `K`-theory, `K₀(R)` is the split Grothendieck
group of finitely generated projective right `R`-modules, encoded as left `Rᵐᵒᵖ`-modules:
`TauCeti.FiniteProjectiveRight R` and `TauCeti.KZero R`, defined in
`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs`. Specializing the generic
left-module rank isomorphism `TauCeti.FiniteProjectiveModules.rankEquiv` (in
`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.SplitK0.Rank`) gives `K₀(R) ≃+ ℤ`, sending
`[R] ↦ 1`, for division rings, possibly noncommutative local rings, and principal right-ideal
domains (`IsPrincipalIdealRing Rᵐᵒᵖ`, including commutative principal ideal domains such as `ℤ`).

## Main definitions

* `TauCeti.KZero.rankEquivOfIsPrincipalIdealRingOpposite`: explicit rank isomorphism
  `KZero R ≃+ ℤ` over a principal right-ideal domain `R` (`IsPrincipalIdealRing Rᵐᵒᵖ`), including
  commutative PIDs and division rings, sending `[R] ↦ 1`.

## Main results

* `TauCeti.KZero.rankEquivOfIsPrincipalIdealRingOpposite_of`,
  `TauCeti.KZero.rankEquivOfIsPrincipalIdealRingOpposite_regular`,
  `TauCeti.KZero.rankEquivOfIsPrincipalIdealRingOpposite_symm_apply`: evaluation and inverse of the
  rank isomorphism.
* `TauCeti.kZero_divisionRing`: `K₀` of a division ring is `ℤ`, with `[D] ↦ 1`.
* `TauCeti.kZero_of_isLocalRing`: `K₀` of a possibly noncommutative local ring is `ℤ`, with
  `[R] ↦ 1`.
* `TauCeti.kZero_of_isPrincipalIdealRing`: `K₀` of a commutative principal ideal domain is `ℤ`,
  with `[R] ↦ 1`, and `TauCeti.kZero_int` the case of `ℤ`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2, the
  examples of division rings and principal ideal domains at the start of the section, p. 5, and
  Chapter I, Lemma 2.2 (finitely generated projective modules over a local ring are free).
-/

public section

namespace TauCeti

open CategoryTheory _root_.Module

universe u

namespace KZero

section IsPrincipalIdealRingOpposite

variable (R : Type u) [Ring R] [Nontrivial R] [NoZeroDivisors R] [IsPrincipalIdealRing Rᵐᵒᵖ]

/-- **Rank isomorphism `KZero R ≃+ ℤ` over a principal right-ideal domain `R`** (requiring
`IsPrincipalIdealRing Rᵐᵒᵖ`, satisfied by any commutative PID and any division ring), sending the
class of a finitely generated projective right module to its rank (`Module.finrank` over `Rᵐᵒᵖ`)
and `[R] ↦ 1`. -/
noncomputable def rankEquivOfIsPrincipalIdealRingOpposite : KZero R ≃+ ℤ :=
  FiniteProjectiveModules.rankEquiv Rᵐᵒᵖ fun P ↦
    have := Module.Free.of_projective_of_isPrincipalIdealRing (R := Rᵐᵒᵖ) (M := P.obj)
    inferInstance

/-- Under `KZero.rankEquivOfIsPrincipalIdealRingOpposite`, the class of a finitely generated
projective right `R`-module maps to its rank, computed as `Module.finrank` over `Rᵐᵒᵖ`. -/
@[simp] theorem rankEquivOfIsPrincipalIdealRingOpposite_of (P) :
    rankEquivOfIsPrincipalIdealRingOpposite R (SplitK0.of.{u} P) =
      (Module.finrank Rᵐᵒᵖ P.obj : ℤ) :=
  have : Module.Free Rᵐᵒᵖ P.obj := Module.Free.of_projective_of_isPrincipalIdealRing
  FiniteProjectiveModules.rankEquiv_of Rᵐᵒᵖ _ P

/-- `KZero.rankEquivOfIsPrincipalIdealRingOpposite` sends the class `regular R` of the free
right module of rank one to `1`. -/
@[simp] theorem rankEquivOfIsPrincipalIdealRingOpposite_regular :
    rankEquivOfIsPrincipalIdealRingOpposite R (regular R) = 1 :=
  regular_def R ▸ FiniteProjectiveModules.rankEquiv_of_finiteProjectiveModulesRegular Rᵐᵒᵖ _

/-- The inverse of `KZero.rankEquivOfIsPrincipalIdealRingOpposite` sends an integer `n` to
`n • regular R`. -/
@[simp] theorem rankEquivOfIsPrincipalIdealRingOpposite_symm_apply (n : ℤ) :
    (rankEquivOfIsPrincipalIdealRingOpposite R).symm n = n • regular R :=
  regular_def R ▸ FiniteProjectiveModules.rankEquiv_symm_apply Rᵐᵒᵖ _ n

end IsPrincipalIdealRingOpposite

end KZero

/-- `K₀` of a division ring `D` is `ℤ`, with the class of the free right module of rank one going
to `1`. -/
theorem kZero_divisionRing (D : Type u) [DivisionRing D] :
    ∃ e : KZero D ≃+ ℤ, e (SplitK0.of (finiteProjectiveModulesRegular Dᵐᵒᵖ)) = 1 :=
  ⟨KZero.rankEquivOfIsPrincipalIdealRingOpposite D,
    KZero.regular_def D ▸ KZero.rankEquivOfIsPrincipalIdealRingOpposite_regular D⟩

/-- `K₀` of a possibly noncommutative local ring `R` is `ℤ`, with the class of the free right
module of rank one going to `1`: every finitely generated projective module is free, and a local
ring has invariant basis number. -/
theorem kZero_of_isLocalRing (R : Type u) [Ring R] [IsLocalRing R] :
    ∃ e : KZero R ≃+ ℤ, e (SplitK0.of (finiteProjectiveModulesRegular Rᵐᵒᵖ)) = 1 :=
  ⟨FiniteProjectiveModules.rankEquiv Rᵐᵒᵖ fun P ↦
      have := Module.free_of_projective_of_isLocalRing (R := Rᵐᵒᵖ) (M := P.obj)
      inferInstance,
    FiniteProjectiveModules.rankEquiv_of_finiteProjectiveModulesRegular _ _⟩

/-- `K₀` of a commutative principal ideal domain `R` is `ℤ`, with the class of the free right
module of rank one going to `1`: every finitely generated projective module is free. -/
theorem kZero_of_isPrincipalIdealRing (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ∃ e : KZero R ≃+ ℤ, e (SplitK0.of (finiteProjectiveModulesRegular Rᵐᵒᵖ)) = 1 :=
  ⟨KZero.rankEquivOfIsPrincipalIdealRingOpposite R,
    KZero.regular_def R ▸ KZero.rankEquivOfIsPrincipalIdealRingOpposite_regular R⟩

/-- `K₀(ℤ)` is `ℤ`, with the class of the free module of rank one going to `1`. -/
theorem kZero_int :
    ∃ e : KZero ℤ ≃+ ℤ, e (SplitK0.of (finiteProjectiveModulesRegular ℤᵐᵒᵖ)) = 1 :=
  kZero_of_isPrincipalIdealRing ℤ

end TauCeti
