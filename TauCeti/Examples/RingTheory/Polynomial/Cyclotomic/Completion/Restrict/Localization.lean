/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Localization
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Units

/-!
# Checks for restriction to a comaximal part as a localization

* For `T = ∅` the restriction projector is `0` and the localization away from it is the zero
  ring.
* For `T = S` the restriction projector is `1` and the localization equivalence is the identity
  on the images of `R[q]^S`.
* Over `ℚ` the cyclotomic polynomials of the orders `1` and `2` are coprime, so the projector
  retaining the order `1` of `{1, 2}` is defined. It has value `1` at order one and `0` at order
  two.
* Over `ℚ`, the localization equivalence retaining the order `1` of `{1, 2}` sends `q` and `q ^ 2`
  to the retained `q` and `q ^ 2`.
* Retaining all orders, the localization equivalence sends `1 - q` to `1 - q`.
* Over `ℤ`, no ring map from the completion at `{1, 2}` localized away from `Φ₂` to the completion
  at `{1}` keeps `Φ₂`.
-/

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- Over `ℚ` the cyclotomic polynomial of the order `1` is coprime to that of every order in
`{1, 2} \ {1}`, so the restriction projector retaining the order `1` of `{1, 2}` is defined. -/
example : ∀ m ∈ ({1} : Set ℕ), ∀ n ∈ ({1, 2} : Set ℕ) \ {1},
    IsCoprime (cyclotomic m ℚ) (cyclotomic n ℚ) := fun _ hm _ hn ↦
  cyclotomic.isCoprime_rat fun h ↦ hn.2 (h ▸ hm)

/-- For `T = ∅` the restriction projector is `0`, and the localization away from it is the zero
ring. -/
example {R : Type*} [CommRing R] (S : Set ℕ) :
    restrictProjector (R := R) (Set.empty_subset S) (by simp) = 0 ∧
      Subsingleton (Localization.Away
        (restrictProjector (R := R) (Set.empty_subset S) (by simp))) :=
  ⟨restrictProjector_empty _ _, (restrictLocalizationEquiv _ _).toEquiv.subsingleton⟩

/-- For `T = S` the restriction projector is `1`, and the localization equivalence is the identity
on the images of `R[q]^S`. -/
example {R : Type*} [CommRing R] (S : Set ℕ) (x : CycloCompletion R S) :
    restrictProjector (R := R) (subset_refl S) (by simp) = 1 ∧
      restrictLocalizationEquiv (R := R) (subset_refl S) (by simp) (algebraMap _ _ x) = x :=
  ⟨restrictProjector_self _ _, by rw [restrictLocalizationEquiv_algebraMap, restrict_rfl_apply]⟩

/-- Over `ℚ` on the orders `1` and `2`, the restriction projector retaining the order `1` has
value `1` at order one and `0` at order two. -/
example (hT : ∀ m ∈ ({1} : Set ℕ), ∀ n ∈ ({1, 2} : Set ℕ) \ {1},
      IsCoprime (cyclotomic m ℚ) (cyclotomic n ℚ)) :
    restrict ℚ (by simp : ({1} : Set ℕ) ⊆ {1, 2}) (restrictProjector (by simp) hT) = 1 ∧
      restrict ℚ (by simp : ({2} : Set ℕ) ⊆ {1, 2}) (restrictProjector (by simp) hT) = 0 := by
  refine ⟨restrict_restrictProjector _ _, ?_⟩
  have h := congrArg (restrict ℚ (by simp : ({2} : Set ℕ) ⊆ {1, 2} \ {1}))
    (restrict_sdiff_restrictProjector (by simp) hT)
  rwa [restrict_restrict, map_zero] at h

/-- Over `ℚ`, the localization equivalence retaining the order `1` of `{1, 2}` sends `q` and
`q ^ 2` to the retained `q` and `q ^ 2`. -/
example (hT : ∀ m ∈ ({1} : Set ℕ), ∀ n ∈ ({1, 2} : Set ℕ) \ {1},
      IsCoprime (cyclotomic m ℚ) (cyclotomic n ℚ)) :
    restrictLocalizationEquiv (by simp) hT (algebraMap _ _ (fromPoly ℚ {1, 2} X)) =
        fromPoly ℚ {1} X ∧
      restrictLocalizationEquiv (by simp) hT (algebraMap _ _ (fromPoly ℚ {1, 2} (X ^ 2))) =
        fromPoly ℚ {1} (X ^ 2) :=
  ⟨by rw [restrictLocalizationEquiv_algebraMap, restrict_fromPoly],
    by rw [restrictLocalizationEquiv_algebraMap, restrict_fromPoly]⟩

/-- Retaining all orders, the localization equivalence sends `1 - q` to `1 - q`. -/
example {R : Type*} [CommRing R] (S : Set ℕ) :
    restrictLocalizationEquiv (R := R) (subset_refl S) (by simp)
      (algebraMap _ _ (fromPoly R S (1 - X))) = fromPoly R S (1 - X) := by
  rw [restrictLocalizationEquiv_algebraMap, restrict_fromPoly]

/-- Over `ℤ`, no ring map from the completion at the orders `{1, 2}` localized away from `Φ₂` to
the completion at the order `1` keeps `Φ₂`. -/
example (f : Localization.Away (fromPoly ℤ {1, 2} (cyclotomic 2 ℤ)) →+* CycloCompletion ℤ {1}) :
    f (algebraMap _ _ (fromPoly ℤ {1, 2} (cyclotomic 2 ℤ))) ≠ fromPoly ℤ {1} (cyclotomic 2 ℤ) :=
  apply_algebraMap_fromPoly_ne (L := Localization.Away (fromPoly ℤ {1, 2} (cyclotomic 2 ℤ)))
    (Set.mem_singleton 1) not_isCoprime_cyclotomic_one_two f

end TauCeti.Examples
