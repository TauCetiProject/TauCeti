/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Morse.Perfect

/-!
# The moment Morse function on the sphere-quotient model of `CPⁿ`

Complex projective space has two models in Tau Ceti: the quotient `TauCeti.ComplexProjectiveSpace n`
of the unit sphere of `ℂⁿ⁺¹` by the circle, which carries the Fubini–Study form, and the
projectivization `ℙ ℂ (Fin (n + 1) → ℂ)`, which carries the moment function
`TauCeti.projectiveMomentFunction ℂ w`, `[z] ↦ (∑ⱼ wⱼ ‖zⱼ‖²) / ∑ⱼ ‖zⱼ‖²`. The homeomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` between them, sending the class of a
unit vector to the line it spans, is a smooth local diffeomorphism of the underlying real
manifolds (`TauCeti.ComplexProjectiveSpace.isLocalDiffeomorph_homeomorphProjectivization`). This
file pulls the Morse theory of the moment function back along it, so that it is available on the
model that carries the symplectic form.

The pulled-back function is `TauCeti.ComplexProjectiveSpace.momentFunction w`, which sends the class
of a unit vector `z` to `∑ⱼ wⱼ ‖zⱼ‖²` (`TauCeti.ComplexProjectiveSpace.momentFunction_mk`). For
pairwise distinct weights `w` it is a Morse function
(`TauCeti.ComplexProjectiveSpace.isMorse_momentFunction`) whose critical points are exactly the
`n + 1` classes `[eₖ]` of the unit coordinate vectors
(`TauCeti.ComplexProjectiveSpace.criticalPoints_momentFunction`,
`TauCeti.ComplexProjectiveSpace.totalCriticalCount_momentFunction`). Its Morse index at a critical
point is that of the moment function of the projectivization at the corresponding line
(`TauCeti.ComplexProjectiveSpace.manifoldMorseIndex_momentFunction`), twice the number of weights
below `w k` at `[eₖ]`
(`TauCeti.ComplexProjectiveSpace.manifoldMorseIndex_momentFunction_mk_single`), so it has one
critical point of each even index `0, 2, …, 2n` and none of odd index
(`TauCeti.ComplexProjectiveSpace.criticalCount_momentFunction_eq_ite`). These indices are
all even, so the function is a perfect Morse function for every division ring of coefficients
(`TauCeti.ComplexProjectiveSpace.isPerfectMorse_momentFunction`), and the Betti numbers of `CPⁿ`
with coefficients in any division ring add up to its number `n + 1` of critical points
(`TauCeti.ComplexProjectiveSpace.sum_bettiNumber`).

## Main definitions

* `TauCeti.ComplexProjectiveSpace.momentFunction`: the moment function with weights `w` on the
  sphere-quotient model of `CPⁿ`.

## Main results

* `TauCeti.ComplexProjectiveSpace.isMorse_momentFunction`: for distinct weights it is a Morse
  function.
* `TauCeti.ComplexProjectiveSpace.criticalPoints_momentFunction`: its critical points are the
  classes `[eₖ]`.
* `TauCeti.ComplexProjectiveSpace.criticalCount_momentFunction_eq_ite`: it has one critical point
  of each even index up to `2n`, and none of any other index.
* `TauCeti.ComplexProjectiveSpace.isPerfectMorse_momentFunction`: it is a perfect Morse function.
* `TauCeti.ComplexProjectiveSpace.sum_bettiNumber`: the Betti numbers of `CPⁿ` add up to `n + 1`.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, §4 (the example of `ℂℙⁿ`).
-/

public section

open Function Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} {w : Fin (n + 1) → ℝ}

/-- The **moment function** with weights `w` on complex projective space `CPⁿ`, in its
sphere-quotient model: the moment function `TauCeti.projectiveMomentFunction ℂ w` of the
projectivization, read through `homeomorphProjectivization`. It sends the class of a unit vector `z`
to `∑ j, w j * ‖z j‖ ^ 2` (`TauCeti.ComplexProjectiveSpace.momentFunction_mk`). -/
noncomputable def momentFunction (w : Fin (n + 1) → ℝ) : ComplexProjectiveSpace n → ℝ :=
  projectiveMomentFunction ℂ w ∘ homeomorphProjectivization n

theorem momentFunction_def (w : Fin (n + 1) → ℝ) :
    momentFunction w = projectiveMomentFunction ℂ w ∘ homeomorphProjectivization n :=
  (rfl)

/-- The moment function sends the class of a unit vector `z` to `∑ j, w j * ‖z j‖ ^ 2`. -/
@[simp]
theorem momentFunction_mk (w : Fin (n + 1) → ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    momentFunction w (mk n z) = ∑ j, w j * ‖(z : EuclideanSpace ℂ (Fin (n + 1))) j‖ ^ 2 := by
  have hz : ∑ j, ‖(z : EuclideanSpace ℂ (Fin (n + 1))) j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere z, one_pow]
  rw [momentFunction_def, comp_apply, homeomorphProjectivization_mk, projectiveMomentFunction_mk]
  simp [hz]

/-- The moment function on `CPⁿ` is smooth. -/
theorem contMDiff_momentFunction (w : Fin (n + 1) → ℝ) {r : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) r (momentFunction w) :=
  (contMDiff_projectiveMomentFunction w).comp
    (isLocalDiffeomorph_homeomorphProjectivization n r).contMDiff

/-- **The moment function on `CPⁿ` is a Morse function** for pairwise distinct weights. -/
theorem isMorse_momentFunction (hw : Injective w) :
    IsMorse 𝓘(ℝ, Fin n → ℂ) (momentFunction w) :=
  (isMorse_projectiveMomentFunction hw).comp_isLocalDiffeomorph
    (isLocalDiffeomorph_homeomorphProjectivization n ∞)

/-- A point of `CPⁿ` is a critical point of the moment function exactly when the corresponding line
is a critical point of the moment function of the projectivization. -/
theorem criticalPoints_momentFunction_eq_preimage (w : Fin (n + 1) → ℝ) :
    criticalPoints 𝓘(ℝ, Fin n → ℂ) (momentFunction w) =
      homeomorphProjectivization n ⁻¹' criticalPoints 𝓘(ℝ, Fin n → ℂ)
        (projectiveMomentFunction ℂ w) :=
  (isLocalDiffeomorph_homeomorphProjectivization n ∞).criticalPoints_comp (by simp)

/-- **The critical points of the moment function on `CPⁿ`.** For pairwise distinct weights, they
are exactly the `n + 1` classes `[eₖ]` of the unit coordinate vectors. -/
theorem criticalPoints_momentFunction (hw : Injective w) :
    criticalPoints 𝓘(ℝ, Fin n → ℂ) (momentFunction w) =
      range fun k : Fin (n + 1) ↦ mk n ⟨EuclideanSpace.single k 1, by simp⟩ := by
  rw [criticalPoints_momentFunction_eq_preimage, criticalPoints_projectiveMomentFunction hw]
  ext x
  simp only [mem_preimage, mem_range]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, (homeomorphProjectivization n).injective ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · simp [homeomorphProjectivization_mk, hk]
  · simp [← hk, homeomorphProjectivization_mk]

/-- For pairwise distinct weights, the moment function on `CPⁿ` has exactly `n + 1` critical
points. -/
theorem totalCriticalCount_momentFunction (hw : Injective w) :
    totalCriticalCount 𝓘(ℝ, Fin n → ℂ) (momentFunction w) = n + 1 := by
  rw [totalCriticalCount_def, criticalPoints_momentFunction_eq_preimage,
    encard_preimage_of_bijective (homeomorphProjectivization n).bijective,
    ← totalCriticalCount_def, totalCriticalCount_projectiveMomentFunction hw]

/-- **The Morse indices of the moment function on `CPⁿ`.** At a critical point `x`, the Morse
index of the moment function on `CPⁿ` is that of the moment function of the projectivization at
the corresponding line. -/
theorem manifoldMorseIndex_momentFunction {x : ComplexProjectiveSpace n}
    (hx : x ∈ criticalPoints 𝓘(ℝ, Fin n → ℂ) (momentFunction w)) :
    manifoldMorseIndex 𝓘(ℝ, Fin n → ℂ) (momentFunction w) x =
      manifoldMorseIndex 𝓘(ℝ, Fin n → ℂ) (projectiveMomentFunction ℂ w)
        (homeomorphProjectivization n x) := by
  rw [criticalPoints_momentFunction_eq_preimage] at hx
  exact (isLocalDiffeomorph_homeomorphProjectivization n ∞ x).manifoldMorseIndex_comp (by simp)
    (contMDiff_projectiveMomentFunction w).contMDiffAt hx

/-- **The critical counts of the moment function on `CPⁿ`** are those of the moment function of the
projectivization: the homeomorphism between the two models matches their critical points and
preserves the Morse index. -/
theorem criticalCount_momentFunction (w : Fin (n + 1) → ℝ) (j : ℕ) :
    criticalCount 𝓘(ℝ, Fin n → ℂ) (momentFunction w) j =
      criticalCount 𝓘(ℝ, Fin n → ℂ) (projectiveMomentFunction ℂ w) j := by
  have hset : {x ∈ criticalPoints 𝓘(ℝ, Fin n → ℂ) (momentFunction w) |
      manifoldMorseIndex 𝓘(ℝ, Fin n → ℂ) (momentFunction w) x = j} =
      homeomorphProjectivization n ⁻¹' {y ∈ criticalPoints 𝓘(ℝ, Fin n → ℂ)
        (projectiveMomentFunction ℂ w) |
          manifoldMorseIndex 𝓘(ℝ, Fin n → ℂ) (projectiveMomentFunction ℂ w) y = j} := by
    ext x
    refine ⟨fun ⟨hx, hj⟩ ↦ ⟨?_, ?_⟩, fun ⟨hx, hj⟩ ↦ ⟨?_, ?_⟩⟩
    · rwa [criticalPoints_momentFunction_eq_preimage] at hx
    · rwa [← manifoldMorseIndex_momentFunction hx]
    · rwa [criticalPoints_momentFunction_eq_preimage]
    · rwa [manifoldMorseIndex_momentFunction (by rwa [criticalPoints_momentFunction_eq_preimage])]
  rw [criticalCount_def, criticalCount_def, hset,
    encard_preimage_of_bijective (homeomorphProjectivization n).bijective]

/-- **The critical counts of the moment function on `CPⁿ`.** For pairwise distinct weights, the
moment function on `CPⁿ` has one critical point of each even index `0, 2, …, 2n` and none of any
other index. -/
theorem criticalCount_momentFunction_eq_ite (hw : Injective w) (j : ℕ) :
    criticalCount 𝓘(ℝ, Fin n → ℂ) (momentFunction w) j = if Even j ∧ j ≤ 2 * n then 1 else 0 := by
  rw [criticalCount_momentFunction]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · have h := criticalCount_projectiveMomentFunction_mul (𝕜 := ℂ) hw m
    rw [Complex.finrank_real_complex] at h
    rw [h]
    simp
  · rw [criticalCount_projectiveMomentFunction_eq_zero hw fun i _ ↦ by
      rw [Complex.finrank_real_complex]
      omega]
    simp

/-- **The Morse index of the moment function on `CPⁿ` at `[eₖ]`** is twice the number of weights
below `w k`. -/
theorem manifoldMorseIndex_momentFunction_mk_single (w : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    manifoldMorseIndex 𝓘(ℝ, Fin n → ℂ) (momentFunction w)
      (mk n ⟨EuclideanSpace.single k 1, by simp⟩) = 2 * {i | w i < w k}.ncard := by
  have h : homeomorphProjectivization n (mk n ⟨EuclideanSpace.single k 1, by simp⟩) =
      Projectivization.mk ℂ (Pi.single k 1) (by simp) := by
    simp [homeomorphProjectivization_mk]
  rw [manifoldMorseIndex_momentFunction (by
      rw [criticalPoints_momentFunction_eq_preimage, mem_preimage, h]
      exact mk_single_mem_criticalPoints_projectiveMomentFunction w k), h,
    manifoldMorseIndex_projectiveMomentFunction, Complex.finrank_real_complex]

/-- **The moment function on `CPⁿ` is perfect.** For pairwise distinct weights, the moment function
on `CPⁿ` is a perfect Morse function for every division ring of coefficients: its Morse indices are
all even. -/
theorem isPerfectMorse_momentFunction (hw : Injective w) (k : Type) [DivisionRing k] :
    IsPerfectMorse 𝓘(ℝ, Fin n → ℂ) k (momentFunction w) := by
  refine (isMorse_momentFunction hw).isPerfectMorse_of_forall_ne_add_one fun x hx y hy ↦ ?_
  rw [manifoldMorseIndex_momentFunction hx, manifoldMorseIndex_momentFunction hy]
  rw [criticalPoints_momentFunction_eq_preimage] at hx hy
  exact manifoldMorseIndex_projectiveMomentFunction_complex_ne_add_one hw _ hx _ hy

variable (n) in
/-- **The total Betti number of `CPⁿ`.** With coefficients in any division ring, the Betti numbers
of complex projective space `CPⁿ`, of real dimension `2n`, add up to `n + 1`. -/
theorem sum_bettiNumber (k : Type) [DivisionRing k] :
    ∑ j ∈ Finset.range (2 * n + 1), bettiNumber k (ComplexProjectiveSpace n) j = n + 1 := by
  have hw : Injective fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ) :=
    Nat.cast_injective.comp Fin.val_injective
  have h := (isPerfectMorse_momentFunction hw k).sum_bettiNumber_eq_totalCriticalCount
  rw [totalCriticalCount_momentFunction hw, Module.finrank_pi_fintype] at h
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm n 2] at h
  exact_mod_cast h

end TauCeti.ComplexProjectiveSpace
