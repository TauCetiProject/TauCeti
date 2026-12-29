/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.PointVortex.Maximal
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Mirror-symmetric motions of point vortices

Reflecting the plane in the real axis reverses all circulations. So if the vortices can be paired
by a permutation `σ` such that partners have opposite circulations, a configuration in which
partners are mirror images of each other stays of this form along its motion.

The basic case is four vortices with circulations `π, π, -π, -π` at `z₁, z₂, conj z₁, conj z₂`: two
pairs, each symmetric about the real axis, which is the configuration of leapfrogging vortex pairs.
The system then reduces to the two equations

`zₖ' = (i / 2) (1 / conj (zₖ - z₃₋ₖ) - 1 / conj (zₖ - conj zₖ) - 1 / conj (zₖ - conj z₃₋ₖ))`

for `k = 1, 2`. In the statements below the indices `1` and `2` are the elements `0` and `1` of
`Fin 2`, exchanged by `Fin.rev`.

## Main results

* `TauCeti.PointVortex.IsSolutionOn.apply_perm_eq_conj`: mirror symmetry is preserved, for any
  number of vortices.
* `TauCeti.PointVortex.mirrorPairs` and `TauCeti.PointVortex.mirrorCirculation`: the four mirror
  symmetric vortices and their circulations. The exchange `j ↦ j + 2` of mirror images acts on them
  by `TauCeti.PointVortex.mirrorPairs_add_two`, `TauCeti.PointVortex.mirrorCirculation_add_two` and
  `TauCeti.PointVortex.velocity_mirrorPairs_add_two`.
* `TauCeti.PointVortex.isSolutionOn_mirrorPairs_iff`: the reduction to two equations.
* `TauCeti.PointVortex.IsSolutionOn.eq_mirrorPairs`: a solution with these circulations which is
  mirror symmetric at one time is mirror symmetric at all times.

## References

* Z. Hassainia, T. Hmidi and N. Masmoudi, *Rigorous derivation of the leapfrogging motion for
  planar Euler equations*, Invent. Math. 242 (2025), arXiv:2311.15765, equation (1.2).
-/

public section

noncomputable section

namespace TauCeti.PointVortex

open Complex Function Set
open scoped ComplexConjugate Real

/-! ### Preservation of mirror symmetry -/

/-- **Mirror symmetry is preserved.** Let `σ` permute the vortices so that `σ j` has the opposite
circulation of `j`. If at one time of an interval of existence `σ j` is the mirror image of `j` in
the real axis for every `j`, this holds at all times. -/
theorem IsSolutionOn.apply_perm_eq_conj {ι : Type*} [Fintype ι] {Γ : ι → ℝ} {z : ℝ → ι → ℂ}
    {s : Set ℝ} {t₀ t : ℝ} (h : IsSolutionOn Γ z s) (hs : s.OrdConnected) (σ : Equiv.Perm ι)
    (hσ : ∀ j, Γ (σ j) = -Γ j) (ht₀ : t₀ ∈ s) (hsymm : ∀ j, z t₀ (σ j) = conj (z t₀ j))
    (ht : t ∈ s) (j : ι) : z t (σ j) = conj (z t j) := by
  have hΓ : -Γ = Γ ∘ σ := funext fun j ↦ (hσ j).symm
  have hrefl : IsSolutionOn (Γ ∘ σ) (fun t j ↦ conj (z t j)) s := hΓ ▸ h.reflect
  have heq := (h.comp_equiv σ).eqOn hrefl hs ht₀ (funext hsymm) ht
  exact congrFun heq j

/-! ### Two mirror-symmetric pairs -/

/-- The four points `z₁, z₂, conj z₁, conj z₂`, for `z = (z₁, z₂)`. -/
def mirrorPairs (z : Fin 2 → ℂ) : Fin 4 → ℂ :=
  ![z 0, z 1, conj (z 0), conj (z 1)]

/-- The circulations `π, π, -π, -π`. -/
def mirrorCirculation : Fin 4 → ℝ :=
  ![π, π, -π, -π]

theorem mirrorPairs_def (z : Fin 2 → ℂ) :
    mirrorPairs z = ![z 0, z 1, conj (z 0), conj (z 1)] :=
  (rfl)

theorem mirrorCirculation_def : mirrorCirculation = ![π, π, -π, -π] :=
  (rfl)

/-- The first two of the four points are `z₁` and `z₂`. -/
@[simp]
theorem mirrorPairs_castAdd (z : Fin 2 → ℂ) (k : Fin 2) : mirrorPairs z (k.castAdd 2) = z k := by
  fin_cases k <;> simp [mirrorPairs]

/-- Exchanging mirror images, `j ↦ j + 2`, reverses the circulations. -/
theorem mirrorCirculation_add_two (j : Fin 4) :
    mirrorCirculation (j + 2) = -mirrorCirculation j := by
  fin_cases j <;> simp [mirrorCirculation]

/-- Exchanging mirror images, `j ↦ j + 2`, reflects the four points in the real axis. -/
theorem mirrorPairs_add_two (z : Fin 2 → ℂ) (j : Fin 4) :
    mirrorPairs z (j + 2) = conj (mirrorPairs z j) := by
  fin_cases j <;> simp [mirrorPairs]

/-- The four points `z₁, z₂, conj z₁, conj z₂` are distinct exactly when `z₁` and `z₂` are off
the real axis and are neither equal nor mirror images of each other. -/
theorem injective_mirrorPairs_iff {z : Fin 2 → ℂ} :
    Injective (mirrorPairs z) ↔
      (z 0).im ≠ 0 ∧ (z 1).im ≠ 0 ∧ z 0 ≠ z 1 ∧ z 0 ≠ conj (z 1) := by
  refine ⟨fun h ↦ ⟨fun h₀ ↦ ?_, fun h₁ ↦ ?_, fun h₂ ↦ ?_, fun h₃ ↦ ?_⟩, fun ⟨h₀, h₁, h₂, h₃⟩ ↦ ?_⟩
  · exact absurd (@h 2 0 (by simpa [mirrorPairs_def] using conj_eq_iff_im.2 h₀)) (by decide)
  · exact absurd (@h 3 1 (by simpa [mirrorPairs_def] using conj_eq_iff_im.2 h₁)) (by decide)
  · exact absurd (@h 0 1 (by simpa [mirrorPairs_def] using h₂)) (by decide)
  · exact absurd (@h 0 3 (by simpa [mirrorPairs_def] using h₃)) (by decide)
  · have h₀' : conj (z 0) ≠ z 0 := mt conj_eq_iff_im.1 h₀
    have h₁' : conj (z 1) ≠ z 1 := mt conj_eq_iff_im.1 h₁
    have h₂' : conj (z 0) ≠ conj (z 1) := (starRingEnd ℂ).injective.ne h₂
    have h₃' : conj (z 0) ≠ z 1 := fun h ↦ h₃ (by rw [← h, conj_conj])
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [mirrorPairs_def, h₂.symm, h₃.symm, h₀'.symm, h₁'.symm, h₂'.symm, h₃'.symm]

/-- The velocities of the vortices `z₁` and `z₂` of two mirror-symmetric pairs. -/
theorem velocity_mirrorPairs_castAdd (z : Fin 2 → ℂ) (k : Fin 2) :
    velocity mirrorCirculation (mirrorPairs z) (k.castAdd 2) =
      I / 2 * (1 / conj (z k - z k.rev) - 1 / conj (z k - conj (z k)) -
        1 / conj (z k - conj (z k.rev))) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : I / (2 * π) * π = I / 2 := by field_simp
  rw [← hI, mul_assoc, velocity_apply]
  congr 1
  fin_cases k <;> simp [Fin.sum_univ_four, mirrorPairs, mirrorCirculation] <;> ring

/-- The velocities of the mirror images are the mirror images of the velocities. -/
theorem velocity_mirrorPairs_add_two (z : Fin 2 → ℂ) (j : Fin 4) :
    velocity mirrorCirculation (mirrorPairs z) (j + 2) =
      conj (velocity mirrorCirculation (mirrorPairs z) j) := by
  have h := congrFun (velocity_comp_equiv mirrorCirculation (mirrorPairs z) (Equiv.addRight 2)) j
  have hΓ : mirrorCirculation ∘ Equiv.addRight 2 = -mirrorCirculation :=
    funext mirrorCirculation_add_two
  have hz : mirrorPairs z ∘ Equiv.addRight 2 = fun j ↦ conj (mirrorPairs z j) :=
    funext (mirrorPairs_add_two z)
  rw [hΓ, hz, velocity_neg_left, velocity_conj, Pi.neg_apply, neg_neg] at h
  exact h.symm

/-- **Two mirror-symmetric pairs.** The four vortices `z₁, z₂, conj z₁, conj z₂` with circulations
`π, π, -π, -π` solve the point-vortex system exactly when `z₁` and `z₂` stay off the real axis,
neither meet nor become mirror images of each other, and satisfy, for `k = 1, 2`,
`zₖ' = (i / 2) (1 / conj (zₖ - z₃₋ₖ) - 1 / conj (zₖ - conj zₖ) - 1 / conj (zₖ - conj z₃₋ₖ))`. -/
theorem isSolutionOn_mirrorPairs_iff {z : ℝ → Fin 2 → ℂ} {s : Set ℝ} :
    IsSolutionOn mirrorCirculation (fun t ↦ mirrorPairs (z t)) s ↔
      ∀ t ∈ s, ((z t 0).im ≠ 0 ∧ (z t 1).im ≠ 0 ∧ z t 0 ≠ z t 1 ∧ z t 0 ≠ conj (z t 1)) ∧
        ∀ k, HasDerivWithinAt (fun τ ↦ z τ k)
          (I / 2 * (1 / conj (z t k - z t k.rev) - 1 / conj (z t k - conj (z t k)) -
            1 / conj (z t k - conj (z t k.rev)))) s t := by
  simp only [← injective_mirrorPairs_iff, ← velocity_mirrorPairs_castAdd]
  refine ⟨fun h t ht ↦ ⟨h.injective t ht, fun k ↦ ?_⟩, fun h ↦ ⟨fun t ht ↦ (h t ht).1,
    fun t ht ↦ hasDerivWithinAt_pi.2 fun j ↦ ?_⟩⟩
  · simpa only [mirrorPairs_castAdd] using
      hasDerivWithinAt_pi.1 (h.hasDerivWithinAt t ht) (k.castAdd 2)
  · -- The derivatives of the last two components are the conjugates of those of the first two.
    have hfst (k : Fin 2) := (h t ht).2 k
    simp only [← mirrorPairs_castAdd (z _)] at hfst
    have hsnd (i : Fin 4) (hi : HasDerivWithinAt (fun τ ↦ mirrorPairs (z τ) i)
        (velocity mirrorCirculation (mirrorPairs (z t)) i) s t) :
        HasDerivWithinAt (fun τ ↦ mirrorPairs (z τ) (i + 2))
          (velocity mirrorCirculation (mirrorPairs (z t)) (i + 2)) s t := by
      simp only [mirrorPairs_add_two, velocity_mirrorPairs_add_two]
      simpa only [star_def] using hi.star
    have hj : ∀ j : Fin 4, ∃ k : Fin 2, j = k.castAdd 2 ∨ j = k.castAdd 2 + 2 := by decide
    obtain ⟨k, rfl | rfl⟩ := hj j
    exacts [hfst k, hsnd _ (hfst k)]

/-- **Mirror symmetry of two pairs is preserved.** If a solution with circulations `π, π, -π, -π` on
an interval has the form `z₁, z₂, conj z₁, conj z₂` at one time, it has this form at all times. -/
theorem IsSolutionOn.eq_mirrorPairs {z : ℝ → Fin 4 → ℂ} {s : Set ℝ} {t₀ t : ℝ}
    (h : IsSolutionOn mirrorCirculation z s) (hs : s.OrdConnected) (ht₀ : t₀ ∈ s)
    (h₂ : z t₀ 2 = conj (z t₀ 0)) (h₃ : z t₀ 3 = conj (z t₀ 1)) (ht : t ∈ s) :
    z t = mirrorPairs ![z t 0, z t 1] := by
  have hsymm := h.apply_perm_eq_conj hs (Equiv.addRight 2) mirrorCirculation_add_two ht₀
    (fun j ↦ by fin_cases j <;> simp [h₂, h₃]) ht
  ext j
  fin_cases j
  · simp [mirrorPairs]
  · simp [mirrorPairs]
  · simpa [mirrorPairs] using hsymm 0
  · simpa [mirrorPairs] using hsymm 1

end TauCeti.PointVortex
