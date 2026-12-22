/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Growth
import Mathlib.NumberTheory.NumberField.House
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates

/-!
# The first minimum of a definite space

Let `V` be a hermitian space over a CM field `E` with an adelic frame whose signs are all equal,
for instance `(1, …, 1)`. Its truncated first minimum is one
(`TauCeti.FramedHermitianSpace.firstMinimum_eq_one_of_forall_eq`). For a nonzero lattice vector
`y`, the Hermitian norm `y* J y` is a nonzero algebraic integer, so some conjugate has absolute
value at least one. At the corresponding infinite place it is bounded by the squared length of
the archimedean coordinates of `y`, so `y` has length at least one.

In particular the standard space has first minimum one
(`TauCeti.FramedHermitianSpace.firstMinimum_standard`), and the height of a definite space is
constant equal to one (`TauCeti.FramedHermitianSpace.height_eq_one_of_definite`). So a function on
the adelic unitary group of a definite space decays rapidly exactly when it is bounded
(`TauCeti.FramedHermitianSpace.hasRapidDecay_iff_of_definite`).

This is `New.Space.one_le_firstMinimum` in `src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean`
of [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean)
at `bc0e48a9c6` (Apache 2.0, descended from lsernau/grh-lean).
-/

public section

open Matrix NumberField

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- **The first minimum of a definite space.** A space whose signs are all equal, positive or
negative definite at every infinite place, has truncated first minimum one: the Hermitian norm of
a nonzero lattice vector is a nonzero algebraic integer, so it has a conjugate of absolute value at
least one. -/
theorem firstMinimum_eq_one_of_forall_eq {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {u : ℤˣ}
    (hs : ∀ i, s i = u) : V.firstMinimum = 1 := by
  refine (firstMinimum_eq_one_iff _).2 fun y hy hy₀ ↦ ?_
  have hlen := V.vectorLength_pos hy₀
  have ha₀ : star y ⬝ᵥ V.gram *ᵥ y ≠ 0 := by
    intro ha
    -- The trace of `y* J y` is `2 u ‖y‖²`.
    have h := V.trace_gram_eq_two_mul_inner_archCoords_sign y y
    have hsign : PiLp.sign (𝕜 := ℝ) (s ∘ Prod.fst) (V.archCoords y) =
        ((u : ℤ) : ℝ) • V.archCoords y := by
      ext i
      simp [hs, Units.smul_def]
    rw [ha, map_zero, Rat.cast_zero, hsign, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← vectorLength_def] at h
    have hu : ((u : ℤ) : ℝ) ≠ 0 := by simp
    exact mul_ne_zero two_ne_zero (mul_ne_zero hu (pow_pos hlen 2).ne') h.symm
  obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm
    (α := ⟨_, V.isIntegral_star_dotProduct_gram_mulVec hy hy⟩)
    (fun h ↦ ha₀ (congrArg Subtype.val h))
  -- The coercion of `⟨a, _⟩ : 𝓞 E` to `E` is `a` by definition.
  replace hσ : 1 ≤ ‖σ (star y ⬝ᵥ V.gram *ᵥ y)‖ := hσ
  have hw := V.infinitePlace_gram_le (InfinitePlace.mk σ) y y
  rw [InfinitePlace.apply] at hw
  have hloc := V.norm_archCoordsAt_le_vectorLength (InfinitePlace.mk σ) y
  have hloc₀ := norm_nonneg (V.archCoordsAt (InfinitePlace.mk σ) y)
  by_contra! h
  nlinarith [mul_le_mul hloc hloc hloc₀ hlen.le]

/-- A space of signs `(1, …, 1)` has truncated first minimum one. -/
@[simp]
theorem firstMinimum_eq_one_of_definite (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    V.firstMinimum = 1 :=
  V.firstMinimum_eq_one_of_forall_eq fun _ ↦ rfl

/-- The standard framed space has truncated first minimum one. -/
theorem firstMinimum_standard : (standard E ι).firstMinimum = 1 :=
  firstMinimum_eq_one_of_definite _

/-- The height of a definite space, one of signs `(1, …, 1)`, is constant equal to one. -/
@[simp]
theorem height_eq_one_of_definite (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (g : adelicUnitaryGroup E (1 : ι → ℤˣ)) : V.height g = 1 := by
  rw [height_def, firstMinimum_eq_one_of_definite, inv_one]

/-- On the adelic unitary group of a definite space, one of signs `(1, …, 1)`, a function decays
rapidly exactly when it is bounded, since the height is constant. -/
theorem hasRapidDecay_iff_of_definite {V : FramedHermitianSpace E (1 : ι → ℤˣ)} {W : Type*}
    [SeminormedAddCommGroup W] {F : adelicUnitaryGroup E (1 : ι → ℤˣ) → W} :
    V.HasRapidDecay F ↔ ∃ C : ℝ, ∀ g, ‖F g‖ ≤ C := by
  simp [hasRapidDecay_iff]

end TauCeti.FramedHermitianSpace
