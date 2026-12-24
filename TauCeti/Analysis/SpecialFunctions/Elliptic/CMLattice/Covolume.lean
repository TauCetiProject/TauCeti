/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Covolume

/-!
# A CM lattice for the order of discriminant `-d` and its covolume

For `d ≡ 3 (mod 4)` and `ω = (1 + √-d) / 2`, there is a CM lattice `(L, t, a₁)` whose lattice is
`Ω₀ (ℤ + ℤ ω)` for some `Ω₀ ≠ 0`; its covolume is `‖Ω₀‖² √d / 2`. Here `ℤ + ℤ ω` is the order of
discriminant `-d` of `ℚ(√-d)`, which is the maximal order when `d` is squarefree. The period `Ω₀`
is the third ingredient of the Taylor scale `TauCeti.OneSidedBound.Parameters.cmTaylorScale`, next
to the vacuum scalar and the Chowla–Selberg unit.

## Main results

* `PeriodPair.exists_isCMLattice_mem_lattice_iff`.

## References

The CM lattice `New.Parameters.cmCurve` and its period `New.Parameters.cmPeriod` in
`src/New/Derivatives/Vacuum/TightFrames.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). Here the lattice is obtained from main's
`PeriodPair.exists_isCMLattice_smul` applied to the period pair of `ω`.
-/

public section

open Complex TauCeti

namespace PeriodPair

variable {d : ℕ}

/-- **CM lattices with lattice `Ω₀ (ℤ + ℤ ω)`** exist for every `d ≡ 3 mod 4`: there are a CM
lattice `(L, t, a₁)` for `ω = (1 + √-d) / 2` and a nonzero `Ω₀` with `L.lattice = Ω₀ (ℤ + ℤ ω)`;
its covolume is `‖Ω₀‖² √d / 2`. The ring `ℤ + ℤ ω` is the order of discriminant `-d` of `ℚ(√-d)`,
the ring of integers when `d` is squarefree. -/
theorem exists_isCMLattice_mem_lattice_iff (hd : d % 4 = 3) :
    ∃ (L : PeriodPair) (t a₁ Ω₀ : ℂ), L.IsCMLattice d t a₁ ∧ Ω₀ ≠ 0 ∧
      (∀ z, z ∈ L.lattice ↔ ∃ m n : ℤ, z = (m + n * cmOmega d) * Ω₀) ∧
      ZLattice.covolume L.lattice = ‖Ω₀‖ ^ 2 * (√(d : ℝ) / 2) := by
  have him : 0 < (cmOmega d).im := by
    rw [im_cmOmega]
    exact div_pos (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))) two_pos
  set τ : UpperHalfPlane := ⟨cmOmega d, him⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, d + 1 = 4 * k := ⟨(d + 1) / 4, by omega⟩
  have hsq : cmOmega d * cmOmega d = cmOmega d - k := by
    rw [← sq, cmOmega_sq]
    have : ((d : ℂ) + 1) = 4 * k := by exact_mod_cast hk
    rw [this]
    ring
  obtain ⟨c, t, a₁, h⟩ := τ.periodPair.exists_isCMLattice_smul (d := d) fun l hl ↦ by
    obtain ⟨m, n, rfl⟩ := mem_lattice.mp hl
    refine mem_lattice.mpr ⟨m + n, -(m * k), ?_⟩
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, τ]
    push_cast
    linear_combination (-(m : ℂ)) * hsq
  refine ⟨_, t, a₁, c, h, c.ne_zero, fun z ↦ ?_, ?_⟩
  · rw [lattice_smul, Submodule.mem_map]
    constructor
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨m, n, rfl⟩ := mem_lattice.mp hl
      refine ⟨n, m, ?_⟩
      simp [τ]
      ring
    · rintro ⟨m, n, rfl⟩
      refine ⟨m + n * cmOmega d, mem_lattice.mpr ⟨n, m, ?_⟩, ?_⟩
      · simp [τ]
        ring
      · simp
        ring
  · rw [covolume_lattice_smul, UpperHalfPlane.covolume_lattice_periodPair]
    simp [τ]

end PeriodPair
