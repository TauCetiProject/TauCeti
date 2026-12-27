/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Energy.Basic

/-!
# The energy of a function on the Sierpiński gasket

The energy of a function `f` on the plane is the supremum `E(f) = ⨆ₘ E_m(f)` of its renormalised
level energies, with values in `[0, ∞]`. The level energies of a function increase with the level
(Kigami, Corollary 6.14: the renormalisation factor `5/3` makes the least energy of an extension
one level up equal to the energy one level down), so `E(f)` is also their limit. The functions of
finite energy form the domain of the energy form of the gasket, and the resistance between two
points is defined from `E` as the reciprocal of the least energy of a function taking the values
`1` and `0` at them.

This file proves the properties of the energy that come from those of each level energy:
it is the least upper bound of the level energies (`ofReal_energy_le_energyLimit`,
`energyLimit_le_iff`), it depends only on the values on the vertex set `V_*`
(`energyLimit_congr`), it is quadratic and blind to constants (`energyLimit_smul`,
`energyLimit_add_const`, `energyLimit_neg`, `energyLimit_const_sub`), and it vanishes exactly on
the functions that are constant on `V_*` (`energyLimit_eq_zero_iff`). It is infinite when the
level energies tend to infinity (`energyLimit_eq_top_of_tendsto`).

## Main definitions

* `TauCeti.SierpinskiGasket.energyLimit`: the energy `E(f) = ⨆ₘ E_m(f)` in `[0, ∞]`.

## Main results

* `TauCeti.SierpinskiGasket.energyLimit_eq_zero_iff`: `E(f) = 0` exactly when `f` is constant on
  `V_*`.
* `TauCeti.SierpinskiGasket.energyLimit_smul`: `E(c • f) = c ^ 2 E(f)`.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Corollary 6.14 and §7.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eqs. (5)–(6).
-/

public section

noncomputable section

open Filter
open scoped ENNReal

namespace TauCeti.SierpinskiGasket

/-- The energy `E(f)` of a function `f` on the plane: the supremum over all levels `m` of the
renormalised level energies `E_m(f)`, with values in `[0, ∞]`. -/
def energyLimit (f : Plane → ℝ) : ℝ≥0∞ :=
  ⨆ m, ENNReal.ofReal (energy m f)

/-- The defining formula of the energy. -/
theorem energyLimit_def (f : Plane → ℝ) :
    energyLimit f = ⨆ m, ENNReal.ofReal (energy m f) := (rfl)

/-- Every level energy is at most the energy. -/
theorem ofReal_energy_le_energyLimit (m : ℕ) (f : Plane → ℝ) :
    ENNReal.ofReal (energy m f) ≤ energyLimit f :=
  le_iSup (fun m ↦ ENNReal.ofReal (energy m f)) m

/-- The energy is at most `c` exactly when every level energy is. -/
theorem energyLimit_le_iff {f : Plane → ℝ} {c : ℝ≥0∞} :
    energyLimit f ≤ c ↔ ∀ m, ENNReal.ofReal (energy m f) ≤ c :=
  iSup_le_iff

/-- For a function of finite energy, every level energy is at most the energy, as real
numbers. -/
theorem energy_le_toReal_energyLimit {f : Plane → ℝ} (hf : energyLimit f ≠ ⊤) (m : ℕ) :
    energy m f ≤ (energyLimit f).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hf).1 (ofReal_energy_le_energyLimit m f)

/-- A function whose level energies tend to infinity has infinite energy. -/
theorem energyLimit_eq_top_of_tendsto {f : Plane → ℝ}
    (hf : Tendsto (fun m ↦ energy m f) atTop atTop) : energyLimit f = ⊤ :=
  top_le_iff.1 <| le_of_tendsto' (ENNReal.tendsto_ofReal_atTop.comp hf)
    (ofReal_energy_le_energyLimit · f)

/-- The energy depends only on the values on the vertex set `V_*`. -/
theorem energyLimit_congr {f g : Plane → ℝ} (h : Set.EqOn f g vertexSet) :
    energyLimit f = energyLimit g := by
  simp only [energyLimit_def]
  congr 1
  exact funext fun m ↦ congrArg _ (energy_congr (h.mono (vertices_subset_vertexSet m)))

/-- A constant function has zero energy. -/
@[simp]
theorem energyLimit_const (c : ℝ) : energyLimit (fun _ ↦ c) = 0 := by
  simp [energyLimit_def]

/-- The zero function has zero energy. -/
@[simp]
theorem energyLimit_zero : energyLimit 0 = 0 :=
  energyLimit_const 0

/-- The energy sees only differences: adding a constant does not change it. -/
@[simp]
theorem energyLimit_add_const (f : Plane → ℝ) (c : ℝ) :
    energyLimit (fun x ↦ f x + c) = energyLimit f := by
  simp [energyLimit_def]

/-- The energy is quadratic: scaling `f` by `c` scales its energy by `c ^ 2`. -/
@[simp]
theorem energyLimit_smul (c : ℝ) (f : Plane → ℝ) :
    energyLimit (c • f) = ENNReal.ofReal (c ^ 2) * energyLimit f := by
  simp only [energyLimit_def, energy_smul, ENNReal.mul_iSup,
    ENNReal.ofReal_mul (sq_nonneg c)]

/-- The energy of `-f` is the energy of `f`. -/
@[simp]
theorem energyLimit_neg (f : Plane → ℝ) : energyLimit (-f) = energyLimit f := by
  rw [← neg_one_smul ℝ f, energyLimit_smul]
  simp

/-- The energy of `c - f` is the energy of `f`. -/
@[simp]
theorem energyLimit_const_sub (c : ℝ) (f : Plane → ℝ) :
    energyLimit (fun x ↦ c - f x) = energyLimit f := by
  rw [← energyLimit_neg f, ← energyLimit_add_const (-f) c]
  congr 1
  exact funext fun x ↦ (neg_add_eq_sub (f x) c).symm

/-- The energy of `f` vanishes exactly when `f` is constant on the vertex set `V_*`. -/
theorem energyLimit_eq_zero_iff {f : Plane → ℝ} :
    energyLimit f = 0 ↔ ∀ x ∈ vertexSet, ∀ y ∈ vertexSet, f x = f y := by
  simp only [energyLimit_def, ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero]
  refine ⟨fun h x hx y hy ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨k, hk⟩ := mem_vertexSet.1 hx
    obtain ⟨l, hl⟩ := mem_vertexSet.1 hy
    refine energy_eq_zero_iff.1 ((h (max k l)).antisymm (energy_nonneg _ _)) x ?_ y ?_
    · exact monotone_vertices (le_max_left k l) hk
    · exact monotone_vertices (le_max_right k l) hl
  · exact (energy_eq_zero_iff.2 fun x hx y hy ↦
      h x (vertices_subset_vertexSet m hx) y (vertices_subset_vertexSet m hy)).le

end TauCeti.SierpinskiGasket
