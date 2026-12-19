/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Algebra.Module.ZLattice.Complex
import TauCeti.Analysis.Complex.Basic

/-!
# The covolume of a period lattice

The covolume of the lattice of a period pair `(ω₁, ω₂)`, for the Lebesgue measure of `ℂ`, is the
area `|Im (conj ω₁ * ω₂)|` of the parallelogram spanned by `ω₁` and `ω₂`
(`PeriodPair.covolume_lattice`, in `TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair`).
For a positively oriented pair, `0 < Im (ω₂ / ω₁)`, it is the signed area `Im (conj ω₁ * ω₂)`
itself (`PeriodPair.covolume_lattice_of_im_div_pos`).
Rescaling the period pair by `c` multiplies it by `‖c‖ ^ 2`
(`PeriodPair.covolume_lattice_smul`), and the lattice `ℤ τ + ℤ` has covolume `Im τ`
(`UpperHalfPlane.covolume_lattice_periodPair`).
-/

public section

open scoped ComplexConjugate Pointwise UpperHalfPlane

namespace PeriodPair

variable (L : PeriodPair)

/-- Rescaling a period pair by `c` multiplies the covolume of its lattice by `‖c‖ ^ 2`. -/
@[simp]
theorem covolume_lattice_smul (c : ℂˣ) :
    ZLattice.covolume (c • L).lattice = ‖(c : ℂ)‖ ^ 2 * ZLattice.covolume L.lattice := by
  have : NeZero (c : ℂ) := ⟨c.ne_zero⟩
  have h : (c • L).lattice = (c : ℂ) • L.lattice := by
    rw [lattice_smul, Submodule.pointwise_smul_def]
    rfl
  rw [← ZLattice.covolume_complex_smul]
  -- The covolumes of the two sides are those of the submodules identified by `h`; the instance
  -- arguments of `ZLattice.covolume` are propositions.
  congr 1

/-- For a positively oriented period pair, `0 < Im (ω₂ / ω₁)`, the covolume of its lattice is the
signed area `Im (conj ω₁ * ω₂)` of the parallelogram spanned by `ω₁` and `ω₂`. Swapping `ω₁` and
`ω₂` keeps the lattice and negates the signed area, so the orientation hypothesis is needed. -/
theorem covolume_lattice_of_im_div_pos (h : 0 < (L.ω₂ / L.ω₁).im) :
    ZLattice.covolume L.lattice = (conj L.ω₁ * L.ω₂).im := by
  -- `Im (ω₂ / ω₁)` is the signed area divided by the positive real `‖ω₁‖²`.
  have him : (L.ω₂ / L.ω₁).im = (conj L.ω₁ * L.ω₂).im / Complex.normSq L.ω₁ := by
    simpa [mul_comm] using Complex.div_im_eq_im_mul_conj_div_normSq L.ω₂ L.ω₁
  rw [him, div_pos_iff_of_pos_right (Complex.normSq_pos.mpr L.ω₁_ne_zero)] at h
  rw [covolume_lattice, abs_of_pos h]

end PeriodPair

namespace UpperHalfPlane

/-- The lattice `ℤ τ + ℤ` has covolume `Im τ`. -/
@[simp]
theorem covolume_lattice_periodPair (τ : ℍ) :
    ZLattice.covolume τ.periodPair.lattice = τ.im := by
  rw [PeriodPair.covolume_lattice, periodPair_ω₁, periodPair_ω₂, mul_one, Complex.conj_im,
    coe_im, abs_neg, abs_of_pos τ.im_pos]

end UpperHalfPlane
