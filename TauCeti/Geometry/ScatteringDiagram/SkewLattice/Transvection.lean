/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Transvection.Basic
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.Basic

/-!
# Transvections of a skew lattice datum

For a skew lattice datum `(N, N_uf, N°, {-, -})`, a mutable vector `v ∈ N_uf` and an integer `c`
with `c v ∈ N°`, the map `x ↦ x + {x, c v} v` is an automorphism of the datum
(`TauCeti.SkewLatticeDatum.transvection`). It is built on Mathlib's `LinearEquiv.transvection`,
with the integral functional `{-, c v}` given by `TauCeti.SkewLatticeDatum.integralFlip`.
-/

public section

noncomputable section

namespace TauCeti.SkewLatticeDatum

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  (d : SkewLatticeDatum N) (v : d.unfrozen) (c : ℤ) (hc : c • (v : N) ∈ d.dualSublattice)

/-- The vector `c • v` as an element of `N_uf ∩ N°`. -/
private def smulUnfrozenInf : ↥(d.unfrozen ⊓ d.dualSublattice) :=
  ⟨c • (v : N), d.unfrozen.smul_mem c v.property, hc⟩

private theorem integralFlip_smulUnfrozenInf_apply_self :
    d.integralFlip (smulUnfrozenInf d v c hc) v = 0 :=
  Int.cast_injective (α := ℚ) (by simp [smulUnfrozenInf])

/-- For `x ∈ N°`, the vector `{x, c v} v` lies in `N°`: it is the integer `{x, v}` times
`c v ∈ N°`. -/
private theorem integralFlip_smulUnfrozenInf_smul_mem {x : N} (hx : x ∈ d.dualSublattice) :
    d.integralFlip (smulUnfrozenInf d v c hc) x • (v : N) ∈ d.dualSublattice := by
  have h : d.integralFlip (smulUnfrozenInf d v c hc) x = (d.form x v).num * c := by
    apply Int.cast_injective (α := ℚ)
    rw [intCast_integralFlip_apply, Int.cast_mul,
      Rat.intCast_num_of_den_eq_one (d.form_dualSublattice_unfrozen_den_eq_one hx v.property)]
    simp [smulUnfrozenInf, zsmul_eq_mul, mul_comm]
  rw [h, mul_smul]
  exact d.dualSublattice.smul_mem _ hc

/-- The *transvection* `x ↦ x + {x, c v} v` of a skew lattice datum, for `v ∈ N_uf` and an
integer `c` with `c v ∈ N°`. It preserves `N_uf`, `N°` and the skew form. -/
def transvection : d.Equiv d where
  toLinearEquiv := LinearEquiv.transvection (integralFlip_smulUnfrozenInf_apply_self d v c hc)
  map_unfrozen_iff x := by
    rw [LinearEquiv.transvection.apply]
    exact d.unfrozen.add_mem_iff_left (d.unfrozen.smul_mem _ v.property)
  map_dualSublattice_iff x := by
    rw [LinearEquiv.transvection.apply]
    refine ⟨fun h ↦ ?_, fun h ↦ add_mem h (integralFlip_smulUnfrozenInf_smul_mem d v c hc h)⟩
    have hfx : d.integralFlip (smulUnfrozenInf d v c hc)
        (x + d.integralFlip (smulUnfrozenInf d v c hc) x • (v : N)) =
          d.integralFlip (smulUnfrozenInf d v c hc) x := by
      simp [integralFlip_smulUnfrozenInf_apply_self]
    have hm := integralFlip_smulUnfrozenInf_smul_mem d v c hc h
    rw [hfx] at hm
    simpa using sub_mem h hm
  map_form x y := by
    rw [LinearEquiv.transvection.apply, LinearEquiv.transvection.apply]
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul,
      intCast_integralFlip_apply, smulUnfrozenInf, form_self, mul_zero, add_zero]
    rw [d.form_skew (v : N) y]
    ring

/-- Evaluation of a transvection: `x ↦ x + {x, c v} v`. -/
theorem transvection_apply (x : N) :
    d.transvection v c hc x = x + d.integralFlip ⟨c • (v : N), d.unfrozen.smul_mem c v.property,
      hc⟩ x • (v : N) := by
  rw [← Equiv.toLinearEquiv_apply]
  exact LinearEquiv.transvection.apply (integralFlip_smulUnfrozenInf_apply_self d v c hc) x

/-- Evaluation of a transvection through the skew form: `x ↦ x + a v` for any integer `a` equal
to `c {x, v}`. -/
theorem transvection_apply_of_intCast_eq (x : N) {a : ℤ} (ha : (a : ℚ) = c * d.form x v) :
    d.transvection v c hc x = x + a • (v : N) := by
  rw [transvection_apply]
  congr 2
  apply Int.cast_injective (α := ℚ)
  simp [ha, zsmul_eq_mul]

/-- A transvection fixes the vector defining it. -/
@[simp]
theorem transvection_apply_self : d.transvection v c hc v = v := by
  rw [transvection_apply, add_eq_left]
  exact smul_eq_zero_of_left (integralFlip_smulUnfrozenInf_apply_self d v c hc) _

end TauCeti.SkewLatticeDatum
