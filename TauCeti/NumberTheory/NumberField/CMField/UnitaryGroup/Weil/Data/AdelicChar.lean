/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
import TauCeti.NumberTheory.NumberField.Global.Ideles.Determinant

/-!
# A scalar determined by its modulus and phase

For Weil data with splitting character `υ` and adelic character `χ_𝔸 = υ |·|^{−1/2}`, a complex
number `c` with `|c|² = |d|` at an idele class `d`, and `c conj m > 0` for some `m` with
`m υ(d) ≥ 0`, is `χ_𝔸(d)⁻¹`. The adelic character is trivial at the determinant
`(det a, det a)` of a rational matrix `a`, a principal idele.

## Main results

* `TauCeti.WeilData.eq_inv_adelicChar_of_norm_sq_of_phase`.
* `TauCeti.WeilData.adelicChar_det_map`: `χ_𝔸(det a) = 1` for `a ∈ GL_p(E)`.

## References

Ported from `New.Space.Splitting.eq_inv_chiAdelic_of_norm_sq_of_phase` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open NumberField IsDedekindDomain ComplexOrder
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

open GlobalNumberFields in
/-- **A scalar determined by its modulus and phase.** Let `d` be an idele class and `c`, `m`
complex numbers with `|c|² = |d|`, `m υ(d) ≥ 0` and `c conj m > 0`. Then `c = χ_𝔸(d)⁻¹`, where
`χ_𝔸 = υ |·|^{−1/2}`. -/
theorem eq_inv_adelicChar_of_norm_sq_of_phase {c m : ℂ} (d : IdeleClassGroup (𝓞 E) E)
    (h_abs : ‖c‖ ^ 2 = ((ideleClassNorm d : NNReal) : ℝ)) (h_phase : 0 < c * conj m)
    (h_sign : 0 ≤ m * W.υ d) :
    c = (W.adelicChar d : ℂ)⁻¹ := by
  set u : ℂ := (W.υ d : ℂ) with hu_def
  set N : ℝ := ((ideleClassNorm d : NNReal) : ℝ) with hN_def
  have hu_norm : ‖u‖ = 1 := W.isSplitting.norm_apply d
  have hu : conj u * u = 1 := by
    rw [Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
  -- `c conj m = I` is a positive real.
  obtain ⟨hPre, hPim⟩ := Complex.lt_def.1 h_phase
  set I : ℝ := (c * conj m).re
  have hI : 0 < I := by simpa using hPre
  have hP : c * conj m = I := Complex.ext (by simp [I]) (by simpa using hPim.symm)
  -- `m u = r` is a nonnegative real, so `conj m = r u`.
  obtain ⟨hre, him⟩ := Complex.le_def.1 h_sign
  set r : ℝ := (m * u).re
  have hr0 : 0 ≤ r := by simpa using hre
  have hr : (r : ℂ) = m * u :=
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, ← him, Complex.zero_im])
  have hm : conj m = r * u := by
    calc conj m = conj m * (conj u * u) := by rw [hu, mul_one]
      _ = conj (m * u) * u := by rw [map_mul]; ring
      _ = r * u := by rw [← hr, Complex.conj_ofReal]
  -- Hence `c u = s` with `s = I / r > 0`.
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr0 fun h ↦ hI.ne ?_
    rw [← Complex.ofReal_inj, ← hP, hm, ← h, Complex.ofReal_zero, zero_mul, mul_zero]
  set s : ℝ := I / r
  have hs : 0 < s := div_pos hI hr_pos
  have hcu : c * u = s := by
    rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hr_pos.ne'), ← hP, hm]
    ring
  -- `|c| = s`, so `s² = N`.
  have hsN : s ^ 2 = N := by
    rw [← h_abs, ← mul_one ‖c‖, ← hu_norm, ← norm_mul, hcu, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  have hN : (N : ℂ) ^ (-(2⁻¹ : ℂ)) = ((s⁻¹ : ℝ) : ℂ) := by
    have h2 : (-(2⁻¹ : ℂ)) = ((-(2⁻¹ : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h2, ← hsN, ← Complex.ofReal_cpow (by positivity), Real.rpow_neg (by positivity),
      show (2⁻¹ : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hs.le two_ne_zero]
  rw [W.adelicChar_apply, ← hu_def, ← hN_def, hN, eq_comm, inv_eq_of_mul_eq_one_left]
  rw [← mul_assoc, hcu, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one]

/-- The adelic character `χ_𝔸` is trivial at the idele `(det a, det a)` of a rational matrix
`a ∈ GL_p(E)`, which is principal. -/
theorem adelicChar_det_map {p : Type*} [Fintype p] [DecidableEq p] (a : GL p E) :
    W.adelicChar (IdeleGroup.ofInfiniteIdele (𝓞 E) E (Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a)) *
      IdeleGroup.ofFiniteIdele (𝓞 E) E (Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)) a))) = 1 := by
  rw [← QuotientGroup.mk_mul, IdeleGroup.ofInfiniteIdele_det_map_mul_ofFiniteIdele_det_map (𝓞 E),
    (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨_, rfl⟩), map_one]

end TauCeti.WeilData

