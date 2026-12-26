/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.ModularForms.QExpansion.Affine

/-!
# Laurent expansions of level raises

Let `f` have positive period `h` and be meromorphic at infinity. If `d * h' = e * h`, the expansion
of `τ ↦ f (d τ)` at period `h'` is that of `f` at period `h` with `q` replaced by `q ^ e`. At the
period `h` itself the Fourier exponents are multiplied by `d`. When the argument and the period
are both multiplied by `d`, they are multiplied by `d²`. This includes the negative exponents of
a pole at infinity.

## Main results

* `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_scaleGL_of_mul_eq`: `τ ↦ f (d τ)` is
  meromorphic at infinity at any such period `h'`.
* `TauCeti.UpperHalfPlane.laurentQExpansion_scaleGL_of_mul_eq`: the expansion of `τ ↦ f (d τ)` at
  any period `h'` with `d * h' = e * h`.
* `TauCeti.UpperHalfPlane.laurentQExpansion_scaleGL`: the case `h' = d * h`.
-/

public section

open UpperHalfPlane Function

namespace TauCeti.UpperHalfPlane

-- The scaling argument below is the one first used for `qExpansion_zero_of_modular_relation`
-- (TauCeti/NumberTheory/ModularForms/LevelOne/ModularPolynomial/Kronecker.lean,
-- commit f37dc3d0950ab157386efe9387f2420642186724), for any compatible pair of periods.
private theorem pos_real_smul_eq_scaleGL_smul (d : ℕ+) (τ : ℍ) :
    (⟨(d : ℕ), by positivity⟩ : {x : ℝ // 0 < x}) • τ = scaleGL (d : ℕ) • τ := by
  ext1
  simp [coe_pos_real_smul, coe_scaleGL_smul, Complex.real_smul]

variable {h h' : ℝ} {f : ℍ → ℂ} {d e : ℕ+}

/-- If `f` has period `h` and is meromorphic at infinity, then `τ ↦ f (d τ)` is meromorphic at
infinity at every period `h'` with `d * h' = e * h`. -/
theorem meromorphicAt_cuspFunction_scaleGL_of_mul_eq
    (hfper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0)
    (hd : (d : ℕ) * h' = (e : ℕ) * h) :
    MeromorphicAt (cuspFunction h' fun τ ↦ f (scaleGL (d : ℕ) • τ)) 0 := by
  obtain rfl : h' = (e : ℕ) * h / (d : ℕ) := by rw [← hd]; field_simp
  rcases le_or_gt h 0 with hh | hh
  · -- At a nonpositive period every cusp function is constant near `0`.
    exact (MeromorphicAt.const _ 0).congr ((cuspFunction_eventuallyEq_const_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh)
        (by positivity)) _).filter_mono nhdsWithin_le_nhds).symm
  simpa only [pos_real_smul_eq_scaleGL_smul] using
    meromorphicAt_cuspFunction_pos_real_smul (by positivity) ⟨(d : ℕ), by positivity⟩
      (meromorphicAt_cuspFunction_pnat_mul hh hfper hf e)

/-- Let `f` have positive period `h` and be meromorphic at infinity. If `d * h' = e * h`, the
expansion of `τ ↦ f (d τ)` at period `h'` is obtained from the expansion of `f` at period `h` by
the substitution `X ↦ X ^ e`. -/
theorem laurentQExpansion_scaleGL_of_mul_eq (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0)
    (hd : (d : ℕ) * h' = (e : ℕ) * h) :
    laurentQExpansion h' (fun τ ↦ f (scaleGL (d : ℕ) • τ)) =
      LaurentSeries.expand ℂ e (laurentQExpansion h f) := by
  obtain rfl : h' = (e : ℕ) * h / (d : ℕ) := by rw [← hd]; field_simp
  simpa only [pos_real_smul_eq_scaleGL_smul, laurentQExpansion_pnat_mul hfper hf] using
    laurentQExpansion_pos_real_smul (by positivity) ⟨(d : ℕ), by positivity⟩
      (meromorphicAt_cuspFunction_pnat_mul hh hfper hf e)

/-- Let `f` have positive period `h` and be meromorphic at infinity. At period `d h`, the expansion
of `τ ↦ f (d τ)` is obtained from the expansion of `f` at period `h` by the substitution
`X ↦ X ^ (d ^ 2)`. -/
theorem laurentQExpansion_scaleGL (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) (d : ℕ+) :
    laurentQExpansion ((d : ℕ) * h) (fun τ ↦ f (scaleGL (d : ℕ) • τ)) =
      LaurentSeries.expand ℂ (d ^ 2) (laurentQExpansion h f) :=
  laurentQExpansion_scaleGL_of_mul_eq hh hfper hf (by push_cast; ring)

end TauCeti.UpperHalfPlane
