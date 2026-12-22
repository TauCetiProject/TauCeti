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

When the argument and the period are both multiplied by `d`, the Fourier exponents
are multiplied by `d²`. This includes the negative exponents of a pole at infinity.
-/

public section

open UpperHalfPlane Function

namespace TauCeti.UpperHalfPlane

-- The proof adapts the scaling argument in `qExpansion_zero_of_modular_relation`
-- (TauCeti/NumberTheory/ModularForms/LevelOne/ModularPolynomial/Kronecker.lean,
-- commit f37dc3d0950ab157386efe9387f2420642186724) to a simultaneous change of period.
/-- At period `d h`, the expansion of `τ ↦ f (d τ)` is obtained from the expansion of `f`
at period `h` by the substitution `X ↦ X ^ (d ^ 2)`. -/
theorem laurentQExpansion_scaleGL {h : ℝ} {f : ℍ → ℂ} (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) (d : ℕ+) :
    laurentQExpansion ((d : ℕ) * h) (fun τ ↦ f (scaleGL (d : ℕ) • τ)) =
      LaurentSeries.expand ℂ (d ^ 2) (laurentQExpansion h f) := by
  let c : {x : ℝ // 0 < x} := ⟨d, by positivity⟩
  have hc (τ : ℍ) : c • τ = scaleGL (d : ℕ) • τ := by
    ext1
    simp [coe_pos_real_smul, coe_scaleGL_smul, c, Complex.real_smul]
  have hdiv : ((↑(d ^ 2 : ℕ+) : ℕ) : ℝ) * h / c = (d : ℕ) * h := by
    simp only [c, PNat.pow_coe, Nat.cast_pow]
    field_simp
  have hm := meromorphicAt_cuspFunction_pnat_mul hh hfper hf (d ^ 2)
  simpa only [hdiv, hc, laurentQExpansion_pnat_mul hfper hf] using
    laurentQExpansion_pos_real_smul (by positivity) c hm

end TauCeti.UpperHalfPlane
