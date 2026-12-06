/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.LubinTateEquation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import TauCeti.RingTheory.PowerSeries.DilationEquation
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# The rescaled logarithmic exponent at an inert prime

The projected theta logarithm satisfies a dilation equation with an integral right-hand side
in a Lubin–Tate parameter. At a scale `a` with `p ∣ a^(p² - 1)`, the normalized right-hand side
reduces modulo `p` to its first term in the rescaled parameter. The integral exponent therefore
reduces to a multiple of `(X + X^(p²) + X^(p⁴) + ⋯)^(p+1)`. Its odd-gap expansion gives the
monomials used in the coupling of theta functions.

This is the rescaling step in `New.CMLattice.exists_eq_exponentSeries_dvd_sub_tsum_of_inert`
in `grh/src/New/Derivatives/FormalGroup/Exponent.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

namespace PowerSeries

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

-- Keep the factor from the leading term separate from the extra scale on the tail.
private theorem rescale_subst_X_pow_mul_C_add {p : ℕ} {a l : R} {T : K⟦X⟧} {Y B : R⟦X⟧}
    (hY₀ : constantCoeff Y = 0)
    (hT : rescale (algebraMap R K a) T = algebraMap R K a • map (algebraMap R K) Y) :
    rescale (algebraMap R K a) ((X ^ (p + 1) * (C l + X ^ (p ^ 2 - 1) * B)).subst T) =
      algebraMap R K a ^ (p + 1) • map (algebraMap R K)
        (Y ^ (p + 1) *
          (C l + C (a ^ (p ^ 2 - 1)) * (Y ^ (p ^ 2 - 1) * (rescale a B).subst Y))) := by
  let A := algebraMap R K a
  let M := map (algebraMap R K)
  have hSY : HasSubst Y := .of_constantCoeff_zero' hY₀
  have hMY₀ : constantCoeff (map (algebraMap R K) Y) = 0 := by
    simp only [← coeff_zero_eq_constantCoeff_apply, coeff_map] at hY₀ ⊢
    rw [hY₀, map_zero]
  have hT₀ : constantCoeff T = 0 := by
    rw [← constantCoeff_rescale A, hT, constantCoeff_smul, hMY₀, smul_zero]
  have hTY : HasSubst (algebraMap R K a • map (algebraMap R K) Y) :=
    .of_constantCoeff_zero' (by simp only [constantCoeff_smul, hMY₀, smul_zero])
  have hSMY : HasSubst (M Y) := .of_constantCoeff_zero' hMY₀
  have hB : B.subst (algebraMap R K a • map (algebraMap R K) Y) = M ((rescale a B).subst Y) := by
    -- Use the univariate `map` in the substitution identity.
    have hmap : M ((rescale a B).subst Y) = (M (rescale a B)).subst (M Y) :=
      map_subst hSY (rescale a B)
    rw [hmap, show M (rescale a B) = rescale A (M B) from (rescale_map _ _ _).symm]
    simp only [rescale_eq_subst, subst_comp_subst_apply (.smul_X' A) hSMY,
      subst_smul hSMY, subst_X hSMY]
    change B.subst (A • M Y) = (map (algebraMap R K) B).subst (A • M Y)
    rw [map_algebraMap_eq_subst_X B, subst_comp_subst_apply HasSubst.X' hTY, subst_X hTY]
  have hC : (C l).subst (algebraMap R K a • map (algebraMap R K) Y) =
      (C (algebraMap R K l) : K⟦X⟧) := by
    simpa only [coe_substAlgHom, PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]
      using (substAlgHom hTY).commutes l
  rw [rescale_eq_subst, subst_comp_subst_apply (.of_constantCoeff_zero' hT₀) (.smul_X' A),
    ← rescale_eq_subst, hT]
  simp only [subst_mul hTY, subst_pow hTY, subst_add hTY, subst_X hTY, hC, hB, smul_pow,
    M, map_mul, map_add, map_pow, map_C, smul_mul_assoc]
  rw [← map_pow (C (R := K)), ← smul_eq_C_mul]

/-- Suppose the projected logarithm `g` satisfies `p² g(X) - g(pX) = p H(T(X))`, where
`H(X) = X^(p+1) (l + X^(p²-1) B(X))` is integral. If `a ≠ 0`, `p ∣ a^(p²-1)` and
`T(aX) = aY(X)` with `Y` integral and congruent to `X + X^(p²) + X^(p⁴) + ⋯` modulo `p`,
then `p g(aX) / a^(p+1)` is
integral and reduces to `l (X + X^(p²) + X^(p⁴) + ⋯)^(p+1)`. The degree-two
coefficient of `g` must vanish, since dilation does not determine it. -/
theorem exists_map_eq_and_C_dvd_sub_C_mul_sumXPowPow_pow
    {R K : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    {p : ℕ} (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    {a l : R} (ha : algebraMap R K a ≠ 0) (hdiv : (p : R) ∣ a ^ (p ^ 2 - 1))
    {g T : K⟦X⟧} {Y B : R⟦X⟧} (hY₀ : constantCoeff Y = 0)
    (hT : rescale (algebraMap R K a) T = algebraMap R K a • map (algebraMap R K) Y)
    (hY : C (p : R) ∣ Y - sumXPowPow R (p ^ 2)) (hg₂ : coeff 2 g = 0)
    (hg : (p : K) ^ 2 • g - rescale (p : K) g =
      (p : K) • ((X ^ (p + 1) * (C l + X ^ (p ^ 2 - 1) * B)).subst T)) :
    ∃ U : R⟦X⟧,
      map (algebraMap R K) U = ((p : K) / algebraMap R K a ^ (p + 1)) •
        rescale (algebraMap R K a) g ∧
      C (p : R) ∣ U - C l * sumXPowPow R (p ^ 2) ^ (p + 1) := by
  have hp₀ : (p : K) ≠ 0 := by
    intro h
    have hd := map_dvd (algebraMap R K) hdiv
    rw [map_natCast, map_pow, h, zero_dvd_iff] at hd
    exact pow_ne_zero _ ha hd
  have hp₂ : 2 ≤ p := by
    by_contra! h
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · simp at hp₀
    · simp at hp
  let A := algebraMap R K a
  let M := map (algebraMap R K)
  let S : R⟦X⟧ := (rescale a B).subst Y
  let F := ((p : K) / A ^ (p + 1)) • rescale A g
  let G := Y ^ (p + 1) * (C l + C (a ^ (p ^ 2 - 1)) * (Y ^ (p ^ 2 - 1) * S))
  -- Dilate the equation, then divide by the leading rescaling factor.
  have hE := congrArg (rescale A) hg
  simp only [map_sub, rescale_smul, rescale_rescale] at hE
  dsimp only [A] at hE
  rw [mul_comm (p : K), rescale_subst_X_pow_mul_C_add hY₀ hT] at hE
  have hF : (p : K) ^ 2 • F - rescale (p : K) F = (p : K) ^ 2 • M G := by
    dsimp only [F]
    rw [rescale_smul, rescale_rescale, smul_comm ((p : K) ^ 2), ← smul_sub, hE,
      smul_smul, smul_smul]
    congr 1
    dsimp only [A]
    field_simp [ha]
  have hG : (X : R⟦X⟧) ^ (2 + 1) ∣ G := by
    have hXY := (X_dvd_iff.mpr hY₀ : (X : R⟦X⟧) ∣ Y)
    exact ((pow_dvd_pow _ (by omega : 2 + 1 ≤ p + 1)).trans
      (pow_dvd_pow_of_dvd hXY _)).trans (dvd_mul_right _ _)
  obtain ⟨U, hU, hUG⟩ := exists_map_eq_and_C_dvd_sub_of_smul_sub_rescale hp
    (by simpa using (IsRegular.of_ne_zero hp₀).left) (k := 2) (F := F) (G := G)
    (by simp [F, hg₂]) hG (by simpa [M] using hF)
  have htail : C (p : R) ∣ G - C l * Y ^ (p + 1) := by
    have hC := map_dvd C hdiv
    dsimp only [G]
    rw [mul_comm (C l), mul_add, add_sub_cancel_left]
    exact (hC.trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
  have hpow := hY.trans (sub_dvd_pow_sub_pow Y (sumXPowPow R (p ^ 2)) (p + 1))
  refine ⟨U, hU, ?_⟩
  rw [← sub_add_sub_cancel U G, ← sub_add_sub_cancel G (C l * Y ^ (p + 1)), ← mul_sub]
  exact dvd_add hUG (dvd_add htail (hpow.trans (dvd_mul_left _ _)))

end PowerSeries
