/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Ideal
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Homothety
import TauCeti.Analysis.Complex.AppellHumbert.Nonvanishing

/-!
# Uniform bounds on translated CM theta values

Translating reduced sigma by the CM point and dividing by its value at zero gives the
pointed theta function. The absolute values of its translated values at zero are unchanged
under homothety: the scaling factor cancels against the normalization, and changing the
representative of the CM point contributes only unit phases. Compactness gives a bound
on each representative of the finite set of ideal classes.

The bound corresponds to `New.CMLattice.exists_norm_twistedTranslate_theta_le` in
[lsernau/grh-lean][finite-lattices]. Here homothety invariance lets us take a bound over the
ideal classes directly, without first counting the actual normalized lattices.

[finite-lattices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FiniteLattices.lean
-/

public section

open Complex ZLattice TauCeti TauCeti.QuadraticOrder TauCeti.GlobalNumberFields

namespace PeriodPair

/-- The absolute normalized value of reduced sigma is the same when evaluated at corresponding
points of homothetic CM lattices. The CM points need not be normalized by a Weierstrass equation. -/
theorem IsCMPoint.norm_twistedTranslate_reducedSigma_div_eq_of_lattice_eq_smul
    {d : ℕ} {L L' : PeriodPair} {t t' : ℂ} (ht : L.IsCMPoint d t)
    (ht' : L'.IsCMPoint d t') (hd : d % 8 = 7) {c : ℂˣ} (hc : L'.lattice = (c • L).lattice)
    (u : ℂ) :
    let D := sigmaSignData L.lattice
    let D' := sigmaSignData L'.lattice
    ‖D'.twistedTranslate ((c : ℂ) * u + t') L'.reducedSigma 0‖ /
        ‖D'.twistedTranslate t' L'.reducedSigma 0‖ =
      ‖D.twistedTranslate (u + t) L.reducedSigma 0‖ / ‖D.twistedTranslate t L.reducedSigma 0‖ := by
  dsimp only
  simp only [twistedTranslate_reducedSigma_eq_of_lattice_eq hc]
  let D := sigmaSignData (c • L).lattice
  let l : (c • L).lattice := ⟨t' - c * t, (ht'.of_lattice_eq hc).sub_mem_lattice hd (ht.smul c)⟩
  have heq : t' = c * t + (l : ℂ) := by simp [l]
  have hperiod (z : ℂ) : ‖D.twistedTranslate (z + l) (c • L).reducedSigma 0‖ =
      ‖D.twistedTranslate z (c • L).reducedSigma 0‖ := by
    rw [AppellHumbertData.twistedTranslate_add_eq_smul_of_mem_thetaSpace
      (c • L).reducedSigma_mem_thetaSpace_sigmaSignData]
    simp [D, Complex.norm_exp]
  have hscale (z : ℂ) := L.twistedTranslate_reducedSigma_smul c z 0
  simp only [mul_zero] at hscale
  rw [heq, ← add_assoc, hperiod, hperiod, ← mul_add, hscale, hscale, norm_mul, norm_mul]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr c.ne_zero)

/-- For squarefree `d ≡ 7 mod 8`, all degree-one theta functions obtained by centering reduced
sigma at the CM point and normalizing it to take value one at zero have a common bound for
the norms of their translated values at zero. In particular this applies at torsion points of
all normalized CM lattices for the given discriminant. -/
theorem exists_norm_twistedTranslate_theta_le {d : ℕ} (hd : d % 8 = 7) (hsq : Squarefree d) :
    ∃ B : ℝ, ∀ {L : PeriodPair} {t : ℂ}, L.IsCMPoint d t → ∀ u : ℂ,
      let D := sigmaSignData L.lattice
      ‖D.twistedTranslate u ((D.twistedTranslate t L.reducedSigma 0)⁻¹ •
        D.twistedTranslate t L.reducedSigma) 0‖ ≤ B := by
  classical
  let : NeZero d := ⟨hsq.ne_zero⟩
  let hdisc : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1 := Or.inr (by omega)
  let Cl := Pic (numberFieldOrder (-d : ℤ) hdisc)
  let : Finite Cl := inferInstanceAs (Finite (Pic (numberFieldOrder (-d : ℤ) hdisc)))
  choose L₀ t₀ a₀ H using fun I : Cl ↦ exists_isCMLattice_isInIdealClass (by omega) I
  have hclass (I : Cl) : ∃ B : ℝ, ∀ u : ℂ,
      ‖(sigmaSignData (L₀ I).lattice).twistedTranslate u (L₀ I).reducedSigma 0‖ ≤ B := by
    obtain ⟨B, hB⟩ := (AppellHumbertData.isCompact_range_norm_twistedTranslate
      (L₀ I).reducedSigma_mem_thetaSpace_sigmaSignData).bddAbove
    exact ⟨B, fun u ↦ hB ⟨u, rfl⟩⟩
  choose B hB using hclass
  let A (I : Cl) := B I / ‖(sigmaSignData (L₀ I).lattice).twistedTranslate
    (t₀ I) (L₀ I).reducedSigma 0‖
  obtain ⟨M, hM⟩ := (Set.finite_range A).bddAbove
  refine ⟨M, fun {L t} ht u ↦ ?_⟩
  obtain ⟨I, hI⟩ := L.exists_isInIdealClass hsq (fun _ ↦ ht.cmOmega_mul_mem)
  obtain ⟨c, hc⟩ := homothetic_def.mp ((H I).2.homothetic hI)
  let v : ℂ := (c : ℂ)⁻¹ * u
  have hv : (c : ℂ) * v = u := by simp [v, c.ne_zero]
  -- The Heisenberg phase has norm one, so only the numerator and normalizing denominator remain.
  have heq := (H I).1.isCMPoint.norm_twistedTranslate_reducedSigma_div_eq_of_lattice_eq_smul
    ht hd hc v
  simp only [hv] at heq
  have hphase : ‖exp (-(Real.pi * Complex.I *
      (sigmaSignData L.lattice).riemannForm u t))‖ = 1 := by simp [Complex.norm_exp]
  simp only [map_smul, AppellHumbertData.twistedTranslate_twistedTranslate, Pi.smul_apply,
    smul_eq_mul, norm_mul, norm_inv, hphase, one_mul]
  rw [inv_mul_eq_div, heq]
  exact (div_le_div_of_nonneg_right (hB I (v + t₀ I)) (norm_nonneg _)).trans (hM ⟨I, rfl⟩)

end PeriodPair
