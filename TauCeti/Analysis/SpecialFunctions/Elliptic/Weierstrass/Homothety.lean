/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma
public import TauCeti.Analysis.Complex.AppellHumbert.Translation
import TauCeti.Analysis.Complex.AppellHumbert.LatticeSigma

/-!
# Rescaling reduced sigma functions

The Hermitian form in the automorphy law is unchanged when both arguments and the lattice
are rescaled together. The sign of a period is unchanged as well. Thus the reduced sigma
function scales by the scalar needed to preserve its derivative at zero, and this same
scalar relates its twisted translates on the two lattices.
-/

public section

open Complex ZLattice TauCeti
open scoped ComplexConjugate Pointwise

namespace PeriodPair

/-- Twisted translates of reduced sigma scale with degree one when the lattice, translation
vector and argument are all rescaled by the same complex unit. -/
theorem twistedTranslate_reducedSigma_smul (L : PeriodPair) (c : ℂˣ) (u z : ℂ) :
    (sigmaSignData (c • L).lattice).twistedTranslate (c * u) (c • L).reducedSigma (c * z) =
      c * (sigmaSignData L.lattice).twistedTranslate u L.reducedSigma z := by
  let : NeZero (c : ℂ) := ⟨c.ne_zero⟩
  have hA : covolume (c • L).lattice = ‖(c : ℂ)‖ ^ 2 * covolume L.lattice := by
    have hL : (c • L).lattice = (c : ℂ) • L.lattice := by
      rw [lattice_smul, Submodule.pointwise_smul_def]
      rfl
    rw [hL, covolume_complex_smul]
  have hform (v w : ℂ) :
      (sigmaSignData (c • L).lattice).form (c * v) (c * w) =
        (sigmaSignData L.lattice).form v w := by
    have hc : conj (c : ℂ) * c = ((‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, mul_conj, ← normSq_eq_norm_sq]
    rw [form_sigmaSignData_apply, form_sigmaSignData_apply, hA, map_mul, ofReal_mul,
      mul_mul_mul_comm (conj (c : ℂ)) (conj v) c w, hc]
    have hc₀ := ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr c.ne_zero))
    field_simp [hc₀]
  -- The rescaled sigma, divided by `c`, has the original automorphy and derivative.
  let f : ℂ → ℂ := fun z ↦ (c : ℂ)⁻¹ * (c • L).reducedSigma (c * z)
  have hder : HasDerivAt f 1 0 := by
    have h₁ : HasDerivAt (fun z : ℂ ↦ (c : ℂ) * z) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (c : ℂ)
    have h₂ : HasDerivAt (c • L).reducedSigma 1 ((c : ℂ) * 0) := by
      simpa only [mul_zero] using (c • L).hasDerivAt_reducedSigma_zero
    simpa [f, c.ne_zero] using (h₂.comp 0 h₁).const_mul ((c : ℂ)⁻¹)
  have hf : f ∈ (sigmaSignData L.lattice).thetaSpace := by
    refine (AppellHumbertData.mem_thetaSpace_iff _).mpr ⟨by dsimp only [f]; fun_prop, ?_⟩
    intro l y
    let l' : (c • L).lattice := ⟨c * l, (L.mul_mem_lattice_smul_iff c).mpr l.property⟩
    have hhalf : (l' : ℂ) / 2 ∈ (c • L).lattice ↔ (l : ℂ) / 2 ∈ L.lattice := by
      simpa only [l', mul_div_assoc] using (L.mul_mem_lattice_smul_iff c (x := (l : ℂ) / 2))
    have hsign : sigmaSign (c • L).lattice l' = sigmaSign L.lattice l := by
      by_cases hl : (l : ℂ) / 2 ∈ L.lattice
      · rw [sigmaSign_of_div_two_mem (hhalf.mpr hl), sigmaSign_of_div_two_mem hl]
      · rw [sigmaSign_of_div_two_notMem (mt hhalf.mp hl), sigmaSign_of_div_two_notMem hl]
    have hl := AppellHumbertData.apply_add_of_mem_thetaSpace
      (c • L).reducedSigma_mem_thetaSpace_sigmaSignData l' (c * y)
    simp only [AppellHumbertData.factor_def, semichar_sigmaSignData, hsign] at hl ⊢
    simp only [f, mul_add]
    rw [hl, hform l y, hform l l]
    ring
  have hσ (y : ℂ) : (c • L).reducedSigma (c * y) = c * L.reducedSigma y := by
    have hy := congrFun (L.eq_reducedSigma_of_mem_thetaSpace_sigmaSignData hf hder.deriv) y
    simpa [f, c.ne_zero, mul_assoc] using congrArg (fun w : ℂ ↦ (c : ℂ) * w) hy
  simp only [AppellHumbertData.twistedTranslate_apply, hform, ← mul_add, hσ]
  ring

/-- Reduced sigma scales with degree one under simultaneous rescaling of lattice and argument. -/
theorem reducedSigma_smul (L : PeriodPair) (c : ℂˣ) (z : ℂ) :
    (c • L).reducedSigma (c * z) = c * L.reducedSigma z := by
  simpa only [mul_zero, AppellHumbertData.twistedTranslate_zero] using
    L.twistedTranslate_reducedSigma_smul c 0 z

/-- The twisted translates of reduced sigma do not depend on the choice of period basis. -/
theorem twistedTranslate_reducedSigma_eq_of_lattice_eq {L L' : PeriodPair}
    (h : L.lattice = L'.lattice) (u z : ℂ) :
    (sigmaSignData L.lattice).twistedTranslate u L.reducedSigma z =
      (sigmaSignData L'.lattice).twistedTranslate u L'.reducedSigma z := by
  simp only [AppellHumbertData.twistedTranslate_apply, form_sigmaSignData_apply,
    reducedSigma_eq_of_lattice_eq h, h]

end PeriodPair
