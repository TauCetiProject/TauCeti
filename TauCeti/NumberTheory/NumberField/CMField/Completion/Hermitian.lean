/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.NumberTheory.NumberField.CMField.ConjCompletion
import TauCeti.LinearAlgebra.Matrix.Hermitian.LocalRing
import TauCeti.NumberTheory.NumberField.CMField.Completion.Norm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Orthonormal bases at finite places fixed by conjugation

At an odd finite place of a CM field where conjugation acts nontrivially on the residue field,
unimodular hermitian matrices over the completion integers have orthonormal bases. The local
norm theorem and Gram–Schmidt over a local ring supply the change of basis.

## References

* R. Jacobowitz, *Hermitian forms over local fields*, Amer. J. Math. 84 (1962), 441–465.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField

namespace IsDedekindDomain.HeightOneSpectrum

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Orthonormal bases at a place fixed by conjugation.** At an odd place unramified over
the maximal real subfield, a unimodular hermitian matrix over the completion integers admits an
orthonormal basis for the star structure `adicCompletionIntegersStarRing`. -/
theorem exists_conjTranspose_mul_mul_eq_one_of_conjPlace_eq
    (w : HeightOneSpectrum (𝓞 E)) (h : w.conjPlace = w) (h2 : (2 : 𝓞 E) ∉ w.asIdeal)
    (hne : ∃ x, ringOfIntegersComplexConj E x - x ∉ w.asIdeal) :
    let _ := w.adicCompletionIntegersStarRing h
    ∀ {B : Matrix ι ι (w.adicCompletionIntegers E)}, B.IsHermitian → IsUnit B.det →
      ∃ K : Matrix ι ι (w.adicCompletionIntegers E), IsUnit K ∧ Kᴴ * B * K = 1 := by
  let _ := w.adicCompletionIntegersStarRing h
  dsimp only
  intro B hB hdet
  have hstar := w.coe_star_adicCompletionIntegers h
  have h2O : IsUnit (1 + star 1 : w.adicCompletionIntegers E) := by
    rw [star_one, one_add_one_eq_two, ← map_ofNat (algebraMap (𝓞 E) _) 2]
    exact (w.isUnit_algebraMap_adicCompletionIntegers_iff (K := E) 2).2 h2
  have hnorm (u : w.adicCompletionIntegers E) (hu : IsUnit u) (hsu : star u = u) :
      ∃ y, star y * y = u := by
    obtain ⟨y, hy, hyu⟩ := exists_adicCompletionCongr_mul_self_eq h h2 hne
      (adicCompletionIntegers.isUnit_iff_valued_eq_one.1 hu) (by rw [← hstar, hsu])
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, hstar]
    exact hyu
  exact hB.exists_conjTranspose_mul_mul_eq_one hdet h2O hnorm

end IsDedekindDomain.HeightOneSpectrum
