/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Kernel
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField
public import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Conjugation

/-!
# Totally odd Galois characters

Over a totally real base, a character taking every complex conjugation to `-1` cuts out a
CM field when `2 ≠ 0` in the coefficient ring. All complex embeddings of the fixed field have the
same conjugation, the unique automorphism sent to `-1` by the descended character. Its minus
eigenspace occurs in Gross's regulator.

The kernel is required to be closed in the Krull topology. For a continuous finite-image
character with Hausdorff coefficients it is even open.

## References

* S. Dasgupta, M. Kakde and K. Ventullo, *On the Gross–Stark conjecture*, §1, pp. 834–836.
-/

public section

open NumberField IntermediateField

namespace MonoidHom

open NumberField.ComplexEmbedding

variable {F L R : Type*} [Field F] [Field L] [Algebra F L] [Ring R]

/-- A Galois character is totally odd if every conjugation above a real embedding of the
base has value `-1`. This includes the identity at a real embedding of the extension. -/
def IsTotallyOdd (χ : Gal(L/F) →* Rˣ) : Prop :=
  ∀ (φ : L →+* ℂ) (c : Gal(L/F)), IsConj φ c → χ c = -1

/-- Total oddness may be tested on the conjugations of the complex embeddings. -/
theorem isTotallyOdd_iff (χ : Gal(L/F) →* Rˣ) :
    χ.IsTotallyOdd ↔ ∀ (φ : L →+* ℂ) (c : Gal(L/F)), IsConj φ c → χ c = -1 :=
  Iff.rfl

/-- Inversion preserves total oddness. -/
@[simp]
theorem isTotallyOdd_inv_iff {S : Type*} [CommRing S] (χ : Gal(L/F) →* Sˣ) :
    (χ⁻¹).IsTotallyOdd ↔ χ.IsTotallyOdd := by
  simp [IsTotallyOdd, inv_eq_iff_eq_inv]

variable [IsGalois F L] {χ : Gal(L/F) →* Rˣ}

/-- For a totally odd character, the automorphism of the field cut out by its kernel with
character value `-1` conjugates every complex embedding of that field. -/
theorem IsTotallyOdd.existsUnique_isConj_fixedField_ker [IsTotallyReal F] [CharZero L]
    [Algebra.IsIntegral ℚ L] (hodd : χ.IsTotallyOdd) (hχ : IsClosed (χ.ker : Set Gal(L/F))) :
    ∃! c : Gal(↥(fixedField χ.ker)/F), (χ.fixedFieldKerEquivRange hχ c : Rˣ) = -1 ∧
      ∀ φ : fixedField χ.ker →+* ℂ, IsConj φ c := by
  let H := fixedField χ.ker
  let e := χ.fixedFieldKerEquivRange hχ
  have atEmbedding (φ : H →+* ℂ) : ∃ c : Gal(↥H/F), (e c : Rˣ) = -1 ∧ IsConj φ c := by
    let ψ := lift L φ
    obtain ⟨s, hs⟩ := (exists_isConj_iff_isReal_comp (F := F) ψ).2
      (IsTotallyReal.complexEmbedding_isReal _)
    refine ⟨s.restrictNormal H, ?_, ?_⟩
    · simpa [e, H] using hodd ψ s hs
    · simpa only [ψ, lift_comp_algebraMap] using hs.restrictNormal H
  let ψ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨c, hc, -⟩ := atEmbedding (ψ.toRingHom.comp (algebraMap H L))
  refine ⟨c, ⟨hc, fun φ ↦ ?_⟩, fun d hd ↦ e.injective (Subtype.ext (hd.1.trans hc.symm))⟩
  obtain ⟨d, hd, hφ⟩ := atEmbedding φ
  rwa [e.injective (Subtype.ext (hd.trans hc.symm))] at hφ

/-- Over a totally real base, a totally odd character cuts out a CM field whenever
the coefficient ring has `2 ≠ 0`. -/
theorem IsTotallyOdd.isCMField_fixedField_ker [IsTotallyReal F] [CharZero L]
    [Algebra.IsIntegral ℚ L] [NeZero (2 : R)] (hodd : χ.IsTotallyOdd)
    (hχ : IsClosed (χ.ker : Set Gal(L/F))) : IsCMField (fixedField χ.ker) := by
  obtain ⟨c, ⟨hc, hφ⟩, -⟩ := hodd.existsUnique_isConj_fixedField_ker hχ
  have hne : c ≠ 1 := by
    rintro rfl
    have he : (1 : R) = -1 := by simpa using congrArg Units.val hc
    exact NeZero.ne (2 : R) (one_add_one_eq_two.symm.trans (eq_neg_iff_add_eq_zero.mp he))
  have : CharZero F := (algebraMap F L).charZero
  have : Algebra.IsIntegral ℚ (fixedField χ.ker) :=
    Algebra.IsIntegral.of_injective (algebraMap (fixedField χ.ker) L).toRatAlgHom
      (algebraMap (fixedField χ.ker) L).injective
  apply TauCeti.NumberField.isCMField_of_forall_isConj (σ := c.restrictScalars ℚ)
  · exact fun h ↦ hne (AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x)
  · exact hφ

end MonoidHom
