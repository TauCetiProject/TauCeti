/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.QuasiSplitLattice.SplitPrime
import TauCeti.NumberTheory.NumberField.SplitsCompletely.PadicEmbedding

/-!
# The unitary similitude group at a completely split prime: checks

These examples test the description of the unitary similitude group at a prime `q` which splits
completely in the CM field `F`:

* for the standard datum, and a set `Φ` of embeddings of `F` which extend a given embedding of an
  imaginary quadratic subfield, the pair `(G(ℚ_[q]), G(ℤ_[q]))` is
  `∏_Φ GL_(2n)(ℚ_[q]) × ℚ_[q]ˣ` with its subgroup `∏_Φ GL_(2n)(ℤ_[q]) × ℤ_[q]ˣ`, without a change of
  basis;
* for an imaginary quadratic field there is one factor `GL_(2n)(ℚ_[q])`;
* the scalar similitude `q` is not an integral point, since its multiplier `q²` is not a unit.
-/

public section

open HeckeRing.UnitarySimilitude Matrix Module NumberField
open scoped TensorProduct

namespace TauCeti

variable {F : Type*} [Field F] [NumberField F] [IsCMField F] {n : ℕ} [NeZero n] {q : ℕ}
  [Fact q.Prime]

/-- The factors are indexed by the embeddings extending an embedding `τ` of an imaginary quadratic
subfield `E`, that is, by the places of `F` above one of the two places of `E` above `q`. -/
example {E : Type*} [Field E] [NumberField E] [IsCMField E] [Algebra E F] (hE : finrank ℚ E = 2)
    (hq : ((Ideal.span {(q : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F) (τ : E →ₐ[ℚ] ℚ_[q]) :
    haveI := isFiniteSplit_padic_tensorProduct hq
    ((UnitarySimilitudeDatum.standard F n).similitudeMap (algebraMap ℤ_[q] ℚ_[q])).range.map
        ((UnitarySimilitudeDatum.standard F n).similitudePointsEquivSplit
          (isValuedCMType_setOf_comp_eq hE τ) 1).toMonoidHom =
      similitudeInt {φ : F →ₐ[ℚ] ℚ_[q] | φ.comp (IsScalarTower.toAlgHom ℚ E F) = τ} (n + n) q := by
  have := isFiniteSplit_padic_tensorProduct hq
  refine UnitarySimilitudeDatum.map_range_similitudeMap _ _ fun φ ↦ ?_
  rw [Pi.one_apply, one_smul, UnitarySimilitudeDatum.embeddingLattice_standard]

/-- For an imaginary quadratic field there is one factor. -/
example (hF : finrank ℚ F = 2)
    (hq : ((Ideal.span {(q : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F)
    {Φ : Set (F →ₐ[ℚ] ℚ_[q])} (hΦ : IsValuedCMType Φ) : Nat.card Φ = 1 := by
  have := isFiniteSplit_padic_tensorProduct hq
  rw [hΦ.natCard_eq_finrank_maximalRealSubfield,
    IsCMField.finrank_maximalRealSubfield_eq_one_of_finrank_eq_two hF]

/-- The scalar similitude `q` is not an integral point. -/
example [Algebra.IsFiniteSplit ℚ_[q] (ℚ_[q] ⊗[ℚ] F)] {Φ : Set (F →ₐ[ℚ] ℚ_[q])}
    (hΦ : IsValuedCMType Φ) (D : UnitarySimilitudeDatum F n) :
    D.scalarSimilitude (Units.mk0 (q : ℚ_[q]) (NeZero.ne _)) ∉
      (D.similitudeMap (algebraMap ℤ_[q] ℚ_[q])).range := by
  obtain ⟨h, hh⟩ := D.exists_smul_standard_eq_embeddingLattice Φ
  rw [← D.similitudePointsEquivSplit_mem_similitudeInt_iff hΦ hh,
    D.similitudePointsEquivSplit_scalarSimilitude, mem_similitudeInt_iff]
  rintro ⟨-, h2⟩
  have hq : ((q : ℝ)⁻¹) ^ 2 = 1 := by simpa using h2
  rw [pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero, inv_eq_one] at hq
  exact (Fact.out : q.Prime).ne_one (mod_cast hq)

end TauCeti
