/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Derivative.Left
import TauCeti.RingTheory.Binomial.Finsupp
import TauCeti.Algebra.Vertex.Truncation

/-!
# Right derivative descent of the mode bracket

The raw bracket intertwines the translation-plus-loop derivative in its second
argument. This identity supplies right descent to the derivative quotient.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]

private theorem translated_right_sum (A : FormalVertexAxioms 𝕜 V)
    (m k : ℤ) (a b : V) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), Ring.choose (R := ℤ) m i •
      Finsupp.single (m + k - i) (((A.field a)[[(i : ℤ)]]) (A.translation b))) =
      (∑ i ∈ Finset.range (N + 1), Ring.choose (R := ℤ) m i •
        Finsupp.single (m + k - i) (A.translation (((A.field a)[[(i : ℤ)]]) b))) +
      ∑ i ∈ Finset.range N, (((i : ℤ) + 1) * Ring.choose (R := ℤ) m (i + 1)) •
        Finsupp.single (m + k - i - 1) (((A.field a)[[(i : ℤ)]]) b) := by
  classical
  have ht (i : ℕ) : ((A.field a)[[(i : ℤ)]]) (A.translation b) =
      A.translation (((A.field a)[[(i : ℤ)]]) b) +
        (i : ℤ) • ((A.field a)[[(i : ℤ) - 1]]) b := by
    rw [A.ncoeff_field_apply_translation]
  simp_rw [ht, Finsupp.single_add, smul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  simpa only [Int.cast_id] using
    TauCeti.Ring.sum_range_succ_choose_smul_single_natCast_smul_eq_sum_range
    (R := ℤ) m k (fun i ↦ ((A.field a)[[i]]) b) N

/-- Right differentiation commutes with the raw bracket on two mode generators. -/
theorem rawBracket_single_modeDerivation_right (A : FormalVertexAxioms 𝕜 V)
    (m k : ℤ) (a b : V) :
    rawBracket A (Finsupp.single m a) (A.modeDerivation (Finsupp.single k b)) =
      A.modeDerivation (rawBracket A (Finsupp.single m a) (Finsupp.single k b)) := by
  classical
  obtain ⟨N, hN⟩ := A.exists_product_cutoff_finset_nat
    {(a, b), (a, A.translation b)} Prod.fst Prod.snd
  have hb (i : ℕ) (hi : N ≤ i) : ((A.field a)[[(i : ℤ)]]) b = 0 :=
    hN (a, b) (by simp) i hi
  have ht (i : ℕ) (hi : N ≤ i) : ((A.field a)[[(i : ℤ)]]) (A.translation b) = 0 :=
    hN (a, A.translation b) (by simp) i hi
  rw [A.modeDerivation_single, map_add, map_smul,
    rawBracket_single_eq_sum_intCast A m k a (A.translation b) (N := N + 1)
      (fun i hi ↦ ht i (by omega)),
    rawBracket_single_eq_sum_intCast A m (k - 1) a b (N := N + 1)
      (fun i hi ↦ hb i (by omega)),
    rawBracket_single_eq_sum_intCast A m k a b (N := N + 1)
      (fun i hi ↦ hb i (by omega))]
  simp only [Int.cast_smul_eq_zsmul]
  rw [translated_right_sum, map_sum]
  simp only [map_zsmul, A.modeDerivation_single, smul_add, Finset.sum_add_distrib,
    Int.cast_smul_eq_zsmul]
  rw [add_assoc, add_right_inj]
  have hindex (i : ℕ) : m + (k - 1) - (i : ℤ) = m + k - i - 1 := by ring
  simpa only [hindex, Int.cast_id] using
    TauCeti.Ring.sum_range_add_one_mul_choose_add_one_smul_single_add
      (R := ℤ) m k (fun i ↦ ((A.field a)[[(i : ℤ)]]) b) N (hb N le_rfl)

/-- The full right derivative relation: [x,Dy]=D[x,y] on the raw canonical mode space. -/
theorem rawBracket_modeDerivation_right (A : FormalVertexAxioms 𝕜 V)
    (x y : ℤ →₀ V) :
    rawBracket A x (A.modeDerivation y) = A.modeDerivation (rawBracket A x y) := by
  have h : (rawBracket A).compl₂ A.modeDerivation =
      (rawBracket A).compr₂ A.modeDerivation := by
    apply Finsupp.lhom_ext
    intro m a
    apply Finsupp.lhom_ext
    intro k b
    simpa only [LinearMap.compl₂_apply, LinearMap.compr₂_apply] using
      rawBracket_single_modeDerivation_right A m k a b
  exact LinearMap.congr_fun₂ h x y

end TauCeti.FormalVertexAxioms.ModeQuotient
