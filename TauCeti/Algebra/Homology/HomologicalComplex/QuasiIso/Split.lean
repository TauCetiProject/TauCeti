/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
import TauCeti.Algebra.Homology.ShortComplex.Splitting.QuasiIso

/-!
# Splitting off the upper degrees of a complex

In a preadditive category with homology, a cochain complex whose
homology projections split above `i` admits a quasi-isomorphism from a complex with zero
differentials out of all degrees at least `i`
(`CochainComplex.exists_quasiIso_d_eq_zero_of_isSplitEpi_homologyπ_gt`).

Use the canonical truncation through `i` and the graded complex of higher homology objects.
The comparison extends the construction of `HomologicalComplex.fromHomologyComplex` in
`TauCeti.Algebra.Homology.Split` by the Tau Ceti contributors, Axel Delaval, Jie Xu and Shitan Xu.
-/

public section

open CategoryTheory Limits ZeroObject HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C]
  [CategoryWithHomology C]

/-- If homology projections split above `i`, the complex admits a quasi-isomorphism
from a complex whose differentials vanish out of every degree at least `i`. -/
theorem exists_quasiIso_d_eq_zero_of_isSplitEpi_homologyπ_gt (K : CochainComplex C ℤ)
    (i : ℤ) (h : ∀ n > i, IsSplitEpi (K.homologyπ n)) :
    ∃ (M : CochainComplex C ℤ) (q : M ⟶ K), QuasiIso q ∧ ∀ n ≥ i, ∀ j, M.d n j = 0 := by
  have : HasZeroObject C := (isZero_kernel_of_mono (𝟙 (K.X i))).hasZeroObject
  -- Use a chosen section above the cutoff, and the zero object elsewhere.
  have aux (n : ℤ) : ∃ (E : C) (e : E ⟶ K.cycles n),
      (i < n → IsIso (e ≫ K.homologyπ n)) ∧ (n ≤ i → IsZero E) := by
    by_cases hn : i < n
    · have := h n hn
      refine ⟨_, section_ (K.homologyπ n), fun _ ↦ ?_, fun hni ↦ (hn.not_ge hni).elim⟩
      rw [IsSplitEpi.id]
      infer_instance
    · exact ⟨0, 0, fun hi ↦ (hn hi).elim, fun _ ↦ isZero_zero C⟩
  choose E e he using aux
  let G := graded (.up ℤ) E
  have hG (n : ℤ) (hn : n ≤ i) : IsZero (G.X n) := by
    rw [graded_X]
    exact (he n).2 hn
  -- The two terms never overlap, so their biproduct exists without any global assumption.
  have (n : ℤ) : HasBinaryBiproduct ((K.truncLE i).X n) (G.X n) := by
    rcases le_or_gt n i with hn | hn
    · exact hasBinaryBiproduct_of_total
        { pt := (K.truncLE i).X n, fst := 𝟙 _, snd := 0, inl := 𝟙 _, inr := 0
          inr_snd := (hG n hn).eq_of_src _ _ } (by simp)
    · have hT := (K.truncLE i).isZero_of_isStrictlyLE i n hn
      exact hasBinaryBiproduct_of_total
        { pt := G.X n, fst := 0, snd := 𝟙 _, inl := 0, inr := 𝟙 _
          inl_fst := hT.eq_of_src _ _ } (by simp)
  refine ⟨K.truncLE i ⊞ G, biprod.desc (K.ιTruncLE i) (K.fromGraded e), ?_, ?_⟩
  · rw [quasiIso_iff]
    intro n
    let b := ShortComplex.Splitting.ofHasBinaryBiproduct (K.truncLE i) G
    rcases le_or_gt n i with hn | hn
    · have : QuasiIsoAt (biprod.inl : K.truncLE i ⟶ K.truncLE i ⊞ G) n :=
        (b.quasiIsoAt_f_iff n).2 (ExactAt.of_isZero (hG n hn))
      rw [← quasiIsoAt_iff_comp_left (biprod.inl : K.truncLE i ⟶ K.truncLE i ⊞ G),
        biprod.inl_desc]
      exact K.quasiIsoAt_ιTruncLE i n hn
    · have : QuasiIsoAt (biprod.inr : G ⟶ K.truncLE i ⊞ G) n :=
        (b.quasiIsoAt_s_iff n).2 ((K.truncLE i).exactAt_of_isLE i n hn)
      rw [← quasiIsoAt_iff_comp_left (biprod.inr : G ⟶ K.truncLE i ⊞ G), biprod.inr_desc]
      exact (K.quasiIsoAt_fromGraded_iff e n).2 ((he n).1 hn)
  · intro n hn j
    by_cases hj : (ComplexShape.up ℤ).Rel n j
    · rw [ComplexShape.up_Rel] at hj
      have hd := ((K.truncLE i).isZero_of_isStrictlyLE i j (by lia)).eq_of_tgt
        ((K.truncLE i).d n j) 0
      apply biprodX_ext_from
      · rw [Hom.comm, hd, zero_comp, comp_zero]
      · rw [Hom.comm, graded_d, zero_comp, comp_zero]
    · exact (K.truncLE i ⊞ G).shape n j hj

end CochainComplex
