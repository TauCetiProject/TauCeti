/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor.PolynomialVector
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.RealMatrix

/-!
# Slices of positive polynomial vectors

Let `D` split `V` over `V₀`, let `g` be adapted to `t`, and let `F = (F_l, F_k, F_ι)` be the frames
of `D` seen from `g` and scaled by `t`. Let `P` be a polynomial in the variables of positive
sign. In the real mixed model of `g` (`TauCeti.IsotropicSplitting.IsAdapted.mixedModel`), the value
at `u` of the slice at `a` of the Fock vector `v_P` is the value of `v_P` itself at the point
`Φ(F_ι) u - (Φ(F_l) a + Φ(F_k) a)`.

## Main results

* `TauCeti.IsotropicSplitting.IsAdapted.mixedModel_slice_polyVector_apply`: the slices of `v_P`.
* `TauCeti.IsotropicSplitting.IsAdapted.realSliceZeroTerm_polyVector_apply`: a slice of `v_P`
  followed by a real zero term.

## References

Ported from `New.slice_realHeisenbergOp_vacElem_apply` and `New.slice_polyVector_apply` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
The source treats the point `1`; the slice followed by a zero term is added here.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  [DecidableEq (InfinitePlace E)]

/-- Let `y` be fixed by the matrix of the signs of `V`. In the real mixed model of an adapted point,
the value at `u` of the slice at `a` of the translate `ϱ(y) e` of the vacuum is the value of
`ϱ(y) e` at `Φ(F_ι) u - (Φ(F_l) a + Φ(F_k) a)`. The slice is a multiple of a translate `ϱ(w) e` of
the small vacuum by a vector `w` fixed by the matrix of the signs of `V₀`. -/
private theorem IsAdapted.mixedModel_slice_heisenbergRep_vacuum (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) (a : InfinitePlace E × p → ℂ)
    {y : InfinitePlace E × n → ℂ}
    (hy : Fock.signMatrix (Fock.blockSign (InfinitePlace E) s) *ᵥ y = y) :
    ∃ (k : ℂ) (w : InfinitePlace E × n₀ → ℂ),
      Fock.signMatrix (Fock.blockSign (InfinitePlace E) s₀) *ᵥ w = w ∧
      (hg.mixedModel W h₄ h₇ hT hT0).slice a
        (ReproducingModel.heisenbergRep y ReproducingModel.vacuum) =
          k • ReproducingModel.heisenbergRep w ReproducingModel.vacuum ∧
      ∀ u, (hg.mixedModel W h₄ h₇ hT hT0).slice a
        (ReproducingModel.heisenbergRep y ReproducingModel.vacuum) u =
          (ReproducingModel.heisenbergRep y ReproducingModel.vacuum :
            Fock.FockSpace (Fock.blockSign (InfinitePlace E) s))
            (Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ u -
              (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a +
                Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ a)) := by
  obtain ⟨c, w, hw, h_eq⟩ := hg.exists_realMatrixL_add_realMatrixI_add_realMatrixK_eq Φ hy
  have h_slice := (hg.mixedModel W h₄ h₇ hT hT0).slice_heisenbergRep a c w c
    ReproducingModel.vacuum
  rw [IsAdapted.mixedModel_L, IsAdapted.mixedModel_I, IsAdapted.mixedModel_K, h_eq,
    Fock.MixedModel.slice_vacuum, map_smul, smul_smul] at h_slice
  refine ⟨_, w, hw, h_slice, fun u ↦ ?_⟩
  have h_pt : Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ u -
      (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a +
        Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ a) =
      Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ (-a) +
        Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ u +
          Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ (-a) := by
    rw [mulVec_neg, mulVec_neg]
    abel
  -- Both sides are exponentials: compare the exponents with the inner products of the frames.
  rw [h_slice, ReproducingModel.smul_apply,
    Fock.heisenbergRep_vacuum_apply_of_signMatrix_mulVec_eq hw,
    Fock.heisenbergRep_vacuum_apply_of_signMatrix_mulVec_eq hy, Fock.heisenbergDatum_apply,
    Fock.signMatrix_one, one_mulVec, one_mulVec, ← Complex.exp_add, ← Complex.exp_add, h_pt]
  conv_rhs => rw [← h_eq]
  rw [hg.star_realMatrixL_add_realMatrixI_add_realMatrixK_dotProduct Φ,
    hg.star_realMatrixL_add_realMatrixI_add_realMatrixK_dotProduct Φ,
    hg.star_realMatrixL_add_realMatrixI_add_realMatrixK_dotProduct Φ]
  congr 1
  simp only [two_nsmul, star_add, star_neg, add_dotProduct, dotProduct_add, neg_dotProduct,
    dotProduct_neg]
  ring

/-- **Slices of positive polynomial vectors.** Let `P` be a polynomial in the variables of positive
sign. In the real mixed model of an adapted point, the value at `u` of the slice at `a` of the Fock
vector `v_P` is the value of `v_P` at `Φ(F_ι) u - (Φ(F_l) a + Φ(F_k) a)`. -/
theorem IsAdapted.mixedModel_slice_polyVector_apply (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) (a : InfinitePlace E × p → ℂ)
    {P : MvPolynomial (InfinitePlace E × n) ℂ}
    (hP : P ∈ supported ℂ {i | Fock.blockSign (InfinitePlace E) s i = 1})
    (u : InfinitePlace E × n₀ → ℂ) :
    (hg.mixedModel W h₄ h₇ hT hT0).slice a (Fock.polyVector _ P) u =
      Fock.polyVector (Fock.blockSign (InfinitePlace E) s) P
        (Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ u -
          (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a +
            Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ a)) := by
  suffices h : (ReproducingModel.evalCLM u ∘L (hg.mixedModel W h₄ h₇ hT hT0).slice a)
      (Fock.polyVector _ P) = ReproducingModel.evalCLM _ (Fock.polyVector _ P) by
    simpa only [ContinuousLinearMap.comp_apply, ReproducingModel.evalCLM_apply] using h
  refine Fock.map_polyVector_eq_of_mem_supported (fun y hy ↦ ?_) hP
  obtain ⟨-, -, -, -, h⟩ := hg.mixedModel_slice_heisenbergRep_vacuum W h₄ h₇ hT hT0 a
    (Fock.signMatrix_mulVec_eq_of_forall_eq_zero hy)
  simpa only [ContinuousLinearMap.comp_apply, ReproducingModel.evalCLM_apply] using h u

variable {n₁ q : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q]
  {s₁ : n₁ → ℤˣ} {V₁ : FramedHermitianSpace E s₁} {D₂ : IsotropicSplitting V₀.gram V₁.gram q}
  {g₂ : adelicUnitaryGroup E s₀} {t₂ : GL q (InfiniteAdeleRing E) × GL q 𝔸ᶠ[E]}
  {T₂ : ((q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) → W.spaceOfData s₀ →L[ℂ] W.spaceOfData s₁}

/-- **A slice followed by a zero term on positive polynomial vectors.** Let `P` be a polynomial in
the variables of positive sign, and let `F` and `F'` be the frames of `D` and of the splitting `D₂`
of its core. The value at `u` of the real slice at `a` followed by the real zero term of the Fock
vector `v_P` is the value of `v_P` at `Φ(F_ι) Φ(F'_ι) u - (Φ(F_l) a + Φ(F_k) a)`. -/
theorem IsAdapted.realSliceZeroTerm_polyVector_apply (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) (hT₂ : D₂.IsMixedLaw W T₂) (hg₂ : D₂.IsAdapted g₂ t₂)
    (hT₂0 : T₂ 0 ≠ 0) (a : InfinitePlace E × p → ℂ) {P : MvPolynomial (InfinitePlace E × n) ℂ}
    (hP : P ∈ supported ℂ {i | Fock.blockSign (InfinitePlace E) s i = 1})
    (u : InfinitePlace E × n₁ → ℂ) :
    hg.realSliceZeroTerm W h₄ h₇ hT hT0 hT₂ hg₂ hT₂0 a (Fock.polyVector _ P) u =
      Fock.polyVector (Fock.blockSign (InfinitePlace E) s) P
        (Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ
            (Φ.realMatrixI (D₂.adelicFramesAt g₂ t₂).1 *ᵥ u) -
          (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a +
            Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ a)) := by
  suffices h : (ReproducingModel.evalCLM u ∘L hg.realSliceZeroTerm W h₄ h₇ hT hT0 hT₂ hg₂ hT₂0 a)
      (Fock.polyVector _ P) = ReproducingModel.evalCLM _ (Fock.polyVector _ P) by
    simpa only [ContinuousLinearMap.comp_apply, ReproducingModel.evalCLM_apply] using h
  refine Fock.map_polyVector_eq_of_mem_supported (fun y hy ↦ ?_) hP
  obtain ⟨k, w, hw, h_slice, h_val⟩ := hg.mixedModel_slice_heisenbergRep_vacuum W h₄ h₇ hT hT0 a
    (Fock.signMatrix_mulVec_eq_of_forall_eq_zero hy)
  obtain ⟨-, -, -, -, h₂⟩ := hg₂.mixedModel_slice_heisenbergRep_vacuum W h₄ h₇ hT₂ hT₂0 0 hw
  rw [ContinuousLinearMap.comp_apply, ReproducingModel.evalCLM_apply,
    ReproducingModel.evalCLM_apply, IsAdapted.realSliceZeroTerm_def,
    ContinuousLinearMap.comp_apply, ← h_val, h_slice, map_smul, ReproducingModel.smul_apply,
    ReproducingModel.smul_apply, h₂, mulVec_zero, mulVec_zero, add_zero, sub_zero]

end IsotropicSplitting

end TauCeti
