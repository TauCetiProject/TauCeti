/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Translation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Theta products along a tight frame

When the pullbacks of the component forms add to the source form, normalized translation of a
product is the product of the normalized translations. In complex coordinates, the weighted
frame identity computes the sum of the forms; it therefore gives the automorphy of products of
one-variable sections at the standard Hermitian form.

The frame and translation identities correspond to
`New.Parameters.sum_pullForm_resolutionLinearForm_apply` and
`New.Parameters.normalizedShift_prod_comp_of_mem_lattice` in [lsernau/grh-lean][tight-frames].

[tight-frames]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Vacuum/TightFrames.lean
-/

public section

open Complex Finset Matrix
open scoped Real

namespace TauCeti.AppellHumbertData

variable {ι : Type*} [Fintype ι]

section Pullbacks

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {L : Submodule ℤ V} {M : ι → Submodule ℤ W}

/-- A sum of pulled-back forms induces the sum of their pulled-back Riemann forms. -/
theorem riemannForm_eq_sum_comp (D : AppellHumbertData L) (E : ∀ i, AppellHumbertData (M i))
    (A : ι → V →L[ℂ] W) (hform : ∀ x y, D.form x y = ∑ i, (E i).form (A i x) (A i y))
    (x y : V) : D.riemannForm x y = ∑ i, (E i).riemannForm (A i x) (A i y) := by
  simp only [riemannForm_apply, hform, ← sum_sub_distrib]
  rw [← Complex.imLm_coe, map_sum, Finset.sum_div]

/-- Normalized translation commutes with a product of pullbacks when the forms add and the
linear maps intertwine the normalizing endomorphisms at the translation vector. No condition on
periods or on the input functions is needed for this identity. -/
theorem normalizedTranslate_prod_comp (D : AppellHumbertData L)
    (E : ∀ i, AppellHumbertData (M i)) (A : ι → V →L[ℂ] W)
    (b : V →L[ℂ] V) (b' : ι → W →L[ℂ] W) (u : V) (f : ι → W → ℂ)
    (hform : ∀ x y, D.form x y = ∑ i, (E i).form (A i x) (A i y))
    (hb : ∀ i, A i (b u) = b' i (A i u)) :
    D.normalizedTranslate b u (fun z ↦ ∏ i, f i (A i z)) =
      fun z ↦ ∏ i, (E i).normalizedTranslate (b' i) (A i u) (f i) (A i z) := by
  have hphase : (π * D.riemannForm u (b u) : ℝ) =
      ∑ i, π * (E i).riemannForm (A i u) (b' i (A i u)) := by
    rw [D.riemannForm_eq_sum_comp E A hform, mul_sum]
    simp only [hb]
  have hexp (z : V) : -(D.form u z + D.form u u / 2) =
      ∑ i, -((E i).form (A i u) (A i z) + (E i).form (A i u) (A i u) / 2) := by
    simp only [hform, sum_neg_distrib, sum_add_distrib, Finset.sum_div]
  funext z
  simp only [normalizedTranslate_apply, Pi.smul_apply, smul_eq_mul, twistedTranslate_apply,
    Circle.coe_exp, map_add, hexp, hphase, ofReal_sum, sum_mul, exp_sum, prod_inv_distrib,
    prod_mul_distrib]

/-- A product of pullbacks of sections is a section for a datum with the sum of the pulled-back
forms and the product of the pulled-back semicharacters. -/
theorem prod_comp_mem_thetaSpace (D : AppellHumbertData L) (E : ∀ i, AppellHumbertData (M i))
    (A : ι → V →L[ℂ] W) (hL : ∀ i (l : L), A i l ∈ M i) {f : ι → W → ℂ}
    (hf : ∀ i, f i ∈ (E i).thetaSpace)
    (hform : ∀ x y, D.form x y = ∑ i, (E i).form (A i x) (A i y))
    (hχ : ∀ l : L, D.semichar l = ∏ i, (E i).semichar ⟨A i l, hL i l⟩) :
    (fun z ↦ ∏ i, f i (A i z)) ∈ D.thetaSpace := by
  refine (D.mem_thetaSpace_iff).mpr ⟨?_, fun l z ↦ ?_⟩
  · classical
    have hprod : Differentiable ℂ (fun w : ι → ℂ ↦ ∏ i, w i) :=
      fun _ ↦ (hasFDerivAt_finsetProd (u := univ)).differentiableAt
    exact hprod.comp (differentiable_pi.mpr fun i ↦
      (differentiable_of_mem_thetaSpace (hf i)).comp (A i).differentiable)
  · have hshift (i : ι) : f i (A i z + A i l) =
        (E i).factor ⟨A i l, hL i l⟩ (A i z) * f i (A i z) :=
      apply_add_of_mem_thetaSpace (hf i) ⟨A i l, hL i l⟩ (A i z)
    have hcoe : (↑(∏ i, (E i).semichar ⟨A i l, hL i l⟩) : ℂ) =
        ∏ i, ((E i).semichar ⟨A i l, hL i l⟩ : ℂ) := map_prod Circle.coeHom _ _
    simp only [map_add, hshift, factor_def, hχ, hcoe, hform, Finset.sum_div, ← sum_add_distrib,
      exp_sum, prod_mul_distrib, mul_assoc]

/-- If the pulled-back forms add and the maps intertwine the normalizing endomorphisms on the
periods, then the product of pullbacks of sections has the canonical semicharacter of the sum.
The canonical phases are used only on the indicated period subgroups. -/
theorem prod_comp_mem_thetaSpace_of_canonical (D : AppellHumbertData L)
    (E : ∀ i, AppellHumbertData (M i)) (A : ι → V →L[ℂ] W)
    (b : V →L[ℂ] V) (b' : ι → W →L[ℂ] W) (hL : ∀ i (l : L), A i l ∈ M i)
    {f : ι → W → ℂ} (hf : ∀ i, f i ∈ (E i).thetaSpace)
    (hform : ∀ x y, D.form x y = ∑ i, (E i).form (A i x) (A i y))
    (hb : ∀ i (l : L), A i (b l) = b' i (A i l))
    (hD : ∀ l : L, D.semichar l = Circle.exp (π * D.riemannForm l (b l)))
    (hE : ∀ i (l : L), (E i).semichar ⟨A i l, hL i l⟩ =
      Circle.exp (π * (E i).riemannForm (A i l) (b' i (A i l)))) :
    (fun z ↦ ∏ i, f i (A i z)) ∈ D.thetaSpace := by
  apply D.prod_comp_mem_thetaSpace E A hL hf hform
  intro l
  apply Subtype.ext
  have hp := map_prod Circle.coeHom
    (fun i ↦ (E i).semichar ⟨A i l, hL i l⟩) (univ : Finset ι)
  rw [hD, D.riemannForm_eq_sum_comp E A hform, mul_sum]
  calc
    _ = ∏ i, ((E i).semichar ⟨A i l, hL i l⟩ : ℂ) := by
      simp only [hE, hb, Circle.coe_exp, ofReal_sum, sum_mul, exp_sum]
    _ = _ := hp.symm

end Pullbacks

open scoped Matrix in
/-- Pull back one-variable sections of degrees `m i` along the rows of a scaled tight frame.
If the rows carry the periods into the one-variable period subgroup, the product is a section
for the standard form and its canonical semicharacter. The frame normalization
`c • (Aᴴ * diagonal m * A) = 1` accounts both for the scalar `c` in the one-variable form and for
the degrees. A common scalar endomorphism defines the canonical phases on both sides. -/
theorem prod_mulVec_mem_thetaSpace_of_tightFrame {n : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq ι] {L : Submodule ℤ (n → ℂ)} {M : Submodule ℤ ℂ}
    (D : AppellHumbertData L) (E : AppellHumbertData M) (A : Matrix ι n ℂ)
    (m : ι → ℕ) (c a : ℂ) {f : ι → ℂ → ℂ} (hf : ∀ i, f i ∈ (m i • E).thetaSpace)
    (hL : ∀ i (l : L), (A *ᵥ (l : n → ℂ)) i ∈ M)
    (hA : c • (Aᴴ * diagonal (fun i ↦ (m i : ℂ)) * A) = 1)
    (hD : ∀ x y, D.form x y = star x ⬝ᵥ y)
    (hE : ∀ x y, E.form x y = c * (star x * y))
    (hχD : ∀ l : L, D.semichar l = Circle.exp (π * D.riemannForm l (a • (l : n → ℂ))))
    (hχE : ∀ l : M, E.semichar l = Circle.exp (π * E.riemannForm l (a * (l : ℂ)))) :
    (fun z ↦ ∏ i, f i ((A *ᵥ z) i)) ∈ D.thetaSpace := by
  let r (i : ι) : (n → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp A.mulVecLin.toContinuousLinearMap
  have hr (i : ι) (z : n → ℂ) : r i z = (A *ᵥ z) i := by
    simp [r]
  simp_rw [← hr]
  refine D.prod_comp_mem_thetaSpace_of_canonical (fun i ↦ m i • E) r
    (a • ContinuousLinearMap.id ℂ _) (fun _ ↦ a • ContinuousLinearMap.id ℂ _)
    (fun i l ↦ (hr i l).symm ▸ hL i l) hf ?_ ?_ ?_ ?_
  · intro x y
    rw [hD]
    simp only [form_nsmul, _root_.smul_apply, hr]
    simp only [hE, nsmul_eq_mul]
    calc
      star x ⬝ᵥ y = star x ⬝ᵥ ((c • (Aᴴ * diagonal (fun i ↦ (m i : ℂ)) * A)) *ᵥ y) := by
        rw [hA, one_mulVec]
      _ = c * (star (A *ᵥ x) ⬝ᵥ (diagonal (fun i ↦ (m i : ℂ)) *ᵥ (A *ᵥ y))) := by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec, star_mulVec]
      _ = _ := by
        rw [dotProduct, mul_sum]
        exact sum_congr rfl fun i _ ↦ by rw [Pi.star_apply, mulVec_diagonal]; ring
  · intro i l
    simp [map_smul]
  · simpa only [_root_.smul_apply, ContinuousLinearMap.id_apply] using hχD
  · intro i l
    rw [semichar_nsmul, Pi.pow_apply, hχE, ← Circle.exp_nsmul]
    simp [riemannForm_nsmul, _root_.smul_apply, smul_eq_mul, nsmul_eq_mul, mul_left_comm]

end TauCeti.AppellHumbertData
