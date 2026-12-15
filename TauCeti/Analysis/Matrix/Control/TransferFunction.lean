/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Control.TransferFunction
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Set
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Topology.Instances.Matrix

/-!
# First-order interpolation of projected transfer functions

Let `K = s • E - A`. At a parameter value `p`, suppose both the full pencil `K` and the
reduced pencil `Wᵀ K V` are invertible. Assume the trial space contains the solution of
`K x = B b` and the test space contains the transpose of the row `lᵀ C K⁻¹` at `p`.

The frequency and the system matrices may vary together. If `K` and `B` are entrywise
differentiable at `p` and `C` is continuous there, the full and reduced scalar responses
in directions `b` and `l` agree at `p` and their difference has zero differential there.

Choose a trial state that solves the full system at `p` and keep it fixed nearby. The
transfer error pairs its residual with the error in the dual row. Both factors vanish at
`p`. The residual is differentiable and the dual error is continuous, so their product
has zero derivative. This avoids differentiating the inverse and only requires continuity
of the output matrix.

## Main results

* `Matrix.hasFDerivAt_sub_bitangential_zero`: the transfer error has zero differential.
* `Matrix.fderiv_bitangential_eq`: equality of the `fderiv` values at `p`.
* `Matrix.deriv_bitangential_eq`: Hermite interpolation in the frequency variable.

## References

* P. Benner, S. Gugercin and K. Willcox, *A Survey of Projection-Based Model Reduction Methods
  for Parametric Dynamical Systems*, SIAM Review 57 (2015), Theorem 3.1(c), p. 498.
-/

public section

open Filter Topology

namespace Matrix

variable {𝕜 𝕃 P : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕃]
  [NormedAlgebra 𝕜 𝕃] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {n r m q : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  [Fintype m] [Fintype q]

/-- Continuity of the two dual rows and local regularity of the two pencils. -/
private theorem continuousAt_dual_error {X R : Type*} [TopologicalSpace X]
    [Field R] [TopologicalSpace R] [IsTopologicalRing R] [ContinuousInv₀ R] [T1Space R]
    (V W : Matrix n r R)
    (E A : X → Matrix n n R) (C : X → Matrix q n R) (s : X → R) {p : X}
    (hK : IsUnit (s p • E p - A p).det)
    (hKr : IsUnit (s p • (Wᵀ * E p * V) - Wᵀ * A p * V).det)
    (hc : ContinuousAt (fun t => s t • E t - A t) p) (hC : ContinuousAt C p) (l : q → R) :
    ContinuousAt (fun t => l ᵥ* transferFunction (E t) (A t) (1 : Matrix n n R) (C t) (s t) -
      l ᵥ* reducedTransfer V W (E t) (A t) 1 (C t) (s t)) p ∧
    ∀ᶠ t in 𝓝 p, IsUnit (s t • E t - A t).det ∧
      IsUnit (s t • (Wᵀ * E t * V) - Wᵀ * A t * V).det := by
  let K := fun t => s t • E t - A t
  have hr : ContinuousAt (fun t => Wᵀ * K t * V) p :=
    (((continuous_const (y := Wᵀ)).matrix_mul continuous_id).matrix_mul
      (continuous_const (y := V))).continuousAt.comp hc
  simp only [smul_sub_mul_mul] at hKr ⊢
  constructor
  · have hi : ContinuousAt (fun t => (K t)⁻¹) p := hc.matrix_inv hK.ne_zero
    have hj := hr.matrix_inv hKr.ne_zero
    have hf : Continuous (fun a : Matrix q n R × Matrix n n R => l ᵥ* (a.1 * a.2)) :=
      continuous_const.matrix_vecMul (continuous_fst.matrix_mul continuous_snd)
    have hg : Continuous (fun a : Matrix q n R × Matrix r r R =>
        l ᵥ* (a.1 * V * a.2 * Wᵀ)) :=
      continuous_const.matrix_vecMul (((continuous_fst.matrix_mul continuous_const).matrix_mul
        continuous_snd).matrix_mul continuous_const)
    simp only [reducedTransfer_eq, transferFunction_def, Matrix.mul_one]
    have h₁ := hf.continuousAt.comp (hC.prodMk hi)
    have h₂ := hg.continuousAt.comp (hC.prodMk hj)
    simpa only [Function.comp_def, Pi.sub_def, K] using h₁.sub h₂
  · filter_upwards [hc.tendsto.eventually_matrix_det_ne_zero hK.ne_zero,
      hr.tendsto.eventually_matrix_det_ne_zero hKr.ne_zero] with t ht ht'
    exact ⟨ht.isUnit, ht'.isUnit⟩

/-- At a point of two-sided interpolation, the bitangential error has zero differential.
The frequency and the system matrices can vary together. Only continuity is needed for
the output matrix. The separate coefficients of the pencil need not be differentiable. -/
theorem hasFDerivAt_sub_bitangential_zero
    (V W : Matrix n r 𝕃) (E A : P → Matrix n n 𝕃) (B : P → Matrix n m 𝕃)
    (C : P → Matrix q n 𝕃) (s : P → 𝕃) {p : P}
    (hd : ∀ i j, DifferentiableAt 𝕜 (fun t => s t * E t i j - A t i j) p)
    (hB : ∀ i j, DifferentiableAt 𝕜 (fun t => B t i j) p) (hC : ContinuousAt C p)
    (hK : IsUnit (s p • E p - A p).det)
    (hKr : IsUnit (s p • (Wᵀ * E p * V) - Wᵀ * A p * V).det) (b : m → 𝕃) (l : q → 𝕃)
    (hV : (s p • E p - A p)⁻¹ *ᵥ (B p *ᵥ b) ∈ LinearMap.range V.mulVecLin)
    (hW : l ᵥ* (C p * (s p • E p - A p)⁻¹) ∈ LinearMap.range W.mulVecLin) :
    HasFDerivAt (fun t => l ⬝ᵥ (transferFunction (E t) (A t) (B t) (C t) (s t) *ᵥ b) -
      l ⬝ᵥ (reducedTransfer V W (E t) (A t) (B t) (C t) (s t) *ᵥ b)) (0 : P →L[𝕜] 𝕃) p := by
  let K := fun t => s t • E t - A t
  have hc : ContinuousAt K p :=
    Matrix.tendsto_iff_tendsto_apply.mpr fun i j => (hd i j).continuousAt
  obtain ⟨v, hv⟩ := hV
  rw [mulVecLin_apply] at hv
  let d := fun t => l ᵥ* transferFunction (E t) (A t) (1 : Matrix n n 𝕃) (C t) (s t) -
    l ᵥ* reducedTransfer V W (E t) (A t) 1 (C t) (s t)
  let u := fun t => B t *ᵥ b - K t *ᵥ (V *ᵥ v)
  have hu : u p = 0 := by
    simp only [u, K, hv, mulVec_nonsing_inv_mulVec hK, sub_self]
  have hzero : d p = 0 :=
    sub_eq_zero.mpr (vecMul_transferFunction_eq_of_mem_range V W (E p) (A p) 1 (C p) hK hKr l hW)
  obtain ⟨hcont, he⟩ := continuousAt_dual_error V W E A C s hK hKr hc hC l
  have hdu (i : n) : DifferentiableAt 𝕜 (fun t => u t i) p := by
    simp only [u, K, Pi.sub_apply, mulVec, dotProduct]
    exact (DifferentiableAt.fun_sum fun j _ => (hB i j).mul_const (b j)).sub
      (DifferentiableAt.fun_sum fun j _ => (hd i j).mul_const ((V *ᵥ v) j))
  have hz (i : n) : HasFDerivAt (fun t => u t i * d t i) (0 : P →L[𝕜] 𝕃) p := by
    have hdi : ContinuousAt (fun t => d t i) p := (continuous_apply i).continuousAt.comp hcont
    have h := (hdu i).hasFDerivAt.smul_of_eq_zero hdi (by rw [hu, Pi.zero_apply])
    simpa only [smul_eq_mul, hzero, Pi.zero_apply, ContinuousLinearMap.smulRight_zero] using h
  have hsum : HasFDerivAt (fun t => u t ⬝ᵥ d t) (0 : P →L[𝕜] 𝕃) p := by
    simpa only [dotProduct, Finset.sum_const_zero] using
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hz i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [he] with t ht
  exact transferFunction_sub_reducedTransfer_eq_dotProduct V W _ _ _ _ ht.1 ht.2 b l v

/-- **Bitangential gradient matching.** The full and projected scalar responses have
equal `fderiv` values at `p`. By `Matrix.hasFDerivAt_sub_bitangential_zero`, their difference
has zero differential at `p`. It follows that either both responses are differentiable there
or neither is. In the latter case, both `fderiv` values are zero by definition. -/
theorem fderiv_bitangential_eq
    (V W : Matrix n r 𝕃) (E A : P → Matrix n n 𝕃) (B : P → Matrix n m 𝕃)
    (C : P → Matrix q n 𝕃) (s : P → 𝕃) {p : P}
    (hd : ∀ i j, DifferentiableAt 𝕜 (fun t => s t * E t i j - A t i j) p)
    (hB : ∀ i j, DifferentiableAt 𝕜 (fun t => B t i j) p) (hC : ContinuousAt C p)
    (hK : IsUnit (s p • E p - A p).det)
    (hKr : IsUnit (s p • (Wᵀ * E p * V) - Wᵀ * A p * V).det) (b : m → 𝕃) (l : q → 𝕃)
    (hV : (s p • E p - A p)⁻¹ *ᵥ (B p *ᵥ b) ∈ LinearMap.range V.mulVecLin)
    (hW : l ᵥ* (C p * (s p • E p - A p)⁻¹) ∈ LinearMap.range W.mulVecLin) :
    fderiv 𝕜 (fun t => l ⬝ᵥ (transferFunction (E t) (A t) (B t) (C t) (s t) *ᵥ b)) p =
      fderiv 𝕜 (fun t => l ⬝ᵥ (reducedTransfer V W (E t) (A t) (B t) (C t) (s t) *ᵥ b)) p := by
  set f := fun t => l ⬝ᵥ (transferFunction (E t) (A t) (B t) (C t) (s t) *ᵥ b)
  set g := fun t => l ⬝ᵥ (reducedTransfer V W (E t) (A t) (B t) (C t) (s t) *ᵥ b)
  have h : HasFDerivAt (f - g) (0 : P →L[𝕜] 𝕃) p :=
    hasFDerivAt_sub_bitangential_zero V W E A B C s hd hB hC hK hKr b l hV hW
  by_cases hg : DifferentiableAt 𝕜 g p
  · simpa using (h.add hg.hasFDerivAt).fderiv
  · have hf : ¬DifferentiableAt 𝕜 f p := fun hf =>
      hg (by simpa using hf.sub h.differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hg]

/-- **Bitangential Hermite interpolation in frequency.** Suppose the full and reduced
pencils are invertible at `s`. If the trial and test spaces contain the right and left
solutions, respectively, the frequency derivatives of the scalar responses agree at `s`. -/
theorem deriv_bitangential_eq (V W : Matrix n r 𝕜) (E A : Matrix n n 𝕜)
    (B : Matrix n m 𝕜) (C : Matrix q n 𝕜) {s : 𝕜} (hK : IsUnit (s • E - A).det)
    (hKr : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V).det) (b : m → 𝕜) (l : q → 𝕜)
    (hV : (s • E - A)⁻¹ *ᵥ (B *ᵥ b) ∈ LinearMap.range V.mulVecLin)
    (hW : l ᵥ* (C * (s • E - A)⁻¹) ∈ LinearMap.range W.mulVecLin) :
    deriv (fun z => l ⬝ᵥ (transferFunction E A B C z *ᵥ b)) s =
      deriv (fun z => l ⬝ᵥ (reducedTransfer V W E A B C z *ᵥ b)) s := by
  have h := fderiv_bitangential_eq (𝕜 := 𝕜) V W (fun _ => E) (fun _ => A)
    (fun _ => B) (fun _ => C) id (p := s)
    (fun i j => (differentiableAt_id.mul_const (E i j)).sub_const (A i j))
    (fun i j => differentiableAt_const (B i j)) continuousAt_const hK hKr b l hV hW
  simp only [id_eq] at h
  rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv, h]

end Matrix
