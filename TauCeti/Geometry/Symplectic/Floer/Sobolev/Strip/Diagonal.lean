/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.ScalarCauchyRiemann
import Mathlib.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Sobolev.Strip.Frame
import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Diagonal Cauchy–Riemann operators on the strip

For a finite family `λ_j` of measurable bounded functions of `s`, the operator
`∂s + i ∂t - diag (λ s)` on functions on the strip `ℝ × [0, 1]` with values in `ι → ℂ` and real
boundary values is the direct sum of the scalar operators `∂s + i ∂t - λ_j(s)`,
`TauCeti.StripSobolev.scalarCauchyRiemann (λ j)`. This file proves the corresponding statement for
the realizations from `W^{1,2}` to `L²`: the spaces of tuples are products, and the operator acts on
each factor (`TauCeti.StripSobolev.exists_equiv_pi_jetOperator_diagonalCauchyRiemannJetCoeff`).

## Main definitions

* `TauCeti.StripSobolev.diagonalCauchyRiemannJetCoeff`: the coefficients of
  `∂s + i ∂t - diag (λ s)`.

## Main results

* `TauCeti.StripSobolev.exists_equiv_pi_jetOperator_diagonalCauchyRiemannJetCoeff`: the splitting.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C (real Cauchy–Riemann operators and direct sums).
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

local notation "ℓ" => Submodule.span ℝ {(1 : ℂ)}

variable {ι : Type*} [Fintype ι]

local notation "ℓι" => Submodule.pi (R := ℝ) (univ : Set ι) fun _ ↦ ℓ

omit [Fintype ι] in
/-- A tuple lies in the product of the real lines when its entries are real. -/
private theorem mem_pi_span_one_iff {x : ι → ℂ} : x ∈ ℓι ↔ ∀ j, x j ∈ ℓ := by
  simp only [Submodule.mem_pi, mem_univ, true_implies]

/-- The coefficients of `∂s + i ∂t - diag (λ s)` on functions with values in `ι → ℂ`. -/
def diagonalCauchyRiemannJetCoeff (lam : ι → ℝ → ℝ) (z : ℝ × ℝ) :
    (ι → ℂ) × (ι → ℂ) × (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  firstOrderJetCoeff (LinearMap.toContinuousLinearMap
    (AlmostComplexStructure.ofComplexModule (ι → ℂ)).toLinearMap)
    (.pi fun j ↦ -lam j z.1 • .proj j)

/-- The operator `∂s + i ∂t - diag (λ s)` in coordinates. -/
@[simp]
theorem diagonalCauchyRiemannJetCoeff_apply (lam : ι → ℝ → ℝ) (z : ℝ × ℝ)
    (v : (ι → ℂ) × (ι → ℂ) × (ι → ℂ)) (j : ι) :
    diagonalCauchyRiemannJetCoeff lam z v j =
      v.2.1 j + Complex.I * v.2.2 j - lam j z.1 * v.1 j := by
  simp [diagonalCauchyRiemannJetCoeff, sub_eq_add_neg]

section DecidableEq

variable [DecidableEq ι]

/-- The inclusion of the `j`-th coordinate line of `ι → ℂ`. -/
private def inclCLM (j : ι) : ℂ →L[ℝ] (ι → ℂ) := .single ℝ (fun _ : ι ↦ ℂ) j

private theorem sum_inclCLM (x : ι → ℂ) : ∑ j, inclCLM j (x j) = x := by
  simp [inclCLM, Finset.univ_sum_single]

/-- The zeroth-order term of `∂s + i ∂t - diag (λ s)` as a sum over the coordinates. -/
private theorem pi_neg_smul_proj_eq_sum (lam : ι → ℝ → ℝ) (z : ℝ × ℝ) :
    (ContinuousLinearMap.pi fun j ↦ -lam j z.1 • .proj j : (ι → ℂ) →L[ℝ] (ι → ℂ)) =
      ∑ j, -lam j z.1 • (inclCLM j).comp (.proj j) := by
  ext x i
  simp [inclCLM, Finset.sum_apply, Pi.single_apply]

end DecidableEq

/-- For measurable and bounded `λ` the coefficients of `∂s + i ∂t - diag (λ s)` are essentially
bounded. -/
theorem memLp_diagonalCauchyRiemannJetCoeff {lam : ι → ℝ → ℝ} (hlam : ∀ j, Measurable (lam j))
    {K : ℝ} (hK : ∀ j s, ‖lam j s‖ ≤ K) :
    MemLp (diagonalCauchyRiemannJetCoeff lam) ∞ stripMeasure := by
  classical
  refine memLp_top_firstOrderJetCoeff (memLp_top_const _) ?_
  simp only [pi_neg_smul_proj_eq_sum]
  refine memLp_top_of_bound (C := ∑ j, K * ‖(inclCLM j).comp (.proj j : (ι → ℂ) →L[ℝ] ℂ)‖)
    (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((hlam j).comp measurable_fst).neg.aestronglyMeasurable.smul_const _)
    (.of_forall fun z ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, norm_neg]
  gcongr
  exact hK j _

omit [Fintype ι] in
private theorem norm_fderiv_const_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (A : W)
    (z : ℝ × ℝ) : ‖fderiv ℝ (fun _ : ℝ × ℝ ↦ A) z‖ ≤ 0 := by
  simp

/-- Reading a complex function in a constant frame `A`, real on the boundary lines. -/
private def constFrameL {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Submodule ℝ V} {G : Submodule ℝ W}
    (A : V →L[ℝ] W) (hA : MapsTo A F G) : H1 F F →L[ℝ] H1 G G :=
  frameL (Φ := fun _ ↦ A) contDiff_const
    (fun _ ↦ frame_mem_testSection_of_mapsTo contDiff_const (fun _ ↦ hA) fun _ ↦ hA)
    (fun _ ↦ le_rfl) (B' := 0) fun _ ↦ norm_fderiv_const_le A _

/-- A constant frame acts on each component of a jet. -/
private theorem coeFn_constFrameL {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Submodule ℝ V} {G : Submodule ℝ W}
    (A : V →L[ℝ] W) (hA : MapsTo A F G) (x : H1 F F) :
    (constFrameL A hA x : Lp (W × W × W) 2 stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ (A ((x : Lp (V × V × V) 2 stripMeasure) z).1,
        A ((x : Lp (V × V × V) 2 stripMeasure) z).2.1,
        A ((x : Lp (V × V × V) 2 stripMeasure) z).2.2) := by
  rw [constFrameL, coe_frameL]
  filter_upwards [coeFn_jetOperator (memLp_frameJetCoeff (Φ := fun _ ↦ A) contDiff_const
    (fun _ ↦ le_rfl) (B' := 0) fun _ ↦ norm_fderiv_const_le A _)
    (x : Lp (V × V × V) 2 stripMeasure)] with z h
  rw [h, frameJetCoeff_const, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
    ContinuousLinearMap.coe_prodMap', Prod.map_apply]

section DecidableEq

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The inclusion of a coordinate line is real on real numbers. -/
private theorem mapsTo_inclCLM (j : ι) : MapsTo (inclCLM j) ℓ ℓι := fun x hx ↦
  mem_pi_span_one_iff.2 fun i ↦ by
    rcases eq_or_ne i j with rfl | h
    · simpa [inclCLM] using hx
    · simp [inclCLM, h]

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinates of a real tuple are real. -/
private theorem mapsTo_proj (j : ι) : MapsTo (ContinuousLinearMap.proj j : (ι → ℂ) →L[ℝ] ℂ) ℓι ℓ :=
  fun _ hx ↦ mem_pi_span_one_iff.1 hx j

omit [DecidableEq ι] in
/-- A finite sum in `L²` is computed pointwise almost everywhere. -/
private theorem coeFn_sum_ae_eq {W : Type*} [NormedAddCommGroup W] (u : ι → Lp W 2 stripMeasure)
    {f : ι → ℝ × ℝ → W} (h : ∀ j, u j =ᵐ[stripMeasure] f j) :
    (∑ j, u j : Lp W 2 stripMeasure) =ᵐ[stripMeasure] fun z ↦ ∑ j, f j z := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ u, ae_all_iff.2 h] with z h₁ h₂
  rw [h₁, Finset.sum_apply, Finset.sum_congr rfl fun j _ ↦ h₂ j]

/-- The Sobolev function with values in `ι → ℂ` with the given coordinates. -/
private def piH1 : (ι → H1 ℓ ℓ) →L[ℝ] H1 ℓι ℓι :=
  ∑ j, (constFrameL (inclCLM j) (mapsTo_inclCLM j)).comp (.proj j)

/-- The coordinates of a Sobolev function with values in `ι → ℂ`. -/
private def coordH1 : H1 ℓι ℓι →L[ℝ] (ι → H1 ℓ ℓ) :=
  .pi fun j ↦ constFrameL (.proj j) (mapsTo_proj j)

/-- The jet of the function with coordinates `x` consists of the jets of the `x j`. -/
private theorem coeFn_piH1 (x : ι → H1 ℓ ℓ) :
    (piH1 x : Lp ((ι → ℂ) × (ι → ℂ) × (ι → ℂ)) 2 stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ (fun j ↦ ((x j : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).1,
        fun j ↦ ((x j : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).2.1,
        fun j ↦ ((x j : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).2.2) := by
  have h : (piH1 x : Lp ((ι → ℂ) × (ι → ℂ) × (ι → ℂ)) 2 stripMeasure) =
      ∑ j, ((constFrameL (inclCLM j) (mapsTo_inclCLM j) (x j) : H1 ℓι ℓι) :
        Lp ((ι → ℂ) × (ι → ℂ) × (ι → ℂ)) 2 stripMeasure) := by
    simp only [piH1, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Submodule.coe_sum]
  rw [h]
  have hj (j : ι) := coeFn_constFrameL (inclCLM j) (mapsTo_inclCLM j) (x j)
  filter_upwards [coeFn_sum_ae_eq _ hj] with z hz
  rw [hz]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [Prod.fst_sum]
    exact sum_inclCLM _
  · rw [Prod.snd_sum, Prod.fst_sum]
    exact sum_inclCLM _
  · rw [Prod.snd_sum, Prod.snd_sum]
    exact sum_inclCLM _

omit [DecidableEq ι] in
/-- The jets of the coordinates of a Sobolev function are the coordinates of its jet. -/
private theorem coeFn_coordH1 (y : H1 ℓι ℓι) (j : ι) :
    (coordH1 y j : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) =ᵐ[stripMeasure] fun z ↦
      (((y : Lp ((ι → ℂ) × (ι → ℂ) × (ι → ℂ)) 2 stripMeasure) z).1 j,
        ((y : Lp ((ι → ℂ) × (ι → ℂ) × (ι → ℂ)) 2 stripMeasure) z).2.1 j,
        ((y : Lp ((ι → ℂ) × (ι → ℂ) × (ι → ℂ)) 2 stripMeasure) z).2.2 j) := by
  have h : coordH1 y j = constFrameL (.proj j) (mapsTo_proj j) y := by
    rw [coordH1, ContinuousLinearMap.pi_apply]
  rw [h]
  exact coeFn_constFrameL _ (mapsTo_proj j) y

/-- Sobolev functions with values in `ι → ℂ` and real boundary values are families of complex
Sobolev functions with real boundary values. -/
private def piH1Equiv : (ι → H1 ℓ ℓ) ≃L[ℝ] H1 ℓι ℓι :=
  .ofContinuousLinearMap piH1 coordH1
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext <| Lp.ext <| by
      filter_upwards [coeFn_piH1 (coordH1 y), ae_all_iff.2 (coeFn_coordH1 y)] with z h₁ h₂
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      refine h₁.trans ?_
      simp only [h₂, Prod.mk.eta])
    (ContinuousLinearMap.ext fun x ↦ funext fun j ↦ Subtype.ext <| Lp.ext <| by
      filter_upwards [coeFn_coordH1 (piH1 x) j, coeFn_piH1 x] with z h₁ h₂
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      refine h₁.trans ?_
      simp only [h₂, Prod.mk.eta])

end DecidableEq

/-- Square-integrable functions with values in `ι → ℂ` are families of square-integrable complex
functions: `MeasureTheory.Lp.piLpEquiv`, read with the sup norm on `ι → ℂ`. -/
private def piL2Equiv : (ι → Lp ℂ 2 stripMeasure) ≃L[ℝ] Lp (ι → ℂ) 2 stripMeasure :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ Lp ℂ 2 stripMeasure).symm.trans
    ((Lp.piLpEquiv 2 ℝ (fun _ : ι ↦ ℂ) stripMeasure).symm.toContinuousLinearEquiv.trans
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).compLpL 2 stripMeasure))

/-- The function with coordinates `x j` is computed pointwise almost everywhere. -/
private theorem coeFn_piL2Equiv (x : ι → Lp ℂ 2 stripMeasure) :
    piL2Equiv x =ᵐ[stripMeasure] fun z j ↦ x j z := by
  filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (e := PiLp.continuousLinearEquiv 2 ℝ
      fun _ : ι ↦ ℂ) ((Lp.piLpEquiv 2 ℝ (fun _ : ι ↦ ℂ) stripMeasure).symm (WithLp.toLp 2 x)),
    Lp.coeFn_piLpEquiv_symm (𝕜 := ℝ) (WithLp.toLp 2 x)] with z h₁ h₂
  rw [piL2Equiv, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    PiLp.coe_symm_continuousLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv, h₁, h₂,
    PiLp.coe_continuousLinearEquiv, WithLp.ofLp_toLp]

/-- **Splitting.** A function with values in `ι → ℂ` is a family of complex functions, for the
Sobolev spaces with real boundary values and for `L²`, and `∂s + i ∂t - diag (λ s)` acts on each of
them as `∂s + i ∂t - λ_j(s)`. -/
theorem exists_equiv_pi_jetOperator_diagonalCauchyRiemannJetCoeff {lam : ι → ℝ → ℝ}
    (hlam : ∀ j, Measurable (lam j)) {K : ℝ} (hK : ∀ j s, ‖lam j s‖ ≤ K) :
    ∃ (e : (ι → H1 ℓ ℓ) ≃L[ℝ] H1 ℓι ℓι)
      (G : (ι → Lp ℂ 2 stripMeasure) ≃L[ℝ] Lp (ι → ℂ) 2 stripMeasure),
      (∀ x, jetOperator 2 stripMeasure (diagonalCauchyRiemannJetCoeff lam)
        (e x : Lp _ 2 stripMeasure) = G fun j ↦ scalarCauchyRiemann (lam j) (x j)) ∧
      ∀ x, (fun z ↦ ((e x : Lp ((ι → ℂ) × (ι → ℂ) × (ι → ℂ)) 2 stripMeasure) z).1)
        =ᵐ[stripMeasure] fun z j ↦ valueL ℓ ℓ 2 (x j) z := by
  classical
  have he (x : ι → H1 ℓ ℓ) := coeFn_piH1 x
  refine ⟨piH1Equiv, piL2Equiv, fun x ↦ Lp.ext ?_, fun x ↦ ?_⟩
  · filter_upwards [coeFn_jetOperator (memLp_diagonalCauchyRiemannJetCoeff hlam hK)
      (piH1 x : Lp _ 2 stripMeasure),
      he x, coeFn_piL2Equiv fun j ↦ scalarCauchyRiemann (lam j) (x j),
      ae_all_iff.2 fun j ↦ coeFn_scalarCauchyRiemann (hlam j) (hK j) (x j)] with z h₁ h₂ h₃ h₄
    refine h₁.trans (.trans ?_ h₃.symm)
    funext j
    rw [h₂]
    exact (diagonalCauchyRiemannJetCoeff_apply lam z _ j).trans (h₄ j).symm
  · filter_upwards [he x, ae_all_iff.2 fun j ↦ coeFn_valueL (x j)] with z h₁ h₂
    exact (congrArg Prod.fst h₁).trans (funext fun j ↦ (h₂ j).symm)

end TauCeti.StripSobolev
