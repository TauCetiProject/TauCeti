/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Piecewise
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The index form on piecewise smooth sections

For a continuous piecewise `C^n` curve `γ` on `[a, b]` with `1 ≤ n`, the Riemannian index form
descends to a symmetric real bilinear form `TauCeti.Manifold.piecewiseIndexForm` on
`TauCeti.Manifold.PiecewiseContMDiffSectionAlong`, and restricts to
`TauCeti.Manifold.endpointZeroIndexForm` on `PiecewiseContMDiffSectionAlong.endpointZero`.

When `V` is `C²` on each piece `[τᵢ, τᵢ₊₁]` of a partition of `[a, b]` and `W` is continuous and
piecewise `C¹`, integrating by parts on each piece expresses `indexForm I γ V W a b` as the
endpoint boundary terms minus the interior covariant-derivative jump pairings
`∑ j, ⟪D_t⁺ V(τⱼ₊₁) - D_t⁻ V(τⱼ₊₁), W(τⱼ₊₁)⟫` minus the sum of the piece Jacobi-operator integrals.
For a broken Jacobi field the piece integrals vanish; for an unbroken Jacobi field on `[a, b]` the
interior jumps also vanish.

## Main definitions and results

* `TauCeti.Manifold.IsPiecewiseContMDiffOn.intervalIntegrable_indexFormIntegrand`,
  `TauCeti.Manifold.IsPiecewiseContMDiffOn.indexForm_add_left`,
  `TauCeti.Manifold.IsPiecewiseContMDiffOn.indexForm_sum_left`, and right/subtraction/pointwise
  variants: integrability and bilinearity of `indexForm` on continuous piecewise `C¹` fields.
* `TauCeti.Manifold.indexForm_eq_inner_sub_inner_sub_sum_inner_sub_sum_integral`,
  `TauCeti.Manifold.indexForm_eq_inner_sub_inner_sub_sum_inner_of_isJacobiFieldOn`, and
  `TauCeti.Manifold.IsJacobiFieldOn.indexForm_eq_inner_sub_inner_of_isPiecewiseContMDiffOn`.
* `TauCeti.Manifold.piecewiseIndexForm`, `TauCeti.Manifold.endpointZeroIndexForm`, and `@[simp]`
  lemmas eliminating `extendByZero` on `ofPiecewise`, `ofContMDiffOn`, and `restrict`.
* `TauCeti.Manifold.IsJacobiFieldOn.piecewiseIndexForm_eq_inner_sub_inner` and
  `TauCeti.Manifold.IsJacobiFieldOn.piecewiseIndexForm_eq_zero_of_mem_endpointZero`: a Jacobi
  field pairs with a bundled section through the boundary term, which vanishes on
  `PiecewiseContMDiffSectionAlong.endpointZero`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press (1963),
  §§13–14.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Chapter 10.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 10.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {V V' W W' : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {n : ℕ∞ω} {a b : ℝ}

/-! ### Integrability and bilinearity on piecewise `C¹` fields -/

/-- The integrand of the index form is interval integrable on `[a, b]` when both fields are
piecewise `C¹` on `[a, b]`. -/
theorem IsPiecewiseContMDiffOn.intervalIntegrable_indexFormIntegrand
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b) :
    IntervalIntegrable (indexFormIntegrand I γ V W) MeasureTheory.volume a b :=
  (hV.prodMk hW).induction_on
    (fun _ _ huv hpair ↦ TauCeti.Manifold.intervalIntegrable_indexFormIntegrand
      (uIcc_of_le huv.le ▸ contMDiff_fst.comp_contMDiffOn hpair)
      (uIcc_of_le huv.le ▸ contMDiff_snd.comp_contMDiffOn hpair))
    fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂

/-- The index form is additive in its first slot on continuous piecewise `C¹` fields, even when
their witnessing partitions differ. -/
@[to_fun IsPiecewiseContMDiffOn.indexForm_fun_add_left]
theorem IsPiecewiseContMDiffOn.indexForm_add_left
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) a b)
    (hV' : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V' r)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b) :
    indexForm I γ (V + V') W a b = indexForm I γ V W a b + indexForm I γ V' W a b := by
  refine ((hV.prodMk hV').prodMk hW).induction_on
    (P := fun u v ↦
      IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) u v →
      IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V' r)) u v →
      IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) u v →
      indexForm I γ (V + V') W u v = indexForm I γ V W u v + indexForm I γ V' W u v)
    (fun u v huv htriple _ _ _ ↦ ?_) (fun u v w huv hvw ih₁ ih₂ hVuv hV'uv hWuv ↦ ?_) hV hV' hW
  · have hpair := contMDiff_fst.comp_contMDiffOn htriple
    exact TauCeti.Manifold.indexForm_add_left
      (uIcc_of_le huv.le ▸ contMDiff_fst.comp_contMDiffOn hpair)
      (uIcc_of_le huv.le ▸ contMDiff_snd.comp_contMDiffOn hpair)
      (uIcc_of_le huv.le ▸ contMDiff_snd.comp_contMDiffOn htriple)
  · have hsum : IsPiecewiseContMDiffOn I.tangent 1
        (fun r ↦ TotalSpace.mk' E (γ r) ((V + V') r)) u w := hVuv.add_sectionAlong hV'uv
    have hV₁ := hVuv.mono le_rfl huv hvw.le
    have hV₂ := hVuv.mono huv.le hvw le_rfl
    have hV'₁ := hV'uv.mono le_rfl huv hvw.le
    have hV'₂ := hV'uv.mono huv.le hvw le_rfl
    have hW₁ := hWuv.mono le_rfl huv hvw.le
    have hW₂ := hWuv.mono huv.le hvw le_rfl
    rw [← indexForm_add_adjacent_intervals
        ((hsum.mono le_rfl huv hvw.le).intervalIntegrable_indexFormIntegrand hW₁)
        ((hsum.mono huv.le hvw le_rfl).intervalIntegrable_indexFormIntegrand hW₂),
      ← indexForm_add_adjacent_intervals (hV₁.intervalIntegrable_indexFormIntegrand hW₁)
        (hV₂.intervalIntegrable_indexFormIntegrand hW₂),
      ← indexForm_add_adjacent_intervals (hV'₁.intervalIntegrable_indexFormIntegrand hW₁)
        (hV'₂.intervalIntegrable_indexFormIntegrand hW₂),
      ih₁ hV₁ hV'₁ hW₁, ih₂ hV₂ hV'₂ hW₂]
    ring

/-- The index form is additive in its second slot on continuous piecewise `C¹` fields. -/
@[to_fun IsPiecewiseContMDiffOn.indexForm_fun_add_right]
theorem IsPiecewiseContMDiffOn.indexForm_add_right
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b)
    (hW' : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W' r)) a b) :
    indexForm I γ V (W + W') a b = indexForm I γ V W a b + indexForm I γ V W' a b := by
  rw [indexForm_comm, hW.indexForm_add_left hW' hV, indexForm_comm, indexForm_comm (V := W')]

/-- The index form respects subtraction in its first slot on continuous piecewise `C¹` fields. -/
@[to_fun IsPiecewiseContMDiffOn.indexForm_fun_sub_left]
theorem IsPiecewiseContMDiffOn.indexForm_sub_left
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) a b)
    (hV' : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V' r)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b) :
    indexForm I γ (V - V') W a b = indexForm I γ V W a b - indexForm I γ V' W a b := by
  rw [sub_eq_add_neg, hV.indexForm_add_left (V' := -V') hV'.neg_sectionAlong hW,
    indexForm_neg_left, sub_eq_add_neg]

/-- The index form respects subtraction in its second slot on continuous piecewise `C¹` fields. -/
@[to_fun IsPiecewiseContMDiffOn.indexForm_fun_sub_right]
theorem IsPiecewiseContMDiffOn.indexForm_sub_right
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b)
    (hW' : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W' r)) a b) :
    indexForm I γ V (W - W') a b = indexForm I γ V W a b - indexForm I γ V W' a b := by
  rw [indexForm_comm, hW.indexForm_sub_left hW' hV, indexForm_comm, indexForm_comm (V := W')]

/-- The quadratic index of `W - r • V` has cross term `-2 * r * indexForm I γ V W a b`. -/
theorem IsPiecewiseContMDiffOn.indexForm_sub_const_smul_self
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) a b)
    (r : ℝ) :
    indexForm I γ (W - r • V) (W - r • V) a b =
      indexForm I γ W W a b - 2 * r * indexForm I γ V W a b +
        r ^ 2 * indexForm I γ V V a b := by
  have hrV : IsPiecewiseContMDiffOn I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) ((r • V) t)) a b :=
    hV.smul_sectionAlong (.of_contMDiffOn hV.lt (contMDiffOn_const (c := r)))
  have hsymm : indexForm I γ W V a b = indexForm I γ V W a b := indexForm_comm
  calc
    _ = indexForm I γ W (W - r • V) a b - indexForm I γ (r • V) (W - r • V) a b :=
      hW.indexForm_sub_left (V' := r • V) (W := W - r • V) hrV (hW.sub_sectionAlong hrV)
    _ = _ := by
      rw [hW.indexForm_sub_right hW (W' := r • V) hrV,
        hrV.indexForm_sub_right (V := r • V) hW (W' := r • V) hrV]
      simp only [indexForm_const_smul_left, indexForm_const_smul_right, hsymm]
      ring

/-- A field with zero self-pairing and positive pairing with a second field produces a
negative-index direction by subtracting a sufficiently large multiple of the first field. -/
theorem IsPiecewiseContMDiffOn.exists_indexForm_neg_of_indexForm_eq_zero_of_pos
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) a b)
    (hVV : indexForm I γ V V a b = 0) (hVW : 0 < indexForm I γ V W a b) :
    ∃ r : ℝ, indexForm I γ (W - r • V) (W - r • V) a b < 0 := by
  let r := (|indexForm I γ W W a b| + 1) / indexForm I γ V W a b
  have hr : r * indexForm I γ V W a b = |indexForm I γ W W a b| + 1 :=
    div_mul_cancel₀ _ hVW.ne'
  refine ⟨r, ?_⟩
  rw [hV.indexForm_sub_const_smul_self hW r, hVV, mul_zero, add_zero, mul_assoc, hr]
  linarith [le_abs_self (indexForm I γ W W a b), abs_nonneg (indexForm I γ W W a b)]

/-- The index form commutes with finite sums of continuous piecewise `C¹` fields in its first
slot. -/
@[to_fun IsPiecewiseContMDiffOn.indexForm_fun_sum_left]
theorem IsPiecewiseContMDiffOn.indexForm_sum_left {ι : Type*} (A : Finset ι)
    (X : ι → ∀ r, TangentSpace I (γ r))
    (hX : ∀ i ∈ A, IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (X i r)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b) :
    indexForm I γ (∑ i ∈ A, X i) W a b = ∑ i ∈ A, indexForm I γ (X i) W a b := by
  obtain ⟨k, τ, hτa, hτb, hτ, hWpieces⟩ := hW.exists_partition
  have hγ : IsPiecewiseContMDiffOn I 1 γ a b := .of_partition τ hτa hτb hτ fun j ↦
    (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn (hWpieces j)
  classical
  induction A using Finset.induction_on with
  | empty => simp [indexForm_zero_left]
  | @insert i A hi ih =>
    have hsum : IsPiecewiseContMDiffOn I.tangent 1
        (fun r ↦ TotalSpace.mk' E (γ r) ((∑ j ∈ A, X j) r)) a b := by
      simpa only [Finset.sum_apply] using IsPiecewiseContMDiffOn.sum_sectionAlong A X hγ fun j hj ↦
        hX j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (hX i (Finset.mem_insert_self i A)).indexForm_add_left hsum hW,
      ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj)]

/-- The index form commutes with finite sums of continuous piecewise `C¹` fields in its second
slot. -/
@[to_fun IsPiecewiseContMDiffOn.indexForm_fun_sum_right]
theorem IsPiecewiseContMDiffOn.indexForm_sum_right {ι : Type*} (A : Finset ι)
    (X : ι → ∀ r, TangentSpace I (γ r))
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) a b)
    (hX : ∀ i ∈ A, IsPiecewiseContMDiffOn I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (X i r)) a b) :
    indexForm I γ V (∑ i ∈ A, X i) a b = ∑ i ∈ A, indexForm I γ V (X i) a b := by
  simp_rw [indexForm_comm (V := V)]
  exact hV.indexForm_sum_left A X hX

/-! ### Piecewise integration by parts and covariant-derivative jumps -/

/-- **Piecewise integration by parts.** On a partition `τ₀ ≤ τ₁ ≤ ⋯ ≤ τ_{k+1}` where `V` is `C²`
on each closed piece and `W` is `C¹` on each closed piece, the index form equals the endpoint
boundary pairings minus the interior covariant-derivative jump pairings minus the sum of the piece
Jacobi-operator integrals. -/
theorem indexForm_eq_inner_sub_inner_sub_sum_inner_sub_sum_integral {k : ℕ} (τ : Fin (k + 2) → ℝ)
    (hτ : ∀ i : Fin (k + 1), τ i.castSucc ≤ τ i.succ)
    (hV : ∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) (Icc (τ i.castSucc) (τ i.succ)))
    (hW : ∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (W r)) (Icc (τ i.castSucc) (τ i.succ))) :
    indexForm I γ V W (τ 0) (τ (Fin.last (k + 1))) =
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V
          (Icc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ)) (τ (Fin.last (k + 1))))
        (W (τ (Fin.last (k + 1)))) -
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V
          (Icc (τ (0 : Fin (k + 1)).castSucc) (τ (0 : Fin (k + 1)).succ)) (τ 0))
        (W (τ 0)) -
      ∑ j : Fin k, inner ℝ
        (alongCurveWithin (leviCivitaConnection I M) γ V
            (Icc (τ j.succ.castSucc) (τ j.succ.succ)) (τ j.castSucc.succ) -
          alongCurveWithin (leviCivitaConnection I M) γ V
            (Icc (τ j.castSucc.castSucc) (τ j.castSucc.succ)) (τ j.castSucc.succ))
        (W (τ j.castSucc.succ)) -
      ∑ i : Fin (k + 1), ∫ t in (τ i.castSucc)..(τ i.succ),
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ
            (alongCurveWithin (leviCivitaConnection I M) γ V
              (Icc (τ i.castSucc) (τ i.succ))) (Icc (τ i.castSucc) (τ i.succ)) t +
          (leviCivitaConnection I M).curvatureTensor (γ t) (V t)
            (curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t)
            (curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t)) (W t) := by
  have hint (i : Fin (k + 1)) : IntervalIntegrable (indexFormIntegrand I γ V W)
      MeasureTheory.volume (τ i.castSucc) (τ i.succ) :=
    intervalIntegrable_indexFormIntegrand
      (uIcc_of_le (hτ i) ▸ (hV i).of_le one_le_two) (uIcc_of_le (hτ i) ▸ hW i)
  rw [← sum_indexForm_adjacent_intervals τ hint]
  have hpiece (i : Fin (k + 1)) :
      indexForm I γ V W (τ i.castSucc) (τ i.succ) =
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V
            (Icc (τ i.castSucc) (τ i.succ)) (τ i.succ)) (W (τ i.succ)) -
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V
            (Icc (τ i.castSucc) (τ i.succ)) (τ i.castSucc)) (W (τ i.castSucc)) -
        ∫ t in (τ i.castSucc)..(τ i.succ),
          inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ
              (alongCurveWithin (leviCivitaConnection I M) γ V
                (Icc (τ i.castSucc) (τ i.succ))) (Icc (τ i.castSucc) (τ i.succ)) t +
            (leviCivitaConnection I M).curvatureTensor (γ t) (V t)
              (curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t)
              (curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t)) (W t) :=
    indexForm_eq_inner_alongCurveWithin_sub_inner_sub_integral
      (fun t ht ↦ hV i t (uIcc_of_le (hτ i) ▸ ht))
      (uIcc_of_le (hτ i) ▸ hW i) (uIcc_of_le (hτ i)).le
  simp_rw [hpiece, Finset.sum_sub_distrib]
  congr 1
  let R : Fin (k + 1) → ℝ := fun i ↦
    inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V
      (Icc (τ i.castSucc) (τ i.succ)) (τ i.succ)) (W (τ i.succ))
  let L : Fin (k + 1) → ℝ := fun i ↦
    inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V
      (Icc (τ i.castSucc) (τ i.succ)) (τ i.castSucc)) (W (τ i.castSucc))
  -- Split off the final right-endpoint pairing and the initial left-endpoint pairing; the
  -- remaining interior terms pair up because `(j.castSucc).succ` and `(j.succ).castSucc` are
  -- definitionally the same vertex of `τ`.
  simp_rw [inner_sub_left]
  change (∑ i : Fin (k + 1), R i) - (∑ i : Fin (k + 1), L i) =
    R (Fin.last k) - L 0 - ∑ j : Fin k, (L j.succ - R j.castSucc)
  rw [Fin.sum_univ_castSucc R, Fin.sum_univ_succ L, Finset.sum_sub_distrib]
  ring

/-- **Broken-Jacobi integration by parts.** When `V` is a Jacobi field on each piece
`[τᵢ, τᵢ₊₁]` of a partition and `W` is `C¹` on each piece, the index form reduces to the endpoint
boundary pairings minus the interior covariant-derivative jump pairings. -/
theorem indexForm_eq_inner_sub_inner_sub_sum_inner_of_isJacobiFieldOn {k : ℕ} (τ : Fin (k + 2) → ℝ)
    (hτ : ∀ i : Fin (k + 1), τ i.castSucc ≤ τ i.succ)
    (hV : ∀ i : Fin (k + 1), IsJacobiFieldOn I γ V (Icc (τ i.castSucc) (τ i.succ)))
    (hW : ∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (W r)) (Icc (τ i.castSucc) (τ i.succ))) :
    indexForm I γ V W (τ 0) (τ (Fin.last (k + 1))) =
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V
          (Icc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ)) (τ (Fin.last (k + 1))))
        (W (τ (Fin.last (k + 1)))) -
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V
          (Icc (τ (0 : Fin (k + 1)).castSucc) (τ (0 : Fin (k + 1)).succ)) (τ 0))
        (W (τ 0)) -
      ∑ j : Fin k, inner ℝ
        (alongCurveWithin (leviCivitaConnection I M) γ V
            (Icc (τ j.succ.castSucc) (τ j.succ.succ)) (τ j.castSucc.succ) -
          alongCurveWithin (leviCivitaConnection I M) γ V
            (Icc (τ j.castSucc.castSucc) (τ j.castSucc.succ)) (τ j.castSucc.succ))
        (W (τ j.castSucc.succ)) := by
  rw [indexForm_eq_inner_sub_inner_sub_sum_inner_sub_sum_integral τ hτ (fun i ↦ (hV i).contMDiffOn)
    hW]
  have hzero (i : Fin (k + 1)) :
      (∫ t in (τ i.castSucc)..(τ i.succ),
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ
            (alongCurveWithin (leviCivitaConnection I M) γ V
              (Icc (τ i.castSucc) (τ i.succ))) (Icc (τ i.castSucc) (τ i.succ)) t +
          (leviCivitaConnection I M).curvatureTensor (γ t) (V t)
            (curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t)
            (curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t)) (W t)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      simp only [(hV i).equation t (uIcc_of_le (hτ i) ▸ ht), inner_zero_left]]
    exact intervalIntegral.integral_zero
  simp only [hzero, Finset.sum_const_zero, sub_zero]

/-- **Jacobi integration by parts against a piecewise `C¹` field.** For an unbroken Jacobi field
`V` on `s ⊇ [a, b]` and a continuous piecewise `C¹` field `W` on `[a, b]`,
`I(V, W) = ⟪D_t V(b), W(b)⟫ - ⟪D_t V(a), W(a)⟫`. -/
theorem IsJacobiFieldOn.indexForm_eq_inner_sub_inner_of_isPiecewiseContMDiffOn
    (hV : IsJacobiFieldOn I γ V s)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b)
    (hsub : Icc a b ⊆ s) :
    indexForm I γ V W a b =
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V s b) (W b) -
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V s a) (W a) := by
  refine hW.induction_on
    (P := fun u v ↦ Icc u v ⊆ s →
      IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) u v →
      indexForm I γ V W u v =
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V s v) (W v) -
          inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V s u) (W u))
    (fun u v huv hWpiece huvs _ ↦ hV.indexForm_eq_inner_sub_inner
      (uIcc_of_le huv.le ▸ hWpiece) (uIcc_of_le huv.le ▸ huvs))
    (fun u v w huv hvw ih₁ ih₂ huws hWuw ↦ ?_) hsub hW
  have hVu : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) u w :=
    .of_contMDiffOn (huv.trans hvw) ((hV.contMDiffOn.mono huws).of_le one_le_two)
  rw [← indexForm_add_adjacent_intervals
      ((hVu.mono le_rfl huv hvw.le).intervalIntegrable_indexFormIntegrand
        (hWuw.mono le_rfl huv hvw.le))
      ((hVu.mono huv.le hvw le_rfl).intervalIntegrable_indexFormIntegrand
        (hWuw.mono huv.le hvw le_rfl)),
    ih₁ ((Icc_subset_Icc_right hvw.le).trans huws) (hWuw.mono le_rfl huv hvw.le),
    ih₂ ((Icc_subset_Icc_left huv.le).trans huws) (hWuw.mono huv.le hvw le_rfl)]
  ring

/-- Extending a Jacobi field by zero retains its boundary pairing at the join when
the test field vanishes at the initial point. -/
theorem IsJacobiFieldOn.indexForm_eq_inner_of_eqOn_of_eqOn_zero
    {U : ∀ t, TangentSpace I (γ t)} {c : ℝ} (hV : IsJacobiFieldOn I γ V (Icc a c))
    (hac : a < c) (hcb : c < b)
    (hU : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (U t)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) a b)
    (hleft : ∀ t ∈ Icc a c, U t = V t)
    (hright : ∀ t ∈ Icc c b, U t = 0) (hWa : W a = 0) :
    indexForm I γ U W a b =
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a c) c) (W c) := by
  have hWleft := hW.mono le_rfl hac hcb.le
  rw [← indexForm_add_adjacent_intervals
    ((hU.mono le_rfl hac hcb.le).intervalIntegrable_indexFormIntegrand hWleft)
    ((hU.mono hac.le hcb le_rfl).intervalIntegrable_indexFormIntegrand
      (hW.mono hac.le hcb le_rfl))]
  have h₁ : indexForm I γ U W a c = indexForm I γ V W a c :=
    indexForm_congr (fun _ _ ↦ rfl)
      (fun t ht ↦ heq_of_eq (hleft t (Ioo_subset_Icc_self (uIoo_of_lt hac ▸ ht))))
      (fun _ _ ↦ .rfl)
  have h₂ : indexForm I γ U W c b = indexForm I γ 0 W c b :=
    indexForm_congr (fun _ _ ↦ rfl)
      (fun t ht ↦ heq_of_eq (hright t (Ioo_subset_Icc_self (uIoo_of_lt hcb ▸ ht))))
      (fun _ _ ↦ .rfl)
  rw [h₁, h₂, indexForm_zero_left, add_zero,
    hV.indexForm_eq_inner_sub_inner_of_isPiecewiseContMDiffOn hWleft Subset.rfl,
    hWa, inner_zero_right, sub_zero]

/-- Every unbroken Jacobi field on `[a, b]` is index-orthogonal to every continuous piecewise `C¹`
field vanishing at `a` and `b`. -/
theorem IsJacobiFieldOn.indexForm_eq_zero_of_isPiecewiseContMDiffOn
    (hV : IsJacobiFieldOn I γ V s)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b)
    (hsub : Icc a b ⊆ s) (hWa : W a = 0) (hWb : W b = 0) :
    indexForm I γ V W a b = 0 := by
  rw [hV.indexForm_eq_inner_sub_inner_of_isPiecewiseContMDiffOn hW hsub, hWa, hWb,
    inner_zero_right, inner_zero_right, sub_self]

/-- Boundary-corrected Jacobi integration by parts for a continuous piecewise `C¹` test field:
if `D_t V(a) + u` is orthogonal to `W(a)`, then `I(V, W) - ⟪u, W(a)⟫ = ⟪D_t V(b), W(b)⟫`. -/
theorem IsJacobiFieldOn.indexForm_sub_inner_eq_inner_of_isPiecewiseContMDiffOn
    (hV : IsJacobiFieldOn I γ V s)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b)
    (hsub : Icc a b ⊆ s) {u : TangentSpace I (γ a)}
    (hinit : inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V s a + u) (W a) = 0) :
    indexForm I γ V W a b - inner ℝ u (W a) =
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V s b) (W b) := by
  rw [hV.indexForm_eq_inner_sub_inner_of_isPiecewiseContMDiffOn hW hsub]
  rw [inner_add_left] at hinit
  linarith

/-! ### The bilinear index form on bundled piecewise smooth sections -/

/-- Eliminating `extendByZero` on `ofPiecewise` in the first slot of `indexForm`. -/
@[simp] theorem indexForm_extendByZero_ofPiecewise_left
    {hγ : IsPiecewiseContMDiffOn I n γ a b} (U W : ∀ t, TangentSpace I (γ t))
    (hU : IsPiecewiseContMDiffOn I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (U t)) a b) :
    indexForm I γ (PiecewiseContMDiffSectionAlong.ofPiecewise (hγ := hγ) U hU).extendByZero W a b =
      indexForm I γ U W a b :=
  indexForm_congr (fun _ _ ↦ rfl)
    (fun t ht ↦ heq_of_eq (by rw [uIoo_of_lt hγ.lt] at ht; simp [Ioo_subset_Icc_self ht]))
    fun _ _ ↦ HEq.rfl

/-- Eliminating `extendByZero` on `ofPiecewise` in the second slot of `indexForm`. -/
@[simp] theorem indexForm_extendByZero_ofPiecewise_right
    {hγ : IsPiecewiseContMDiffOn I n γ a b} (V U : ∀ t, TangentSpace I (γ t))
    (hU : IsPiecewiseContMDiffOn I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (U t)) a b) :
    indexForm I γ V (PiecewiseContMDiffSectionAlong.ofPiecewise (hγ := hγ) U hU).extendByZero a b =
      indexForm I γ V U a b := by
  rw [indexForm_comm, indexForm_extendByZero_ofPiecewise_left, indexForm_comm]

/-- Eliminating `extendByZero` on `ofContMDiffOn` in the first slot of `indexForm`. -/
@[simp] theorem indexForm_extendByZero_ofContMDiffOn_left
    {hγ : IsPiecewiseContMDiffOn I n γ a b} (U W : ∀ t, TangentSpace I (γ t))
    (hU : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (U t)) (Icc a b)) :
    indexForm I γ (PiecewiseContMDiffSectionAlong.ofContMDiffOn (hγ := hγ) U hU).extendByZero W
      a b = indexForm I γ U W a b :=
  indexForm_congr (fun _ _ ↦ rfl)
    (fun t ht ↦ heq_of_eq (by rw [uIoo_of_lt hγ.lt] at ht; simp [Ioo_subset_Icc_self ht]))
    fun _ _ ↦ HEq.rfl

/-- Eliminating `extendByZero` on `ofContMDiffOn` in the second slot of `indexForm`. -/
@[simp] theorem indexForm_extendByZero_ofContMDiffOn_right
    {hγ : IsPiecewiseContMDiffOn I n γ a b} (V U : ∀ t, TangentSpace I (γ t))
    (hU : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (U t)) (Icc a b)) :
    indexForm I γ V (PiecewiseContMDiffSectionAlong.ofContMDiffOn (hγ := hγ) U hU).extendByZero
      a b = indexForm I γ V U a b := by
  rw [indexForm_comm, indexForm_extendByZero_ofContMDiffOn_left, indexForm_comm]

/-- Eliminating `extendByZero` on `restrict` in the first slot of `indexForm` over `[c, d]`. -/
@[simp] theorem indexForm_extendByZero_restrict_left {hγ : IsPiecewiseContMDiffOn I n γ a b}
    {c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (V : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγ)
    (W : ∀ t, TangentSpace I (γ t)) :
    indexForm I γ (PiecewiseContMDiffSectionAlong.restrict hac hcd hdb V).extendByZero W c d =
      indexForm I γ V.extendByZero W c d :=
  indexForm_congr (fun _ _ ↦ rfl) (fun t ht ↦ heq_of_eq (by
    rw [uIoo_of_lt hcd] at ht; simp [ht.1.le, ht.2.le, hac.trans ht.1.le, ht.2.le.trans hdb]))
    fun _ _ ↦ HEq.rfl

/-- Eliminating `extendByZero` on `restrict` in the second slot of `indexForm` over `[c, d]`. -/
@[simp] theorem indexForm_extendByZero_restrict_right {hγ : IsPiecewiseContMDiffOn I n γ a b}
    {c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (V : ∀ t, TangentSpace I (γ t))
    (W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγ) :
    indexForm I γ V (PiecewiseContMDiffSectionAlong.restrict hac hcd hdb W).extendByZero c d =
      indexForm I γ V W.extendByZero c d := by
  rw [indexForm_comm, indexForm_extendByZero_restrict_left, indexForm_comm]

section Bundled

variable (hγ : IsPiecewiseContMDiffOn I n γ a b) (hn : 1 ≤ n)

/-- The Riemannian index form as a real bilinear form on bundled continuous piecewise `C^n`
tangent sections along `γ` on `[a, b]`, for `1 ≤ n`. -/
def piecewiseIndexForm :
    LinearMap.BilinForm ℝ (PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγ) :=
  LinearMap.mk₂ ℝ (fun V W ↦ indexForm I γ V.extendByZero W.extendByZero a b)
    (fun V₁ V₂ W ↦ by
      rw [map_add]
      exact (V₁.isPiecewiseContMDiffOn_extendByZero.of_le hn).indexForm_add_left
        (V₂.isPiecewiseContMDiffOn_extendByZero.of_le hn)
        (W.isPiecewiseContMDiffOn_extendByZero.of_le hn))
    (fun c _ _ ↦ by rw [map_smul]; exact indexForm_const_smul_left c)
    (fun V W₁ W₂ ↦ by
      rw [map_add]
      exact (V.isPiecewiseContMDiffOn_extendByZero.of_le hn).indexForm_add_right
        (W₁.isPiecewiseContMDiffOn_extendByZero.of_le hn)
        (W₂.isPiecewiseContMDiffOn_extendByZero.of_le hn))
    (fun c _ _ ↦ by rw [map_smul]; exact indexForm_const_smul_right c)

/-- Defining formula for `piecewiseIndexForm` via canonical zero extensions. -/
@[simp] theorem piecewiseIndexForm_apply
    (V W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγ) :
    piecewiseIndexForm hγ hn V W = indexForm I γ V.extendByZero W.extendByZero a b := (rfl)

/-- `piecewiseIndexForm` equals the unbundled `indexForm` of any extensions agreeing on `(a, b)`. -/
theorem piecewiseIndexForm_eq_indexForm_of_eqOn_Ioo
    (V W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγ)
    {U U' : ∀ t, TangentSpace I (γ t)}
    (hU : ∀ t (ht : t ∈ Ioo a b), U t = V.val ⟨t, Ioo_subset_Icc_self ht⟩)
    (hU' : ∀ t (ht : t ∈ Ioo a b), U' t = W.val ⟨t, Ioo_subset_Icc_self ht⟩) :
    piecewiseIndexForm hγ hn V W = indexForm I γ U U' a b :=
  indexForm_congr (fun _ _ ↦ rfl)
    (fun t ht ↦ heq_of_eq (by
      rw [uIoo_of_lt hγ.lt] at ht
      exact (V.extendByZero_apply_of_mem (Ioo_subset_Icc_self ht)).trans (hU t ht).symm))
    (fun t ht ↦ heq_of_eq (by
      rw [uIoo_of_lt hγ.lt] at ht
      exact (W.extendByZero_apply_of_mem (Ioo_subset_Icc_self ht)).trans (hU' t ht).symm))

/-- Evaluating `piecewiseIndexForm` on fields from piecewise `C^n` sections recovers `indexForm`. -/
theorem piecewiseIndexForm_ofPiecewise (U U' : ∀ t, TangentSpace I (γ t))
    (hU : IsPiecewiseContMDiffOn I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (U t)) a b)
    (hU' : IsPiecewiseContMDiffOn I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (U' t)) a b) :
    piecewiseIndexForm hγ hn (.ofPiecewise U hU) (.ofPiecewise U' hU') =
      indexForm I γ U U' a b := by simp

/-- Evaluating `piecewiseIndexForm` on fields from `C^n` sections on `[a, b]` gives `indexForm`. -/
theorem piecewiseIndexForm_ofContMDiffOn (U U' : ∀ t, TangentSpace I (γ t))
    (hU : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (U t)) (Icc a b))
    (hU' : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (U' t)) (Icc a b)) :
    piecewiseIndexForm hγ hn (.ofContMDiffOn U hU) (.ofContMDiffOn U' hU') =
      indexForm I γ U U' a b := by simp

/-- The bundled piecewise index form is symmetric in its two arguments. -/
theorem piecewiseIndexForm_comm
    (V W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγ) :
    piecewiseIndexForm hγ hn V W = piecewiseIndexForm hγ hn W V := indexForm_comm

/-- Symmetry of `piecewiseIndexForm` as `LinearMap.BilinForm.IsSymm`. -/
theorem isSymm_piecewiseIndexForm : (piecewiseIndexForm hγ hn).IsSymm :=
  ⟨piecewiseIndexForm_comm hγ hn⟩

/-- Lowering the differentiability order of bundled sections leaves `piecewiseIndexForm`
unchanged. -/
theorem piecewiseIndexForm_ofLE {m : ℕ∞ω} (hnm : n ≤ m) {hγm : IsPiecewiseContMDiffOn I m γ a b}
    (V W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγm) :
    piecewiseIndexForm (hγm.of_le hnm) hn (.ofLE hnm V) (.ofLE hnm W) =
      piecewiseIndexForm hγm (hn.trans hnm) V W := by simp [piecewiseIndexForm_apply]

/-- Splitting `[a, b]` at `c ∈ (a, b)` splits `piecewiseIndexForm` over `[a, c]` and `[c, b]`. -/
theorem piecewiseIndexForm_add_adjacent_intervals {c : ℝ} (hac : a < c) (hcb : c < b)
    (V W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγ) :
    piecewiseIndexForm (hγ.mono le_rfl hac hcb.le) hn
        (.restrict le_rfl hac hcb.le V) (.restrict le_rfl hac hcb.le W) +
      piecewiseIndexForm (hγ.mono hac.le hcb le_rfl) hn
        (.restrict hac.le hcb le_rfl V) (.restrict hac.le hcb le_rfl W) =
      piecewiseIndexForm hγ hn V W := by
  have hV1 := V.isPiecewiseContMDiffOn_extendByZero.of_le hn
  have hW1 := W.isPiecewiseContMDiffOn_extendByZero.of_le hn
  simp only [piecewiseIndexForm_apply, indexForm_extendByZero_restrict_left,
    indexForm_extendByZero_restrict_right]
  exact indexForm_add_adjacent_intervals
    ((hV1.mono le_rfl hac hcb.le).intervalIntegrable_indexFormIntegrand
      (hW1.mono le_rfl hac hcb.le))
    ((hV1.mono hac.le hcb le_rfl).intervalIntegrable_indexFormIntegrand
      (hW1.mono hac.le hcb le_rfl))

/-- **Jacobi integration by parts on piecewise smooth sections.** If the bundled section `U` is
given on `[a, b]` by a Jacobi field `V` on a set containing `[a, b]`, then for every bundled section
`W`, `I(U, W) = ⟪D_t V(b), W(b)⟫ - ⟪D_t V(a), W(a)⟫`. -/
theorem IsJacobiFieldOn.piecewiseIndexForm_eq_inner_sub_inner (h : IsJacobiFieldOn I γ V s)
    (hsub : Icc a b ⊆ s) {U : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγ}
    (hU : ∀ t : Icc a b, V t = U.val t)
    (W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγ) :
    piecewiseIndexForm hγ hn U W =
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V s b)
          (W.val ⟨b, hγ.lt.le, le_rfl⟩) -
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V s a)
          (W.val ⟨a, le_rfl, hγ.lt.le⟩) := by
  rw [piecewiseIndexForm_eq_indexForm_of_eqOn_Ioo hγ hn U W
      (fun t ht ↦ hU ⟨t, Ioo_subset_Icc_self ht⟩)
      (fun t ht ↦ W.extendByZero_apply_of_mem (Ioo_subset_Icc_self ht)),
    h.indexForm_eq_inner_sub_inner_of_isPiecewiseContMDiffOn
      (W.isPiecewiseContMDiffOn_extendByZero.of_le hn) hsub,
    W.extendByZero_apply_of_mem ⟨hγ.lt.le, le_rfl⟩,
    W.extendByZero_apply_of_mem ⟨le_rfl, hγ.lt.le⟩]

/-- **Jacobi fields are orthogonal to the fixed-endpoint sections.** If the bundled section `U` is
given on `[a, b]` by a Jacobi field on a set containing `[a, b]`, then `I(U, W) = 0` for every
bundled section `W` vanishing at `a` and `b`. -/
theorem IsJacobiFieldOn.piecewiseIndexForm_eq_zero_of_mem_endpointZero
    (h : IsJacobiFieldOn I γ V s) (hsub : Icc a b ⊆ s)
    {U W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγ}
    (hU : ∀ t : Icc a b, V t = U.val t) (hW : W ∈ PiecewiseContMDiffSectionAlong.endpointZero) :
    piecewiseIndexForm hγ hn U W = 0 := by
  rw [PiecewiseContMDiffSectionAlong.mem_endpointZero_iff] at hW
  rw [h.piecewiseIndexForm_eq_inner_sub_inner hγ hn hsub hU, hW.1, hW.2, inner_zero_right,
    inner_zero_right, sub_zero]

/-- The Riemannian index form restricted to `PiecewiseContMDiffSectionAlong.endpointZero`. -/
def endpointZeroIndexForm :
    LinearMap.BilinForm ℝ
      (PiecewiseContMDiffSectionAlong.endpointZero (F := E) (V := TangentSpace I) (hγ := hγ)) :=
  (piecewiseIndexForm hγ hn).restrict _

/-- Evaluating `endpointZeroIndexForm` delegates to `piecewiseIndexForm` on interval sections. -/
@[simp] theorem endpointZeroIndexForm_apply
    (V W : PiecewiseContMDiffSectionAlong.endpointZero (F := E) (V := TangentSpace I) (hγ := hγ)) :
    endpointZeroIndexForm hγ hn V W = piecewiseIndexForm hγ hn V.val W.val := (rfl)

/-- Lowering differentiability order leaves `endpointZeroIndexForm` unchanged. -/
theorem endpointZeroIndexForm_ofLE {m : ℕ∞ω} (hnm : n ≤ m) {hγm : IsPiecewiseContMDiffOn I m γ a b}
    (V W : PiecewiseContMDiffSectionAlong.endpointZero (F := E) (V := TangentSpace I) (hγ := hγm)) :
    endpointZeroIndexForm (hγm.of_le hnm) hn (PiecewiseContMDiffSectionAlong.endpointZeroOfLE hnm V)
      (PiecewiseContMDiffSectionAlong.endpointZeroOfLE hnm W) =
      endpointZeroIndexForm hγm (hn.trans hnm) V W := by simp [piecewiseIndexForm_ofLE hn hnm]

/-- The fixed-endpoint index form is symmetric in its two arguments. -/
theorem endpointZeroIndexForm_comm
    (V W : PiecewiseContMDiffSectionAlong.endpointZero (F := E) (V := TangentSpace I) (hγ := hγ)) :
    endpointZeroIndexForm hγ hn V W = endpointZeroIndexForm hγ hn W V :=
  piecewiseIndexForm_comm hγ hn V.val W.val

/-- Symmetry of `endpointZeroIndexForm` as `LinearMap.BilinForm.IsSymm`. -/
theorem isSymm_endpointZeroIndexForm : (endpointZeroIndexForm hγ hn).IsSymm :=
  (isSymm_piecewiseIndexForm hγ hn).restrict _

end Bundled

end TauCeti.Manifold
