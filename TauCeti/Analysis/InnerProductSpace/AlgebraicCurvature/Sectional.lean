/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Dimension
import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Compact
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Extremal sectional curvatures on algebraic curvature tensors

`sectionalMin r` and `sectionalMax r` are the infimum and supremum of `r ![u, v, u, v]` over
orthonormal two-frames (`0` if none exist); both are `1`-Lipschitz, `O(V)`-invariant, and attained
in finite dimension `≥ 2`. For algebraic curvature tensors, Gram–Schmidt gives
`r ![u, v, u, v] = det(Gram(u, v)) * r ![e₀, e₁, e₀, e₁]` and global Gram-determinant bounds.

The slot action of an endomorphism vanishes on a null plane of a nonnegative four-tensor.
At a minimizing orthonormal pair the slot action is determined by the sectional value.

## Main definitions & statements

* `sectionalMin`, `sectionalMax`, `lipschitzWith_sectionalMin`, `lipschitzWith_sectionalMax`,
  `IsAlgebraicCurvature.exists_orthonormal_apply_self_eq_det_gram_mul`,
  `IsAlgebraicCurvature.sectionalMin_mul_det_gram_le_and_le_sectionalMax`,
  `exists_orthonormal_eq_sectionalMin`, `exists_orthonormal_eq_sectionalMax`.

## References

* A. L. Besse, *Einstein Manifolds*, Springer (1987), Section 1.G.
-/

public section

open Set
open scoped InnerProductSpace NNReal Pointwise

noncomputable section

namespace TauCeti.FourTensor

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If the sectional evaluation is nonnegative on every pair and vanishes at `(u, v)`, the
slot action of any continuous endomorphism vanishes at `![u, v, u, v]`. -/
theorem endomorphismSlotSum_apply_eq_zero_of_sectional_nonneg {r : FourTensor V}
    (hsec : ∀ u v, 0 ≤ r ![u, v, u, v]) {u v : V} (hzero : r ![u, v, u, v] = 0)
    (A : V →L[ℝ] V) : r.endomorphismSlotSum A ![u, v, u, v] = 0 := by
  let m : Fin 4 → V := ![u, v, u, v]
  have hd : HasDerivAt (fun q : ℝ ↦ r (m + q • (A ∘ m)))
      (r.endomorphismSlotSum A m) 0 := by
    rw [endomorphismSlotSum_apply]
    exact (r.hasFDerivAt m).hasLineDerivAt (A ∘ m)
  refine IsLocalMin.hasDerivAt_eq_zero ?_ hd
  refine Filter.Eventually.of_forall fun q ↦ ?_
  have heq : m + q • (A ∘ m) = ![u + q • A u, v + q • A v, u + q • A u, v + q • A v] := by
    ext i
    fin_cases i <;> rfl
  simpa only [heq, zero_smul, add_zero, m, hzero] using
    hsec (u + q • A u) (v + q • A v)

end NormedSpace

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Infimum of `r ![u 0, u 1, u 0, u 1]` over orthonormal two-frames in `V` (`0` if none exist). -/
def sectionalMin (r : FourTensor V) : ℝ :=
  sInf ((fun u : Fin 2 → V ↦ r ![u 0, u 1, u 0, u 1]) '' {u : Fin 2 → V | Orthonormal ℝ u})

/-- Supremum of `r ![u 0, u 1, u 0, u 1]` over orthonormal two-frames in `V` (`0` if none exist). -/
def sectionalMax (r : FourTensor V) : ℝ :=
  sSup ((fun u : Fin 2 → V ↦ r ![u 0, u 1, u 0, u 1]) '' {u : Fin 2 → V | Orthonormal ℝ u})

/-- Defining formula for `sectionalMin`. -/
theorem sectionalMin_def (r : FourTensor V) : sectionalMin r = sInf
    ((fun u : Fin 2 → V ↦ r ![u 0, u 1, u 0, u 1]) '' {u : Fin 2 → V | Orthonormal ℝ u}) := (rfl)

/-- Defining formula for `sectionalMax`. -/
theorem sectionalMax_def (r : FourTensor V) : sectionalMax r = sSup
    ((fun u : Fin 2 → V ↦ r ![u 0, u 1, u 0, u 1]) '' {u : Fin 2 → V | Orthonormal ℝ u}) := (rfl)

/-- Negation duality between `sectionalMin` and `sectionalMax`. -/
@[simp]
theorem sectionalMin_neg (r : FourTensor V) : sectionalMin (-r) = -sectionalMax r := by
  rw [sectionalMin_def, sectionalMax_def, ← Real.sInf_neg]; congr 1; ext; simp [neg_eq_iff_eq_neg]

/-- `sectionalMax` of `-r` is `-sectionalMin r`. -/
@[simp]
theorem sectionalMax_neg (r : FourTensor V) : sectionalMax (-r) = -sectionalMin r := by
  simpa using (neg_inj.2 (sectionalMin_neg (-r))).symm

/-- `sectionalMin` is homogeneous under nonnegative scalar multiplication. -/
theorem sectionalMin_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (r : FourTensor V) :
    sectionalMin (c • r) = c * sectionalMin r := by
  rw [sectionalMin_def, sectionalMin_def, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hc,
    ← image_smul, ← image_comp]
  exact congrArg sInf (image_congr fun _ _ ↦ by simp only [Function.comp_apply, smul_apply])

/-- `sectionalMax` is homogeneous under nonnegative scalar multiplication. -/
theorem sectionalMax_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (r : FourTensor V) :
    sectionalMax (c • r) = c * sectionalMax r := by
  have h := sectionalMin_smul_of_nonneg hc (-r)
  rwa [smul_neg, sectionalMin_neg, sectionalMin_neg, mul_neg, neg_inj] at h

/-- `sectionalMin` vanishes on the zero four-tensor. -/
@[simp]
theorem sectionalMin_zero : sectionalMin (0 : FourTensor V) = 0 := by
  simpa using sectionalMin_smul_of_nonneg le_rfl (0 : FourTensor V)

/-- `sectionalMax` vanishes on the zero four-tensor. -/
@[simp]
theorem sectionalMax_zero : sectionalMax (0 : FourTensor V) = 0 := by
  simpa using sectionalMax_smul_of_nonneg le_rfl (0 : FourTensor V)

private theorem bddBelow_sectionalImage (r : FourTensor V) :
    BddBelow ((fun u : Fin 2 → V ↦ r ![u 0, u 1, u 0, u 1]) '' {u : Fin 2 → V | Orthonormal ℝ u}) :=
  ⟨-‖r‖, fun _ ⟨_, hu, h⟩ ↦ h ▸ neg_le_of_abs_le
    (abs_apply_le_norm_of_norm_eq_one r (hu.1 0) (hu.1 1) (hu.1 0) (hu.1 1))⟩

private theorem bddAbove_sectionalImage (r : FourTensor V) :
    BddAbove ((fun u : Fin 2 → V ↦ r ![u 0, u 1, u 0, u 1]) '' {u : Fin 2 → V | Orthonormal ℝ u}) :=
  ⟨‖r‖, fun _ ⟨_, hu, h⟩ ↦ h ▸ (le_abs_self _).trans
    (abs_apply_le_norm_of_norm_eq_one r (hu.1 0) (hu.1 1) (hu.1 0) (hu.1 1))⟩

/-- `sectionalMin r` bounds `r ![u, v, u, v]` below on every orthonormal pair `(u, v)`. -/
theorem sectionalMin_le_of_orthonormal (r : FourTensor V) {u v : V}
    (huv : Orthonormal ℝ ![u, v]) : sectionalMin r ≤ r ![u, v, u, v] :=
  csInf_le (bddBelow_sectionalImage r) ⟨![u, v], huv, rfl⟩

/-- `sectionalMax r` bounds `r ![u, v, u, v]` above on every orthonormal pair `(u, v)`. -/
theorem le_sectionalMax_of_orthonormal (r : FourTensor V) {u v : V}
    (huv : Orthonormal ℝ ![u, v]) : r ![u, v, u, v] ≤ sectionalMax r :=
  le_csSup (bddAbove_sectionalImage r) ⟨![u, v], huv, rfl⟩

/-- `sectionalMin r ≤ sectionalMax r` for every four-tensor `r`. -/
theorem sectionalMin_le_sectionalMax (r : FourTensor V) : sectionalMin r ≤ sectionalMax r := by
  rcases {u : Fin 2 → V | Orthonormal ℝ u}.eq_empty_or_nonempty with h | ⟨u, hu⟩
  · simp [sectionalMin_def, sectionalMax_def, h]
  · exact (csInf_le (bddBelow_sectionalImage r) ⟨u, hu, rfl⟩).trans
      (le_csSup (bddAbove_sectionalImage r) ⟨u, hu, rfl⟩)

/-- A lower bound on all orthonormal pairs bounds `sectionalMin r` below when frames exist. -/
theorem le_sectionalMin_of_forall_le {r : FourTensor V} {c : ℝ}
    (hne : {u : Fin 2 → V | Orthonormal ℝ u}.Nonempty)
    (hc : ∀ u v : V, Orthonormal ℝ ![u, v] → c ≤ r ![u, v, u, v]) : c ≤ sectionalMin r :=
  let ⟨u₀, hu₀⟩ := hne
  le_csInf ⟨_, ⟨u₀, hu₀, rfl⟩⟩ fun _ ⟨u, hu, h⟩ ↦ h ▸ hc (u 0) (u 1) (hu.pair zero_ne_one)

/-- An upper bound on all orthonormal pairs bounds `sectionalMax r` above when frames exist. -/
theorem sectionalMax_le_of_forall_le {r : FourTensor V} {c : ℝ}
    (hne : {u : Fin 2 → V | Orthonormal ℝ u}.Nonempty)
    (hc : ∀ u v : V, Orthonormal ℝ ![u, v] → r ![u, v, u, v] ≤ c) : sectionalMax r ≤ c := by
  simpa [sectionalMin_neg] using
    le_sectionalMin_of_forall_le (r := -r) (c := -c) hne fun u v huv ↦ by simpa using hc u v huv

/-- `sectionalMin` is `1`-Lipschitz on `FourTensor V`. -/
theorem lipschitzWith_sectionalMin : LipschitzWith 1 (sectionalMin (V := V)) :=
  TauCeti.lipschitzWith_sInf_image bddBelow_sectionalImage fun u hu ↦
    LipschitzWith.of_dist_le_mul fun r q ↦ by
      simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul, ← sub_apply] using
        abs_apply_le_norm_of_norm_eq_one (r - q) (hu.1 0) (hu.1 1) (hu.1 0) (hu.1 1)

/-- `sectionalMax` is `1`-Lipschitz on `FourTensor V`. -/
theorem lipschitzWith_sectionalMax : LipschitzWith 1 (sectionalMax (V := V)) :=
  LipschitzWith.of_dist_le_mul fun r q ↦ by
    simpa only [sectionalMin_neg, dist_neg_neg, NNReal.coe_one, one_mul] using
      lipschitzWith_sectionalMin.dist_le_mul (-r) (-q)

/-- `sectionalMin` is continuous on `FourTensor V`. -/
theorem continuous_sectionalMin : Continuous (sectionalMin (V := V)) :=
  lipschitzWith_sectionalMin.continuous

/-- `sectionalMax` is continuous on `FourTensor V`. -/
theorem continuous_sectionalMax : Continuous (sectionalMax (V := V)) :=
  lipschitzWith_sectionalMax.continuous

/-- `sectionalMin` is invariant under pullback by linear isometric equivalences. -/
@[simp]
theorem sectionalMin_compContinuousLinearMap_linearIsometryEquiv {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : W ≃ₗᵢ[ℝ] V) (r : FourTensor V) :
    sectionalMin (r.compContinuousLinearMap fun _ ↦ (e : W →L[ℝ] V)) = sectionalMin r := by
  rw [sectionalMin_def, sectionalMin_def]; congr 1; ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e ∘ u, e.toLinearIsometry.orthonormal_comp_iff.2 hu,
      by dsimp only; rw [compContinuousLinearMap_apply_vec]; rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e.symm ∘ u, e.symm.toLinearIsometry.orthonormal_comp_iff.2 hu,
      by dsimp only; rw [compContinuousLinearMap_apply_vec]; simp⟩

/-- `sectionalMax` is invariant under pullback by linear isometric equivalences. -/
@[simp]
theorem sectionalMax_compContinuousLinearMap_linearIsometryEquiv {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : W ≃ₗᵢ[ℝ] V) (r : FourTensor V) :
    sectionalMax (r.compContinuousLinearMap fun _ ↦ (e : W →L[ℝ] V)) = sectionalMax r := by
  have h := sectionalMin_compContinuousLinearMap_linearIsometryEquiv e (-r)
  have hneg : (-r).compContinuousLinearMap (fun _ ↦ (e : W →L[ℝ] V)) =
      -(r.compContinuousLinearMap fun _ ↦ (e : W →L[ℝ] V)) := by ext m; rfl
  rwa [hneg, sectionalMin_neg, sectionalMin_neg, neg_inj] at h

/-- Gram–Schmidt normalization of a linearly independent pair `(u, v)` into an orthonormal pair
`(e₀, e₁)` in `span {u, v}` with `r ![u, v, u, v] = det(Gram(u, v)) * r ![e₀, e₁, e₀, e₁]`. -/
theorem IsAlgebraicCurvature.exists_orthonormal_apply_self_eq_det_gram_mul {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) {u v : V} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ e₀ e₁ : V, Orthonormal ℝ ![e₀, e₁] ∧
      e₀ ∈ Submodule.span ℝ {u, v} ∧ e₁ ∈ Submodule.span ℝ {u, v} ∧
      r ![u, v, u, v] = (Matrix.gram ℝ ![u, v]).det * r ![e₀, e₁, e₀, e₁] := by
  obtain ⟨a, b, c, -, -, he⟩ := huv.exists_orthonormal_normalization
  let e₀ : V := a • u
  let e₁ : V := b • (v + c • u)
  have hscale (T : FourTensor V) (hT : IsAlgebraicCurvature T) :
      T ![e₀, e₁, e₀, e₁] = a ^ 2 * b ^ 2 * T ![u, v, u, v] := by
    simp only [e₀, e₁, T.apply_smul_first, T.apply_smul_third, T.apply_smul_second,
      T.apply_smul_fourth, T.apply_add_second, T.apply_add_fourth,
      hT.isBivectorSymmetric.self_first, hT.isBivectorSymmetric.self_last]
    ring
  -- The triangular change of frame scales the Gram determinant by the same factor as `r`.
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; b * c, b]
  have hframe : (fun i ↦ ∑ j, A i j • ![u, v] j) = ![e₀, e₁] := by
    funext i
    fin_cases i <;> simp [A, Fin.sum_univ_two, e₀, e₁, smul_add, mul_smul, add_comm]
  have hgram := Matrix.det_gram_matrix_smul A ![u, v]
  rw [hframe, Matrix.gram_eq_one_iff_orthonormal.mpr he, Matrix.det_one] at hgram
  have hdet : A.det ^ 2 = a ^ 2 * b ^ 2 := by
    simp [A, Matrix.det_fin_two, mul_pow]
  rw [hdet] at hgram
  have hu : u ∈ Submodule.span ℝ {u, v} := Submodule.subset_span (by simp)
  have hv : v ∈ Submodule.span ℝ {u, v} := Submodule.subset_span (by simp)
  refine ⟨e₀, e₁, he, Submodule.smul_mem _ _ hu,
    Submodule.smul_mem _ _ (Submodule.add_mem _ hv (Submodule.smul_mem _ _ hu)), ?_⟩
  calc
    r ![u, v, u, v] = (a ^ 2 * b ^ 2 * (Matrix.gram ℝ ![u, v]).det) * r ![u, v, u, v] := by
      rw [← hgram, one_mul]
    _ = (Matrix.gram ℝ ![u, v]).det * r ![e₀, e₁, e₀, e₁] := by rw [hscale r hr]; ring

/-- For an algebraic curvature tensor `r`, `sectionalMin r` and `sectionalMax r` bound every
sectional numerator `r ![u, v, u, v]` against `det(Gram(u, v))`. -/
theorem IsAlgebraicCurvature.sectionalMin_mul_det_gram_le_and_le_sectionalMax {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (u v : V) :
    sectionalMin r * (Matrix.gram ℝ ![u, v]).det ≤ r ![u, v, u, v] ∧
      r ![u, v, u, v] ≤ sectionalMax r * (Matrix.gram ℝ ![u, v]).det := by
  by_cases huv : LinearIndependent ℝ ![u, v]
  · obtain ⟨e₀, e₁, horth, -, -, heq⟩ := hr.exists_orthonormal_apply_self_eq_det_gram_mul huv
    have hdet := (Matrix.posDef_gram_of_linearIndependent huv).det_pos.le
    rw [heq, mul_comm (Matrix.gram ℝ ![u, v]).det]
    exact ⟨mul_le_mul_of_nonneg_right (sectionalMin_le_of_orthonormal r horth) hdet,
      mul_le_mul_of_nonneg_right (le_sectionalMax_of_orthonormal r horth) hdet⟩
  · have hdet : (Matrix.gram ℝ ![u, v]).det = 0 :=
      not_not.mp (Matrix.det_gram_ne_zero_iff_linearIndependent.not.mpr huv)
    simp [hdet, hr.apply_self_eq_zero_of_not_linearIndependent huv]

end InnerProductSpace

section FiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- At a minimizing orthonormal pair, the slot action of curvature is the slot action
of the constant-curvature tensor with the same sectional value. -/
theorem _root_.Orthonormal.endomorphismSlotSum_apply_sectional_of_lower_bound {r : FourTensor V}
    {u v : V} (huv : Orthonormal ℝ ![u, v]) {k : ℝ}
    (hle : ∀ p q : V, k * constantCurvature V ![p, q, p, q] ≤ r ![p, q, p, q])
    (hk : r ![u, v, u, v] = k) (A : V →L[ℝ] V) :
    r.endomorphismSlotSum A ![u, v, u, v] = 2 * k * (⟪A u, u⟫_ℝ + ⟪A v, v⟫_ℝ) := by
  have huv₀ : ⟪u, v⟫_ℝ = 0 := huv.2 (by decide : (0 : Fin 2) ≠ 1)
  have hvu₀ : ⟪v, u⟫_ℝ = 0 := huv.2 (by decide : (1 : Fin 2) ≠ 0)
  have huu : ⟪u, u⟫_ℝ = 1 := by simp [show ‖u‖ = 1 from huv.1 0]
  have hvv : ⟪v, v⟫_ℝ = 1 := by simp [show ‖v‖ = 1 from huv.1 1]
  let S := r - k • constantCurvature V
  have hS (p q : V) : 0 ≤ S ![p, q, p, q] := by
    simpa only [S, sub_apply, smul_apply, smul_eq_mul, sub_nonneg] using hle p q
  have hS₀ : S ![u, v, u, v] = 0 := by
    simp only [S, sub_apply, smul_apply, smul_eq_mul,
      huv.constantCurvature_apply_self_eq_one, hk, mul_one, sub_self]
  have hslot := endomorphismSlotSum_apply_eq_zero_of_sectional_nonneg hS hS₀ A
  simp only [endomorphismSlotSum_apply_vec, S, sub_apply, smul_apply, smul_eq_mul,
    constantCurvature_apply, huu, hvv, huv₀, hvu₀, mul_one, one_mul, mul_zero, zero_mul,
    sub_zero, real_inner_comm (A u) u, real_inner_comm (A v) v] at hslot
  rw [endomorphismSlotSum_apply_vec]
  linarith only [hslot]

/-- In dimension at least two, `sectionalMin r` is attained at an orthonormal pair `(u, v)`. -/
theorem exists_orthonormal_eq_sectionalMin (hn : 2 ≤ Module.finrank ℝ V) (r : FourTensor V) :
    ∃ u v : V, Orthonormal ℝ ![u, v] ∧ r ![u, v, u, v] = sectionalMin r := by
  have hKne : {u : Fin 2 → V | Orthonormal ℝ u}.Nonempty :=
    (TauCeti.nonempty_setOfPred_orthonormal_iff (ι := Fin 2)).2 (by simpa using hn)
  obtain ⟨u, hu, hmin⟩ := TauCeti.isCompact_setOfPred_orthonormal.exists_isMinOn hKne
    (r.cont.comp (f := fun u : Fin 2 → V ↦ ![u 0, u 1, u 0, u 1])
      (continuous_pi fun k ↦ by fin_cases k <;> exact continuous_apply _)).continuousOn
  exact ⟨u 0, u 1, hu.pair zero_ne_one, le_antisymm
    (le_sectionalMin_of_forall_le hKne fun w z hwz ↦ isMinOn_iff.1 hmin ![w, z] hwz)
    (sectionalMin_le_of_orthonormal r (hu.pair zero_ne_one))⟩

/-- In dimension at least two, `sectionalMax r` is attained at an orthonormal pair `(u, v)`. -/
theorem exists_orthonormal_eq_sectionalMax (hn : 2 ≤ Module.finrank ℝ V) (r : FourTensor V) :
    ∃ u v : V, Orthonormal ℝ ![u, v] ∧ r ![u, v, u, v] = sectionalMax r := by
  obtain ⟨u, v, huv, heq⟩ := exists_orthonormal_eq_sectionalMin hn (-r)
  exact ⟨u, v, huv, by simpa using neg_inj.2 heq⟩

end FiniteDimensional

end TauCeti.FourTensor
