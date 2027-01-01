/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.MatrixGroup
public import TauCeti.Analysis.Polynomial.Matrix.Basic
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Analysis.Polynomial.Tail
import Mathlib.Analysis.Matrix.Normed

/-!
# Polynomial arcs in real matrix groups

Suppose a polynomial matrix path takes values in a subgroup on an initial
interval. Divide on the left by the value at zero. The group need not be closed.
The arc has semialgebraic image. The local containment theorem
`Subgroup.exists_isAlgebraicSet_eventually_mem_ambientConnectedComponentOfOne` gives
an algebraic subgroup whose equations hold on the arc near zero.
They hold for all parameters by polynomial continuation.

The path can pass through singular matrices. On a final half-line it is
invertible, and ratios lie in the identity component of the algebraic
subgroup. This puts the ratios back in the original subgroup.
-/

public section

open Matrix Set Filter Topology MvPolynomial TauCeti TauCeti.Polynomial
open scoped Matrix.Norms.Operator

namespace TauCeti

variable {J : Type*} {d : ℕ}

/-- The image of a closed interval under a polynomial path is semialgebraic. -/
theorem Polynomial.IsPolynomialPath.isSemialgebraic_image_Icc [Finite J] {P : ℝ → J → ℝ}
    (hp : IsPolynomialPath d P) (a b : ℝ) : IsSemialgebraic (P '' Icc a b) := by
  choose p _ he using hp.exists_polynomial
  have hs : IsSemialgebraic {x : Unit → ℝ | x () ∈ Icc a b} := by
    simpa only [eval_C, eval_X, mem_Icc, Set.ofPred_and] using
      (isSemialgebraic_eval_le (C a) (X ())).inter (isSemialgebraic_eval_le (X ()) (C b))
  convert hs.image_eval (fun i ↦ (p i).toMvPolynomial ()) using 1
  simp only [eval_toMvPolynomial, he]
  ext y
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨fun _ ↦ t, ht, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x (), hx, h⟩⟩

end TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TauCeti.Polynomial.IsPolynomialPath

variable {d : ℕ} {P : ℝ → Matrix ι ι ℝ} {F : Subgroup (GeneralLinearGroup ι ℝ)} {δ : ℝ}

private theorem exists_algebraic_extension
    (hp : IsPolynomialPath d (fun t ↦ Function.uncurry (P t))) (h0 : P 0 = 1)
    (hd : 0 < δ) (hf : ∀ t ∈ Icc 0 δ, ∃ g ∈ F, g.val = P t) :
    ∃ H : Subgroup (GeneralLinearGroup ι ℝ), H.ambientConnectedComponentOfOne ≤ F ∧
      ∀ (t : ℝ) (g : GeneralLinearGroup ι ℝ), g.val = P t → g ∈ H := by
  let c := matrixCoordinates (MonoidHom.id (GeneralLinearGroup ι ℝ))
  let S := (fun t ↦ Function.uncurry (P t)) '' Icc (0 : ℝ) δ
  have hs : S ⊆ c '' (F : Set (GeneralLinearGroup ι ℝ)) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨g, hg, he⟩ := hf t ht
    refine ⟨g, hg, ?_⟩
    simp only [c, matrixCoordinates_def, MonoidHom.id_apply, he]
  obtain ⟨H, ha, hh, hpieces⟩ :=
    F.exists_isAlgebraicSet_eventually_mem_ambientConnectedComponentOfOne
      (ρ := MonoidHom.id _) IsClosedEmbedding.id
  have hev := hpieces S (hp.isSemialgebraic_image_Icc _ _) hs
  have hc : Continuous P := continuous_matrix fun i j ↦
    (continuous_apply j).comp (hp.matrix_row i).continuous
  choose! g _ hg using hf
  have ht : Tendsto g (𝓝[≥] 0) (𝓝 1) := by
    have he : IsEmbedding (Units.val : GeneralLinearGroup ι ℝ → Matrix ι ι ℝ) :=
      Units.isOpenEmbedding_val.isEmbedding
    rw [he.tendsto_nhds_iff, Units.val_one, ← h0]
    exact (hc.continuousWithinAt).tendsto.congr'
      ((eventually_mem_set.mpr (Icc_mem_nhdsGE hd)).mono (fun t ht ↦ (hg t ht).symm))
  have hid : matrixCoordinates (MonoidHom.id (GeneralLinearGroup ι ℝ)) =
      (fun M : Matrix ι ι ℝ ↦ Function.uncurry M) ∘ Units.val := by
    funext a
    simp only [matrixCoordinates_def, MonoidHom.id_apply, Function.comp_apply]
  rw [hid] at ha
  obtain ⟨B, hB, hHB⟩ := isAlgebraicSet_comp_iff.mp ha
  have hmemB (a : GeneralLinearGroup ι ℝ) : a ∈ H ↔ a.val ∈ B := by
    rw [← SetLike.mem_coe, hHB, mem_preimage]
  have hmem : ∀ᶠ t in 𝓝[≥] 0, P t ∈ B := by
    filter_upwards [Icc_mem_nhdsGE hd, ht.eventually hev] with t ht ht'
    rw [← hg t ht, ← hmemB]
    refine H.ambientConnectedComponentOfOne_le (ht' ⟨t, ht, ?_⟩)
    simp only [matrixCoordinates_def, MonoidHom.id_apply, hg t ht]
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hmem
  have hinf : (P ⁻¹' B).Infinite := (Icc_infinite hb).mono hsub
  refine ⟨H, hh, fun t a heq ↦ ?_⟩
  rw [hmemB, heq]
  exact hB.mem_of_polynomial_path (f := P)
    (fun i ↦ (hp.exists_polynomial i).imp fun _ h ↦ h.2) hinf t

/-- Suppose a polynomial matrix path takes values in a subgroup `F` on `[0, δ]`,
where `0 < δ`. Then there is a time `T` such that `P T` is invertible and
`(P T)⁻¹ * P t` belongs to `F` for each `t ≥ T`. -/
theorem exists_tail_ratios
    (hp : IsPolynomialPath d (fun t ↦ Function.uncurry (P t)))
    (hd : 0 < δ) (hf : ∀ t ∈ Icc 0 δ, ∃ g ∈ F, g.val = P t) :
    ∃ (T : ℝ) (B : GeneralLinearGroup ι ℝ), B.val = P T ∧
      ∀ t ≥ T, ∃ g ∈ F, B.val * g.val = P t := by
  obtain ⟨A, ha, ha0⟩ := hf 0 ⟨le_rfl, hd.le⟩
  let Q := fun t ↦ (A⁻¹).val * P t
  have hq : IsPolynomialPath (0 + d) (fun t ↦ Function.uncurry (Q t)) :=
    IsPolynomialPath.matrix_mul (M := fun _ ↦ (A⁻¹).val) (N := P)
      (IsPolynomialPath.const (Function.uncurry (A⁻¹).val)) hp
  have h0 : Q 0 = 1 := Units.inv_mul_of_eq ha0
  have hqf (t : ℝ) (ht : t ∈ Icc 0 δ) : ∃ g ∈ F, g.val = Q t := by
    obtain ⟨g, hg, he⟩ := hf t ht
    exact ⟨A⁻¹ * g, F.mul_mem (F.inv_mem ha) hg, by simp only [Units.val_mul, he, Q]⟩
  obtain ⟨H, hh, he⟩ := exists_algebraic_extension hq h0 hd hqf
  have hdet := (IsPolynomialOnTail.det (hq.isPolynomialOnTail_entry 0)).eventually_abs_ge_one
    (by rw [h0, Matrix.det_one])
  obtain ⟨T, ht⟩ := eventually_atTop.mp hdet
  have hu (t : ℝ) (h : T ≤ t) : ∃ g : GeneralLinearGroup ι ℝ, g.val = Q t := by
    have hd : IsUnit (Q t).det :=
      isUnit_iff_ne_zero.mpr (abs_pos.mp (lt_of_lt_of_le zero_lt_one (ht t h)))
    exact ⟨GeneralLinearGroup.mk'' _ hd, rfl⟩
  choose! g hg using hu
  have hP (t : ℝ) (ht : T ≤ t) : A.val * (g t).val = P t := by
    rw [hg t ht]
    exact Units.mul_inv_cancel_left A (P t)
  refine ⟨T, A * g T, by rw [Units.val_mul, hP T le_rfl], ?_⟩
  have hc : Continuous Q := continuous_matrix fun i j ↦
    (continuous_apply j).comp (hq.matrix_row i).continuous
  have hgc : ContinuousOn g (Ici T) :=
    (Units.isOpenEmbedding_val (R := Matrix ι ι ℝ)).isEmbedding.continuousOn_iff.mpr
      (hc.continuousOn.congr hg)
  let r := fun t ↦ (g T)⁻¹ * g t
  have hrc : ContinuousOn r (Ici T) := continuousOn_const.mul hgc
  have hr (u : Ici T) : r u ∈ H :=
    H.mul_mem (H.inv_mem (he _ _ (hg _ le_rfl))) (he _ _ (hg _ u.property))
  have : PreconnectedSpace (Ici T) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  intro t ht
  refine ⟨r t, hh ?_, ?_⟩
  · exact Subgroup.mem_ambientConnectedComponentOfOne_of_continuous hrc.domRestrict hr
      (x₀ := ⟨T, le_rfl⟩) (inv_mul_cancel (g T)) ⟨t, ht⟩
  simp only [r, Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left, hP t ht]

end TauCeti.Polynomial.IsPolynomialPath
