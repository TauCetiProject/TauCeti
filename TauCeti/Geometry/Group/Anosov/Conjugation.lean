/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Geometry.Group.Anosov

/-!
# Conjugation invariance of Anosov representations

For a real or complex representation `ρ : Γ →* GL n 𝕜` and an invertible matrix `h`, the conjugate
representation `γ ↦ h ρ(γ) h⁻¹` is `k`-Anosov exactly when `ρ` is. Conjugation rescales every
singular value of `ρ(γ)` by at most `κ = ‖h‖ ‖h⁻¹‖`, so every logarithmic gap moves by at most
`2 log κ`.

This closes the conjugation half of `HigherTeichmullerTheoryDictionary` README 4.1.

## Main definitions

* `Group.Generators.conjRep`: conjugation of a representation by an invertible matrix.

## Main results

* `singularValues_conj_le`, `singularValues_conj_ge`: the pointwise bounds
  `σᵢ(h g h⁻¹) ≤ κ σᵢ(g)` and `σᵢ(g) ≤ κ σᵢ(h g h⁻¹)`.
* `abs_singularValueGap_conj_sub_le`: conjugation moves each singular-value gap by at most
  `2 log κ`.
* `IsKAnosov.conj`: conjugating a `k`-Anosov representation gives a `k`-Anosov representation.
* `isKAnosov_conj_iff`: `k`-Anosov is invariant under conjugation.

## References

* J. Bochi, R. Potrie and A. Sambarino, *Anosov representations and dominated splittings*,
  J. Eur. Math. Soc. 21 (2019), (3.2).
* O. Guichard, F. Labourie, A. Wienhard, *Anosov representations: domains of discontinuity and
  applications*, Inventiones Mathematicae 190 (2012), §2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace Group.Generators

variable {𝕜 n Γ ι : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Group Γ]

/-- Conjugation of a representation by an invertible matrix: `γ ↦ h ρ(γ) h⁻¹`. -/
def conjRep (h : GL n 𝕜) (ρ : Γ →* GL n 𝕜) : Γ →* GL n 𝕜 :=
  (MulAut.conj h).toMonoidHom.comp ρ

/-- The conjugate representation sends `γ` to `h * ρ γ * h⁻¹`. -/
@[simp]
theorem conjRep_apply (h : GL n 𝕜) (ρ : Γ →* GL n 𝕜) (γ : Γ) :
    conjRep h ρ γ = h * ρ γ * h⁻¹ :=
  by simp [conjRep]

/-- Conjugating by `h⁻¹` undoes conjugation by `h`. -/
@[simp]
theorem conjRep_conjRep (h : GL n 𝕜) (ρ : Γ →* GL n 𝕜) :
    conjRep h⁻¹ (conjRep h ρ) = ρ := by
  ext γ
  simp only [conjRep_apply, inv_inv]
  group

/-- The operator-norm factor `κ = max 1 (‖h‖ ‖h⁻¹‖)` by which conjugation can move singular
values. The `max 1` makes the factor at least one, including in dimension zero. -/
def conjFactor (h : GL n 𝕜) : ℝ :=
  max 1 (‖toEuclideanCLM (n := n) (𝕜 := 𝕜) (h : Matrix n n 𝕜)‖ *
    ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) ((h⁻¹ : GL n 𝕜) : Matrix n n 𝕜)‖)

/-- The conjugation factor is at least one. -/
theorem one_le_conjFactor (h : GL n 𝕜) : 1 ≤ conjFactor h :=
  by
    rw [conjFactor]
    exact le_max_left _ _

/-- The conjugation factor is positive. -/
theorem conjFactor_pos (h : GL n 𝕜) : 0 < conjFactor h :=
  one_pos.trans_le (one_le_conjFactor h)

/-- The logarithm of the conjugation factor is nonnegative. -/
theorem log_conjFactor_nonneg (h : GL n 𝕜) : 0 ≤ Real.log (conjFactor h) :=
  Real.log_nonneg (one_le_conjFactor h)

/-- Conjugation of a matrix is multiplication on the left and on the right by `h`. -/
private theorem coe_mul_conj (h g : GL n 𝕜) :
    ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜) =
      (h : Matrix n n 𝕜) * (g : Matrix n n 𝕜) * ((h⁻¹ : GL n 𝕜) : Matrix n n 𝕜) := by
  simp [Units.val_mul]

/-- On Euclidean space, conjugation of matrices is multiplication of the corresponding
continuous linear endomorphisms. -/
private theorem toEuclideanCLM_conj (h g : GL n 𝕜) :
    toEuclideanCLM (n := n) (𝕜 := 𝕜) ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜) =
      toEuclideanCLM (n := n) (𝕜 := 𝕜) (h : Matrix n n 𝕜) *
        toEuclideanCLM (n := n) (𝕜 := 𝕜) (g : Matrix n n 𝕜) *
          toEuclideanCLM (n := n) (𝕜 := 𝕜) ((h⁻¹ : GL n 𝕜) : Matrix n n 𝕜) := by
  rw [coe_mul_conj, map_mul, map_mul]

/-- On Euclidean space, matrix conjugation is composition with the two operator norms. -/
private theorem toEuclideanLin_conj (h g : GL n 𝕜) :
    toEuclideanLin ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜) =
      toEuclideanLin (h : Matrix n n 𝕜) ∘ₗ toEuclideanLin (g : Matrix n n 𝕜) ∘ₗ
        toEuclideanLin ((h⁻¹ : GL n 𝕜) : Matrix n n 𝕜) := by
  have hCLM := toEuclideanCLM_conj h g
  have hlin := congrArg (fun f : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n => f.toLinearMap) hCLM
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.toLinearMap_comp,
    coe_toEuclideanCLM_eq_toEuclideanLin, LinearMap.comp_assoc] using hlin

/-- The two-sided singular-value bound for conjugation:
`σᵢ(h g h⁻¹) ≤ κ σᵢ(g)` with `κ = max 1 (‖h‖ ‖h⁻¹‖)`. -/
theorem singularValues_conj_le (h g : GL n 𝕜) (i : ℕ) :
    (toEuclideanLin ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜)).singularValues i ≤
      conjFactor h * (toEuclideanLin (g : Matrix n n 𝕜)).singularValues i := by
  let T : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    toEuclideanCLM (n := n) (𝕜 := 𝕜) (h : Matrix n n 𝕜)
  let U : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    toEuclideanCLM (n := n) (𝕜 := 𝕜) ((h⁻¹ : GL n 𝕜) : Matrix n n 𝕜)
  let G : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    toEuclideanCLM (n := n) (𝕜 := 𝕜) (g : Matrix n n 𝕜)
  have hcomp : toEuclideanLin ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜) =
      T.toLinearMap ∘ₗ G.toLinearMap ∘ₗ U.toLinearMap := by
    simpa only [T, U, G, ← coe_toEuclideanCLM_eq_toEuclideanLin] using toEuclideanLin_conj h g
  have hG : toEuclideanLin (g : Matrix n n 𝕜) = G.toLinearMap :=
    (coe_toEuclideanCLM_eq_toEuclideanLin (g : Matrix n n 𝕜)).symm
  rw [hcomp, hG]
  have h1 : ((T.toLinearMap ∘ₗ (G.toLinearMap ∘ₗ U.toLinearMap)).singularValues i) ≤
      ‖T‖ * (G.toLinearMap ∘ₗ U.toLinearMap).singularValues i := by
    exact LinearMap.singularValues_comp_le T.toLinearMap (G.toLinearMap ∘ₗ U.toLinearMap)
      (c := ‖T‖) (fun y => T.le_opNorm y) i
  have h2 : (G.toLinearMap ∘ₗ U.toLinearMap).singularValues i ≤
      ‖U‖ * G.toLinearMap.singularValues i := by
    exact LinearMap.singularValues_comp_le_right G.toLinearMap U.toLinearMap
      (c := ‖U‖) (norm_nonneg U) (fun x => U.le_opNorm x) i
  calc
    (T.toLinearMap ∘ₗ (G.toLinearMap ∘ₗ U.toLinearMap)).singularValues i
        ≤ ‖T‖ * (G.toLinearMap ∘ₗ U.toLinearMap).singularValues i := h1
    _ ≤ ‖T‖ * (‖U‖ * G.toLinearMap.singularValues i) := by
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg T)
    _ = (‖T‖ * ‖U‖) * G.toLinearMap.singularValues i := by ring
    _ ≤ conjFactor h * G.toLinearMap.singularValues i := by
      rw [conjFactor]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (G.toLinearMap.singularValues_nonneg i)

/-- The reverse singular-value bound for conjugation:
`σᵢ(g) ≤ κ σᵢ(h g h⁻¹)`. -/
theorem singularValues_conj_ge (h g : GL n 𝕜) (i : ℕ) :
    (toEuclideanLin (g : Matrix n n 𝕜)).singularValues i ≤
      conjFactor h * (toEuclideanLin ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜)).singularValues i := by
  have h' := singularValues_conj_le h⁻¹ (h * g * h⁻¹) i
  have hc : conjFactor h⁻¹ = conjFactor h := by
    simp only [conjFactor, inv_inv, mul_comm]
  have hmul : h⁻¹ * (h * g * h⁻¹) * h = g := by group
  simpa only [hc, inv_inv, hmul] using h'

private theorem abs_singularValueGap_conj_sub_le_of_lt (h g : GL n 𝕜) {k : ℕ}
    (hklt : k < Fintype.card n) :
    |singularValueGap k (h * g * h⁻¹) - singularValueGap k g| ≤
      2 * Real.log (conjFactor h) := by
  let κ : ℝ := conjFactor h
  have hκ : 0 < κ := conjFactor_pos h
  rw [singularValueGap_eq_log_sub_log hklt, singularValueGap_eq_log_sub_log hklt]
  have hposG : 0 < (toEuclideanLin (g : Matrix n n 𝕜)).singularValues k :=
    singularValues_toEuclideanLin_pos g.det_ne_zero hklt
  have hposG' : 0 < (toEuclideanLin (g : Matrix n n 𝕜)).singularValues (k - 1) :=
    singularValues_toEuclideanLin_pos g.det_ne_zero ((Nat.sub_le k 1).trans_lt hklt)
  have hposC : 0 < (toEuclideanLin ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜)).singularValues k :=
    singularValues_toEuclideanLin_pos (h * g * h⁻¹).det_ne_zero hklt
  have hposC' : 0 <
      (toEuclideanLin ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜)).singularValues (k - 1) :=
    singularValues_toEuclideanLin_pos (h * g * h⁻¹).det_ne_zero
      ((Nat.sub_le k 1).trans_lt hklt)
  have hlo := singularValues_conj_ge h g (k - 1)
  have hhi := singularValues_conj_le h g k
  have hlo' := singularValues_conj_le h g (k - 1)
  have hhi' := singularValues_conj_ge h g k
  have hL1 : Real.log ((toEuclideanLin (g : Matrix n n 𝕜)).singularValues (k - 1)) -
      Real.log κ ≤
      Real.log ((toEuclideanLin ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜)).singularValues
        (k - 1)) := by
    have hle := (Real.log_le_log_iff hposG' (mul_pos hκ hposC')).2 hlo
    rw [Real.log_mul (ne_of_gt hκ) (ne_of_gt hposC')] at hle
    linarith
  have hR1 : Real.log ((toEuclideanLin ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜)).singularValues
        (k - 1)) ≤
      Real.log ((toEuclideanLin (g : Matrix n n 𝕜)).singularValues (k - 1)) + Real.log κ := by
    have hle := (Real.log_le_log_iff hposC' (mul_pos hκ hposG')).2 hlo'
    rw [Real.log_mul (ne_of_gt hκ) (ne_of_gt hposG')] at hle
    linarith
  have hL2 : Real.log ((toEuclideanLin (g : Matrix n n 𝕜)).singularValues k) -
      Real.log κ ≤
      Real.log ((toEuclideanLin ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜)).singularValues k) := by
    have hle := (Real.log_le_log_iff hposG (mul_pos hκ hposC)).2 hhi'
    rw [Real.log_mul (ne_of_gt hκ) (ne_of_gt hposC)] at hle
    linarith
  have hR2 : Real.log ((toEuclideanLin ((h * g * h⁻¹ : GL n 𝕜) : Matrix n n 𝕜)).singularValues
        k) ≤
      Real.log ((toEuclideanLin (g : Matrix n n 𝕜)).singularValues k) + Real.log κ := by
    have hle := (Real.log_le_log_iff hposC (mul_pos hκ hposG)).2 hhi
    rw [Real.log_mul (ne_of_gt hκ) (ne_of_gt hposG)] at hle
    linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Conjugation moves each singular-value gap by at most `2 log κ`:
`|gap(h g h⁻¹) - gap(g)| ≤ 2 log κ` with `κ = max 1 (‖h‖ ‖h⁻¹‖)`. -/
theorem abs_singularValueGap_conj_sub_le (h g : GL n 𝕜) (k : ℕ) :
    |singularValueGap k (h * g * h⁻¹) - singularValueGap k g| ≤
      2 * Real.log (conjFactor h) := by
  rcases lt_or_ge k (Fintype.card n) with hklt | hkge
  · exact abs_singularValueGap_conj_sub_le_of_lt h g hklt
  · have hcard : Fintype.card n ≤ k := hkge
    simp only [singularValueGap_of_card_le hcard, sub_self, abs_zero]
    linarith [log_conjFactor_nonneg h]

/-- Conjugation by an invertible matrix preserves `k`-Anosov representations. -/
theorem IsKAnosov.conj {S : Group.Generators Γ ι} {k : ℕ} {ρ : Γ →* GL n 𝕜}
    (hρ : S.IsKAnosov k ρ) (h : GL n 𝕜) : S.IsKAnosov k (conjRep h ρ) := by
  obtain ⟨c, hc, C, hC, hgap⟩ := isKAnosov_iff.1 hρ
  refine isKAnosov_iff.2 ⟨c, hc, C + 2 * Real.log (conjFactor h), ?_, fun γ => ?_⟩
  · linarith [log_conjFactor_nonneg h]
  · have hg := abs_singularValueGap_conj_sub_le h (ρ γ) k
    have hlow : singularValueGap k (ρ γ) - 2 * Real.log (conjFactor h) ≤
        singularValueGap k (conjRep h ρ γ) := by
      have := (abs_le.mp hg).1
      rw [conjRep_apply]
      linarith
    linarith [hgap γ]

/-- Conjugation by an invertible matrix leaves `k`-Anosov representations unchanged. -/
@[simp]
theorem isKAnosov_conj_iff {S : Group.Generators Γ ι} {k : ℕ} {ρ : Γ →* GL n 𝕜}
    (h : GL n 𝕜) : S.IsKAnosov k (conjRep h ρ) ↔ S.IsKAnosov k ρ :=
  ⟨fun h' => by
    simpa only [conjRep_conjRep] using h'.conj h⁻¹, fun h' => h'.conj h⟩

end Group.Generators

end

end
