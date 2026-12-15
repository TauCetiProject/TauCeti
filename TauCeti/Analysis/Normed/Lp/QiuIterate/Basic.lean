/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Exponent

/-!
# Iterated two-coordinate mixed norms

Starting with a normed space `E`, `QiuIterate p q E n` applies the operation
`X ↦ ℓ^p_2(ℓ^q_2(X))` exactly `n` times. Its coordinates are indexed by binary trees
with two successive choices at each iteration. Flattening the coordinates into an
ℓᵖ sum costs distortion at most `2 ^ (n * |1 / p - 1 / q|)`.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Proposition 3.11.
-/

public noncomputable section

open scoped ENNReal

namespace TauCeti

/-- The result of iterating `X ↦ ℓ^p_2(ℓ^q_2(X))`, starting with `E`. -/
abbrev QiuIterate (p q : ℝ≥0∞) (E : Type*) : ℕ → Type _
  | 0 => E
  | n + 1 => PiLp p (fun _ : Fin 2 ↦ PiLp q (fun _ : Fin 2 ↦ QiuIterate p q E n))

namespace QiuIterate

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

instance instNormedAddCommGroup (n : ℕ) : NormedAddCommGroup (QiuIterate p q E n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedAddCommGroup E)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (NormedAddCommGroup (PiLp p (fun _ : Fin 2 ↦
      PiLp q (fun _ : Fin 2 ↦ QiuIterate p q E n))))

instance instNormedSpace (n : ℕ) : NormedSpace 𝕜 (QiuIterate p q E n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedSpace 𝕜 E)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (NormedSpace 𝕜 (PiLp p (fun _ : Fin 2 ↦
      PiLp q (fun _ : Fin 2 ↦ QiuIterate p q E n))))

/-- Iteration preserves completeness of the fibre. -/
instance instCompleteSpace [CompleteSpace E] (n : ℕ) :
    CompleteSpace (QiuIterate p q E n) := by
  induction n with
  | zero => exact inferInstanceAs (CompleteSpace E)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (CompleteSpace (PiLp p (fun _ : Fin 2 ↦
      PiLp q (fun _ : Fin 2 ↦ QiuIterate p q E n))))

/-- Coordinate choices in an iterated two-coordinate mixed norm. -/
abbrev Coordinates : ℕ → Type
  | 0 => PUnit
  | n + 1 => (_ : Fin 2) × ((_ : Fin 2) × Coordinates n)

instance instFintypeCoordinates (n : ℕ) : Fintype (Coordinates n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((_ : Fin 2) × ((_ : Fin 2) × Coordinates n)))

/-- There are four scalar coordinates per iteration. -/
@[simp] theorem card_coordinates (n : ℕ) : Fintype.card (Coordinates n) = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Coordinates, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [ih, pow_succ]
    ring

/-- Flatten the coordinates into a finite ℓᵖ sum, retaining their order and values. -/
def flatten : (n : ℕ) → QiuIterate p q E n ≃ₗ[𝕜] PiLp p (fun _ : Coordinates n ↦ E)
  | 0 => (LinearEquiv.funUnique PUnit 𝕜 E).symm ≪≫ₗ (WithLp.linearEquiv p 𝕜 _).symm
  | n + 1 =>
    (WithLp.linearEquiv p 𝕜 _) ≪≫ₗ
      (LinearEquiv.piCongrRight fun _ : Fin 2 ↦
        (WithLp.linearEquiv q 𝕜 _) ≪≫ₗ
          (LinearEquiv.piCongrRight fun _ : Fin 2 ↦ flatten n) ≪≫ₗ
          (WithLp.linearEquiv p 𝕜 _).symm ≪≫ₗ
          (LinearIsometryEquiv.piLpCurry 𝕜 p (fun _ : Fin 2 ↦ fun _ : Coordinates n ↦ E)
            ).symm.toLinearEquiv) ≪≫ₗ
      (WithLp.linearEquiv p 𝕜 _).symm ≪≫ₗ
      (LinearIsometryEquiv.piLpCurry 𝕜 p
        (fun _ : Fin 2 ↦ fun _ : (_ : Fin 2) × Coordinates n ↦ E)).symm.toLinearEquiv

/-- Flattening the zeroth iterate gives the one-coordinate constant family. -/
@[simp] theorem flatten_zero_apply (x : E) (i : Coordinates 0) :
    flatten (p := p) (q := q) (𝕜 := 𝕜) 0 x i = x := (rfl)

/-- A coordinate of a flattened successor is the corresponding coordinate in its block. -/
@[simp] theorem flatten_succ_apply (n : ℕ) (x : QiuIterate p q E (n + 1))
    (i j : Fin 2) (k : Coordinates n) :
    flatten (𝕜 := 𝕜) (n + 1) x ⟨i, ⟨j, k⟩⟩ =
      flatten (p := p) (q := q) (E := E) (𝕜 := 𝕜) n (x i j) k := (rfl)

/-- Flattening the zeroth iterate preserves its norm. -/
private theorem norm_flatten_zero (x : E) :
    ‖flatten (p := p) (q := q) (E := E) (𝕜 := 𝕜) 0 x‖ = ‖x‖ := by
  have he : flatten (p := p) (q := q) (E := E) (𝕜 := 𝕜) 0 x =
      PiLp.single p PUnit.unit x := by
    ext i
    simpa [PiLp.single_apply, Subsingleton.elim i PUnit.unit] using
      (flatten_zero_apply (p := p) (q := q) (𝕜 := 𝕜) x i)
  rw [he, PiLp.norm_single]

private theorem norm_flatten_succ (n : ℕ) (x : QiuIterate p q E (n + 1)) :
    ‖flatten (𝕜 := 𝕜) (n + 1) x‖ =
      ‖WithLp.toLp p (fun i : Fin 2 ↦ WithLp.toLp p (fun j : Fin 2 ↦
        flatten (p := p) (q := q) (E := E) (𝕜 := 𝕜) n (x i j)))‖ := by
  let e := (LinearIsometryEquiv.piLpCurry 𝕜 p
      (fun _ : Fin 2 ↦ fun _ : (_ : Fin 2) × Coordinates n ↦ E)).trans
    (LinearIsometryEquiv.piLpCongrRight p fun _ : Fin 2 ↦
      LinearIsometryEquiv.piLpCurry 𝕜 p (fun _ : Fin 2 ↦ fun _ : Coordinates n ↦ E))
  have he : e (flatten (𝕜 := 𝕜) (n + 1) x) =
      WithLp.toLp p (fun i : Fin 2 ↦ WithLp.toLp p (fun j : Fin 2 ↦
        flatten (p := p) (q := q) (E := E) (𝕜 := 𝕜) n (x i j))) := by
    ext i j k
    simp only [e, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.piLpCongrRight_apply, LinearIsometryEquiv.piLpCurry_apply,
      PiLp.toLp_apply, Sigma.curry]
    exact flatten_succ_apply n x i j k
  exact (e.norm_map _).symm.trans (congrArg norm he)

/-- Flattening the mixed norm into ℓᵖ costs at most
`2 ^ max (1 / p - 1 / q) 0` per iteration. -/
theorem norm_flatten_le (n : ℕ) (x : QiuIterate p q E n) :
    ‖flatten (p := p) (q := q) (E := E) (𝕜 := 𝕜) n x‖ ≤
      ((2 : ℝ) ^ max (1 / p.toReal - 1 / q.toReal) 0) ^ n * ‖x‖ := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  induction n with
  | zero =>
    simpa only [pow_zero, one_mul] using
      (norm_flatten_zero (p := p) (q := q) (E := E) (𝕜 := 𝕜) x).le
  | succ n ih =>
    rw [norm_flatten_succ]
    calc
      _ ≤ ((2 : ℝ) ^ max (1 / p.toReal - 1 / q.toReal) 0) ^ n *
          ‖WithLp.toLp p (fun i : Fin 2 ↦ WithLp.toLp p (fun j : Fin 2 ↦ x i j))‖ :=
        PiLp.norm_le_mul_of_forall_norm_le_mul fun i ↦
          PiLp.norm_le_mul_of_forall_norm_le_mul fun j ↦ ih (x i j)
      _ ≤ _ := by
        have hrow (i : Fin 2) :=
          (x i).norm_toLp_ofLp_le_card_rpow_max_mul_norm hp hq
        have h := PiLp.norm_le_mul_of_forall_norm_le_mul
          (x := WithLp.toLp p fun i : Fin 2 ↦ WithLp.toLp p (fun j : Fin 2 ↦ x i j))
          (y := x) (fun i ↦ by simpa only [Fintype.card_fin, Nat.cast_ofNat] using hrow i)
        calc
          _ ≤ ((2 : ℝ) ^ max (1 / p.toReal - 1 / q.toReal) 0) ^ n *
              (((2 : ℝ) ^ max (1 / p.toReal - 1 / q.toReal) 0) * ‖x‖) := by
            gcongr
          _ = _ := by rw [pow_succ]; ring

/-- The inverse comparison costs at most
`2 ^ max (1 / q - 1 / p) 0` per iteration. -/
theorem norm_le_mul_norm_flatten (n : ℕ)
    (x : QiuIterate p q E n) :
    ‖x‖ ≤ ((2 : ℝ) ^ max (1 / q.toReal - 1 / p.toReal) 0) ^ n *
      ‖flatten (p := p) (q := q) (E := E) (𝕜 := 𝕜) n x‖ := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  induction n with
  | zero =>
    simpa only [pow_zero, one_mul] using
      (norm_flatten_zero (p := p) (q := q) (E := E) (𝕜 := 𝕜) x).ge
  | succ n ih =>
    rw [norm_flatten_succ]
    apply PiLp.norm_le_mul_of_forall_norm_le_mul
    intro i
    calc
      ‖x i‖ ≤ ((2 : ℝ) ^ max (1 / q.toReal - 1 / p.toReal) 0) ^ n *
          ‖WithLp.toLp q (fun j : Fin 2 ↦
            flatten (p := p) (q := q) (E := E) (𝕜 := 𝕜) n (x i j))‖ :=
        PiLp.norm_le_mul_of_forall_norm_le_mul fun j ↦ ih (x i j)
      _ ≤ _ := by
        have h := PiLp.norm_toLp_ofLp_le_card_rpow_max_mul_norm (p := q)
          (WithLp.toLp p (fun j : Fin 2 ↦
          flatten (p := p) (q := q) (E := E) (𝕜 := 𝕜) n (x i j)
          )) hq hp
        simp only [Fintype.card_fin, Nat.cast_ofNat] at h
        calc
          _ ≤ ((2 : ℝ) ^ max (1 / q.toReal - 1 / p.toReal) 0) ^ n *
              (((2 : ℝ) ^ max (1 / q.toReal - 1 / p.toReal) 0) *
                ‖WithLp.toLp p (fun j : Fin 2 ↦
                  flatten (p := p) (q := q) (E := E) (𝕜 := 𝕜) n (x i j))‖) := by
            gcongr
          _ = _ := by rw [pow_succ]; ring

end QiuIterate
end TauCeti
