/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison

/-!
# Iterated binary mixed norms

Starting with a normed space `E`, `QiuIterate p q E n` applies the operation
`X ↦ ℓ^p_2(ℓ^q_2(X))` exactly `n` times. Changing each inner exponent to `p` identifies
this space with a finite ℓᵖ sum, for norm exponents at least one, with distortion at most
`2 ^ (n * |1 / p.toReal - 1 / q.toReal|)`.

Selecting one inner coordinate at every step gives an isometric binary ℓᵖ block;
selecting one outer coordinate instead gives an isometric binary ℓ^q block. Their
dimensions grow with the iteration depth, detecting restrictions on uniform type and
cotype estimates.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Proposition 3.11.
-/

public noncomputable section

open scoped ENNReal

universe u

namespace TauCeti

/-- The `n`-fold iteration of the binary mixed sum `X ↦ ℓ^p_2(ℓ^q_2(X))`. -/
abbrev QiuIterate (p q : ℝ≥0∞) (E : Type u) : ℕ → Type u
  | 0 => E
  | n + 1 => PiLp p fun _ : Fin 2 ↦ PiLp q fun _ : Fin 2 ↦ QiuIterate p q E n

namespace QiuIterate

variable {p q : ℝ≥0∞}

instance instNormedAddCommGroup {E : Type*} [NormedAddCommGroup E]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    (n : ℕ) → NormedAddCommGroup (QiuIterate p q E n)
  | 0 => inferInstanceAs (NormedAddCommGroup E)
  | n + 1 =>
    letI : NormedAddCommGroup (QiuIterate p q E n) := instNormedAddCommGroup n
    inferInstanceAs (NormedAddCommGroup
      (PiLp p fun _ : Fin 2 ↦ PiLp q fun _ : Fin 2 ↦ QiuIterate p q E n))

instance instNormedSpace {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    (n : ℕ) → NormedSpace 𝕜 (QiuIterate p q E n)
  | 0 => inferInstanceAs (NormedSpace 𝕜 E)
  | n + 1 =>
    letI : NormedSpace 𝕜 (QiuIterate p q E n) := instNormedSpace n
    inferInstanceAs (NormedSpace 𝕜
      (PiLp p fun _ : Fin 2 ↦ PiLp q fun _ : Fin 2 ↦ QiuIterate p q E n))

instance instCompleteSpace {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    (n : ℕ) → CompleteSpace (QiuIterate p q E n)
  | 0 => inferInstanceAs (CompleteSpace E)
  | n + 1 =>
    letI : CompleteSpace (QiuIterate p q E n) := instCompleteSpace n
    inferInstanceAs (CompleteSpace
      (PiLp p fun _ : Fin 2 ↦ PiLp q fun _ : Fin 2 ↦ QiuIterate p q E n))

/-- Every finite iterate of a finite-dimensional fibre is finite-dimensional, for any
choice of its two norm exponents. -/
instance instModuleFinite {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Module.Finite 𝕜 E]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    (n : ℕ) → Module.Finite 𝕜 (QiuIterate p q E n)
  | 0 => inferInstanceAs (Module.Finite 𝕜 E)
  | n + 1 =>
    letI : Module.Finite 𝕜 (QiuIterate p q E n) := instModuleFinite n
    inferInstanceAs (Module.Finite 𝕜
      (PiLp p fun _ : Fin 2 ↦ PiLp q fun _ : Fin 2 ↦ QiuIterate p q E n))

/-- The four-branch coordinate tree of depth `n`. -/
abbrev Index : ℕ → Type
  | 0 => PUnit
  | n + 1 => Σ _ : Fin 2, Σ _ : Fin 2, Index n

instance (n : ℕ) : Fintype (Index n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Σ _ : Fin 2, Σ _ : Fin 2, Index n))

/-- The depth-`n` coordinate tree has exactly `4 ^ n` leaves. -/
@[simp] theorem card_index (n : ℕ) : Fintype.card (Index n) = 4 ^ n := by
  induction n with
  | zero => simp [Index]
  | succ n ih => simp [Index, ih, pow_succ]; ring

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (𝕜 : Type*) [NormedField 𝕜] (E : Type u)
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The coordinate identification with the iteration having both exponents equal to `p`.
The map preserves every scalar coordinate; its norm comparison is given below. -/
def diagonalEquiv : (n : ℕ) → QiuIterate p q E n ≃ₗ[𝕜] QiuIterate p p E n
  | 0 => LinearEquiv.refl 𝕜 E
  | n + 1 =>
    { toFun x := WithLp.toLp p fun i ↦ WithLp.toLp p fun j ↦ diagonalEquiv n (x i j)
      invFun x := WithLp.toLp p fun i ↦ WithLp.toLp q fun j ↦
        (diagonalEquiv n).symm (x i j)
      left_inv x := by ext i j; simp
      right_inv x := by ext i j; simp
      map_add' x y := by ext i j; simp
      map_smul' c x := by ext i j; simp }

/-- At depth zero the coordinate identification is the identity equivalence. -/
@[simp] theorem diagonalEquiv_zero :
    diagonalEquiv (p := p) (q := q) 𝕜 E 0 = LinearEquiv.refl 𝕜 E := (rfl)

/-- The coordinate identification acts recursively on each of the four subblocks. -/
@[simp] theorem diagonalEquiv_succ_apply (n : ℕ) (x : QiuIterate p q E (n + 1))
    (i j : Fin 2) : diagonalEquiv (p := p) (q := q) 𝕜 E (n + 1) x i j =
      diagonalEquiv (p := p) (q := q) 𝕜 E n (x i j) := (rfl)

/-- Each inner block of the coordinate identification changes its exponent to `p`
after recursively identifying its two entries. -/
@[simp] theorem diagonalEquiv_succ_apply_eq (n : ℕ) (x : QiuIterate p q E (n + 1))
    (i : Fin 2) : diagonalEquiv (p := p) (q := q) 𝕜 E (n + 1) x i =
      WithLp.toLp p (fun j ↦ diagonalEquiv (p := p) (q := q) 𝕜 E n (x i j)) := by
  ext j
  exact diagonalEquiv_succ_apply 𝕜 E n x i j

/-- The inverse coordinate identification acts recursively on the four subblocks. -/
@[simp] theorem diagonalEquiv_symm_succ_apply (n : ℕ) (x : QiuIterate p p E (n + 1))
    (i j : Fin 2) : (diagonalEquiv (p := p) (q := q) 𝕜 E (n + 1)).symm x i j =
      (diagonalEquiv (p := p) (q := q) 𝕜 E n).symm (x i j) := (rfl)

/-- Changing the inner exponent to the outer exponent has this one-sided norm cost
at each iteration, including infinite norm exponents. -/
theorem norm_diagonalEquiv_le (n : ℕ) (x : QiuIterate p q E n) :
    ‖diagonalEquiv (p := p) (q := q) 𝕜 E n x‖ ≤
      (2 ^ max (1 / p.toReal - 1 / q.toReal) 0) ^ n * ‖x‖ := by
  induction n with
  | zero =>
    simp only [diagonalEquiv_zero, LinearEquiv.refl_apply, pow_zero, one_mul, le_refl]
  | succ n ih =>
    apply PiLp.norm_le_mul_of_forall_norm_le_mul
    intro i
    let y := WithLp.toLp q fun j : Fin 2 ↦ diagonalEquiv (p := p) (q := q) 𝕜 E n (x i j)
    have h₁ := PiLp.norm_toLp_ofLp_le_card_rpow_max (p := p) y
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
    have h₂ : ‖y‖ ≤ (2 ^ max (1 / p.toReal - 1 / q.toReal) 0) ^ n * ‖x i‖ :=
      PiLp.norm_le_mul_of_forall_norm_le_mul fun j ↦ ih (x i j)
    rw [diagonalEquiv_succ_apply_eq]
    calc
      _ ≤ 2 ^ max (1 / p.toReal - 1 / q.toReal) 0 * ‖y‖ := by simpa using h₁
      _ ≤ 2 ^ max (1 / p.toReal - 1 / q.toReal) 0 *
          ((2 ^ max (1 / p.toReal - 1 / q.toReal) 0) ^ n * ‖x i‖) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- The inverse coordinate identification has the reciprocal one-sided norm cost. -/
theorem norm_le_mul_norm_diagonalEquiv (n : ℕ) (x : QiuIterate p q E n) :
    ‖x‖ ≤ (2 ^ max (1 / q.toReal - 1 / p.toReal) 0) ^ n *
      ‖diagonalEquiv (p := p) (q := q) 𝕜 E n x‖ := by
  induction n with
  | zero =>
    simp only [diagonalEquiv_zero, LinearEquiv.refl_apply, pow_zero, one_mul, le_refl]
  | succ n ih =>
    apply PiLp.norm_le_mul_of_forall_norm_le_mul
    intro i
    let y := WithLp.toLp q fun j : Fin 2 ↦ diagonalEquiv (p := p) (q := q) 𝕜 E n (x i j)
    have h₁ : ‖x i‖ ≤ (2 ^ max (1 / q.toReal - 1 / p.toReal) 0) ^ n * ‖y‖ :=
      PiLp.norm_le_mul_of_forall_norm_le_mul fun j ↦ ih (x i j)
    have h₂ := PiLp.norm_toLp_ofLp_le_card_rpow_max (p := q)
      (WithLp.toLp p (WithLp.ofLp y))
      (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    rw [diagonalEquiv_succ_apply_eq]
    calc
      _ ≤ (2 ^ max (1 / q.toReal - 1 / p.toReal) 0) ^ n * ‖y‖ := h₁
      _ ≤ (2 ^ max (1 / q.toReal - 1 / p.toReal) 0) ^ n *
          (2 ^ max (1 / q.toReal - 1 / p.toReal) 0 *
            ‖WithLp.toLp p (WithLp.ofLp y)‖) := by gcongr; simpa using h₂
      _ = _ := by rw [pow_succ]; ring

/-- When both exponents coincide, flattening the coordinate tree is an isometry onto
an ℓᵖ sum of `4 ^ n` copies of the original fibre. -/
def diagonalIsometry : (n : ℕ) →
    QiuIterate p p E n ≃ₗᵢ[𝕜] PiLp p (fun _ : Index n ↦ E)
  | 0 =>
    { toLinearEquiv := (PiLp.equivOfUnique p 𝕜 (fun _ : PUnit ↦ E)).symm.toLinearEquiv
      norm_map' x := by
        exact (PiLp.norm_apply_eq_norm
          (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' _ PUnit.unit).symm }
  | n + 1 =>
    (LinearIsometryEquiv.piLpCongrRight p fun _ : Fin 2 ↦
      LinearIsometryEquiv.piLpCongrRight p fun _ : Fin 2 ↦ diagonalIsometry n).trans
      ((LinearIsometryEquiv.piLpCongrRight p fun _ : Fin 2 ↦
        (LinearIsometryEquiv.piLpCurry 𝕜 p (fun _ : Fin 2 ↦ fun _ : Index n ↦ E)).symm).trans
        (LinearIsometryEquiv.piLpCurry 𝕜 p
          (fun _ : Fin 2 ↦ fun _ : (Σ _ : Fin 2, Index n) ↦ E)).symm)

/-- Flattening a depth-zero tree produces the constant function on the singleton. -/
@[simp] theorem diagonalIsometry_zero_apply (x : E) (i : Index 0) :
    diagonalIsometry (p := p) 𝕜 E 0 x i = x := by
  simp [diagonalIsometry]

/-- Flattening reads the indicated subblock and then the remaining branch. -/
@[simp] theorem diagonalIsometry_succ_apply (n : ℕ) (x : QiuIterate p p E (n + 1))
    (i j : Fin 2) (k : Index n) :
    diagonalIsometry (p := p) 𝕜 E (n + 1) x ⟨i, j, k⟩ =
      diagonalIsometry (p := p) 𝕜 E n (x i j) k := by
  simp [diagonalIsometry, Sigma.uncurry]

/-- The inverse flattening of a depth-zero tree reads its unique coordinate. -/
-- The simpNF linter rejects this inverse form as an inapplicable simp rule.
theorem diagonalIsometry_symm_zero_apply (x : PiLp p (fun _ : Index 0 ↦ E)) :
    (diagonalIsometry (p := p) 𝕜 E 0).symm x = x PUnit.unit := by
  apply (diagonalIsometry (p := p) 𝕜 E 0).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact PiLp.ext fun i ↦ (congrArg x (Subsingleton.elim i PUnit.unit)).trans
    (diagonalIsometry_zero_apply 𝕜 E (x PUnit.unit) i).symm

/-- The inverse flattening reconstructs each subblock from its coordinate slice. -/
@[simp] theorem diagonalIsometry_symm_succ_apply (n : ℕ)
    (x : PiLp p (fun _ : Index (n + 1) ↦ E)) (i j : Fin 2) :
    (diagonalIsometry (p := p) 𝕜 E (n + 1)).symm x i j =
      (diagonalIsometry (p := p) 𝕜 E n).symm (WithLp.toLp p fun k ↦ x ⟨i, j, k⟩) := by
  apply (diagonalIsometry (p := p) 𝕜 E n).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext k
  rw [← diagonalIsometry_succ_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The outer coordinates contain an isometric copy of the binary ℓᵖ sum of depth `n`.
Only the zeroth inner coordinate is used at each step. -/
theorem nonempty_outerIsometry (n : ℕ) :
    Nonempty ((PiLp p fun _ : Fin n → Fin 2 ↦ E) →ₗᵢ[𝕜] QiuIterate p q E n) := by
  induction n with
  | zero =>
    exact ⟨{ toLinearMap := (PiLp.proj p (fun _ : Fin 0 → Fin 2 ↦ E) default).toLinearMap
             norm_map' x := by
               simpa using
                 PiLp.norm_apply_eq_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' x default }⟩
  | succ n ih =>
    obtain ⟨T⟩ := ih
    let S : (PiLp p fun _ : Fin 2 ↦ PiLp p fun _ : Fin n → Fin 2 ↦ E) →ₗᵢ[𝕜]
        QiuIterate p q E (n + 1) :=
      { toLinearMap := (PiLp.piMap p fun _ : Fin 2 ↦
          (PiLp.singleLI q (fun _ : Fin 2 ↦ QiuIterate p q E n) 0).toContinuousLinearMap ∘L
            T.toContinuousLinearMap).toLinearMap
        norm_map' x := PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp }
    let e : (Fin (n + 1) → Fin 2) ≃ (Σ _ : Fin 2, Fin n → Fin 2) :=
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)).symm.trans
        (Equiv.sigmaEquivProd (Fin 2) (Fin n → Fin 2)).symm
    exact ⟨S.comp ((LinearIsometryEquiv.piLpCurry 𝕜 p
      (fun _ : Fin 2 ↦ fun _ : Fin n → Fin 2 ↦ E)).toLinearIsometry.comp
        (LinearIsometryEquiv.piLpCongrLeft p 𝕜 E e).toLinearIsometry)⟩

/-- The inner coordinates contain an isometric copy of the binary ℓ^q sum of depth `n`.
Only the zeroth outer coordinate is used at each step. -/
theorem nonempty_innerIsometry (n : ℕ) :
    Nonempty ((PiLp q fun _ : Fin n → Fin 2 ↦ E) →ₗᵢ[𝕜] QiuIterate p q E n) := by
  induction n with
  | zero =>
    exact ⟨{ toLinearMap := (PiLp.proj q (fun _ : Fin 0 → Fin 2 ↦ E) default).toLinearMap
             norm_map' x := by
               simpa using
                 PiLp.norm_apply_eq_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' x default }⟩
  | succ n ih =>
    obtain ⟨T⟩ := ih
    let S : (PiLp q fun _ : Fin 2 ↦ PiLp q fun _ : Fin n → Fin 2 ↦ E) →ₗᵢ[𝕜]
        QiuIterate p q E (n + 1) :=
      (PiLp.singleLI p (fun _ : Fin 2 ↦ PiLp q fun _ : Fin 2 ↦
        QiuIterate p q E n) 0).comp
        { toLinearMap := (PiLp.piMap q fun _ : Fin 2 ↦ T.toContinuousLinearMap).toLinearMap
          norm_map' x := PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp }
    let e : (Fin (n + 1) → Fin 2) ≃ (Σ _ : Fin 2, Fin n → Fin 2) :=
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)).symm.trans
        (Equiv.sigmaEquivProd (Fin 2) (Fin n → Fin 2)).symm
    exact ⟨S.comp ((LinearIsometryEquiv.piLpCurry 𝕜 q
      (fun _ : Fin 2 ↦ fun _ : Fin n → Fin 2 ↦ E)).toLinearIsometry.comp
        (LinearIsometryEquiv.piLpCongrLeft q 𝕜 E e).toLinearIsometry)⟩

end QiuIterate
end TauCeti
