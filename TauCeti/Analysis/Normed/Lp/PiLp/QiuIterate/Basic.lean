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

The linear equivalence `TauCeti.QiuIterate.leafEquiv` describes an iterate by its values at the
`4 ^ n` leaves of the coordinate tree, and the mixed norm is monotone in the norms of those
values. For a scalar fibre this gives the coordinate basis `TauCeti.QiuIterate.basis`, which is
1-unconditional; its Stein constant bounds the upper randomized UMD constant from below.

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

/-- Compatible scalar actions on the fibre remain compatible on every iterate; for instance
the real and complex actions on a complex fibre. -/
instance instIsScalarTower {R 𝕜 E : Type*} [NormedField R] [NormedField 𝕜] [SMul R 𝕜]
    [NormedAddCommGroup E] [NormedSpace R E] [NormedSpace 𝕜 E] [IsScalarTower R 𝕜 E]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    (n : ℕ) → IsScalarTower R 𝕜 (QiuIterate p q E n)
  | 0 => inferInstanceAs (IsScalarTower R 𝕜 E)
  | n + 1 =>
    letI : IsScalarTower R 𝕜 (QiuIterate p q E n) := instIsScalarTower n
    inferInstanceAs (IsScalarTower R 𝕜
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

instance (n : ℕ) : DecidableEq (Index n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Σ _ : Fin 2, Σ _ : Fin 2, Index n))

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

/-! ### Leaf coordinates -/

/-- An iterate of depth `n` is the space of families indexed by the `4 ^ n` leaves of the
coordinate tree, with the iterated mixed norm. This linear equivalence places the value at
each leaf; it is the inverse flattening `diagonalIsometry` followed by the inverse
identification `diagonalEquiv`. -/
def leafEquiv (n : ℕ) : (Index n → E) ≃ₗ[𝕜] QiuIterate p q E n :=
  (WithLp.linearEquiv p 𝕜 (Index n → E)).symm ≪≫ₗ
    (diagonalIsometry (p := p) 𝕜 E n).symm.toLinearEquiv ≪≫ₗ
      (diagonalEquiv (p := p) (q := q) 𝕜 E n).symm

/-- At depth zero the only leaf is the whole space. -/
-- The simpNF linter rejects this depth-zero form as an inapplicable simp rule.
theorem leafEquiv_zero_apply (y : Index 0 → E) :
    leafEquiv (p := p) (q := q) 𝕜 E 0 y = y PUnit.unit := by
  simp only [leafEquiv, LinearEquiv.trans_apply, diagonalEquiv_zero, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, LinearIsometryEquiv.coe_toLinearEquiv, WithLp.coe_symm_linearEquiv]
  exact diagonalIsometry_symm_zero_apply 𝕜 E _

/-- Each of the four subblocks of an iterate collects the leaves below it. -/
@[simp] theorem leafEquiv_succ_apply (n : ℕ) (y : Index (n + 1) → E) (i j : Fin 2) :
    leafEquiv (p := p) (q := q) 𝕜 E (n + 1) y i j =
      leafEquiv (p := p) (q := q) 𝕜 E n fun k ↦ y ⟨i, j, k⟩ := by
  simp only [leafEquiv, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    WithLp.coe_symm_linearEquiv]
  exact (diagonalEquiv_symm_succ_apply 𝕜 E n _ i j).trans
    (congrArg _ (diagonalIsometry_symm_succ_apply 𝕜 E n _ i j))

/-- At depth zero the leaf coordinate of an iterate is the iterate itself. -/
-- The simpNF linter rejects depth-zero forms as inapplicable simp rules.
theorem leafEquiv_symm_zero_apply (x : QiuIterate p q E 0) (k : Index 0) :
    (leafEquiv (p := p) (q := q) 𝕜 E 0).symm x k = x :=
  congrFun ((LinearEquiv.symm_apply_eq _).2 (leafEquiv_zero_apply 𝕜 E fun _ ↦ x).symm) k

/-- The leaf coordinates below a subblock are the leaf coordinates of that subblock. -/
-- The simpNF linter rejects this sigma-pattern form as an inapplicable simp rule.
theorem leafEquiv_symm_succ_apply (n : ℕ) (x : QiuIterate p q E (n + 1)) (i j : Fin 2)
    (k : Index n) :
    (leafEquiv (p := p) (q := q) 𝕜 E (n + 1)).symm x ⟨i, j, k⟩ =
      (leafEquiv (p := p) (q := q) 𝕜 E n).symm (x i j) k := by
  obtain ⟨y, rfl⟩ := (leafEquiv (p := p) (q := q) 𝕜 E (n + 1)).surjective x
  rw [LinearEquiv.symm_apply_apply, leafEquiv_succ_apply, LinearEquiv.symm_apply_apply]

variable {𝕜 E} in
/-- The iterated mixed norm is monotone in the norms of the leaf values, even across different
fibres and scalar fields. -/
theorem norm_leafEquiv_mono {𝕜' F : Type*} [NormedField 𝕜'] [NormedAddCommGroup F]
    [NormedSpace 𝕜' F] {n : ℕ} {y : Index n → E} {z : Index n → F}
    (h : ∀ k, ‖y k‖ ≤ ‖z k‖) :
    ‖leafEquiv (p := p) (q := q) 𝕜 E n y‖ ≤ ‖leafEquiv (p := p) (q := q) 𝕜' F n z‖ := by
  induction n with
  | zero =>
    rw [leafEquiv_zero_apply, leafEquiv_zero_apply]
    exact h PUnit.unit
  | succ n ih =>
    refine PiLp.norm_mono fun i ↦ PiLp.norm_mono fun j ↦ ?_
    rw [leafEquiv_succ_apply, leafEquiv_succ_apply]
    exact ih fun k ↦ h ⟨i, j, k⟩

variable {𝕜 E} in
/-- The iterated mixed norm of a family of leaf values depends only on the norms of those
values, even across different fibres and scalar fields. -/
theorem norm_leafEquiv_congr {𝕜' F : Type*} [NormedField 𝕜'] [NormedAddCommGroup F]
    [NormedSpace 𝕜' F] {n : ℕ} {y : Index n → E} {z : Index n → F}
    (h : ∀ k, ‖y k‖ = ‖z k‖) :
    ‖leafEquiv (p := p) (q := q) 𝕜 E n y‖ = ‖leafEquiv (p := p) (q := q) 𝕜' F n z‖ :=
  le_antisymm (norm_leafEquiv_mono fun k ↦ (h k).le) (norm_leafEquiv_mono fun k ↦ (h k).ge)

/-- The coordinate basis of an iterate of the scalar field, indexed by the leaves of the
coordinate tree. -/
def basis (n : ℕ) : Module.Basis (Index n) 𝕜 (QiuIterate p q 𝕜 n) :=
  .ofEquivFun (leafEquiv 𝕜 𝕜 n).symm

/-- Each basis vector has a single nonzero leaf, equal to one. -/
theorem basis_apply (n : ℕ) (k : Index n) :
    basis (p := p) (q := q) 𝕜 n k = leafEquiv (p := p) (q := q) 𝕜 𝕜 n (Pi.single k 1) := by
  simp [basis, Module.Basis.coe_ofEquivFun]

/-- The coordinates of a vector in the basis are its leaf values. -/
@[simp] theorem basis_repr_apply (n : ℕ) (x : QiuIterate p q 𝕜 n) (k : Index n) :
    (basis (p := p) (q := q) 𝕜 n).repr x k = (leafEquiv (p := p) (q := q) 𝕜 𝕜 n).symm x k :=
  Module.Basis.ofEquivFun_repr_apply _ x k

/-- A combination of basis vectors has the coefficients as its leaf values. -/
@[simp] theorem sum_smul_basis (n : ℕ) (c : Index n → 𝕜) :
    ∑ k, c k • basis (p := p) (q := q) 𝕜 n k = leafEquiv (p := p) (q := q) 𝕜 𝕜 n c := by
  rw [← Module.Basis.equivFun_symm_apply, basis, Module.Basis.equivFun_ofEquivFun,
    LinearEquiv.symm_symm]

/-- A combination of basis vectors over a finite set of leaves has the coefficients, extended by
zero, as its leaf values. -/
theorem finsetSum_smul_basis (n : ℕ) (s : Finset (Index n)) (c : Index n → 𝕜) :
    ∑ k ∈ s, c k • basis (p := p) (q := q) 𝕜 n k =
      leafEquiv (p := p) (q := q) 𝕜 𝕜 n fun k ↦ if k ∈ s then c k else 0 := by
  rw [← sum_smul_basis]
  simp [ite_smul, Finset.sum_ite_mem]

variable {𝕜} in
/-- The norm of a finite combination of the coordinate basis depends only on the norms of its
coefficients. -/
theorem norm_sum_smul_basis_congr (n : ℕ) {s : Finset (Index n)} {c d : Index n → 𝕜}
    (h : ∀ k ∈ s, ‖c k‖ = ‖d k‖) :
    ‖∑ k ∈ s, c k • basis (p := p) (q := q) 𝕜 n k‖ =
      ‖∑ k ∈ s, d k • basis (p := p) (q := q) 𝕜 n k‖ := by
  rw [finsetSum_smul_basis, finsetSum_smul_basis]
  refine norm_leafEquiv_congr fun k ↦ ?_
  split_ifs with hk
  exacts [h k hk, rfl]

variable {𝕜} in
/-- The coordinate basis of an iterate is 1-unconditional: changing the signs of the
coefficients does not change the norm of a finite combination. -/
theorem norm_sum_units_smul_smul_basis (n : ℕ) (s : Finset (Index n)) (c : Index n → 𝕜)
    (ε : Index n → ℤˣ) :
    ‖∑ k ∈ s, ε k • c k • basis (p := p) (q := q) 𝕜 n k‖ =
      ‖∑ k ∈ s, c k • basis (p := p) (q := q) 𝕜 n k‖ := by
  simp_rw [← smul_assoc]
  exact norm_sum_smul_basis_congr n fun k _ ↦ by
    rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]

variable {𝕜 E} in
/-- The norm of an iterate of depth `n + 1` is the norm, in the first block `ℓ^p_2(ℓ^q_2)`, of
the norms of its four subblocks of depth `n`. -/
theorem norm_leafEquiv_succ (n : ℕ) (y : Index (n + 1) → E) :
    ‖leafEquiv (p := p) (q := q) 𝕜 E (n + 1) y‖ =
      ‖leafEquiv (p := p) (q := q) ℝ ℝ 1
        fun a ↦ ‖leafEquiv (p := p) (q := q) 𝕜 E n fun k ↦ y ⟨a.1, a.2.1, k⟩‖‖ := by
  refine PiLp.norm_eq_of_forall_norm_eq fun i ↦ PiLp.norm_eq_of_forall_norm_eq fun j ↦ ?_
  rw [leafEquiv_succ_apply, leafEquiv_succ_apply, leafEquiv_zero_apply, Real.norm_eq_abs,
    abs_norm]

/-- Over `ℝ` or `ℂ`, a finite combination of the coordinate basis has the same norm as the
combination with the moduli of its coefficients. -/
theorem norm_sum_ofReal_norm_smul_basis {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (s : Finset (Index n))
    (c : Index n → 𝕜) :
    ‖∑ k ∈ s, (‖c k‖ : 𝕜) • basis (p := p) (q := q) 𝕜 n k‖ =
      ‖∑ k ∈ s, c k • basis (p := p) (q := q) 𝕜 n k‖ :=
  norm_sum_smul_basis_congr n fun k _ ↦ by simp

/-- The leaves of depth `n + 1` are the pairs of a first-block position and a leaf of depth `n`
below it. -/
def indexSuccEquiv (n : ℕ) : Index 1 × Index n ≃ Index (n + 1) where
  toFun w := ⟨w.1.1, w.1.2.1, w.2⟩
  invFun k := (⟨k.1, k.2.1, PUnit.unit⟩, k.2.2)
  left_inv := by rintro ⟨⟨i, j, ⟨⟩⟩, k⟩; rfl
  right_inv := by rintro ⟨i, j, k⟩; rfl

/-- The coordinates of depth `n + 1` form the tensor family of the first-block coordinates and
the coordinates of depth `n`: a finite combination has the norm of the first-block combination
of the norms of its depth-`n` blocks. -/
theorem norm_sum_sum_smul_basis_indexSuccEquiv {𝕜 : Type*} [RCLike 𝕜] (n : ℕ)
    (s : Finset (Index 1)) (u : Finset (Index n)) (c : Index 1 → Index n → 𝕜) :
    ‖∑ a ∈ s, ∑ k ∈ u, c a k • basis (p := p) (q := q) 𝕜 (n + 1) (indexSuccEquiv n (a, k))‖ =
      ‖∑ a ∈ s, (‖∑ k ∈ u, c a k • basis (p := p) (q := q) 𝕜 n k‖ : 𝕜) •
        basis (p := p) (q := q) 𝕜 1 a‖ := by
  -- Reindex the double sum by the leaves of depth `n + 1` below `s` and `u`.
  have hlhs : ∑ a ∈ s, ∑ k ∈ u, c a k • basis (p := p) (q := q) 𝕜 (n + 1)
        (indexSuccEquiv n (a, k)) =
      ∑ K ∈ (s ×ˢ u).map (indexSuccEquiv n).toEmbedding,
        c ((indexSuccEquiv n).symm K).1 ((indexSuccEquiv n).symm K).2 •
          basis (p := p) (q := q) 𝕜 (n + 1) K := by
    rw [Finset.sum_map, Finset.sum_product]
    simp
  rw [hlhs, finsetSum_smul_basis, finsetSum_smul_basis, norm_leafEquiv_succ]
  simp_rw [finsetSum_smul_basis]
  refine norm_leafEquiv_congr fun a ↦ ?_
  rcases a with ⟨i, j, ⟨⟩⟩
  -- By definition, `indexSuccEquiv` splits a leaf into its first-block position and its leaf.
  have he (k : Index n) : (indexSuccEquiv n).symm ⟨i, j, k⟩ = (⟨i, j, PUnit.unit⟩, k) := rfl
  by_cases ha : (⟨i, j, PUnit.unit⟩ : Index 1) ∈ s <;> simp [ha, he, ← Pi.zero_def]

end QiuIterate
end TauCeti
