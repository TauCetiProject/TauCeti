/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension

/-!
# Examples: the weighted compact form pair

The **weighted pair** is the running example of the compact-form-pair layers of the variational
roadmap. In weighted coordinates it is `V = {u | Σ (n+1)² |uₙ|² < ∞}`, `H = ℓ²`, `j` the inclusion
and `a(u, v) = Σ (n+1)² conj(uₙ) vₙ`. Transported along the isometry `u ↦ ((n+1) uₙ)` of `V` onto
`ℓ²`, it is the **diagonal-map pair** built here: `V = H = ℓ²(ℕ, 𝕜)`, the inclusion is the diagonal
map `(j u)ₙ = uₙ / (n+1)` and the form is the inner product of `V`, so the energy is `q(u) = ‖u‖²`.
The weighted vector `eₙ` corresponds to `(n+1) eₙ` here: it has energy `(n+1)²` and `‖j·‖ = 1`.

* `TauCeti.Examples.WeightedPair.weightedPair`: the pair, with `c = 1` and `ω = 0`; `j` is
  compact (its coefficients tend to `0`), injective and of dense range (its range contains the
  coordinate vectors).
* `TauCeti.Examples.WeightedPair.isMinOn_energy_unitConstraint_top`: on the sphere `S_H` the minimum
  of the energy is `1`, attained at `e₀`.
* `TauCeti.Examples.WeightedPair.isMinOn_energy_unitConstraint_orthogonal`: on the sphere of
  `W = {e₀}ᗮ` the minimum is `4`, attained at `2 e₁` (the weighted `e₁`).
* `TauCeti.Examples.WeightedPair.unitConstraint_span_eq_empty`: for `xₙ = 1/(n+1)`, the line
  `W = span{x}` of `ℓ²` meets the range of `j` only in `0`, so `S_W = ∅` although `W ≠ 0`.
* `TauCeti.Examples.WeightedPair.not_isClosed_toWeakSpace_unitConstraint_top`: `S_H` is not weakly
  closed.
* `TauCeti.Examples.WeightedPair.form_e_zero` and `TauCeti.Examples.WeightedPair.form_two_e_one`:
  the Euler–Lagrange equations `a(e₀, v) = 1 · ⟪j e₀, j v⟫` for every `v` and
  `a(2 e₁, v) = 4 ⟪j (2 e₁), j v⟫` for `j v ⊥ e₀`.
-/

public section

noncomputable section

open RCLike Set
open scoped lp ENNReal NNReal InnerProductSpace

namespace TauCeti.Examples.WeightedPair

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- The space `ℓ²(ℕ, 𝕜)`. -/
abbrev L2 : Type _ := ℓ^2(ℕ, 𝕜)

variable (𝕜) in
/-- The coordinate vector `eₙ` of `ℓ²`. -/
abbrev e (n : ℕ) : L2 𝕜 := lp.single 2 n 1

/-- The coordinate vectors have norm `1`. -/
theorem norm_e (n : ℕ) : ‖e 𝕜 n‖ = 1 := by simp [e, lp.norm_single]

variable (𝕜) in
/-- The compact diagonal map `j = diag(1/(n + 1))` of `ℓ²`. -/
def j : L2 𝕜 →L[𝕜] L2 𝕜 := lp.diagonalCLM (lp.ofAntitone 𝕜 antitone_one_div_add_one)

/-- `j` divides the `n`-th coordinate by `n + 1`. -/
theorem j_apply (u : L2 𝕜) (n : ℕ) : j 𝕜 u n = u n / (n + 1) := by
  simp [j, lp.ofAntitone_apply, div_eq_inv_mul]

/-- `j` maps `a eₙ` to `(a / (n + 1)) eₙ`. -/
theorem j_single (n : ℕ) (a : 𝕜) : j 𝕜 (lp.single 2 n a) = lp.single 2 n (a / (n + 1)) := by
  simp [j, lp.ofAntitone_apply, div_eq_inv_mul]

/-- `j` is compact, since its coefficients tend to `0`. -/
theorem isCompactOperator_j : IsCompactOperator (j 𝕜) := by
  refine lp.isCompactOperator_diagonalCLM _ ?_
  simp only [lp.norm_ofAntitone_apply, Nat.cofinite_eq_atTop]
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- `j` is injective, since no coefficient vanishes. -/
theorem injective_j : Function.Injective (j 𝕜) :=
  (lp.injective_diagonalCLM_ofAntitone_iff 𝕜 _).2 fun n ↦ by positivity

/-- `j` has dense range: its range contains every coordinate vector `eₙ = j ((n + 1) eₙ)`, and
these span a dense subspace of `ℓ²`. -/
theorem denseRange_j : DenseRange (j 𝕜) := by
  let b : HilbertBasis ℕ 𝕜 (L2 𝕜) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 _)
  have hb (n : ℕ) : b n = e 𝕜 n := by
    rw [← b.repr_symm_single]
    rfl
  have hle : Submodule.span 𝕜 (range b) ≤ LinearMap.range (j 𝕜 : L2 𝕜 →ₗ[𝕜] L2 𝕜) :=
    Submodule.span_le.2 <| by
      rintro _ ⟨n, rfl⟩
      refine ⟨lp.single 2 n ((n : 𝕜) + 1), ?_⟩
      rw [hb, ContinuousLinearMap.coe_coe, j_single, div_self (by exact_mod_cast n.succ_ne_zero)]
  have htop := b.dense_span
  rw [eq_top_iff] at htop
  exact Submodule.dense_iff_topologicalClosure_eq_top.2
    (eq_top_iff.2 (htop.trans (Submodule.topologicalClosure_mono hle)))

/-- The squared norm of `u ∈ ℓ²` is `Σ |uₙ|²`. -/
theorem norm_sq_eq_tsum (u : L2 𝕜) : ‖u‖ ^ 2 = ∑' n, ‖u n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- The sequence `|uₙ|²` of `u ∈ ℓ²` is summable. -/
theorem summable_norm_sq (u : L2 𝕜) : Summable fun n ↦ ‖u n‖ ^ 2 := by
  have h := (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- `‖j u‖ ≤ ‖u‖`. -/
theorem norm_j_le (u : L2 𝕜) : ‖j 𝕜 u‖ ≤ ‖u‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [j, lp.norm_diagonalCLM]
  refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
  rw [lp.norm_ofAntitone_apply]
  simp only [one_div, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])

/-! ### The pair -/

variable (𝕜) in
/-- **The weighted pair**, in its diagonal form: `V = H = ℓ²(ℕ, 𝕜)`, the inclusion
`j = diag(1/(n + 1))` and the inner product of `V` as form, with `c = 1` and `ω = 0`. -/
def weightedPair : CompactFormPair 𝕜 (L2 𝕜) (L2 𝕜) where
  inclusion := j 𝕜
  injective := injective_j
  denseRange := denseRange_j
  isCompactOperator := isCompactOperator_j
  form := innerSL 𝕜
  hermitian u v := by simp [innerSL_apply_apply, inner_conj_symm]
  exists_shifted_coercive := ⟨1, one_pos, 0, fun u ↦ by
    simp [innerSL_apply_apply]⟩

@[simp]
theorem weightedPair_inclusion : (weightedPair 𝕜).inclusion = j 𝕜 := (rfl)

@[simp]
theorem weightedPair_form_apply (u v : L2 𝕜) : (weightedPair 𝕜).form u v = ⟪u, v⟫_𝕜 := (rfl)

/-- The energy of the weighted pair is `q(u) = ‖u‖²`. -/
@[simp]
theorem weightedPair_energy (u : L2 𝕜) : (weightedPair 𝕜).energy u = ‖u‖ ^ 2 := by
  simp [CompactFormPair.energy_def]

/-- The shifted coercivity bound of the weighted pair holds with `c = 1` and `ω = 0`. -/
theorem norm_sq_le_energy (u : L2 𝕜) :
    1 * ‖u‖ ^ 2 ≤ (weightedPair 𝕜).energy u + 0 * ‖(weightedPair 𝕜).inclusion u‖ ^ 2 := by
  simp

/-! ### Constrained minima -/

/-- `e₀` lies on the sphere `S_H`: `j e₀ = e₀`. -/
theorem e_zero_mem_unitConstraint_top : e 𝕜 0 ∈ (weightedPair 𝕜).unitConstraint ⊤ := by
  rw [CompactFormPair.mem_unitConstraint, weightedPair_inclusion, j_single]
  simp [lp.norm_single]

/-- **On `S_H` the minimum of the energy is `1`, attained at `e₀`**: `q(u) = ‖u‖² ≥ ‖j u‖² = 1`. -/
theorem isMinOn_energy_unitConstraint_top :
    IsMinOn (weightedPair 𝕜).energy ((weightedPair 𝕜).unitConstraint ⊤) (e 𝕜 0) := by
  intro u hu
  have h1 := (CompactFormPair.mem_unitConstraint.1 hu).2
  rw [weightedPair_inclusion] at h1
  simp only [mem_ofPred_eq, weightedPair_energy, norm_e]
  nlinarith [norm_j_le u, norm_nonneg (j 𝕜 u)]

/-- The energy of `e₀` is `1`. -/
theorem energy_e_zero : (weightedPair 𝕜).energy (e 𝕜 0) = 1 := by simp

/-- `j u ⊥ e₀` exactly when `u₀ = 0`. -/
theorem j_mem_orthogonal_iff (u : L2 𝕜) :
    j 𝕜 u ∈ (𝕜 ∙ e 𝕜 0)ᗮ ↔ u 0 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, lp.inner_single_left, j_apply]
  simp

/-- If `u₀ = 0`, then `4 ‖j u‖² ≤ ‖u‖²`: every remaining coefficient of `j` is at most `1/2`. -/
theorem four_mul_norm_j_sq_le (u : L2 𝕜) (hu : u 0 = 0) : 4 * ‖j 𝕜 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum, ← tsum_mul_left]
  refine (summable_norm_sq (j 𝕜 u)).mul_left 4 |>.tsum_le_tsum (fun n ↦ ?_) (summable_norm_sq u)
  rcases n with _ | n
  · simp [j_apply, hu]
  · rw [j_apply, norm_div, div_pow]
    have h2 : (2 : ℝ) ≤ ‖((n + 1 : ℕ) : 𝕜) + 1‖ := by
      rw [← Nat.cast_succ, RCLike.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ n.zero_le)
    have hpos : 0 < ‖((n + 1 : ℕ) : 𝕜) + 1‖ ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [sq_nonneg ‖u (n + 1)‖, mul_le_mul h2 h2 zero_le_two (by linarith)]

/-- `2 e₁` lies on the sphere of `W = {e₀}ᗮ`: `j (2 e₁) = e₁`. -/
theorem two_e_one_mem_unitConstraint_orthogonal :
    (2 : 𝕜) • e 𝕜 1 ∈ (weightedPair 𝕜).unitConstraint (𝕜 ∙ e 𝕜 0)ᗮ := by
  rw [CompactFormPair.mem_unitConstraint, weightedPair_inclusion, j_mem_orthogonal_iff]
  refine ⟨by simp, ?_⟩
  rw [← lp.single_smul, j_single]
  norm_num [lp.norm_single]

/-- **On the sphere of `W = {e₀}ᗮ` the minimum of the energy is `4`, attained at `2 e₁`**: there
`q(u) = ‖u‖² ≥ 4 ‖j u‖² = 4`. -/
theorem isMinOn_energy_unitConstraint_orthogonal :
    IsMinOn (weightedPair 𝕜).energy ((weightedPair 𝕜).unitConstraint (𝕜 ∙ e 𝕜 0)ᗮ)
      ((2 : 𝕜) • e 𝕜 1) := by
  intro u hu
  obtain ⟨hW, h1⟩ := CompactFormPair.mem_unitConstraint.1 hu
  rw [weightedPair_inclusion] at hW h1
  have h4 := four_mul_norm_j_sq_le u ((j_mem_orthogonal_iff u).1 hW)
  simp only [mem_ofPred_eq, weightedPair_energy, norm_smul, norm_e, h1] at h4 ⊢
  norm_num
  linarith

/-- The energy of `2 e₁` is `4`. -/
theorem energy_two_e_one : (weightedPair 𝕜).energy ((2 : 𝕜) • e 𝕜 1) = 4 := by
  simp
  norm_num

/-- The vector `x = (1/(n + 1))ₙ` of `ℓ²`. -/
def x : L2 𝕜 :=
  ⟨fun n ↦ 1 / ((n : 𝕜) + 1), by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_one]
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine h.congr fun n ↦ ?_
    rw [← Nat.cast_succ, RCLike.norm_natCast]
    push_cast
    rw [div_pow, one_pow]⟩

/-- **The sphere of the line `W = span{x}`, `xₙ = 1/(n + 1)`, is empty** although `W ≠ 0`:
`j u = c x` forces `uₙ = c` for every `n`, which lies in `ℓ²` only for `c = 0`. -/
theorem unitConstraint_span_eq_empty : (weightedPair 𝕜).unitConstraint (𝕜 ∙ x) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun u hu ↦ ?_
  obtain ⟨hW, h1⟩ := CompactFormPair.mem_unitConstraint.1 hu
  rw [weightedPair_inclusion] at hW h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hW
  have hcoord (n : ℕ) : u n = c := by
    have h := congrArg (fun v : L2 𝕜 ↦ v n) hc
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, j_apply] at h
    have hn : ((n : 𝕜) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    change c * (1 / ((n : 𝕜) + 1)) = u n / ((n : 𝕜) + 1) at h
    field_simp at h
    exact h.symm
  have hs : Summable fun _ : ℕ ↦ ‖c‖ ^ 2 := by
    simpa only [hcoord] using summable_norm_sq u
  have hc0 : c = 0 := by
    simpa using (summable_const_iff (‖c‖ ^ 2)).1 hs
  have hu0 : j 𝕜 u = 0 := by rw [← hc, hc0, zero_smul]
  rw [hu0, norm_zero] at h1
  exact zero_ne_one h1

/-- `S_H` is not weakly closed, since `ℓ²` is infinite dimensional. -/
theorem not_isClosed_toWeakSpace_unitConstraint_top :
    ¬ IsClosed (toWeakSpace 𝕜 (L2 𝕜) '' (weightedPair 𝕜).unitConstraint ⊤) :=
  (weightedPair 𝕜).not_isClosed_toWeakSpace_unitConstraint_top fun h ↦
    (HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 (L2 𝕜))).infinite_iff_not_finiteDimensional.1
      inferInstance h

/-! ### The Euler–Lagrange equations -/

/-- **The equation at `e₀` with `W = H`**: `a(e₀, v) = v₀ = q(e₀) ⟪j e₀, j v⟫` for every `v`. -/
theorem form_e_zero (v : L2 𝕜) :
    (weightedPair 𝕜).form (e 𝕜 0) v = v 0 ∧
      (weightedPair 𝕜).form (e 𝕜 0) v =
        ((weightedPair 𝕜).energy (e 𝕜 0) : 𝕜) *
          ⟪(weightedPair 𝕜).inclusion (e 𝕜 0), (weightedPair 𝕜).inclusion v⟫_𝕜 :=
  ⟨by simp [lp.inner_single_left],
    (weightedPair 𝕜).form_apply_eq_mul_inner_of_isMinOn e_zero_mem_unitConstraint_top
      isMinOn_energy_unitConstraint_top Submodule.mem_top⟩

/-- **The equation at `2 e₁` with `W = {e₀}ᗮ`**: `a(2 e₁, v) = 4 ⟪j (2 e₁), j v⟫` for every `v`
with `v₀ = 0`. -/
theorem form_two_e_one {v : L2 𝕜} (hv : v 0 = 0) :
    (weightedPair 𝕜).form ((2 : 𝕜) • e 𝕜 1) v =
      ((weightedPair 𝕜).energy ((2 : 𝕜) • e 𝕜 1) : 𝕜) *
        ⟪(weightedPair 𝕜).inclusion ((2 : 𝕜) • e 𝕜 1), (weightedPair 𝕜).inclusion v⟫_𝕜 :=
  (weightedPair 𝕜).form_apply_eq_mul_inner_of_isMinOn two_e_one_mem_unitConstraint_orthogonal
    isMinOn_energy_unitConstraint_orthogonal
    (by rw [weightedPair_inclusion, j_mem_orthogonal_iff]; exact hv)

end TauCeti.Examples.WeightedPair
