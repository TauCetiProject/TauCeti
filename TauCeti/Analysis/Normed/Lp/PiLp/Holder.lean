/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Operator.Extend

/-!
# Hölder's inequality and its norming form for finite `Lᵖ` sums

For Hölder conjugate exponents `p` and `q` and finitely many scalars, the pairing
`∑ i, x i * y i` of `x : PiLp p` and `y : PiLp q` is bounded by `‖x‖ * ‖y‖`
(`PiLp.norm_sum_mul_le`). Conversely the unit ball of `PiLp q` norms `PiLp p`: every `x` is
paired to its norm by some `y` of norm at most one (`PiLp.exists_sum_mul_eq_norm`). Both
statements include the endpoint exponents `1` and `∞`. The values of a functional at the unit
coordinate vectors form a vector of `PiLp q` whose norm is at most that of the functional
(`PiLp.norm_toLp_apply_single_le`). By the Hahn–Banach theorem, in the form
`LinearMap.exists_comp_eq_of_norm_le`, if a linear map `T` from `PiLp p`
to `PiLp r` satisfies `‖v‖ ≤ C * ‖T v‖`, then its transpose maps the ball of radius `C * ‖b‖` of
the conjugate space onto every `b` (`PiLp.exists_norm_le_mul_forall_sum_mul_eq`).

These are the finite forms of the isometric duality between sequence spaces. The proofs
transfer to `lp` along `lpPiLpₗᵢ`: the bound is the finite Hölder inequality
`lp.sum_norm_mul_norm_le` for `lp`, and the norming statement combines the Hahn–Banach theorem
with the bound `ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single` on the coordinates of
a functional on `lp`.
-/

public section

noncomputable section

open scoped ENNReal

namespace PiLp

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]

/-- **Hölder's inequality** for finite sums of scalars, at Hölder conjugate exponents `p` and
`q`, including `p = 1` and `p = ∞`. -/
theorem norm_sum_mul_le (x : PiLp p fun _ : ι ↦ 𝕜) (y : PiLp q fun _ : ι ↦ 𝕜) :
    ‖∑ i, x i * y i‖ ≤ ‖x‖ * ‖y‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have h := lp.sum_norm_mul_norm_le ((lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm x)
    ((lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm y) Finset.univ
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
  calc ‖∑ i, x i * y i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])
    _ ≤ ‖x‖ * ‖y‖ := h

/-- A functional on `PiLp p` is determined by its values on the unit coordinate vectors. -/
theorem apply_eq_sum_mul_apply_single [DecidableEq ι] (g : StrongDual 𝕜 (PiLp p fun _ : ι ↦ 𝕜))
    (x : PiLp p fun _ : ι ↦ 𝕜) : g x = ∑ i, x i * g (single p i 1) := by
  rw [← g.sum_comp_piLpSingleCLM x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsingle : single p i (x i) = x i • single (β := fun _ : ι ↦ 𝕜) p i 1 := by
    rw [← single_smul, smul_eq_mul, mul_one]
  rw [ContinuousLinearMap.comp_apply, singleCLM_apply, hsingle, map_smul, smul_eq_mul,
    PiLp.toLp_apply]

/-- The values of a functional on `PiLp p` at the unit coordinate vectors form a vector of
`PiLp q` whose norm is at most the norm of the functional, for Hölder conjugate exponents `p` and
`q`. -/
theorem norm_toLp_apply_single_le [Fact (1 ≤ p)] [DecidableEq ι]
    (g : StrongDual 𝕜 (PiLp p fun _ : ι ↦ 𝕜)) :
    ‖WithLp.toLp q fun i ↦ g (single p i 1)‖ ≤ ‖g‖ := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let e := lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜 (p := p)
  let f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := g.comp (e : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] _)
  let y : PiLp q (fun _ : ι ↦ 𝕜) := WithLp.toLp q fun i ↦ g (single p i 1)
  have hfy (i : ι) : (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm y i = f (lp.single p i 1) := by
    have hsingle : e (lp.single p i 1) = single p i 1 := by
      rw [← lpPiLpₗᵢ_symm_single (𝕜 := 𝕜)]
      exact e.apply_symm_apply _
    simp only [f, ContinuousLinearMap.comp_apply, coe_lpPiLpₗᵢ_symm, y,
      LinearIsometryEquiv.coe_coe'', hsingle]
  rw [← (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm.norm_map y]
  exact (ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single f _ hfy).trans
    (g.opNorm_comp_linearIsometryEquiv e).le

/-- The unit ball of `PiLp q` norms `PiLp p` for Hölder conjugate exponents `p` and `q`:
every `x` is paired to its norm by some `y` of norm at most one. -/
theorem exists_sum_mul_eq_norm (x : PiLp p fun _ : ι ↦ 𝕜) :
    ∃ y : PiLp q (fun _ : ι ↦ 𝕜), ‖y‖ ≤ 1 ∧ ∑ i, x i * y i = (‖x‖ : 𝕜) := by
  classical
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 x
  refine ⟨WithLp.toLp q fun i ↦ g (single p i 1), (norm_toLp_apply_single_le g).trans hg, ?_⟩
  rw [← hgx, apply_eq_sum_mul_apply_single g x]

/-- **Finite `ℓᵖ` duality for maps bounded below.** Let `p, q` and `r, r'` be pairs of Hölder
conjugate exponents. If a linear map `T` from `ℓᵖ(ι)` to `ℓʳ(κ)` satisfies `‖v‖ ≤ C * ‖T v‖` for
every `v`, then every `b` in `ℓ^q(ι)` is the image under the transpose of `T` of some `β` in
`ℓ^{r'}(κ)` with `‖β‖ ≤ C * ‖b‖`: the pairing of `T v` with `β` equals the pairing of `v` with
`b` for every `v`. -/
theorem exists_norm_le_mul_forall_sum_mul_eq {κ : Type*} [Fintype κ] {r r' : ℝ≥0∞}
    [r.HolderConjugate r'] (T : (PiLp p fun _ : ι ↦ 𝕜) →ₗ[𝕜] PiLp r fun _ : κ ↦ 𝕜) {C : ℝ}
    (hT : ∀ v, ‖v‖ ≤ C * ‖T v‖) (b : PiLp q fun _ : ι ↦ 𝕜) :
    ∃ β : PiLp r' (fun _ : κ ↦ 𝕜), ‖β‖ ≤ C * ‖b‖ ∧ ∀ v, ∑ k, T v k * β k = ∑ i, v i * b i := by
  classical
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r r'⟩
  -- A nonzero `b` needs a nonempty index type, where `T` bounded below forces `0 < C`.
  have hCb : 0 ≤ C * ‖b‖ := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨i, -⟩ : ∃ i, b i ≠ 0 := by
      by_contra! h
      exact hb (PiLp.ext h)
    have h1 : 0 < C * ‖T (single p i (1 : 𝕜))‖ :=
      lt_of_lt_of_le (by rw [norm_single, norm_one]; exact one_pos) (hT _)
    exact mul_nonneg (pos_of_mul_pos_left h1 (norm_nonneg _)).le (norm_nonneg _)
  -- Extend the pairing with `b` along `T`, then read off the coefficients of the extension.
  let ℓ : (PiLp p fun _ : ι ↦ 𝕜) →ₗ[𝕜] 𝕜 :=
    { toFun v := ∑ i, v i * b i
      map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
      map_smul' c v := by simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨g, hg, hgn⟩ := LinearMap.exists_comp_eq_of_norm_le ℓ T hCb fun v ↦ by
    simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk]
    calc ‖∑ i, v i * b i‖ ≤ ‖v‖ * ‖b‖ := norm_sum_mul_le v b
      _ ≤ C * ‖T v‖ * ‖b‖ := mul_le_mul_of_nonneg_right (hT v) (norm_nonneg b)
      _ = C * ‖b‖ * ‖T v‖ := by ring
  refine ⟨WithLp.toLp r' fun k ↦ g (single r k 1), (norm_toLp_apply_single_le g).trans hgn,
    fun v ↦ ?_⟩
  have hv := LinearMap.congr_fun hg v
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, apply_eq_sum_mul_apply_single g (T v)]
    at hv
  simpa only [PiLp.toLp_apply, ℓ, LinearMap.coe_mk, AddHom.coe_mk] using hv

end PiLp
