/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Friedrichs' scheme

This file sets up Friedrichs' explicit difference scheme (for `n = 1` the Lax–Friedrichs scheme)
for a linear symmetric hyperbolic system `∂ₜu + Σᵢ Aⁱ ∂ᵢu + B u = F` with `A⁰ = 1`, on the
lattice of mesh `h` with time step `k`. The coefficients enter through lattice fields: `a i j`
stands for `Aⁱ(t, x_j)`, `b j` for `B(t, x_j)`, and the source is a finitely supported state `g`,
the grid restriction of `F(t, ·)`.

* `friedrichsOp h k a` is the Friedrichs operator
  `P v (j) = Σᵢ [(2n)⁻¹ (v(j+eᵢ) + v(j−eᵢ)) − (k/2h) aᵢ(j) (v(j+eᵢ) − v(j−eᵢ))]`
  (`friedrichsOp_apply`), and for `n ≥ 1`, `h ≠ 0` it is
  `P v = v + (h²/2n) Σᵢ D₊ᵢD₋ᵢ v − k Σᵢ aᵢ D₀ᵢ v` (`friedrichsOp_eq`), the identity plus a
  second-order diffusion term and a centred transport term; for all `h` and `n` it is
  `P v = Σᵢ (2n)⁻¹ (τ_{eᵢ} v + τ_{−eᵢ} v) − k Σᵢ aᵢ D₀ᵢ v` (`friedrichsOp_eq_sum_sub_smul_sum`),
  averaging minus centred transport;
* `friedrichsStep h k a b g v = P v + k (g − b v)` is one step `Q` of the scheme;
* `friedrichsIter h k a b g u₀ m` is the iterate `u^m`, with `u⁰ = u₀` and
  `u^{m+1} = Q_{t_m} u^m`, using the coefficients `a m`, `b m` and the source `g m` at step `m`.
  It is linear in the pair `(g, u₀)` (`friedrichsIterₗ`). For `k = μ h` one step reads
  `u^{m+1}(j) − u^m(j) = k [(2nμ)⁻¹ Σᵢ (D₊ᵢu^m(j) − D₊ᵢu^m(j − eᵢ))
    − Σᵢ aᵢ ½ (D₊ᵢu^m(j) + D₊ᵢu^m(j − eᵢ)) − b u^m(j) + g^m(j)]`
  in forward difference quotients only (`friedrichsIter_succ_apply_sub`);
* support: if `u₀` and every `g l` vanish outside the box `|jᵢ| ≤ J`, then `u^m` vanishes
  outside the box `|jᵢ| ≤ J + m` (`abs_le_of_mem_support_friedrichsIter`); at the grid points
  this is the numerical domain of dependence `‖x_j‖_∞ ≤ R + m h`
  (`abs_gridPoint_le_of_mem_support_friedrichsIter`), which for `m k ≤ T` lies in
  `‖x_j‖_∞ ≤ R + T/μ` with `μ = k/h` (`abs_gridPoint_le_add_div_of_mem_support_friedrichsIter`).

See Lax, *Hyperbolic Partial Differential Equations* (2006), (8.9)–(8.10), p. 84, and (8.69),
p. 104, and John, *Partial Differential Equations* (1982), Ch. 5 §3 (b); compare Friedrichs,
*Symmetric hyperbolic linear differential equations* (1954), §15.
-/
public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-! ### The Friedrichs operator -/

/-- The Friedrichs operator
`P v = Σᵢ [(2n)⁻¹ (τ_{eᵢ} v + τ_{−eᵢ} v) − (k/2h) aᵢ (τ_{eᵢ} v − τ_{−eᵢ} v)]` for lattice matrix
fields `a i`, standing for the coefficients `Aⁱ(t, x_j)`. -/
noncomputable def friedrichsOp (h k : ℝ) (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) :
    State n N →ₗ[ℝ] State n N :=
  ∑ i, ((2 * n : ℝ)⁻¹ • (shiftₗ (Pi.single i 1) + shiftₗ (-Pi.single i 1)) -
    (k / (2 * h)) • (fieldMulVec (a i) ∘ₗ (shiftₗ (Pi.single i 1) - shiftₗ (-Pi.single i 1))))

/-- Evaluation of the Friedrichs operator at a lattice point. -/
@[simp] theorem friedrichsOp_apply (h k : ℝ) (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (v : State n N) (j : Fin n → ℤ) :
    friedrichsOp h k a v j = ∑ i, ((2 * n : ℝ)⁻¹ • (v (j + Pi.single i 1) + v (j - Pi.single i 1)) -
      (k / (2 * h)) • (a i j *ᵥ (v (j + Pi.single i 1) - v (j - Pi.single i 1)))) := by
  rw [friedrichsOp, LinearMap.sum_apply, Finset.sum_apply']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sub_eq_add_neg, mulVec_add, mulVec_neg]

/-- **The Friedrichs operator as a perturbed identity.** For `n ≥ 1` and `h ≠ 0`,
`P v = v + (h²/2n) Σᵢ D₊ᵢ D₋ᵢ v − k Σᵢ aᵢ D₀ᵢ v`. -/
theorem friedrichsOp_eq {h : ℝ} (hn : n ≠ 0) (hh : h ≠ 0) (k : ℝ)
    (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) :
    friedrichsOp h k a v = v + (h ^ 2 / (2 * n)) •
        ∑ i, fwdQuot h (Pi.single i 1) (bwdQuot h (Pi.single i 1) v) -
      k • ∑ i, fieldMulVec (a i) (ctrQuot h (Pi.single i 1) v) := by
  ext j : 1
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  set vp := fun i : Fin n ↦ v (j + Pi.single i 1)
  set vm := fun i : Fin n ↦ v (j - Pi.single i 1)
  have hterm (i : Fin n) :
      (2 * n : ℝ)⁻¹ • (vp i + vm i) - (k / (2 * h)) • (a i j *ᵥ (vp i - vm i)) =
        (n : ℝ)⁻¹ • v j +
          (h ^ 2 / (2 * n)) • (h⁻¹ • (h⁻¹ • (vp i - v j) - h⁻¹ • (v j - vm i))) -
          k • (a i j *ᵥ ((2 * h)⁻¹ • (vp i - vm i))) := by
    rw [mulVec_smul]
    match_scalars <;> field_simp
    ring
  have hR : (v + (h ^ 2 / (2 * n)) •
        ∑ i, fwdQuot h (Pi.single i 1) (bwdQuot h (Pi.single i 1) v) -
      k • ∑ i, fieldMulVec (a i) (ctrQuot h (Pi.single i 1) v)) j =
      v j + (h ^ 2 / (2 * n)) • ∑ i, h⁻¹ • (h⁻¹ • (vp i - v j) - h⁻¹ • (v j - vm i)) -
        k • ∑ i, a i j *ᵥ ((2 * h)⁻¹ • (vp i - vm i)) := by
    simp [vp, vm]
  rw [hR, friedrichsOp_apply, Finset.sum_congr rfl fun i _ ↦ hterm i]
  ext c
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum, hn']

/-- The Friedrichs operator is averaging minus centred transport:
`P v = Σᵢ (2n)⁻¹ (τ_{eᵢ} v + τ_{−eᵢ} v) − k Σᵢ aᵢ D₀ᵢ v`. -/
theorem friedrichsOp_eq_sum_sub_smul_sum (h k : ℝ)
    (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) :
    friedrichsOp h k a v =
      ∑ i, (2 * n : ℝ)⁻¹ • (shift (Pi.single i 1) v + shift (-Pi.single i 1) v) -
        k • ∑ i, fieldMulVec (a i) (ctrQuot h (Pi.single i 1) v) := by
  ext j : 1
  simp only [friedrichsOp_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finset.sum_apply',
    Finsupp.add_apply, shift_apply, fieldMulVec_apply, ctrQuot_apply, mulVec_smul, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← sub_eq_add_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, div_eq_mul_inv]

/-! ### One step and the iterates -/

/-- One step `Q v = P v + k (g − b v)` of Friedrichs' scheme, with `a i` and `b` the lattice
fields of the coefficients `Aⁱ(t, ·)` and `B(t, ·)` and `g` the grid restriction of the source
`F(t, ·)`. -/
noncomputable def friedrichsStep (h k : ℝ) (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (g v : State n N) : State n N :=
  friedrichsOp h k a v + k • (g - fieldMulVec b v)

/-- The defining formula of one step of the scheme. -/
theorem friedrichsStep_def (h k : ℝ) (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (g v : State n N) :
    friedrichsStep h k a b g v = friedrichsOp h k a v + k • (g - fieldMulVec b v) := by
  rw [friedrichsStep]

/-- Evaluation of one step of the scheme at a lattice point:
`Q v (j) = Σᵢ [(2n)⁻¹ (v(j+eᵢ) + v(j−eᵢ)) − (k/2h) aᵢ(j)(v(j+eᵢ) − v(j−eᵢ))] + k (g j − b j v j)`.
-/
@[simp] theorem friedrichsStep_apply (h k : ℝ) (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (g v : State n N) (j : Fin n → ℤ) :
    friedrichsStep h k a b g v j =
      ∑ i, ((2 * n : ℝ)⁻¹ • (v (j + Pi.single i 1) + v (j - Pi.single i 1)) -
        (k / (2 * h)) • (a i j *ᵥ (v (j + Pi.single i 1) - v (j - Pi.single i 1)))) +
      k • (g j - b j *ᵥ v j) := by
  simp [friedrichsStep_def, friedrichsOp_apply, fieldMulVec_apply]

/-- One step of the scheme is jointly additive in the source and the state. -/
theorem friedrichsStep_add (h k : ℝ) (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (g g' v v' : State n N) :
    friedrichsStep h k a b (g + g') (v + v') =
      friedrichsStep h k a b g v + friedrichsStep h k a b g' v' := by
  simp only [friedrichsStep_def, map_add]
  module

/-- One step of the scheme is jointly homogeneous in the source and the state. -/
theorem friedrichsStep_smul (h k : ℝ) (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (g v : State n N) :
    friedrichsStep h k a b (c • g) (c • v) = c • friedrichsStep h k a b g v := by
  simp only [friedrichsStep_def, map_smul]
  module

/-- The iterates `u^m` of Friedrichs' scheme: `u⁰ = u₀` and `u^{m+1} = Q_{t_m} u^m`, where the
step `m` uses the coefficient fields `a m`, `b m` and the source `g m`. -/
noncomputable def friedrichsIter (h k : ℝ)
    (a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (g : ℕ → State n N) (u₀ : State n N) :
    ℕ → State n N
  | 0 => u₀
  | m + 1 => friedrichsStep h k (a m) (b m) (g m) (friedrichsIter h k a b g u₀ m)

variable (h k : ℝ) (a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
  (b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)

/-- The zeroth iterate is the initial state. -/
@[simp] theorem friedrichsIter_zero (g : ℕ → State n N) (u₀ : State n N) :
    friedrichsIter h k a b g u₀ 0 = u₀ := by
  rw [friedrichsIter]

/-- Each iterate is one step of the scheme applied to the previous one. -/
@[simp] theorem friedrichsIter_succ (g : ℕ → State n N) (u₀ : State n N) (m : ℕ) :
    friedrichsIter h k a b g u₀ (m + 1) =
      friedrichsStep h k (a m) (b m) (g m) (friedrichsIter h k a b g u₀ m) := by
  rw [friedrichsIter]

/-- The iterates are additive in the pair of the sources and the initial state. -/
theorem friedrichsIter_add (g g' : ℕ → State n N) (u₀ u₀' : State n N) (m : ℕ) :
    friedrichsIter h k a b (g + g') (u₀ + u₀') m =
      friedrichsIter h k a b g u₀ m + friedrichsIter h k a b g' u₀' m := by
  induction m with
  | zero => simp
  | succ m ih => rw [friedrichsIter_succ, ih, Pi.add_apply, friedrichsStep_add,
      friedrichsIter_succ, friedrichsIter_succ]

/-- The iterates are homogeneous in the pair of the sources and the initial state. -/
theorem friedrichsIter_smul (c : ℝ) (g : ℕ → State n N) (u₀ : State n N) (m : ℕ) :
    friedrichsIter h k a b (c • g) (c • u₀) m = c • friedrichsIter h k a b g u₀ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [friedrichsIter_succ, ih, Pi.smul_apply, friedrichsStep_smul,
      friedrichsIter_succ]

/-- The `m`th iterate of Friedrichs' scheme as a linear map of the pair `(g, u₀)` of the sources
and the initial state. -/
noncomputable def friedrichsIterₗ (m : ℕ) : ((ℕ → State n N) × State n N) →ₗ[ℝ] State n N where
  toFun p := friedrichsIter h k a b p.1 p.2 m
  map_add' p q := friedrichsIter_add h k a b p.1 q.1 p.2 q.2 m
  map_smul' c p := friedrichsIter_smul h k a b c p.1 p.2 m

/-- Applying `friedrichsIterₗ` is iterating the scheme. -/
@[simp] theorem friedrichsIterₗ_apply (m : ℕ) (g : ℕ → State n N) (u₀ : State n N) :
    friedrichsIterₗ h k a b m (g, u₀) = friedrichsIter h k a b g u₀ m := by
  rw [friedrichsIterₗ, LinearMap.coe_mk, AddHom.coe_mk]

/-- **One step of Friedrichs' scheme at a lattice point**, for `n ≥ 1`, `h ≠ 0` and `k = μ h`,
`μ ≠ 0`, in terms of forward difference quotients:
`u^{m+1}(j) − u^m(j) = k [(2nμ)⁻¹ ∑ᵢ (D₊ᵢu^m(j) − D₊ᵢu^m(j − eᵢ))
  − ∑ᵢ aᵢ ½ (D₊ᵢu^m(j) + D₊ᵢu^m(j − eᵢ)) − b u^m(j) + g^m(j)]`. -/
theorem friedrichsIter_succ_apply_sub (hn : n ≠ 0) {h μ : ℝ} (hh : h ≠ 0) (hμ : μ ≠ 0)
    (a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (g : ℕ → State n N) (v₀ : State n N)
    (m : ℕ) (j : Fin n → ℤ) :
    friedrichsIter h (μ * h) a b g v₀ (m + 1) j - friedrichsIter h (μ * h) a b g v₀ m j =
      (μ * h) • ((2 * n * μ)⁻¹ • ∑ i, (fwdQuotFun h (Pi.single i 1)
          ⇑(friedrichsIter h (μ * h) a b g v₀ m) j - fwdQuotFun h (Pi.single i 1)
          ⇑(friedrichsIter h (μ * h) a b g v₀ m) (j - Pi.single i 1)) -
        ∑ i, a m i j *ᵥ ((1 / 2 : ℝ) • (fwdQuotFun h (Pi.single i 1)
          ⇑(friedrichsIter h (μ * h) a b g v₀ m) j + fwdQuotFun h (Pi.single i 1)
          ⇑(friedrichsIter h (μ * h) a b g v₀ m) (j - Pi.single i 1))) -
        b m j *ᵥ friedrichsIter h (μ * h) a b g v₀ m j + g m j) := by
  rw [friedrichsIter_succ, friedrichsStep_def, friedrichsOp_eq hn hh]
  set v := friedrichsIter h (μ * h) a b g v₀ m
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  -- `D₊ᵢD₋ᵢv(j) = h⁻¹ (D₊ᵢv(j) − D₊ᵢv(j − eᵢ))` and `D₀ᵢv(j) = ½ (D₊ᵢv(j) + D₊ᵢv(j − eᵢ))`.
  have hD (i : Fin n) : fwdQuot h (Pi.single i 1) (bwdQuot h (Pi.single i 1) v) j = h⁻¹ •
      (fwdQuotFun h (Pi.single i 1) v j - fwdQuotFun h (Pi.single i 1) v (j - Pi.single i 1)) := by
    rw [fwdQuot_bwdQuot_comm, bwdQuot_apply, ← coe_fwdQuot]
  have hC (i : Fin n) : ctrQuot h (Pi.single i 1) v j = (1 / 2 : ℝ) •
      (fwdQuotFun h (Pi.single i 1) v j + fwdQuotFun h (Pi.single i 1) v (j - Pi.single i 1)) := by
    simp only [ctrQuot_eq_smul_add, Finsupp.smul_apply, Finsupp.add_apply, fwdQuot_apply,
      bwdQuot_apply, fwdQuotFun_apply, sub_add_cancel]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finset.sum_apply',
    fieldMulVec_apply, hD, hC, ← Finset.smul_sum, smul_smul]
  have hs : μ * h * (2 * n * μ)⁻¹ = h ^ 2 / (2 * n) * h⁻¹ := by field_simp
  rw [← hs]
  module

/-! ### Supports -/

/-- If `v` and `g` vanish outside the box `|jᵢ| ≤ J`, then one step of the scheme vanishes
outside the box `|jᵢ| ≤ J + 1`. -/
theorem abs_le_of_mem_support_friedrichsStep {J : ℤ} {v g : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (hg : ∀ j ∈ g.support, ∀ i, |j i| ≤ J) (h k : ℝ)
    (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) :
    ∀ j ∈ (friedrichsStep h k a b g v).support, ∀ l, |j l| ≤ J + 1 := by
  intro j hj l
  by_contra! hl
  refine Finsupp.mem_support_iff.1 hj ?_
  have hzero {w : State n N} (hw : j ∈ w.support → |j l| ≤ J + 1) : w j = 0 :=
    Finsupp.notMem_support_iff.1 fun hmem ↦ (hw hmem).not_gt hl
  have hs1 (i : Fin n) : |(Pi.single i 1 : Fin n → ℤ) l| ≤ 1 := by
    rcases eq_or_ne l i with rfl | hli
    · simp
    · simp [hli]
  have hp (i : Fin n) : shift (Pi.single i 1) v j = 0 :=
    hzero fun hm ↦ (abs_le_of_mem_support_shift hv _ j hm l).trans (add_le_add_right (hs1 i) J)
  have hm (i : Fin n) : shift (-Pi.single i 1) v j = 0 := by
    refine hzero fun hmem ↦ (abs_le_of_mem_support_shift hv _ j hmem l).trans ?_
    simpa only [Pi.neg_apply, abs_neg] using add_le_add_right (hs1 i) J
  have hctr (i : Fin n) : ctrQuot h (Pi.single i 1) v j = 0 :=
    hzero fun hm ↦ (abs_le_of_mem_support_ctrQuot hv h _ j hm l).trans (add_le_add_right (hs1 i) J)
  have hvj : v j = 0 := hzero fun hm ↦ (hv j hm l).trans (by lia)
  have hgj : g j = 0 := hzero fun hm ↦ (hg j hm l).trans (by lia)
  rw [friedrichsStep_def, friedrichsOp_eq_sum_sub_smul_sum]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finset.sum_apply',
    fieldMulVec_apply, hp, hm, hctr, hvj, hgj, add_zero, smul_zero, mulVec_zero,
    Finset.sum_const_zero, sub_zero]

/-- **Support of the iterates.** If the initial state and every source vanish outside the box
`|jᵢ| ≤ J`, then the `m`th iterate vanishes outside the box `|jᵢ| ≤ J + m`. -/
theorem abs_le_of_mem_support_friedrichsIter {J : ℤ} {g : ℕ → State n N} {u₀ : State n N}
    (hu₀ : ∀ j ∈ u₀.support, ∀ i, |j i| ≤ J) (hg : ∀ l, ∀ j ∈ (g l).support, ∀ i, |j i| ≤ J)
    (m : ℕ) : ∀ j ∈ (friedrichsIter h k a b g u₀ m).support, ∀ i, |j i| ≤ J + m := by
  induction m with
  | zero => simpa using hu₀
  | succ m ih =>
    have hgm : ∀ j ∈ (g m).support, ∀ i, |j i| ≤ J + m := fun j hj i ↦
      (hg m j hj i).trans (by simp)
    intro j hj i
    rw [friedrichsIter_succ] at hj
    have := abs_le_of_mem_support_friedrichsStep ih hgm h k (a m) (b m) j hj i
    push_cast
    linarith

/-- **Numerical domain of dependence.** For `h > 0`, if the initial state and every source
vanish outside the lattice box `|jᵢ| ≤ J` with `h J ≤ R`, then the `m`th iterate vanishes at every
grid point outside `‖x_j‖_∞ ≤ R + m h`. -/
theorem abs_gridPoint_le_of_mem_support_friedrichsIter {h k : ℝ} (hh : 0 < h) {J : ℤ} {R : ℝ}
    (hJR : h * J ≤ R) {g : ℕ → State n N} {u₀ : State n N}
    (hu₀ : ∀ j ∈ u₀.support, ∀ i, |j i| ≤ J) (hg : ∀ l, ∀ j ∈ (g l).support, ∀ i, |j i| ≤ J)
    (m : ℕ) :
    ∀ j ∈ (friedrichsIter h k a b g u₀ m).support, ∀ i, |gridPoint h j i| ≤ R + m * h := by
  intro j hj i
  have hji := abs_le_of_mem_support_friedrichsIter h k a b hu₀ hg m j hj i
  rw [gridPoint_apply, abs_mul, abs_of_pos hh]
  have : (|j i| : ℝ) ≤ J + m := by exact_mod_cast hji
  nlinarith

/-- Under the hypotheses of `abs_gridPoint_le_of_mem_support_friedrichsIter`, for `k > 0` and
`m k ≤ T` the `m`th iterate vanishes at every grid point outside `‖x_j‖_∞ ≤ R + T/μ`, where
`μ = k/h`. -/
theorem abs_gridPoint_le_add_div_of_mem_support_friedrichsIter {h k : ℝ} (hh : 0 < h)
    (hk : 0 < k) {J : ℤ} {R T : ℝ} (hJR : h * J ≤ R) {g : ℕ → State n N} {u₀ : State n N}
    (hu₀ : ∀ j ∈ u₀.support, ∀ i, |j i| ≤ J) (hg : ∀ l, ∀ j ∈ (g l).support, ∀ i, |j i| ≤ J)
    {m : ℕ} (hmT : m * k ≤ T) :
    ∀ j ∈ (friedrichsIter h k a b g u₀ m).support, ∀ i, |gridPoint h j i| ≤ R + T / (k / h) := by
  intro j hj i
  refine (abs_gridPoint_le_of_mem_support_friedrichsIter a b hh hJR hu₀ hg m j hj i).trans ?_
  rw [div_div_eq_mul_div, add_le_add_iff_left, le_div_iff₀ hk]
  nlinarith

end TauCeti.SymmetricHyperbolic.LatticeGrid
