/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.Matrix.Irreducible.PositiveEntries
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Convergence

/-!
# The Ruelle transfer operator of a one-sided subshift of finite type

Let `A : α → α → Bool` be a relation on a finite discrete alphabet, `Σ = sftOneSided A` its
one-sided subshift of finite type with shift `σ`, and `φ : C(Σ, ℝ)` a potential. The *Ruelle
operator* (transfer operator) of `φ` is the bounded operator on `C(Σ, ℝ)`

`(L f) x = ∑_{σ y = x} exp (φ y) f y`,

the sum being over the finitely many preimages `y = (i, x 0, x 1, …)`, `A i (x 0)`, of `x`
(`TauCeti.ruelleOperator`). Its iterates sum over the preimages under the iterates of the shift,
weighted by the Birkhoff sums `S_n φ`
(`TauCeti.ruelleOperator_pow_apply`):

`(L^n f) x = ∑_{σ^n y = x} exp (S_n φ y) f y`.

The operator is positive, so the norm of `L^n` is that of the function `L^n 1`
(`TauCeti.norm_ruelleOperator_pow`), and it satisfies `L ((g ∘ σ) f) = g (L f)`
(`TauCeti.ruelleOperator_comp_sftShift_mul`,
`TauCeti.ruelleOperator_pow_comp_sftShift_iterate_mul` for the iterates). If `L` has a strictly
positive eigenfunction for the eigenvalue `r`, then `r > 0` and `c r^n ≤ L^n 1 ≤ C r^n` for some
`c, C > 0` (`TauCeti.exists_mul_pow_le_ruelleOperator_pow_one`).

For `θ ∈ [0, 1)`, the functions that are Lipschitz for the metric
`d_θ x y = θ ^ min {k | x k ≠ y k}` are those with `|f x - f y| ≤ K θ ^ m` whenever `x` and `y`
agree on the first `m` coordinates. They form the submodule `TauCeti.sftLipschitz A θ` of
`C(Σ, ℝ)`. If `φ` is in it, then `L` preserves it (`TauCeti.ruelleOperator_mem_sftLipschitz`), with
the *Lasota–Yorke inequality* (`TauCeti.abs_ruelleOperator_pow_sub_le`)

`Lip (L^n f) ≤ C ‖L^n 1‖ (θ^n Lip f + ‖f‖)`,

where `C` depends only on `θ` and on the Lipschitz constant of `φ`; see
`TauCeti.abs_inv_smul_ruelleOperator_pow_sub_le` for the normalized operators `c⁻¹ L^n`. For points
with the same first symbol, `‖L^n 1‖` can be replaced by the value of `L^n 1` at one of them
(`TauCeti.abs_ruelleOperator_pow_sub_le_of_apply_zero_eq`). For the proof, the fibres of
`σ^n` over two points with the same first symbol are paired by exchanging the tails
(`TauCeti.sftFiberEquiv`); paired points agree on `n` more coordinates than their images, so the
Birkhoff sums of `φ` along them differ by a convergent geometric series.

If the potential `φ x = p (x 0) (x 1)` depends on two coordinates, `L` acts on the functions of
the first coordinate by the matrix `B i j = exp (p i j)`, for `A i j`, and `B i j = 0` otherwise
(`TauCeti.ruelleOperator_sftEvalZero`). `B` has the same positive entries as the transition
matrix, so it is primitive exactly when that matrix is (`TauCeti.isPrimitive_sftWeightMatrix_iff`).
So for primitive `B` the convergence of the
normalized powers of `B` to the Perron projection gives uniform convergence of the normalized
iterates of `L` on these functions to a multiple of the eigenfunction given by the left Perron
vector (`TauCeti.tendsto_inv_pow_smul_ruelleOperator_pow_sftEvalZero`).

## References

* W. Parry and M. Pollicott, *Zeta functions and the periodic orbit structure of hyperbolic
  dynamics*, Astérisque 187–188 (1990), Proposition 2.1 (for the Lasota–Yorke inequality in the
  normalized case `L 1 = 1`).
-/

public section

noncomputable section

open Set Filter Topology
open scoped Matrix

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α] {A : α → α → Bool}

/-! ### The operator -/

section Term

variable (φ f : C(sftOneSided A, ℝ))

/-- The summand of the Ruelle operator for the symbol `i`: it is `exp (φ y) * f y` at the preimage
`y = (i, x 0, x 1, …)` of `x` if `i` may precede `x 0`, and `0` otherwise. -/
private def ruelleTerm (i : α) (x : sftOneSided A) : ℝ :=
  if h : A i (x.val 0) then Real.exp (φ (sftCons i x h)) * f (sftCons i x h) else 0

private theorem continuous_ruelleTerm (i : α) : Continuous (ruelleTerm φ f i) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : A i (x.val 0)
  · have hopen : IsOpen {x : sftOneSided A | A i (x.val 0)} := (isClopen_setOf_rel_apply_zero i).2
    refine (hopen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).1
      (Continuous.continuousAt ?_)
    have h := continuous_sftCons (A := A) i
    refine (((Real.continuous_exp.comp φ.continuous).comp h).mul (f.continuous.comp h)).congr
      fun y ↦ ?_
    simp only [Function.comp_apply, Pi.mul_apply, ruelleTerm]
    rw [dite_eq_left y.property]
  · refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [(isClopen_setOf_rel_apply_zero (A := A) i).compl.2.mem_nhds hx] with y hy
    have hy : ¬ A i (y.val 0) := hy
    rw [ruelleTerm, dite_eq_right hy]

end Term

variable [Fintype α]

variable (A) in
/-- The **Ruelle operator**, or transfer operator, of a potential `φ` on the one-sided subshift of
finite type of `A`: `(L f) x = ∑_{σ y = x} exp (φ y) f y`, where the preimages of `x` under the
shift are the points `(i, x 0, x 1, …)` with `A i (x 0)`. -/
def ruelleOperator (φ : C(sftOneSided A, ℝ)) : C(sftOneSided A, ℝ) →L[ℝ] C(sftOneSided A, ℝ) :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun x ↦ ∑ i, ruelleTerm φ f i x,
        continuous_finsetSum _ fun i _ ↦ continuous_ruelleTerm φ f i⟩
      map_add' f g := by
        ext x
        simp only [ContinuousMap.coe_mk, add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        unfold ruelleTerm
        split_ifs <;> simp [mul_add]
      map_smul' c f := by
        ext x
        simp only [ContinuousMap.coe_mk, smul_apply, Finset.smul_sum,
          RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        unfold ruelleTerm
        split_ifs <;> simp [mul_left_comm] }
    (Fintype.card α * Real.exp ‖φ‖) fun f ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
      refine (norm_sum_le _ _).trans ?_
      rw [mul_assoc, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ ?_
      unfold ruelleTerm
      split_ifs with h
      · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
        · exact φ.apply_le_norm _
        · exact f.norm_coe_le_norm _
      · rw [norm_zero]
        positivity

variable (φ f g : C(sftOneSided A, ℝ))

/-- The defining formula of the Ruelle operator, as a sum over the symbols that may precede
`x 0`. -/
theorem ruelleOperator_apply (x : sftOneSided A) :
    ruelleOperator A φ f x =
      ∑ i, if h : A i (x.val 0) then Real.exp (φ (sftCons i x h)) * f (sftCons i x h) else 0 :=
  (rfl)

/-- The Ruelle operator as a sum over the preimages under the shift:
`(L f) x = ∑_{σ y = x} exp (φ y) f y`. -/
theorem ruelleOperator_apply_eq_sum_preimage (x : sftOneSided A) :
    ruelleOperator A φ f x =
      ∑ y ∈ (finite_preimage_sftShift x).toFinset, Real.exp (φ y) * f y := by
  classical
  rw [ruelleOperator_apply, ← Finset.sum_fiberwise _ (fun y : sftOneSided A ↦ y.val 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (sftCons i x h) (by simp)]
    intro y hy hne
    simp only [Finset.mem_filter, Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hy
    obtain ⟨j, hj, rfl⟩ := sftShift_eq_iff.1 hy.1
    rw [sftCons_zero] at hy
    obtain ⟨-, rfl⟩ := hy
    exact absurd rfl hne
  · refine (Finset.sum_eq_zero fun y hy ↦ ?_).symm
    simp only [Finset.mem_filter, Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hy
    obtain ⟨rfl, rfl⟩ := hy
    exact absurd (rel_apply_zero_sftShift y) h

/-- **Iterates of the Ruelle operator.** With `S_n φ = ∑_{j < n} φ ∘ σ^j` the Birkhoff sums of the
potential, `(L^n f) x = ∑_{σ^n y = x} exp (S_n φ y) f y`. -/
theorem ruelleOperator_pow_apply (n : ℕ) (x : sftOneSided A) :
    (ruelleOperator A φ ^ n) f x = ∑ y ∈ (finite_preimage_sftShift_iterate n x).toFinset,
      Real.exp (birkhoffSum (sftShift A) φ n y) * f y := by
  classical
  induction n generalizing f with
  | zero =>
    rw [Finset.sum_eq_single_of_mem x (by simp)]
    · simp
    · intro y hy hne
      simp only [Function.iterate_zero, Finite.mem_toFinset, mem_preimage, id_eq,
        mem_singleton_iff] at hy
      exact absurd hy hne
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih,
      ← Finset.sum_fiberwise_of_maps_to (g := sftShift A)
        (s := (finite_preimage_sftShift_iterate (n + 1) x).toFinset)
        (t := (finite_preimage_sftShift_iterate n x).toFinset)
        (fun y hy ↦ by simpa [Function.iterate_succ_apply] using hy)]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [ruelleOperator_apply_eq_sum_preimage, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun z hz ↦ ?_
    · ext z
      simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hy
      simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff,
        Finset.mem_filter, Function.iterate_succ_apply]
      exact ⟨fun h ↦ ⟨h ▸ hy, h⟩, fun h ↦ h.2⟩
    · simp only [birkhoffSum_succ', Pi.add_apply, Function.comp_apply, (Finset.mem_filter.1 hz).2,
        Real.exp_add]
      ring

/-! ### Positivity and the norm -/

/-- The Ruelle operator is positive, and so are its iterates. -/
theorem ruelleOperator_pow_nonneg (n : ℕ) {f : C(sftOneSided A, ℝ)} (hf : 0 ≤ f) :
    0 ≤ (ruelleOperator A φ ^ n) f := ContinuousMap.le_def.2 fun x ↦ by
  rw [zero_apply, ruelleOperator_pow_apply]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (Real.exp_pos _).le (hf y)

/-- The Ruelle operator is positive. -/
theorem ruelleOperator_nonneg {f : C(sftOneSided A, ℝ)} (hf : 0 ≤ f) :
    0 ≤ ruelleOperator A φ f := by
  simpa using ruelleOperator_pow_nonneg φ 1 hf

/-- The functions `L^n 1` are nonnegative. -/
theorem ruelleOperator_pow_one_apply_nonneg (n : ℕ) (x : sftOneSided A) :
    0 ≤ (ruelleOperator A φ ^ n) 1 x :=
  ContinuousMap.le_def.1 (ruelleOperator_pow_nonneg φ n
    (ContinuousMap.le_def.2 fun _ ↦ zero_le_one)) x

/-- The iterates of the Ruelle operator are monotone. -/
theorem ruelleOperator_pow_mono (n : ℕ) {f g : C(sftOneSided A, ℝ)} (h : f ≤ g) :
    (ruelleOperator A φ ^ n) f ≤ (ruelleOperator A φ ^ n) g :=
  ContinuousMap.le_def.2 fun x ↦ by
    simp only [ruelleOperator_pow_apply]
    exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (h y) (Real.exp_pos _).le

/-- For `f ≥ 0`, the summand of a preimage `y` of `x` in the formula for `(L^n f) x` is at most
`(L^n f) x`. -/
theorem exp_birkhoffSum_mul_le_ruelleOperator_pow_apply (n : ℕ) {f : C(sftOneSided A, ℝ)}
    (hf : 0 ≤ f) {x y : sftOneSided A} (hy : (sftShift A)^[n] y = x) :
    Real.exp (birkhoffSum (sftShift A) φ n y) * f y ≤ (ruelleOperator A φ ^ n) f x := by
  rw [ruelleOperator_pow_apply]
  exact Finset.single_le_sum
    (f := fun y ↦ Real.exp (birkhoffSum (sftShift A) φ n y) * f y)
    (fun z _ ↦ mul_nonneg (Real.exp_pos _).le (hf z)) (by simpa using hy)

/-- For `f ≥ 0`, the value `(L^n f) x` is at least `exp (-n ‖φ‖) f y` for every preimage `y` of `x`
under the `n`-th iterate of the shift. -/
theorem exp_neg_mul_norm_mul_le_ruelleOperator_pow_apply (n : ℕ) {f : C(sftOneSided A, ℝ)}
    (hf : 0 ≤ f) {x y : sftOneSided A} (hy : (sftShift A)^[n] y = x) :
    Real.exp (-(n * ‖φ‖)) * f y ≤ (ruelleOperator A φ ^ n) f x := by
  refine le_trans ?_ (exp_birkhoffSum_mul_le_ruelleOperator_pow_apply φ n hf hy)
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (abs_le.1 (by
      simpa using abs_birkhoffSum_le_nsmul φ.norm_coe_le_norm (sftShift A) n y)).1) (hf y)

/-- If `x` has a preimage under the `n`-th iterate of the shift, then `(L^n f) x > 0` for every
strictly positive `f`. -/
theorem ruelleOperator_pow_apply_pos (n : ℕ) {x : sftOneSided A}
    (hx : ∃ y, (sftShift A)^[n] y = x) {f : C(sftOneSided A, ℝ)} (hf : ∀ y, 0 < f y) :
    0 < (ruelleOperator A φ ^ n) f x := by
  obtain ⟨y, hy⟩ := hx
  exact (mul_pos (Real.exp_pos _) (hf y)).trans_le
    (exp_birkhoffSum_mul_le_ruelleOperator_pow_apply φ n (ContinuousMap.le_def.2
      fun z ↦ (hf z).le) hy)

/-- If the first symbol of `x` has a predecessor, the Ruelle operator maps a strictly positive
function to a function that is strictly positive at `x`. -/
theorem ruelleOperator_apply_pos {x : sftOneSided A} (hx : ∃ i, A i (x.val 0))
    {f : C(sftOneSided A, ℝ)} (hf : ∀ y, 0 < f y) : 0 < ruelleOperator A φ f x := by
  obtain ⟨i, hi⟩ := hx
  simpa using ruelleOperator_pow_apply_pos φ 1 ⟨sftCons i x hi, sftShift_sftCons i x hi⟩ hf

/-- Pointwise, `|L^n f| ≤ ‖f‖ L^n 1`. -/
theorem abs_ruelleOperator_pow_apply_le (n : ℕ) (x : sftOneSided A) :
    |(ruelleOperator A φ ^ n) f x| ≤ (ruelleOperator A φ ^ n) 1 x * ‖f‖ := by
  simp only [ruelleOperator_pow_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _), one_apply, mul_one]
  gcongr
  exact f.norm_coe_le_norm y

/-- The norm of the `n`-th iterate of the Ruelle operator is the maximum of `L^n 1`. -/
theorem norm_ruelleOperator_pow (n : ℕ) :
    ‖ruelleOperator A φ ^ n‖ = ‖(ruelleOperator A φ ^ n) 1‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_) ?_
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
    refine (abs_ruelleOperator_pow_apply_le φ f n x).trans ?_
    gcongr
    exact ContinuousMap.apply_le_norm _ x
  · refine ((ruelleOperator A φ ^ n).le_opNorm 1).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ by simp

/-- The norm of the Ruelle operator is the maximum of `L 1`. -/
theorem norm_ruelleOperator : ‖ruelleOperator A φ‖ = ‖ruelleOperator A φ 1‖ := by
  simpa using norm_ruelleOperator_pow φ 1

/-- The Ruelle operator is linear over functions pulled back along the shift:
`L ((g ∘ σ) f) = g (L f)`. -/
theorem ruelleOperator_comp_sftShift_mul :
    ruelleOperator A φ (g.comp ⟨sftShift A, continuous_sftShift⟩ * f) =
      g * ruelleOperator A φ f := by
  ext x
  simp only [mul_apply, ruelleOperator_apply_eq_sum_preimage, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hy
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hy]
  ring

/-- The iterates of the Ruelle operator are linear over functions pulled back along the iterates of
the shift: `L^n ((g ∘ σ^n) f) = g (L^n f)`. -/
theorem ruelleOperator_pow_comp_sftShift_iterate_mul (n : ℕ) :
    (ruelleOperator A φ ^ n) (g.comp ⟨(sftShift A)^[n], continuous_sftShift.iterate n⟩ * f) =
      g * (ruelleOperator A φ ^ n) f := by
  ext x
  simp only [mul_apply, ruelleOperator_pow_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hy
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hy]
  ring

/-! ### Growth of the iterates for a positive eigenfunction -/

variable {φ f}

/-- The eigenvalue of a strictly positive eigenfunction of the Ruelle operator is positive. -/
theorem eigenvalue_pos_of_ruelleOperator_eq_smul [Nonempty (sftOneSided A)]
    {h : C(sftOneSided A, ℝ)} {r : ℝ} (hpos : ∀ x, 0 < h x)
    (hh : ruelleOperator A φ h = r • h) : 0 < r := by
  let y : sftOneSided A := Classical.arbitrary _
  have h1 := ruelleOperator_pow_apply_pos φ 1 ⟨y, rfl⟩ hpos
  rw [pow_one, hh] at h1
  exact pos_of_mul_pos_left h1 (hpos _).le

/-- If the Ruelle operator has a strictly positive eigenfunction for the eigenvalue `r`, then
`L^n 1` lies between constant multiples of `r^n`. -/
theorem exists_mul_pow_le_ruelleOperator_pow_one {h : C(sftOneSided A, ℝ)} {r : ℝ}
    (hpos : ∀ x, 0 < h x) (hh : ruelleOperator A φ h = r • h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (x : sftOneSided A),
      c * r ^ n ≤ (ruelleOperator A φ ^ n) 1 x ∧ (ruelleOperator A φ ^ n) 1 x ≤ C * r ^ n := by
  rcases isEmpty_or_nonempty (sftOneSided A) with hX | hX
  · exact ⟨1, 1, one_pos, one_pos, fun _ x ↦ hX.elim x⟩
  have hr := eigenvalue_pos_of_ruelleOperator_eq_smul hpos hh
  have hpow (n : ℕ) : (ruelleOperator A φ ^ n) h = r ^ n • h :=
    mod_cast Module.End.pow_apply_of_eq_smul (S := (ruelleOperator A φ).toLinearMap) hh n
  -- `m ≤ h ≤ H` for the minimum `m` and the norm `H` of `h`.
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.continuous.continuousOn
  set m := h x₀
  have hm : 0 < m := hpos x₀
  have hH : 0 < ‖h‖ := hm.trans_le (h.apply_le_norm x₀)
  have hlow : m • (1 : C(sftOneSided A, ℝ)) ≤ h := ContinuousMap.le_def.2 fun x ↦ by
    simpa using hx₀ (mem_univ x)
  have hupp : h ≤ ‖h‖ • (1 : C(sftOneSided A, ℝ)) := ContinuousMap.le_def.2 fun x ↦ by
    simpa using h.apply_le_norm x
  refine ⟨m / ‖h‖, ‖h‖ / m, div_pos hm hH, div_pos hH hm, fun n x ↦ ⟨?_, ?_⟩⟩
  · have h1 : r ^ n * h x ≤ ‖h‖ * (ruelleOperator A φ ^ n) 1 x := by
      simpa [hpow] using ContinuousMap.le_def.1 (ruelleOperator_pow_mono φ n hupp) x
    have h2 : m ≤ h x := hx₀ (mem_univ x)
    rw [div_mul_eq_mul_div, div_le_iff₀ hH]
    nlinarith [pow_pos hr n]
  · have h1 : m * (ruelleOperator A φ ^ n) 1 x ≤ r ^ n * h x := by
      simpa [hpow] using ContinuousMap.le_def.1 (ruelleOperator_pow_mono φ n hlow) x
    have h2 : h x ≤ ‖h‖ := h.apply_le_norm x
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith [pow_pos hr n]

/-! ### The Lasota–Yorke inequality -/

/-- **The pointwise Lasota–Yorke inequality.** Let the potential `φ` and the function `f` have
Lipschitz constants `K` and `M` for the metric `d_θ`, `0 ≤ θ < 1`. If `x` and `x'` have the same
first symbol (`h0`) and agree on their first `m` coordinates (`hx`), then `L^n f` differs at `x` and
`x'` by at most `(L^n 1) x (θ^n M + D exp D ‖f‖) θ^m`, where `D = K / (1 - θ)`. The bound involves
the value of `L^n 1` at `x` rather than its norm, and `h0` is needed only for `m = 0`: without it
the fibres of `σ^n` over `x` and `x'` need not correspond. -/
theorem abs_ruelleOperator_pow_sub_le_of_apply_zero_eq {θ K M : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ < 1)
    (hφ : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |φ x - φ y| ≤ K * θ ^ m)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ M * θ ^ m)
    (n m : ℕ) {x x' : sftOneSided A} (h0 : x.val 0 = x'.val 0) (hx : ∀ k < m, x.val k = x'.val k) :
    |(ruelleOperator A φ ^ n) f x - (ruelleOperator A φ ^ n) f x'| ≤
      (ruelleOperator A φ ^ n) 1 x *
        (θ ^ n * M + K / (1 - θ) * Real.exp (K / (1 - θ)) * ‖f‖) * θ ^ m := by
  have hK : 0 ≤ K := by simpa using hφ 0 x x fun _ _ ↦ rfl
  have hD : 0 ≤ K / (1 - θ) := div_nonneg hK (sub_nonneg.2 hθ₁.le)
  -- Write the sums over the fibres as sums over subtypes and pair the fibres.
  have hsum (z : sftOneSided A) (G : sftOneSided A → ℝ) :
      ∑ y ∈ (finite_preimage_sftShift_iterate n z).toFinset, G y =
        ∑ᶠ y : (sftShift A)^[n] ⁻¹' {z}, G y := by
    rw [finsum_set_coe_eq_finsum_mem, finsum_mem_eq_finite_toFinset_sum]
  have := (finite_preimage_sftShift_iterate n x).fintype
  simp only [ruelleOperator_pow_apply, hsum]
  rw [← finsum_comp_equiv (sftFiberEquiv n h0)]
  simp only [finsum_eq_sum_of_fintype, one_apply, mul_one]
  rw [← Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  have hy : ∀ k < n + m, y.val.val k = (sftFiberEquiv n h0 y).val.val k := fun k hk ↦
    (sftFiberEquiv_apply_eq_of_lt_add hx h0 y hk).symm
  have hS := abs_birkhoffSum_sftShift_sub_le hθ₁ hφ n m hy
  refine (abs_exp_mul_sub_exp_mul_le hS
    (hS.trans (mul_le_of_le_one_right hD (pow_le_one₀ hθ₀ hθ₁.le)))).trans ?_
  gcongr
  calc _ ≤ M * θ ^ (n + m) + K / (1 - θ) * θ ^ m * Real.exp (K / (1 - θ)) * ‖f‖ := by
        gcongr
        · exact hf _ _ _ hy
        · exact f.norm_coe_le_norm _
    _ = _ := by ring

/-- **The Lasota–Yorke inequality.** Let `0 ≤ θ < 1`, and let the potential `φ` have Lipschitz
constant `K` for the metric `d_θ`. If `f` has Lipschitz constant `M`, then `L^n f` has Lipschitz
constant `C ‖L^n 1‖ (θ^n M + ‖f‖)`, where `C = 2 + D exp D` with `D = K / (1 - θ)` depends only on
`θ` and `K`. -/
theorem abs_ruelleOperator_pow_sub_le {θ K M : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hφ : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |φ x - φ y| ≤ K * θ ^ m)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ M * θ ^ m)
    (n m : ℕ) {x y : sftOneSided A} (hxy : ∀ k < m, x.val k = y.val k) :
    |(ruelleOperator A φ ^ n) f x - (ruelleOperator A φ ^ n) f y| ≤
      (2 + K / (1 - θ) * Real.exp (K / (1 - θ))) * ‖(ruelleOperator A φ ^ n) 1‖ *
        (θ ^ n * M + ‖f‖) * θ ^ m := by
  have hK : 0 ≤ K := by simpa using hφ 0 x x fun _ _ ↦ rfl
  have hM : 0 ≤ M := by simpa using hf 0 x x fun _ _ ↦ rfl
  have hD : 0 ≤ K / (1 - θ) := div_nonneg hK (sub_nonneg.2 hθ₁.le)
  set D := K / (1 - θ)
  set N := ‖(ruelleOperator A φ ^ n) 1‖
  have hθn : 0 ≤ θ ^ n * M := by positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- For `m = 0` the points are arbitrary, and the bound by the norm suffices.
    have hb (z : sftOneSided A) : |(ruelleOperator A φ ^ n) f z| ≤ N * ‖f‖ :=
      (abs_ruelleOperator_pow_apply_le φ f n z).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.apply_le_norm _ z) (norm_nonneg _))
    calc _ ≤ N * ‖f‖ + N * ‖f‖ := (abs_sub _ _).trans (add_le_add (hb x) (hb y))
      _ = 2 * N * ‖f‖ := by ring
      _ ≤ (2 + D * Real.exp D) * N * (θ ^ n * M + ‖f‖) := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left hθn
      _ = _ := by simp
  · refine (abs_ruelleOperator_pow_sub_le_of_apply_zero_eq hθ₀ hθ₁ hφ hf n m (hxy 0 hm)
      hxy).trans ?_
    rw [mul_comm (2 + D * Real.exp D) N, mul_assoc N]
    gcongr
    · exact ContinuousMap.apply_le_norm _ x
    · have h1 : 0 ≤ D * Real.exp D := by positivity
      nlinarith [norm_nonneg f, mul_nonneg h1 hθn]

/-- **The normalized Lasota–Yorke inequality.** Let `0 ≤ θ < 1`, let the potential `φ` have
Lipschitz constant `K` for the metric `d_θ`, and let `‖L^n 1‖ ≤ C c` with `c > 0`. If `f` has
Lipschitz constant `M`, then `c⁻¹ L^n f` has Lipschitz constant `(2 + D exp D) C (θ^n M + ‖f‖)`,
where `D = K / (1 - θ)`. -/
theorem abs_inv_smul_ruelleOperator_pow_sub_le {θ K M C c : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hφ : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |φ x - φ y| ≤ K * θ ^ m)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ M * θ ^ m)
    {n : ℕ} (hc : 0 < c) (hC : ‖(ruelleOperator A φ ^ n) 1‖ ≤ C * c) (m : ℕ)
    {x y : sftOneSided A} (hxy : ∀ k < m, x.val k = y.val k) :
    |(c⁻¹ • (ruelleOperator A φ ^ n) f) x - (c⁻¹ • (ruelleOperator A φ ^ n) f) y| ≤
      (2 + K / (1 - θ) * Real.exp (K / (1 - θ))) * C * (θ ^ n * M + ‖f‖) * θ ^ m := by
  have hK : 0 ≤ K := by simpa using hφ 0 x x fun _ _ ↦ rfl
  have hM : 0 ≤ M := by simpa using hf 0 x x fun _ _ ↦ rfl
  have : 0 ≤ K / (1 - θ) := div_nonneg hK (sub_nonneg.2 hθ₁.le)
  have hdiff : (c⁻¹ • (ruelleOperator A φ ^ n) f) x - (c⁻¹ • (ruelleOperator A φ ^ n) f) y =
      ((ruelleOperator A φ ^ n) f x - (ruelleOperator A φ ^ n) f y) / c := by
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [hdiff, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc _ ≤ (2 + K / (1 - θ) * Real.exp (K / (1 - θ))) * ‖(ruelleOperator A φ ^ n) 1‖ *
        (θ ^ n * M + ‖f‖) * θ ^ m := abs_ruelleOperator_pow_sub_le hθ₀ hθ₁ hφ hf n m hxy
    _ ≤ (2 + K / (1 - θ) * Real.exp (K / (1 - θ))) * (C * c) * (θ ^ n * M + ‖f‖) * θ ^ m := by
        gcongr
    _ = _ := by ring

/-- The Ruelle operator of a potential that is Lipschitz for `d_θ` preserves the functions that are
Lipschitz for `d_θ`. -/
theorem ruelleOperator_mem_sftLipschitz {θ : ℝ} (hθ : 0 ≤ θ) (hφ : φ ∈ sftLipschitz A θ)
    (hf : f ∈ sftLipschitz A θ) : ruelleOperator A φ f ∈ sftLipschitz A θ := by
  rw [mem_sftLipschitz_iff] at hφ hf ⊢
  rcases lt_or_ge θ 1 with hθ₁ | hθ₁
  · obtain ⟨K, hK⟩ := hφ
    obtain ⟨M, hM⟩ := hf
    exact ⟨(2 + K / (1 - θ) * Real.exp (K / (1 - θ))) * ‖ruelleOperator A φ 1‖ * (θ * M + ‖f‖),
      fun m x y h ↦ by
        simpa only [pow_one] using abs_ruelleOperator_pow_sub_le hθ hθ₁ hK hM 1 m h⟩
  · -- For `θ ≥ 1` every bounded function is Lipschitz.
    refine ⟨2 * ‖ruelleOperator A φ f‖, fun m x y _ ↦ ?_⟩
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_le_two_norm _ x y).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hθ₁))

/-! ### Potentials depending on two coordinates -/

omit [Fintype α] in
variable (A) in
/-- The function `x ↦ u (x 0)` on a one-sided subshift of finite type, for `u : α → ℝ`, as a linear
map from `α → ℝ` to the continuous functions. -/
def sftEvalZero : (α → ℝ) →ₗ[ℝ] C(sftOneSided A, ℝ) where
  toFun u := ⟨fun x ↦ u (x.val 0),
    continuous_of_discreteTopology.comp ((continuous_apply 0).comp continuous_subtypeVal)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] in
@[simp]
theorem sftEvalZero_apply (u : α → ℝ) (x : sftOneSided A) : sftEvalZero A u x = u (x.val 0) :=
  (rfl)

variable (A) in
/-- The matrix `B i j = exp (p i j)`, for `A i j`, and `B i j = 0` otherwise, through which the
Ruelle operator of the potential `x ↦ p (x 0) (x 1)` acts on functions of the first coordinate. -/
def sftWeightMatrix (p : α → α → ℝ) : Matrix α α ℝ :=
  Matrix.of fun i j ↦ if A i j then Real.exp (p i j) else 0

omit [TopologicalSpace α] [DiscreteTopology α] [Fintype α] in
@[simp]
theorem sftWeightMatrix_apply (p : α → α → ℝ) (i j : α) :
    sftWeightMatrix A p i j = if A i j then Real.exp (p i j) else 0 :=
  (rfl)

omit [TopologicalSpace α] [DiscreteTopology α] [Fintype α] in
/-- For the zero potential the weight matrix is the transition matrix. -/
@[simp]
theorem sftWeightMatrix_zero : sftWeightMatrix A 0 = sftTransitionMatrix ℝ A := by
  ext i j
  simp

omit [TopologicalSpace α] [DiscreteTopology α] [Fintype α] in
/-- The entries of a weight matrix are nonnegative. -/
theorem sftWeightMatrix_nonneg (p : α → α → ℝ) (i j : α) : 0 ≤ sftWeightMatrix A p i j := by
  rw [sftWeightMatrix_apply]
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

omit [TopologicalSpace α] [DiscreteTopology α] [Fintype α] in
/-- An entry of a weight matrix is positive exactly when the transition is allowed. -/
theorem sftWeightMatrix_pos_iff {p : α → α → ℝ} {i j : α} :
    0 < sftWeightMatrix A p i j ↔ A i j := by
  rw [sftWeightMatrix_apply]
  split_ifs with h <;> simp [h, Real.exp_pos]

/-- **The Ruelle operator as a matrix.** For a potential `φ x = p (x 0) (x 1)` depending on two
coordinates, the Ruelle operator maps `x ↦ u (x 0)` to `x ↦ (u B) (x 0)`, with `B` the weight
matrix of `p`. -/
theorem ruelleOperator_sftEvalZero {p : α → α → ℝ} (hφ : ∀ x, φ x = p (x.val 0) (x.val 1))
    (u : α → ℝ) :
    ruelleOperator A φ (sftEvalZero A u) = sftEvalZero A (u ᵥ* sftWeightMatrix A p) := by
  ext x
  rw [ruelleOperator_apply, sftEvalZero_apply, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sftWeightMatrix_apply]
  split_ifs with h
  · rw [hφ, sftEvalZero_apply, sftCons_zero, sftCons_one, mul_comm]
  · rw [mul_zero]

variable [DecidableEq α]

omit [TopologicalSpace α] [DiscreteTopology α] in
/-- A weight matrix is primitive exactly when the transition matrix is: both have the same
positive entries. -/
theorem isPrimitive_sftWeightMatrix_iff {p : α → α → ℝ} :
    (sftWeightMatrix A p).IsPrimitive ↔ (sftTransitionMatrix ℝ A).IsPrimitive :=
  Matrix.isPrimitive_congr (sftWeightMatrix_nonneg p) (sftTransitionMatrix_nonneg A) fun i j ↦ by
    rw [sftWeightMatrix_pos_iff, sftTransitionMatrix_apply]
    split_ifs with h <;> simp [h]

/-- The iterates of the Ruelle operator of a potential depending on two coordinates act on functions
of the first coordinate through the powers of the weight matrix. -/
theorem ruelleOperator_pow_sftEvalZero {p : α → α → ℝ} (hφ : ∀ x, φ x = p (x.val 0) (x.val 1))
    (n : ℕ) (u : α → ℝ) :
    (ruelleOperator A φ ^ n) (sftEvalZero A u) = sftEvalZero A (u ᵥ* sftWeightMatrix A p ^ n) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ruelleOperator_sftEvalZero hφ, ih,
      Matrix.vecMul_vecMul, ← pow_succ']

/-- **Ruelle–Perron–Frobenius convergence for two-coordinate potentials.** Let the potential be
`φ x = p (x 0) (x 1)` with primitive weight matrix `B`, and let `u B = r u` and `B v = r v` for
strictly positive vectors `u` and `v`. Then `x ↦ u (x 0)` is an eigenfunction of the Ruelle operator
for `r` (`TauCeti.ruelleOperator_sftEvalZero`), and for every `w` the functions
`r^(-n) L^n (w ∘ x_0)` converge uniformly to `(w ⬝ᵥ v) / (u ⬝ᵥ v)` times this eigenfunction. -/
theorem tendsto_inv_pow_smul_ruelleOperator_pow_sftEvalZero {p : α → α → ℝ}
    (hφ : ∀ x, φ x = p (x.val 0) (x.val 1)) (hB : (sftWeightMatrix A p).IsPrimitive) {u v : α → ℝ}
    {r : ℝ} (hv : ∀ i, 0 < v i) (hBv : sftWeightMatrix A p *ᵥ v = r • v) (hu : ∀ i, 0 < u i)
    (huB : u ᵥ* sftWeightMatrix A p = r • u) (w : α → ℝ) :
    Tendsto (fun n : ℕ ↦ (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) (sftEvalZero A w)) atTop
      (𝓝 (((w ⬝ᵥ v) / (u ⬝ᵥ v)) • sftEvalZero A u)) := by
  have hcont : Continuous fun B : Matrix α α ℝ ↦ sftEvalZero A (w ᵥ* B) :=
    (LinearMap.continuous_of_finiteDimensional (sftEvalZero A)).comp
      (continuous_const.matrix_vecMul continuous_id)
  have h := (hcont.tendsto _).comp (hB.tendsto_inv_pow_smul_pow hv hBv hu huB)
  refine (h.congr fun n ↦ ?_).trans_eq ?_
  · rw [Function.comp_apply, Matrix.vecMul_smul, map_smul, ruelleOperator_pow_sftEvalZero hφ]
  · rw [Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, map_smul, map_smul, smul_smul,
      div_eq_inv_mul]

end TauCeti
