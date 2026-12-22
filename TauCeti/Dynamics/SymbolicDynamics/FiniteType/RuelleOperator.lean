/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Shift
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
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
(`TauCeti.ruelleOperator_comp_sftShift_mul`).

For `θ ∈ [0, 1)`, the functions that are Lipschitz for the metric
`d_θ x y = θ ^ min {k | x k ≠ y k}` are those with `|f x - f y| ≤ K θ ^ m` whenever `x` and `y`
agree on the first `m` coordinates. They form the submodule `TauCeti.sftLipschitz A θ` of
`C(Σ, ℝ)`. If `φ` is in it, then `L` preserves it (`TauCeti.ruelleOperator_mem_sftLipschitz`), with
the *Lasota–Yorke inequality* (`TauCeti.abs_ruelleOperator_pow_sub_le`)

`Lip (L^n f) ≤ C ‖L^n 1‖ (θ^n Lip f + ‖f‖)`,

where `C` depends only on `θ` and on the Lipschitz constant of `φ`. For the proof, the fibres of
`σ^n` over two points with the same first symbol are paired by exchanging the tails
(`TauCeti.sftFibreEquiv`); paired points agree on `n` more coordinates than their images, so the
Birkhoff sums of `φ` along them differ by a convergent geometric series.

If the potential `φ x = p (x 0) (x 1)` depends on two coordinates, `L` acts on the functions of
the first coordinate by the matrix `B i j = exp (p i j)`, for `A i j`, and `B i j = 0` otherwise
(`TauCeti.ruelleOperator_sftEvalZero`). So for primitive `B` the convergence of the
normalized powers of `B` to the Perron projection gives uniform convergence of the normalized
iterates of `L` on these functions to a multiple of the eigenfunction given by the left Perron
vector (`TauCeti.tendsto_ruelleOperator_pow_sftEvalZero`).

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
    ruelleOperator φ f x =
      ∑ i, if h : A i (x.val 0) then Real.exp (φ (sftCons i x h)) * f (sftCons i x h) else 0 :=
  (rfl)

/-- The Ruelle operator as a sum over the preimages under the shift:
`(L f) x = ∑_{σ y = x} exp (φ y) f y`. -/
theorem ruelleOperator_apply_eq_sum_preimage (x : sftOneSided A) :
    ruelleOperator φ f x =
      ∑ y ∈ (finite_preimage_sftShift_iterate 1 x).toFinset, Real.exp (φ y) * f y := by
  classical
  rw [ruelleOperator_apply, ← Finset.sum_fiberwise _ (fun y : sftOneSided A ↦ y.val 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (sftCons i x h) (by simp)]
    intro y hy hne
    simp only [Function.iterate_one, Finset.mem_filter, Finite.mem_toFinset, mem_preimage,
      mem_singleton_iff] at hy
    obtain ⟨j, hj, rfl⟩ := sftShift_eq_iff.1 hy.1
    rw [sftCons_zero] at hy
    obtain ⟨-, rfl⟩ := hy
    exact absurd rfl hne
  · refine (Finset.sum_eq_zero fun y hy ↦ ?_).symm
    simp only [Function.iterate_one, Finset.mem_filter, Finite.mem_toFinset, mem_preimage,
      mem_singleton_iff] at hy
    obtain ⟨rfl, rfl⟩ := hy
    exact absurd (rel_apply_zero_sftShift y) h

/-- **Iterates of the Ruelle operator.** With `S_n φ = ∑_{j < n} φ ∘ σ^j` the Birkhoff sums of the
potential, `(L^n f) x = ∑_{σ^n y = x} exp (S_n φ y) f y`. -/
theorem ruelleOperator_pow_apply (n : ℕ) (x : sftOneSided A) :
    (ruelleOperator φ ^ n) f x = ∑ y ∈ (finite_preimage_sftShift_iterate n x).toFinset,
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
      simp only [Function.iterate_one, Finite.mem_toFinset, mem_preimage, mem_singleton_iff,
        Finset.mem_filter, Function.iterate_succ_apply]
      exact ⟨fun h ↦ ⟨h ▸ hy, h⟩, fun h ↦ h.2⟩
    · simp only [birkhoffSum_succ', Pi.add_apply, Function.comp_apply, (Finset.mem_filter.1 hz).2,
        Real.exp_add]
      ring

/-! ### Positivity and the norm -/

/-- The Ruelle operator is positive, and so are its iterates. -/
theorem ruelleOperator_pow_nonneg (n : ℕ) {f : C(sftOneSided A, ℝ)} (hf : 0 ≤ f) :
    0 ≤ (ruelleOperator φ ^ n) f := ContinuousMap.le_def.2 fun x ↦ by
  rw [zero_apply, ruelleOperator_pow_apply]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (Real.exp_pos _).le (hf y)

/-- The Ruelle operator is positive. -/
theorem ruelleOperator_nonneg {f : C(sftOneSided A, ℝ)} (hf : 0 ≤ f) :
    0 ≤ ruelleOperator φ f := by
  simpa using ruelleOperator_pow_nonneg φ 1 hf

/-- If every symbol has a predecessor, the Ruelle operator maps strictly positive functions to
strictly positive functions. -/
theorem ruelleOperator_pos (hcol : ∀ j, ∃ i, A i j) {f : C(sftOneSided A, ℝ)}
    (hf : ∀ x, 0 < f x) (x : sftOneSided A) : 0 < ruelleOperator φ f x := by
  obtain ⟨i, hi⟩ := hcol (x.val 0)
  rw [ruelleOperator_apply_eq_sum_preimage]
  exact Finset.sum_pos (fun y _ ↦ mul_pos (Real.exp_pos _) (hf y)) ⟨sftCons i x hi, by simp⟩

/-- Pointwise, `|L^n f| ≤ ‖f‖ L^n 1`. -/
theorem abs_ruelleOperator_pow_apply_le (n : ℕ) (x : sftOneSided A) :
    |(ruelleOperator φ ^ n) f x| ≤ (ruelleOperator φ ^ n) 1 x * ‖f‖ := by
  simp only [ruelleOperator_pow_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _), one_apply, mul_one]
  gcongr
  exact f.norm_coe_le_norm y

/-- The norm of the `n`-th iterate of the Ruelle operator is the maximum of `L^n 1`. -/
theorem norm_ruelleOperator_pow (n : ℕ) :
    ‖ruelleOperator φ ^ n‖ = ‖(ruelleOperator φ ^ n) 1‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_) ?_
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
    refine (abs_ruelleOperator_pow_apply_le φ f n x).trans ?_
    gcongr
    exact ContinuousMap.apply_le_norm _ x
  · refine ((ruelleOperator φ ^ n).le_opNorm 1).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ by simp

/-- The norm of the Ruelle operator is the maximum of `L 1`. -/
theorem norm_ruelleOperator : ‖ruelleOperator φ‖ = ‖ruelleOperator φ 1‖ := by
  simpa using norm_ruelleOperator_pow φ 1

/-- The Ruelle operator is linear over functions pulled back along the shift:
`L ((g ∘ σ) f) = g (L f)`. -/
theorem ruelleOperator_comp_sftShift_mul :
    ruelleOperator φ (g.comp ⟨sftShift A, continuous_sftShift⟩ * f) =
      g * ruelleOperator φ f := by
  ext x
  simp only [mul_apply, ruelleOperator_apply_eq_sum_preimage, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  simp only [Function.iterate_one, Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hy
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hy]
  ring

/-! ### Lipschitz functions and the Lasota–Yorke inequality -/

omit [Fintype α] [DiscreteTopology α] in
variable (A) in
/-- The functions on a one-sided subshift of finite type that are Lipschitz for the metric
`d_θ x y = θ ^ min {k | x k ≠ y k}`: those with `|f x - f y| ≤ K θ ^ m`, for some `K`, whenever `x`
and `y` agree on the first `m` coordinates. -/
def sftLipschitz (θ : ℝ) : Submodule ℝ C(sftOneSided A, ℝ) where
  carrier := {f | ∃ K, ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
    |f x - f y| ≤ K * θ ^ m}
  zero_mem' := ⟨0, fun m x y _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨K, hK⟩ ⟨M, hM⟩
    refine ⟨K + M, fun m x y h ↦ ?_⟩
    rw [add_apply, add_apply, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hK m x y h) (hM m x y h))
  smul_mem' := by
    rintro c f ⟨K, hK⟩
    refine ⟨|c| * K, fun m x y h ↦ ?_⟩
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub,
      abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK m x y h) (abs_nonneg c)

omit [Fintype α] [DiscreteTopology α] in
theorem mem_sftLipschitz_iff {θ : ℝ} {f : C(sftOneSided A, ℝ)} :
    f ∈ sftLipschitz A θ ↔ ∃ K, ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      |f x - f y| ≤ K * θ ^ m :=
  Iff.rfl

omit [Fintype α] [DiscreteTopology α] in
/-- A Lipschitz function for `d_θ` is Lipschitz for `d_θ'` if `θ ≤ θ'`. -/
theorem sftLipschitz_mono {θ θ' : ℝ} (h : θ ≤ θ') : sftLipschitz A θ ≤ sftLipschitz A θ' := by
  rintro f ⟨K, hK⟩
  rcases lt_or_ge θ 0 with hθ | hθ
  · -- For `θ < 0` only the constants are Lipschitz.
    refine ⟨0, fun m x y _ ↦ ?_⟩
    have hK₀ : K ≤ 0 := nonpos_of_mul_nonneg_left (by simpa using hK 1 x x fun _ _ ↦ rfl) hθ
    rw [zero_mul]
    exact (hK 0 x y (by simp)).trans (by simpa using hK₀)
  refine ⟨|K|, fun m x y hxy ↦ (hK m x y hxy).trans ?_⟩
  gcongr
  exact le_abs_self K

variable {φ f}

omit [Fintype α] [DiscreteTopology α] in
/-- Bounded distortion: if `x` and `y` agree on the first `n + m` coordinates, the Birkhoff sums
over `n` steps of a potential with Lipschitz constant `K` for `d_θ` differ by at most
`K / (1 - θ) * θ ^ m`. -/
theorem abs_birkhoffSum_sftShift_sub_le {θ K : ℝ} (hθ₁ : θ < 1)
    (hφ : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |φ x - φ y| ≤ K * θ ^ m)
    (n m : ℕ) {x y : sftOneSided A} (hxy : ∀ k < n + m, x.val k = y.val k) :
    |birkhoffSum (sftShift A) φ n x - birkhoffSum (sftShift A) φ n y| ≤ K / (1 - θ) * θ ^ m := by
  have hK : 0 ≤ K := by simpa using hφ 0 x x fun _ _ ↦ rfl
  rcases lt_or_ge θ 0 with hθ₀ | hθ₀
  · -- For `θ < 0` the potential is constant.
    obtain rfl : K = 0 := le_antisymm
      (nonpos_of_mul_nonneg_left (by simpa using hφ 1 x x fun _ _ ↦ rfl) hθ₀) hK
    have hc (a b : sftOneSided A) : φ a = φ b := by
      simpa [sub_eq_zero] using hφ 0 a b (by simp)
    have : birkhoffSum (sftShift A) φ n x = birkhoffSum (sftShift A) φ n y :=
      Finset.sum_congr rfl fun _ _ ↦ hc _ _
    simp [this]
  rw [← Real.dist_eq]
  calc
    _ ≤ ∑ j ∈ Finset.range n, dist (φ ((sftShift A)^[j] x)) (φ ((sftShift A)^[j] y)) :=
      dist_birkhoffSum_birkhoffSum_le _ _ _ _ _
    _ ≤ ∑ j ∈ Finset.range n, K * θ ^ m * θ ^ (n - 1 - j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj := Finset.mem_range.1 hj
      rw [Real.dist_eq, mul_assoc, ← pow_add]
      refine (hφ (n + m - j) _ _ fun k hk ↦ ?_).trans ?_
      · rw [sftShift_iterate_apply, sftShift_iterate_apply, hxy _ (by omega)]
      · gcongr K * ?_
        exact pow_le_pow_of_le_one hθ₀ hθ₁.le (by omega)
    _ = K * θ ^ m * ∑ j ∈ Finset.range n, θ ^ j := by
      rw [← Finset.mul_sum, Finset.sum_range_reflect (fun j ↦ θ ^ j) n]
    _ ≤ K * θ ^ m * (1 - θ)⁻¹ := by
      gcongr
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hθ₀ hθ₁
      rwa [← Finset.range_eq_Ico, pow_zero, one_div] at this
    _ = K / (1 - θ) * θ ^ m := by ring

/-- Comparison of two weighted values: if `|a - b| ≤ D t` with `t ≤ 1`, then
`|exp a * u - exp b * v| ≤ exp a * (|u - v| + D exp D |v| t)`. -/
private theorem abs_exp_mul_sub_exp_mul_le {a b u v D t : ℝ} (hD : 0 ≤ D) (ht₁ : t ≤ 1)
    (hab : |a - b| ≤ D * t) :
    |Real.exp a * u - Real.exp b * v| ≤
      Real.exp a * (|u - v| + D * Real.exp D * |v| * t) := by
  have hle : |b - a| ≤ D * t := abs_sub_comm a b ▸ hab
  have h : |Real.exp (b - a) - 1| ≤ D * t * Real.exp D := by
    refine (abs_exp_sub_one_le_mul_exp_abs _).trans ?_
    have := hle.trans (mul_le_of_le_one_right hD ht₁)
    gcongr
    exact (abs_nonneg _).trans hle
  have key : Real.exp a * u - Real.exp b * v =
      Real.exp a * ((u - v) - (Real.exp (b - a) - 1) * v) := by
    rw [Real.exp_sub]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (Real.exp_pos a)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (Real.exp_pos a).le
  rw [abs_mul]
  refine add_le_add_right ?_ _
  calc _ ≤ D * t * Real.exp D * |v| := mul_le_mul_of_nonneg_right h (abs_nonneg v)
    _ = _ := by ring

/-- The Lasota–Yorke estimate for two points with the same first symbol. -/
private theorem abs_ruelleOperator_pow_sub_le_of_apply_zero_eq {θ K M : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ < 1)
    (hφ : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |φ x - φ y| ≤ K * θ ^ m)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ M * θ ^ m)
    (n m : ℕ) {x x' : sftOneSided A} (h0 : x.val 0 = x'.val 0) (hx : ∀ k < m, x.val k = x'.val k) :
    |(ruelleOperator φ ^ n) f x - (ruelleOperator φ ^ n) f x'| ≤
      (ruelleOperator φ ^ n) 1 x *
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
  rw [← finsum_comp_equiv (sftFibreEquiv n h0)]
  simp only [finsum_eq_sum_of_fintype, one_apply, mul_one]
  rw [← Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  have hy : ∀ k < n + m, y.val.val k = (sftFibreEquiv n h0 y).val.val k := fun k hk ↦
    (sftFibreEquiv_apply_eq_of_lt_add hx h0 y hk).symm
  refine (abs_exp_mul_sub_exp_mul_le hD (pow_le_one₀ (n := m) hθ₀ hθ₁.le)
    (abs_birkhoffSum_sftShift_sub_le hθ₁ hφ n m hy)).trans ?_
  gcongr
  calc _ ≤ M * θ ^ (n + m) + K / (1 - θ) * Real.exp (K / (1 - θ)) * ‖f‖ * θ ^ m := by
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
    |(ruelleOperator φ ^ n) f x - (ruelleOperator φ ^ n) f y| ≤
      (2 + K / (1 - θ) * Real.exp (K / (1 - θ))) * ‖(ruelleOperator φ ^ n) 1‖ *
        (θ ^ n * M + ‖f‖) * θ ^ m := by
  have hK : 0 ≤ K := by simpa using hφ 0 x x fun _ _ ↦ rfl
  have hM : 0 ≤ M := by simpa using hf 0 x x fun _ _ ↦ rfl
  have hD : 0 ≤ K / (1 - θ) := div_nonneg hK (sub_nonneg.2 hθ₁.le)
  set D := K / (1 - θ)
  set N := ‖(ruelleOperator φ ^ n) 1‖
  have hθn : 0 ≤ θ ^ n * M := by positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- For `m = 0` the points are arbitrary, and the bound by the norm suffices.
    have hb (z : sftOneSided A) : |(ruelleOperator φ ^ n) f z| ≤ N * ‖f‖ :=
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

/-- The Ruelle operator of a potential that is Lipschitz for `d_θ` preserves the functions that are
Lipschitz for `d_θ`. -/
theorem ruelleOperator_mem_sftLipschitz {θ : ℝ} (hθ : 0 ≤ θ) (hφ : φ ∈ sftLipschitz A θ)
    (hf : f ∈ sftLipschitz A θ) : ruelleOperator φ f ∈ sftLipschitz A θ := by
  rcases lt_or_ge θ 1 with hθ₁ | hθ₁
  · obtain ⟨K, hK⟩ := hφ
    obtain ⟨M, hM⟩ := hf
    exact ⟨_, fun m x y h ↦ by
      simpa only [pow_one] using abs_ruelleOperator_pow_sub_le hθ hθ₁ hK hM 1 m h⟩
  · -- For `θ ≥ 1` every bounded function is Lipschitz.
    refine ⟨2 * ‖ruelleOperator φ f‖, fun m x y _ ↦ ?_⟩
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

/-- **The Ruelle operator as a matrix.** For a potential `φ x = p (x 0) (x 1)` depending on two
coordinates, the Ruelle operator maps `x ↦ u (x 0)` to `x ↦ (u B) (x 0)`, with `B` the weight
matrix of `p`. -/
theorem ruelleOperator_sftEvalZero {p : α → α → ℝ} (hφ : ∀ x, φ x = p (x.val 0) (x.val 1))
    (u : α → ℝ) :
    ruelleOperator φ (sftEvalZero A u) = sftEvalZero A (u ᵥ* sftWeightMatrix A p) := by
  ext x
  rw [ruelleOperator_apply, sftEvalZero_apply, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sftWeightMatrix_apply]
  split_ifs with h
  · rw [hφ, sftEvalZero_apply, sftCons_zero, show 1 = 0 + 1 from rfl, sftCons_succ, mul_comm]
  · rw [mul_zero]

variable [DecidableEq α]

/-- The iterates of the Ruelle operator of a potential depending on two coordinates act on functions
of the first coordinate through the powers of the weight matrix. -/
theorem ruelleOperator_pow_sftEvalZero {p : α → α → ℝ} (hφ : ∀ x, φ x = p (x.val 0) (x.val 1))
    (n : ℕ) (u : α → ℝ) :
    (ruelleOperator φ ^ n) (sftEvalZero A u) = sftEvalZero A (u ᵥ* sftWeightMatrix A p ^ n) := by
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
theorem tendsto_ruelleOperator_pow_sftEvalZero {p : α → α → ℝ}
    (hφ : ∀ x, φ x = p (x.val 0) (x.val 1)) (hB : (sftWeightMatrix A p).IsPrimitive) {u v : α → ℝ}
    {r : ℝ} (hv : ∀ i, 0 < v i) (hBv : sftWeightMatrix A p *ᵥ v = r • v) (hu : ∀ i, 0 < u i)
    (huB : u ᵥ* sftWeightMatrix A p = r • u) (w : α → ℝ) :
    Tendsto (fun n : ℕ ↦ (r ^ n)⁻¹ • (ruelleOperator φ ^ n) (sftEvalZero A w)) atTop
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
