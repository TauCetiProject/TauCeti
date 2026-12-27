/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Lipschitz
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.TwoSided.Shift

/-!
# Lipschitz functions on a two-sided subshift of finite type

For `θ ∈ [0, 1)`, the functions on `sftTwoSided A` that are Lipschitz for the distance
`d_θ x y = θ ^ min {|k| | x k ≠ y k}` are those with `|f x - f y| ≤ K θ ^ m` whenever `x` and `y`
agree at the coordinates `k` with `|k| < m`. They form the submodule
`TauCeti.sftTwoSidedLipschitz A θ` of the continuous functions, the two-sided form of
`TauCeti.sftLipschitz A θ`. For `θ ≠ 0` it is invariant under the shift
(`TauCeti.comp_sftTwoSidedShift_mem_sftTwoSidedLipschitz`).

A Lipschitz function of the future `(x 0, x 1, …)` is Lipschitz on `sftTwoSided A`. Conversely, a
Lipschitz function on `sftTwoSided A` that takes the same value at any two points with the same
future is a Lipschitz function of the future, for the same `θ`
(`TauCeti.exists_mem_sftLipschitz_forall_eq_sftFuture`).

## Main definitions

* `TauCeti.sftTwoSidedLipschitz A θ`: the submodule of continuous functions that are Lipschitz for
  the two-sided distance `d_θ`.
-/

public section

open Filter Topology

namespace TauCeti

variable {α : Type*} {A : α → α → Bool} {θ : ℝ}

/-- For `θ < 0`, a function with `|f x - f y| ≤ K θ ^ m` whenever `x` and `y` agree at the
coordinates `k` with `|k| < m` is constant. -/
private theorem apply_eq_of_abs_sub_le_mul_pow_natAbs_of_neg {f : sftTwoSided A → ℝ} {K : ℝ}
    (hθ : θ < 0) (hf : ∀ (m : ℕ) (x y : sftTwoSided A),
      (∀ k : ℤ, k.natAbs < m → x.val k = y.val k) → |f x - f y| ≤ K * θ ^ m)
    (a b : sftTwoSided A) : f a = f b := by
  have hK : K ≤ 0 := nonpos_of_mul_nonneg_left (by simpa using hf 1 a a fun _ _ ↦ rfl) hθ
  have h : |f a - f b| ≤ K := by simpa using hf 0 a b (by simp)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (h.trans hK))

section Submodule

variable [TopologicalSpace α]

variable (A) in
/-- The continuous functions on a two-sided subshift of finite type with `|f x - f y| ≤ K θ ^ m`,
for some `K`, whenever `x` and `y` agree at the coordinates `k` with `|k| < m`. For `0 ≤ θ < 1`
these are the functions that are Lipschitz for the distance `d_θ x y = θ ^ min {|k| | x k ≠ y k}`, a metric
if `0 < θ`; for `1 ≤ θ` they are the bounded continuous functions, and for `θ < 0` the constant
functions. -/
def sftTwoSidedLipschitz (θ : ℝ) : Submodule ℝ C(sftTwoSided A, ℝ) where
  carrier := {f | ∃ K, ∀ (m : ℕ) (x y : sftTwoSided A),
    (∀ k : ℤ, k.natAbs < m → x.val k = y.val k) → |f x - f y| ≤ K * θ ^ m}
  zero_mem' := ⟨0, fun m x y _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨K, hK⟩ ⟨M, hM⟩
    refine ⟨K + M, fun m x y h ↦ ?_⟩
    rw [add_apply, add_apply, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hK m x y h) (hM m x y h))
  smul_mem' := by
    rintro c f ⟨K, hK⟩
    refine ⟨|c| * K, fun m x y h ↦ ?_⟩
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK m x y h) (abs_nonneg c)

theorem mem_sftTwoSidedLipschitz_iff {f : C(sftTwoSided A, ℝ)} :
    f ∈ sftTwoSidedLipschitz A θ ↔ ∃ K, ∀ (m : ℕ) (x y : sftTwoSided A),
      (∀ k : ℤ, k.natAbs < m → x.val k = y.val k) → |f x - f y| ≤ K * θ ^ m :=
  Iff.rfl

/-- The constant functions are Lipschitz for `d_θ`. -/
theorem const_mem_sftTwoSidedLipschitz (c : ℝ) :
    ContinuousMap.const (sftTwoSided A) c ∈ sftTwoSidedLipschitz A θ :=
  ⟨0, fun m x y _ ↦ by simp⟩

/-- For `θ < 0` only the constant functions are Lipschitz for `d_θ`. -/
theorem apply_eq_of_mem_sftTwoSidedLipschitz_of_neg {f : C(sftTwoSided A, ℝ)}
    (hf : f ∈ sftTwoSidedLipschitz A θ) (hθ : θ < 0) (x y : sftTwoSided A) : f x = f y :=
  let ⟨_, hK⟩ := mem_sftTwoSidedLipschitz_iff.1 hf
  apply_eq_of_abs_sub_le_mul_pow_natAbs_of_neg hθ hK x y

/-- A Lipschitz function for `d_θ` is Lipschitz for `d_θ'` if `θ ≤ θ'`. -/
theorem sftTwoSidedLipschitz_mono {θ θ' : ℝ} (h : θ ≤ θ') :
    sftTwoSidedLipschitz A θ ≤ sftTwoSidedLipschitz A θ' := by
  intro f hf
  rcases lt_or_ge θ 0 with hθ | hθ
  · refine ⟨0, fun m x y _ ↦ ?_⟩
    rw [apply_eq_of_mem_sftTwoSidedLipschitz_of_neg hf hθ x y, sub_self, abs_zero, zero_mul]
  obtain ⟨K, hK⟩ := hf
  refine ⟨|K|, fun m x y hxy ↦ (hK m x y hxy).trans ?_⟩
  gcongr
  exact le_abs_self K

/-- For `θ ≤ 0`, a Lipschitz function for `d_θ` depends only on the symbol at the coordinate `0`. -/
theorem apply_eq_of_mem_sftTwoSidedLipschitz_of_nonpos {f : C(sftTwoSided A, ℝ)}
    (hf : f ∈ sftTwoSidedLipschitz A θ) (hθ : θ ≤ 0) {x y : sftTwoSided A}
    (hxy : x.val 0 = y.val 0) : f x = f y := by
  obtain ⟨K, hK⟩ := sftTwoSidedLipschitz_mono hθ hf
  have h := hK 1 x y fun k hk ↦ by rwa [show k = 0 by omega]
  rw [pow_one, mul_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- For `θ > 0`, composition with the shift preserves the Lipschitz functions for `d_θ`. For
`θ = 0` this fails: `x ↦ f (x 0)` becomes `x ↦ f (x 1)`. -/
theorem comp_sftTwoSidedShift_mem_sftTwoSidedLipschitz {f : C(sftTwoSided A, ℝ)}
    (hf : f ∈ sftTwoSidedLipschitz A θ) (hθ : 0 < θ) :
    f.comp ⟨sftTwoSidedShift A, continuous_sftTwoSidedShift⟩ ∈ sftTwoSidedLipschitz A θ := by
  obtain ⟨K, hK⟩ := hf
  refine ⟨K * (1 + θ⁻¹), fun m x y hxy ↦ ?_⟩
  have hK₀ : 0 ≤ K := by simpa using hK 0 x x fun _ _ ↦ rfl
  have h := hK (m - 1) (sftTwoSidedShift A x) (sftTwoSidedShift A y) fun k hk ↦ by
    simpa using hxy (k + 1) (by omega)
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK₀
  rcases m with - | m
  · simpa using hθ.le
  · rw [Nat.add_sub_cancel, pow_succ', add_mul, inv_mul_cancel_left₀ hθ.ne']
    exact le_add_of_nonneg_left (by positivity)

/-- A Lipschitz function of the future is Lipschitz on the two-sided subshift of finite type. -/
theorem comp_sftFuture_mem_sftTwoSidedLipschitz {f : C(sftOneSided A, ℝ)}
    (hf : f ∈ sftLipschitz A θ) :
    f.comp ⟨sftFuture, continuous_sftFuture⟩ ∈ sftTwoSidedLipschitz A θ := by
  obtain ⟨K, hK⟩ := mem_sftLipschitz_iff.1 hf
  exact ⟨K, fun m x y hxy ↦ hK m _ _ fun k hk ↦ by simpa using hxy k (by simpa using hk)⟩

end Submodule

section Continuity

variable [TopologicalSpace α] [DiscreteTopology α]

/-- A real function `f` with `|f x - f y| ≤ K θ ^ m`, for a `θ < 1`, whenever `x` and `y` agree at
the coordinates `k` with `|k| < m` is continuous. -/
theorem continuous_of_forall_abs_sub_le_mul_pow_natAbs {f : sftTwoSided A → ℝ} {K : ℝ}
    (hθ₁ : θ < 1) (hf : ∀ (m : ℕ) (x y : sftTwoSided A),
      (∀ k : ℤ, k.natAbs < m → x.val k = y.val k) → |f x - f y| ≤ K * θ ^ m) :
    Continuous f := by
  rcases lt_or_ge θ 0 with hθ₀ | hθ₀
  · exact continuous_of_const (apply_eq_of_abs_sub_le_mul_pow_natAbs_of_neg hθ₀ hf)
  refine Metric.continuous_iff'.2 fun x ε hε ↦ ?_
  have hlim : Tendsto (fun m : ℕ ↦ K * θ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).const_mul K
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
  have hagree : ∀ᶠ y : sftTwoSided A in 𝓝 x, ∀ k ∈ Finset.Ioo (-m : ℤ) m, y.val k = x.val k :=
    (Finset.eventually_all _).2 fun k _ ↦
      ((continuous_apply k).comp continuous_subtypeVal).continuousAt.eventually_mem
        ((isOpen_discrete {x.val k}).mem_nhds rfl)
  filter_upwards [hagree] with y hy
  exact (hf m y x fun k hk ↦ hy k (Finset.mem_Ioo.2 (by omega))).trans_lt hm

/-- **Lipschitz functions of the future.** Let `f` be Lipschitz for `d_θ` on a two-sided subshift of
finite type, with `f x = f y` whenever `x` and `y` have the same future, that is, agree at the
nonnegative coordinates. Then `f` is a function of the future that is Lipschitz for `d_θ` on the
one-sided subshift. -/
theorem exists_mem_sftLipschitz_forall_eq_sftFuture {f : C(sftTwoSided A, ℝ)}
    (hf : f ∈ sftTwoSidedLipschitz A θ)
    (hfut : ∀ x y : sftTwoSided A, sftFuture x = sftFuture y → f x = f y) :
    ∃ g ∈ sftLipschitz A θ, ∀ x, f x = g (sftFuture x) := by
  rcases isEmpty_or_nonempty (sftTwoSided A) with hX | hX
  · exact ⟨0, zero_mem _, fun x ↦ hX.elim x⟩
  obtain ⟨s, hs, hfuture, hagree⟩ := exists_continuous_sftFuture_section (A := A)
  obtain ⟨K, hK⟩ := hf
  refine ⟨f.comp ⟨s, hs⟩, mem_sftLipschitz_iff.2 ⟨K, fun m y y' hy ↦ hK m _ _ fun k hk ↦ ?_⟩,
    fun x ↦ hfut _ _ (hfuture x).symm⟩
  exact hagree m y y' (by omega) hy k (by omega)

end Continuity

end TauCeti
