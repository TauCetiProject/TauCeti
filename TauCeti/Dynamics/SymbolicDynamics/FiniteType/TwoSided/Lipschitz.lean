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

The continuous functions `f` on `sftTwoSided A` with `|f x - f y| ≤ K θ ^ m`, for some `K`, whenever
`x` and `y` agree at the coordinates `k` with `|k| < m` form the submodule
`TauCeti.sftTwoSidedLipschitz A θ`, the two-sided form of `TauCeti.sftLipschitz A θ`. For
`0 < θ < 1` they are the functions that are Lipschitz for the metric
`d_θ x y = θ ^ min {|k| | x k ≠ y k}`. For `θ = 0` this formula is the pseudometric that only
compares `x 0` and `y 0`, and for `θ < 0`, where there is no distance `d_θ`, the submodule consists
of the constant functions. For `θ > 0` it is invariant under the shift
(`TauCeti.comp_sftTwoSidedShift_mem_sftTwoSidedLipschitz`).

A function of the future `(x 0, x 1, …)` in `sftLipschitz A θ` gives one in
`sftTwoSidedLipschitz A θ`. Conversely, a function in `sftTwoSidedLipschitz A θ` that takes the same
value at any two points with the same future is a function of the future in `sftLipschitz A θ`
(`TauCeti.exists_mem_sftLipschitz_forall_eq_sftFuture`).

## Main definitions

* `TauCeti.sftTwoSidedLipschitz A θ`: the submodule of the continuous functions `f` with
  `|f x - f y| ≤ K θ ^ m`, for some `K`, whenever `x` and `y` agree at the coordinates `k` with
  `|k| < m`.
-/

public section

open Filter SymbolicDynamics.FullShift Topology

namespace TauCeti

variable {α : Type*} {A : α → α → Bool} {θ : ℝ}

section Submodule

variable [TopologicalSpace α]

variable (A) in
/-- The continuous functions on a two-sided subshift of finite type with `|f x - f y| ≤ K θ ^ m`,
for some `K`, whenever `x` and `y` agree at the coordinates `k` with `|k| < m`. For `0 ≤ θ < 1`
these are the functions that are Lipschitz for the distance `d_θ x y = θ ^ min {|k| | x k ≠ y k}`, a
metric if `0 < θ` and a pseudometric if `θ = 0`; for `1 ≤ θ` they are the bounded continuous
functions, and for `θ < 0` the constant functions. -/
def sftTwoSidedLipschitz (θ : ℝ) : Submodule ℝ C(sftTwoSided A, ℝ) :=
  relLipschitz (fun m x y ↦ ∀ k : ℤ, k.natAbs < m → x.val k = y.val k) θ

theorem mem_sftTwoSidedLipschitz_iff {f : C(sftTwoSided A, ℝ)} :
    f ∈ sftTwoSidedLipschitz A θ ↔ ∃ K, ∀ (m : ℕ) (x y : sftTwoSided A),
      (∀ k : ℤ, k.natAbs < m → x.val k = y.val k) → |f x - f y| ≤ K * θ ^ m :=
  mem_relLipschitz_iff

/-- The constant functions are in `sftTwoSidedLipschitz A θ`, for every `θ`. -/
theorem const_mem_sftTwoSidedLipschitz (c : ℝ) :
    ContinuousMap.const (sftTwoSided A) c ∈ sftTwoSidedLipschitz A θ :=
  mem_sftTwoSidedLipschitz_iff.2 ⟨0, fun m x y _ ↦ by simp⟩

/-- For `θ < 0`, a function in `sftTwoSidedLipschitz A θ` is constant. -/
theorem apply_eq_of_mem_sftTwoSidedLipschitz_of_neg {f : C(sftTwoSided A, ℝ)}
    (hf : f ∈ sftTwoSidedLipschitz A θ) (hθ : θ < 0) (x y : sftTwoSided A) : f x = f y :=
  let ⟨_, hK⟩ := mem_sftTwoSidedLipschitz_iff.1 hf
  apply_eq_of_abs_sub_le_mul_pow_of_neg (by simp) (fun _ _ _ ↦ rfl) hθ hK x y

/-- The submodule `sftTwoSidedLipschitz A θ` is monotone in `θ`. -/
theorem sftTwoSidedLipschitz_mono {θ θ' : ℝ} (h : θ ≤ θ') :
    sftTwoSidedLipschitz A θ ≤ sftTwoSidedLipschitz A θ' :=
  relLipschitz_mono (by simp) (fun _ _ _ ↦ rfl) h

/-- For `θ ≤ 0`, a function in `sftTwoSidedLipschitz A θ` depends only on the symbol at the
coordinate `0`. -/
theorem apply_eq_of_mem_sftTwoSidedLipschitz_of_nonpos {f : C(sftTwoSided A, ℝ)}
    (hf : f ∈ sftTwoSidedLipschitz A θ) (hθ : θ ≤ 0) {x y : sftTwoSided A}
    (hxy : x.val 0 = y.val 0) : f x = f y := by
  obtain ⟨K, hK⟩ := mem_sftTwoSidedLipschitz_iff.1 (sftTwoSidedLipschitz_mono hθ hf)
  have h := hK 1 x y fun k hk ↦ by rwa [show k = 0 by omega]
  rw [pow_one, mul_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- For `θ > 0`, composition with the shift preserves the Lipschitz functions for `d_θ`. For
`θ = 0` this fails: `x ↦ f (x 0)` becomes `x ↦ f (x 1)`. -/
theorem comp_sftTwoSidedShift_mem_sftTwoSidedLipschitz {f : C(sftTwoSided A, ℝ)}
    (hf : f ∈ sftTwoSidedLipschitz A θ) (hθ : 0 < θ) :
    f.comp ⟨sftTwoSidedShift A, continuous_sftTwoSidedShift⟩ ∈ sftTwoSidedLipschitz A θ := by
  obtain ⟨K, hK⟩ := mem_sftTwoSidedLipschitz_iff.1 hf
  refine mem_sftTwoSidedLipschitz_iff.2 ⟨K * (1 + θ⁻¹), fun m x y hxy ↦ ?_⟩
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

/-- A function of the future in `sftLipschitz A θ` is, as a function on the two-sided subshift of
finite type, in `sftTwoSidedLipschitz A θ`. -/
theorem comp_sftFuture_mem_sftTwoSidedLipschitz {f : C(sftOneSided A, ℝ)}
    (hf : f ∈ sftLipschitz A θ) :
    f.comp ⟨sftFuture, continuous_sftFuture⟩ ∈ sftTwoSidedLipschitz A θ := by
  obtain ⟨K, hK⟩ := mem_sftLipschitz_iff.1 hf
  exact mem_sftTwoSidedLipschitz_iff.2
    ⟨K, fun m x y hxy ↦ hK m _ _ fun k hk ↦ by simpa using hxy k (by simpa using hk)⟩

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
  · exact continuous_of_const
      (apply_eq_of_abs_sub_le_mul_pow_of_neg (by simp) (fun _ _ _ ↦ rfl) hθ₀ hf)
  refine Metric.continuous_iff'.2 fun x ε hε ↦ ?_
  have hlim : Tendsto (fun m : ℕ ↦ K * θ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).const_mul K
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
  have hagree : ∀ᶠ y : sftTwoSided A in 𝓝 x, ∀ k ∈ Finset.Ioo (-m : ℤ) m, y.val k = x.val k :=
    ((isOpen_cylinder _ x.val).preimage continuous_subtypeVal).mem_nhds
      (mem_cylinder.2 fun _ _ ↦ rfl)
  filter_upwards [hagree] with y hy
  rw [Real.dist_eq]
  exact (hf m y x fun k hk ↦ hy k (Finset.mem_Ioo.2 (by omega))).trans_lt hm

/-- **Lipschitz functions of the future.** Let `f` be a function in `sftTwoSidedLipschitz A θ` with
`f x = f y` whenever `x` and `y` have the same future, that is, agree at the nonnegative
coordinates. Then `f` is a function of the future that is in `sftLipschitz A θ`. For `0 < θ < 1`,
both classes consist of the functions that are Lipschitz for the metric `d_θ`. -/
theorem exists_mem_sftLipschitz_forall_eq_sftFuture {f : C(sftTwoSided A, ℝ)}
    (hf : f ∈ sftTwoSidedLipschitz A θ)
    (hfut : ∀ x y : sftTwoSided A, sftFuture x = sftFuture y → f x = f y) :
    ∃ g ∈ sftLipschitz A θ, ∀ x, f x = g (sftFuture x) := by
  rcases isEmpty_or_nonempty (sftTwoSided A) with hX | hX
  · exact ⟨0, zero_mem _, fun x ↦ hX.elim x⟩
  obtain ⟨s, hs, hfuture, hagree⟩ := exists_continuous_sftFuture_section (A := A)
  obtain ⟨K, hK⟩ := mem_sftTwoSidedLipschitz_iff.1 hf
  refine ⟨f.comp ⟨s, hs⟩, mem_sftLipschitz_iff.2 ⟨K, fun m y y' hy ↦ hK m _ _ fun k hk ↦ ?_⟩,
    fun x ↦ hfut _ _ (hfuture x).symm⟩
  exact hagree m y y' (by omega) hy k (by omega)

end Continuity

end TauCeti
