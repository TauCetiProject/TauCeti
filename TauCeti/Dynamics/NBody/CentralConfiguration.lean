/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.NBody.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Central configurations, homographic motions, and the regular simplex

A configuration `x : Fin n → E` of `n` bodies with real masses `m : Fin n → ℝ` in a real inner
product space `E` is a *central configuration* (`TauCeti.NBody.IsCentralConfiguration`) with
constant `lam` when the positions are pairwise distinct and every body's Newtonian acceleration
points toward the centre of mass `c = Finset.univ.centerMass m x` proportionally to its offset:
`newtonAccel m x j = -lam • (x j - c)`.

Central configurations are closed under similarities (translations when `∑ m ≠ 0`, linear
isometries, and positive dilations `k`, rescaling the constant to `lam / k ^ 3`). Euler's identity
gives `lam * I_c = U`; with nonnegative masses and at least two positive masses, `lam = U / I_c > 0`
and every central configuration is similar to a normalised one (`c = 0`, `I = 1`), uniquely up to
linear isometries.

## Main declarations

* `TauCeti.NBody.IsCentralConfiguration`: central configurations, closure under similarities
  (`IsCentralConfiguration.similarity`), Euler's identity
  (`IsCentralConfiguration.mul_inertia_sub`), and normalisation
  (`IsCentralConfiguration.exists_normalized`, `eq_zero_and_one_of_similarity_normalized`).
* `TauCeti.NBody.isSolutionOn_homothetic`,
  `TauCeti.NBody.exists_isCentralConfiguration_of_homothetic`: direct and converse homothetic
  solution theorems (`r'' = -lam / r ^ 2`).
* `TauCeti.NBody.isSolutionOn_homographic`, `TauCeti.NBody.isSolutionOn_relativeEquilibrium`:
  planar homographic solutions in `ℂ` (`z'' = -(lam / ‖z‖ ^ 3) • z`) and circular relative
  equilibria.
* `TauCeti.NBody.hasFDerivAt_inertia`, `TauCeti.NBody.hasFDerivAt_forceFunction`,
  `TauCeti.NBody.isCritical_iff_isCentralConfiguration`,
  `TauCeti.NBody.isCritical_unitInertia_iff_isCentralConfiguration`: Fréchet derivatives and
  variational characterisation of central configurations on level ellipsoids of `I`.
* `TauCeti.NBody.isCentralConfiguration_of_dist_eq`,
  `TauCeti.NBody.isCentralConfiguration_iff_dist_eq_of_sum_ne_zero`,
  `TauCeti.NBody.isCentralConfiguration_iff_dist_eq`: the regular simplex theorem.

## References

* R. Moeckel, *Lectures on central configurations*, lecture notes, Centre de Recerca
  Matemàtica, Barcelona, 2014, Definition 1 and Propositions 1, 2, 12, and 14.
* R. Montgomery, *The three-body problem and the shape sphere*, arXiv:1402.0841, ansatz (20).
-/

public section

noncomputable section

namespace TauCeti.NBody

open Finset Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

/-! ### Positivity and invariance properties -/

/-- With nonnegative masses, two of them positive, a collision-free configuration has positive
force function. -/
theorem forceFunction_pos {m : Fin n → ℝ} (hm : ∀ k, 0 ≤ m k) {i j : Fin n} (hij : i ≠ j)
    (hi : 0 < m i) (hj : 0 < m j) {x : Fin n → E} (hx : Function.Injective x) :
    0 < forceFunction m x := by
  have hd : 0 < ‖x i - x j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx.ne hij))
  exact (div_pos (mul_pos hi hj) hd).trans_le (mul_div_norm_sub_le_forceFunction hm x i j)

/-- With nonnegative masses, two of them positive, a collision-free configuration has positive
moment of inertia about every point `c`. -/
theorem inertia_sub_pos {m : Fin n → ℝ} (hm : ∀ k, 0 ≤ m k) {i j : Fin n} (hij : i ≠ j)
    (hi : 0 < m i) (hj : 0 < m j) {x : Fin n → E} (hx : Function.Injective x) (c : E) :
    0 < inertia m (fun k ↦ x k - c) := by
  have hne : x i - c ≠ 0 ∨ x j - c ≠ 0 := by
    by_contra h
    push Not at h
    exact hx.ne hij (by rw [sub_eq_zero.1 h.left, sub_eq_zero.1 h.right])
  rw [inertia_def]
  rcases hne with h | h
  · exact sum_pos' (fun k _ ↦ mul_nonneg (hm k) (sq_nonneg _))
      ⟨i, mem_univ i, mul_pos hi (sq_pos_of_pos (norm_pos_iff.2 h))⟩
  · exact sum_pos' (fun k _ ↦ mul_nonneg (hm k) (sq_nonneg _))
      ⟨j, mem_univ j, mul_pos hj (sq_pos_of_pos (norm_pos_iff.2 h))⟩

private theorem exists_sub_ne_zero_of_injective (hn : 2 ≤ n) {x : Fin n → E}
    (hx : Function.Injective x) (c : E) : ∃ j : Fin n, x j - c ≠ 0 := by
  by_contra hall
  push Not at hall
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  exact hx.ne h01 (by rw [sub_eq_zero.1 (hall _), sub_eq_zero.1 (hall _)])

variable {F : Type*} [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Translating every body by a constant vector leaves the Newtonian acceleration unchanged. -/
@[simp]
theorem newtonAccel_add_const (m : Fin n → ℝ) (x : Fin n → E) (a : E) (j : Fin n) :
    newtonAccel m (fun i ↦ x i + a) j = newtonAccel m x j := by
  simp [newtonAccel_def]

/-- Left-translating every body by a constant vector leaves the Newtonian acceleration
unchanged. -/
@[simp]
theorem newtonAccel_const_add (m : Fin n → ℝ) (a : E) (x : Fin n → E) (j : Fin n) :
    newtonAccel m (fun i ↦ a + x i) j = newtonAccel m x j := by
  simp [newtonAccel_def]

/-- Subtracting a constant vector from every body leaves the Newtonian acceleration unchanged. -/
@[simp]
theorem newtonAccel_sub_const (m : Fin n → ℝ) (x : Fin n → E) (a : E) (j : Fin n) :
    newtonAccel m (fun i ↦ x i - a) j = newtonAccel m x j := by
  simp [newtonAccel_def]

/-- Scaling every position by a positive factor `k` scales the Newtonian acceleration by
`(k ^ 2)⁻¹`. -/
theorem newtonAccel_smul_of_pos (m : Fin n → ℝ) (x : Fin n → E) {k : ℝ} (hk : 0 < k) (j : Fin n) :
    newtonAccel m (fun i ↦ k • x i) j = (k ^ 2)⁻¹ • newtonAccel m x j := by
  simp only [newtonAccel_def, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hk.le, mul_pow, smul_smul, smul_smul]
  congr 1
  field_simp [hk.ne']

/-- Newtonian acceleration commutes with every linear isometry. -/
theorem newtonAccel_linearIsometry (L : E →ₗᵢ[ℝ] F) (m : Fin n → ℝ) (x : Fin n → E) (j : Fin n) :
    newtonAccel m (L ∘ x) j = L (newtonAccel m x j) := by
  simp only [newtonAccel_def, Function.comp_apply, map_sum, map_smul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← map_sub, L.norm_map]

/-- In `ℂ`, multiplying every position by `z` multiplies the Newtonian acceleration by
`‖z‖⁻³ • z`. -/
theorem newtonAccel_complex_mul (m : Fin n → ℝ) (x : Fin n → ℂ) (z : ℂ) (j : Fin n) :
    newtonAccel m (fun i ↦ z * x i) j = (‖z‖ ^ 3)⁻¹ • (z * newtonAccel m x j) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [newtonAccel_def]
  have hnzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  simp only [newtonAccel_def, mul_sum, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, norm_mul, mul_pow, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp [hnzC]

private theorem centerMass_add_const {m : Fin n → ℝ} (hM : ∑ i, m i ≠ 0) (x : Fin n → E) (a : E) :
    univ.centerMass m (fun i ↦ x i + a) = univ.centerMass m x + a := by
  simp only [Finset.centerMass, smul_add, sum_add_distrib, ← sum_smul, smul_smul,
    inv_mul_cancel₀ hM, one_smul]

private theorem centerMass_linearIsometry (L : E →ₗᵢ[ℝ] F) (m : Fin n → ℝ) (x : Fin n → E) :
    univ.centerMass m (L ∘ x) = L (univ.centerMass m x) := by
  simp only [Finset.centerMass, Function.comp_apply, map_smul, map_sum]

private theorem inertia_smul (m : Fin n → ℝ) (x : Fin n → E) (k : ℝ) :
    inertia m (fun j ↦ k • x j) = k ^ 2 * inertia m x := by
  simp only [inertia_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

private theorem centerMass_eq_zero_of_newtonAccel_eq {m : Fin n → ℝ} {x : Fin n → E} {lam : ℝ}
    (hlam : lam ≠ 0) (hacc : ∀ j, newtonAccel m x j = -lam • x j) :
    univ.centerMass m x = 0 := by
  have hsum : (-lam) • ∑ j, m j • x j = 0 := by
    rw [smul_sum, ← sum_smul_newtonAccel m x]
    exact sum_congr rfl fun j _ ↦ by rw [hacc j, smul_comm]
  simp [Finset.centerMass, (smul_eq_zero.1 hsum).resolve_left (neg_ne_zero.2 hlam)]

/-- With `n ≥ 2` nonnegative masses and a collision-free configuration, vanishing acceleration on
every body forces every mass to be zero. -/
theorem eq_zero_of_newtonAccel_eq_zero (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ k, 0 ≤ m k)
    {x : Fin n → E} (hx : Function.Injective x) (h0 : newtonAccel m x = 0) (k : Fin n) :
    m k = 0 := by
  by_contra hmk
  have hk : 0 < m k := lt_of_le_of_ne (hm k) (Ne.symm hmk)
  by_cases hother : ∃ j : Fin n, j ≠ k ∧ 0 < m j
  · obtain ⟨j, hjk, hj⟩ := hother
    have hU : 0 < forceFunction m x := forceFunction_pos hm hjk.symm hk hj hx
    have hE := sum_mul_inner_newtonAccel m x
    simp only [h0, Pi.zero_apply, inner_zero_right, mul_zero, sum_const_zero] at hE
    linarith
  · push Not at hother
    have hall : ∀ j : Fin n, j ≠ k → m j = 0 := fun j hj ↦ le_antisymm (hother j hj) (hm j)
    have hcard : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    obtain ⟨j, hjk⟩ := Fintype.exists_ne_of_one_lt_card hcard k
    have hj0 : newtonAccel m x j = 0 := congrFun h0 j
    rw [newtonAccel_def, sum_eq_single k (fun i _ hik ↦ by rw [hall i hik, zero_div, zero_smul])
      (by simp)] at hj0
    have hne : x k - x j ≠ 0 := sub_ne_zero.2 (hx.ne hjk.symm)
    have hcoeff : m k / ‖x k - x j‖ ^ 3 ≠ 0 :=
      (div_pos hk (pow_pos (norm_pos_iff.2 hne) 3)).ne'
    exact absurd (smul_eq_zero.1 hj0) (not_or.2 ⟨hcoeff, hne⟩)

/-! ### Central configurations, similarity, and normalisation -/

/-- A configuration `x` of `n` bodies with masses `m` is a *central configuration* with constant
`lam` when no two bodies coincide and every acceleration satisfies
`newtonAccel m x j = -lam • (x j - Finset.univ.centerMass m x)`. -/
structure IsCentralConfiguration (m : Fin n → ℝ) (x : Fin n → E) (lam : ℝ) : Prop where
  /-- No two bodies occupy the same position. -/
  injective : Function.Injective x
  /-- Every acceleration points toward the centre of mass proportionally to its offset. -/
  newtonAccel_eq : ∀ j, newtonAccel m x j = -lam • (x j - univ.centerMass m x)

namespace IsCentralConfiguration

variable {m : Fin n → ℝ} {x : Fin n → E} {lam : ℝ}

/-- Translating a central configuration preserves centrality when the total mass is nonzero. -/
theorem add_const (hx : IsCentralConfiguration m x lam) (hM : ∑ i, m i ≠ 0) (a : E) :
    IsCentralConfiguration m (fun j ↦ x j + a) lam where
  injective i j h := hx.injective (add_right_cancel h)
  newtonAccel_eq j := by
    rw [newtonAccel_add_const, centerMass_add_const hM, add_sub_add_right_eq_sub,
      hx.newtonAccel_eq j]

/-- Subtracting a constant vector from a central configuration preserves centrality when the total
mass is nonzero. -/
theorem sub_const (hx : IsCentralConfiguration m x lam) (hM : ∑ i, m i ≠ 0) (a : E) :
    IsCentralConfiguration m (fun j ↦ x j - a) lam := by
  simpa only [sub_eq_add_neg] using hx.add_const hM (-a)

/-- Applying a linear isometry preserves central configurations and their constant. -/
theorem linearIsometry (hx : IsCentralConfiguration m x lam) (L : E →ₗᵢ[ℝ] F) :
    IsCentralConfiguration m (L ∘ x) lam where
  injective := L.injective.comp hx.injective
  newtonAccel_eq j := by
    rw [newtonAccel_linearIsometry, hx.newtonAccel_eq j, centerMass_linearIsometry]
    simp

/-- Scaling a central configuration by a positive factor `k` divides the constant by `k ^ 3`. -/
theorem smul (hx : IsCentralConfiguration m x lam) {k : ℝ} (hk : 0 < k) :
    IsCentralConfiguration m (fun j ↦ k • x j) (lam / k ^ 3) where
  injective i j h := hx.injective (smul_right_injective E hk.ne' h)
  newtonAccel_eq j := by
    rw [newtonAccel_smul_of_pos m x hk, hx.newtonAccel_eq j, Finset.centerMass_smul, ← smul_sub,
      smul_smul, smul_smul]
    congr 1
    field_simp [hk.ne']

/-- Central configurations are closed under similarities `j ↦ a + k • L (x j)` (`k > 0`, `L` a
linear isometry) when the total mass is nonzero, with constant `lam / k ^ 3`. -/
theorem similarity (hx : IsCentralConfiguration m x lam) (hM : ∑ i, m i ≠ 0) (a : F)
    (L : E →ₗᵢ[ℝ] F) {k : ℝ} (hk : 0 < k) :
    IsCentralConfiguration m (fun j ↦ a + k • L (x j)) (lam / k ^ 3) := by
  simpa only [add_comm, Function.comp_apply] using ((hx.linearIsometry L).smul hk).add_const hM a

/-- **Euler identity for central configurations:** `lam * I_c = U`, where `I_c` is the moment of
inertia about the centre of mass. Holds for all real masses. -/
theorem mul_inertia_sub (hx : IsCentralConfiguration m x lam) :
    lam * inertia m (fun j ↦ x j - univ.centerMass m x) = forceFunction m x := by
  have hE := sum_mul_inner_sub_newtonAccel m x (univ.centerMass m x)
  have hlhs : ∑ j, m j * ⟪x j - univ.centerMass m x, newtonAccel m x j⟫ =
      -lam * inertia m (fun j ↦ x j - univ.centerMass m x) := by
    rw [inertia_def, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hx.newtonAccel_eq j, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  linarith

/-- With nonnegative masses and two positive masses, the central configuration constant equals
`U / I_c`. -/
theorem lam_eq (hx : IsCentralConfiguration m x lam) (hm : ∀ k, 0 ≤ m k) {i j : Fin n}
    (hij : i ≠ j) (hi : 0 < m i) (hj : 0 < m j) :
    lam = forceFunction m x / inertia m (fun k ↦ x k - univ.centerMass m x) := by
  have hI : inertia m (fun k ↦ x k - univ.centerMass m x) ≠ 0 :=
    (inertia_sub_pos hm hij hi hj hx.injective _).ne'
  rw [eq_div_iff hI, hx.mul_inertia_sub]

/-- With nonnegative masses and two positive masses, the central configuration constant is
strictly positive. -/
theorem lam_pos (hx : IsCentralConfiguration m x lam) (hm : ∀ k, 0 ≤ m k) {i j : Fin n}
    (hij : i ≠ j) (hi : 0 < m i) (hj : 0 < m j) : 0 < lam := by
  rw [hx.lam_eq hm hij hi hj]
  exact div_pos (forceFunction_pos hm hij hi hj hx.injective)
    (inertia_sub_pos hm hij hi hj hx.injective _)

/-- Every central configuration with nonnegative masses and two positive masses is similar (via
translation and positive scaling) to a normalised one with centre of mass `0` and moment of
inertia `1`. -/
theorem exists_normalized (hx : IsCentralConfiguration m x lam) (hm : ∀ k, 0 ≤ m k) {i j : Fin n}
    (hij : i ≠ j) (hi : 0 < m i) (hj : 0 < m j) :
    ∃ k > 0, let y : Fin n → E := fun l ↦ k • (x l - univ.centerMass m x)
      univ.centerMass m y = 0 ∧ inertia m y = 1 ∧ IsCentralConfiguration m y (lam / k ^ 3) := by
  have hM : ∑ l, m l ≠ 0 := (sum_pos' (fun l _ ↦ hm l) ⟨i, mem_univ i, hi⟩).ne'
  set c := univ.centerMass m x
  have hIpos : 0 < inertia m (fun l ↦ x l - c) := inertia_sub_pos hm hij hi hj hx.injective c
  set k := (√(inertia m (fun l ↦ x l - c)))⁻¹
  have hk : 0 < k := inv_pos.2 (Real.sqrt_pos.2 hIpos)
  refine ⟨k, hk, ?_, ?_, (hx.sub_const hM c).smul hk⟩
  · have hsub : (fun l ↦ x l - c) = fun l ↦ x l + (-c) := funext fun l ↦ sub_eq_add_neg _ _
    rw [Finset.centerMass_smul, hsub, centerMass_add_const hM, add_neg_cancel, smul_zero]
  · rw [inertia_smul, inv_pow, Real.sq_sqrt hIpos.le, inv_mul_cancel₀ hIpos.ne']

end IsCentralConfiguration

/-- A similarity `y j = a + k • L (x j)` (`k > 0`, `L` a linear isometry) between two normalised
configurations (centre of mass `0` and moment of inertia `1`, with nonzero total mass) has zero
translation and scale factor `1`. -/
theorem eq_zero_and_one_of_similarity_normalized {m : Fin n → ℝ} (hM : ∑ i, m i ≠ 0)
    {x : Fin n → E} {y : Fin n → F} (hcx : univ.centerMass m x = 0) (hIx : inertia m x = 1)
    (hcy : univ.centerMass m y = 0) (hIy : inertia m y = 1) (a : F) (L : E →ₗᵢ[ℝ] F) {k : ℝ}
    (hk : 0 < k) (hsim : ∀ j, y j = a + k • L (x j)) : a = 0 ∧ k = 1 := by
  have hyeq : y = fun j ↦ k • (L ∘ x) j + a := funext fun j ↦ by rw [hsim j, add_comm]; rfl
  have ha : a = 0 := by
    have hc := hcy
    rw [hyeq, centerMass_add_const hM, Finset.centerMass_smul, centerMass_linearIsometry,
      hcx, map_zero, smul_zero, zero_add] at hc
    exact hc
  refine ⟨ha, ?_⟩
  have hI : inertia m y = k ^ 2 * inertia m x := by
    have hyk : y = fun j ↦ k • (L ∘ x) j := by simpa [ha] using hyeq
    rw [hyk, inertia_smul, inertia_def, inertia_def]
    exact congrArg (k ^ 2 * ·) (sum_congr rfl fun j _ ↦ by simp [L.norm_map])
  rw [hIy, hIx, mul_one] at hI
  nlinarith [sq_nonneg (k - 1)]

/-! ### Homothetic solutions -/

/-- A central configuration scaled about its centre of mass by a positive solution of the
one-dimensional Kepler equation `r'' = -lam / r ^ 2` is a solution of Newton's equations, for
arbitrary real masses. -/
theorem isSolutionOn_homothetic {m : Fin n → ℝ} {x₀ : Fin n → E} {lam : ℝ}
    (hx : IsCentralConfiguration m x₀ lam) {r r' : ℝ → ℝ} {s : Set ℝ}
    (hr : ∀ t ∈ s, 0 < r t) (hr' : ∀ t ∈ s, HasDerivWithinAt r (r' t) s t)
    (hr'' : ∀ t ∈ s, HasDerivWithinAt r' (-lam / r t ^ 2) s t) :
    IsSolutionOn m
      (fun t j ↦ univ.centerMass m x₀ + r t • (x₀ j - univ.centerMass m x₀))
      (fun t j ↦ r' t • (x₀ j - univ.centerMass m x₀)) s where
  injective t ht i j h := by
    have h1 := smul_right_injective E (hr t ht).ne' (add_left_cancel h)
    exact hx.injective (sub_left_injective h1)
  hasDerivWithinAt_pos t ht := hasDerivWithinAt_pi.2 fun j ↦
    ((hr' t ht).smul_const (x₀ j - univ.centerMass m x₀)).const_add (univ.centerMass m x₀)
  hasDerivWithinAt_vel t ht := hasDerivWithinAt_pi.2 fun j ↦ by
    convert (hr'' t ht).smul_const (x₀ j - univ.centerMass m x₀) using 1
    rw [newtonAccel_const_add, newtonAccel_smul_of_pos m _ (hr t ht), newtonAccel_sub_const,
      hx.newtonAccel_eq j, smul_smul]
    congr 1
    ring

/-- Auxiliary extraction of `HasDerivWithinAt r'` along a homothetic solution via a nonzero body. -/
private theorem hasDerivWithinAt_homothetic_vel {m : Fin n → ℝ} {x₀ : Fin n → E}
    {r r' : ℝ → ℝ} {s : Set ℝ}
    (h : IsSolutionOn m (fun t j ↦ r t • x₀ j) (fun t j ↦ r' t • x₀ j) s)
    {j₀ : Fin n} (hj₀ : x₀ j₀ ≠ 0) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt r'
      (⟪x₀ j₀, newtonAccel m (fun k ↦ r t • x₀ k) j₀⟫ / ‖x₀ j₀‖ ^ 2) s t := by
  have hv := hasDerivWithinAt_pi.1 (h.hasDerivWithinAt_vel t ht) j₀
  have hL : HasDerivWithinAt (fun τ ↦ ⟪x₀ j₀, r' τ • x₀ j₀⟫ / ‖x₀ j₀‖ ^ 2)
      (⟪x₀ j₀, newtonAccel m (fun k ↦ r t • x₀ k) j₀⟫ / ‖x₀ j₀‖ ^ 2) s t :=
    ((innerSL ℝ (x₀ j₀)).hasFDerivAt.comp_hasDerivWithinAt t hv).div_const (‖x₀ j₀‖ ^ 2)
  have hfun : (fun τ ↦ ⟪x₀ j₀, r' τ • x₀ j₀⟫ / ‖x₀ j₀‖ ^ 2) = r' := funext fun τ ↦ by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hj₀))]
  rwa [hfun] at hL

/-- Converse for homothetic solutions on any set `s` having a point of unique differentiability:
with `n ≥ 2` nonnegative masses and `r > 0` on `s`, a homothetic solution `r(t) • x₀` forces `x₀`
to be a centred central configuration for some `lam`, with `r'` having derivative `-lam / r ^ 2`
within `s`. -/
theorem exists_isCentralConfiguration_of_homothetic_within (hn : 2 ≤ n) {m : Fin n → ℝ}
    (hm : ∀ j, 0 ≤ m j) {x₀ : Fin n → E} {r r' : ℝ → ℝ} {s : Set ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hdiff : UniqueDiffWithinAt ℝ s t₀) (hr : ∀ t ∈ s, 0 < r t)
    (h : IsSolutionOn m (fun t j ↦ r t • x₀ j) (fun t j ↦ r' t • x₀ j) s) :
    ∃ lam, IsCentralConfiguration m x₀ lam ∧ univ.centerMass m x₀ = 0 ∧
      ∀ t ∈ s, HasDerivWithinAt r' (-lam / r t ^ 2) s t := by
  have hinj : Function.Injective x₀ := fun i j hij ↦ h.injective t₀ ht₀ (by simp only [hij])
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, x₀ j₀ ≠ 0 := by
    simpa only [sub_zero] using exists_sub_ne_zero_of_injective hn hinj 0
  have hr'₀ := hasDerivWithinAt_homothetic_vel h hj₀ ht₀
  set ρ := ⟪x₀ j₀, newtonAccel m (fun k ↦ r t₀ • x₀ k) j₀⟫ / ‖x₀ j₀‖ ^ 2
  set lam := -(r t₀ ^ 2 * ρ)
  have hacc (j : Fin n) : newtonAccel m x₀ j = -lam • x₀ j := by
    have hv₁ := hasDerivWithinAt_pi.1 (h.hasDerivWithinAt_vel t₀ ht₀) j
    have heq := hdiff.eq_deriv s hv₁ (hr'₀.smul_const (x₀ j))
    rw [newtonAccel_smul_of_pos m x₀ (hr t₀ ht₀)] at heq
    have h1 := congrArg (fun v : E ↦ (r t₀ ^ 2) • v) heq
    simp only [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (hr t₀ ht₀).ne'), one_smul] at h1
    simpa [lam] using h1
  have hcm : univ.centerMass m x₀ = 0 := by
    by_cases hlam : lam = 0
    · have hm0 := eq_zero_of_newtonAccel_eq_zero hn hm hinj (funext fun j ↦ by simp [hacc j, hlam])
      simp [Finset.centerMass, hm0]
    · exact centerMass_eq_zero_of_newtonAccel_eq hlam hacc
  refine ⟨lam, ⟨hinj, fun j ↦ by rw [hcm, sub_zero, hacc j]⟩, hcm, fun t ht ↦ ?_⟩
  convert hasDerivWithinAt_homothetic_vel h hj₀ ht using 1
  rw [newtonAccel_smul_of_pos m x₀ (hr t ht), hacc j₀, smul_smul, real_inner_smul_right,
    real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hj₀))]
  ring

/-- Conversely, every homothetic solution `r(t) • x₀` on a nonempty open set `s` with `n ≥ 2`
nonnegative masses and `r > 0` comes from a centred central configuration `x₀`, and `r'` satisfies
`r'' = -lam / r ^ 2` on `s`. -/
theorem exists_isCentralConfiguration_of_homothetic (hn : 2 ≤ n) {m : Fin n → ℝ}
    (hm : ∀ j, 0 ≤ m j) {x₀ : Fin n → E} {r r' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hne : s.Nonempty) (hr : ∀ t ∈ s, 0 < r t)
    (h : IsSolutionOn m (fun t j ↦ r t • x₀ j) (fun t j ↦ r' t • x₀ j) s) :
    ∃ lam, IsCentralConfiguration m x₀ lam ∧ univ.centerMass m x₀ = 0 ∧
      ∀ t ∈ s, HasDerivAt r' (-lam / r t ^ 2) t := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨lam, hcc, hcm, hd⟩ :=
    exists_isCentralConfiguration_of_homothetic_within hn hm ht₀ (hs.uniqueDiffWithinAt ht₀) hr h
  exact ⟨lam, hcc, hcm, fun t ht ↦ (hd t ht).hasDerivAt (hs.mem_nhds ht)⟩

/-! ### Planar homographic solutions -/

/-- In the plane `ℂ`, multiplying a central configuration about its centre of mass by a nonzero
solution of the planar Kepler equation `z'' = -(lam / ‖z‖ ^ 3) • z` yields a solution of Newton's
equations, for arbitrary real masses. -/
theorem isSolutionOn_homographic {m : Fin n → ℝ} {x₀ : Fin n → ℂ} {lam : ℝ}
    (hx : IsCentralConfiguration m x₀ lam) {z z' : ℝ → ℂ} {s : Set ℝ}
    (hz : ∀ t ∈ s, z t ≠ 0) (hz' : ∀ t ∈ s, HasDerivWithinAt z (z' t) s t)
    (hz'' : ∀ t ∈ s, HasDerivWithinAt z' (-(lam / ‖z t‖ ^ 3) • z t) s t) :
    IsSolutionOn m
      (fun t j ↦ univ.centerMass m x₀ + z t * (x₀ j - univ.centerMass m x₀))
      (fun t j ↦ z' t * (x₀ j - univ.centerMass m x₀)) s where
  injective t ht i j h := by
    have h1 := mul_left_cancel₀ (hz t ht) (add_left_cancel h)
    exact hx.injective (sub_left_injective h1)
  hasDerivWithinAt_pos t ht := hasDerivWithinAt_pi.2 fun j ↦
    ((hz' t ht).mul_const (x₀ j - univ.centerMass m x₀)).const_add (univ.centerMass m x₀)
  hasDerivWithinAt_vel t ht := hasDerivWithinAt_pi.2 fun j ↦ by
    convert (hz'' t ht).mul_const (x₀ j - univ.centerMass m x₀) using 1
    rw [newtonAccel_const_add, newtonAccel_complex_mul, newtonAccel_sub_const,
      hx.newtonAccel_eq j, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    push_cast
    ring

/-- Rigid rotation of a planar central configuration with constant `lam > 0` at angular velocity
`√lam` is a relative equilibrium solution on `ℝ` (circular Kepler orbit `z(t) = exp (i √lam t)`). -/
theorem isSolutionOn_relativeEquilibrium {m : Fin n → ℝ} {x₀ : Fin n → ℂ} {lam : ℝ}
    (hx : IsCentralConfiguration m x₀ lam) (hlam : 0 < lam) :
    let ω : ℝ := √lam
    let z : ℝ → ℂ := fun t ↦ Complex.exp ((ω * t : ℝ) * Complex.I)
    IsSolutionOn m
      (fun t j ↦ univ.centerMass m x₀ + z t * (x₀ j - univ.centerMass m x₀))
      (fun t j ↦ ((ω : ℂ) * Complex.I * z t) * (x₀ j - univ.centerMass m x₀)) univ := by
  intro ω z
  have hdz (t : ℝ) : HasDerivAt z ((ω : ℂ) * Complex.I * z t) t := by
    have harg : HasDerivAt (fun τ : ℝ ↦ ((ω * τ : ℝ) : ℂ) * Complex.I)
        ((ω : ℂ) * Complex.I) t := by
      simpa only [Complex.ofReal_mul, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul (ω : ℂ)).mul_const Complex.I
    simpa only [z, Function.comp_def, mul_comm] using
      (Complex.hasDerivAt_exp (((ω * t : ℝ) : ℂ) * Complex.I)).comp t harg
  refine isSolutionOn_homographic hx (fun t _ ↦ Complex.exp_ne_zero _)
    (fun t _ ↦ (hdz t).hasDerivWithinAt) (fun t _ ↦ ?_)
  convert ((hdz t).const_mul ((ω : ℂ) * Complex.I)).hasDerivWithinAt (s := univ) using 1
  rw [Complex.norm_exp_ofReal_mul_I, one_pow, div_one, Complex.real_smul]
  have hωsq : (ω : ℂ) ^ 2 = (lam : ℂ) := by norm_cast; exact Real.sq_sqrt hlam.le
  push_cast
  linear_combination z t * hωsq - (ω : ℂ) ^ 2 * z t * Complex.I_sq

/-! ### Variational characterisation -/

/-- The moment of inertia `x ↦ ∑ j, m j * ‖x j‖ ^ 2` is Fréchet differentiable everywhere. -/
theorem differentiableAt_inertia (m : Fin n → ℝ) (x : Fin n → E) :
    DifferentiableAt ℝ (inertia m) x := by
  have hdef : inertia (E := E) m = fun y : Fin n → E ↦ ∑ j, m j * ‖y j‖ ^ 2 :=
    funext (inertia_def m)
  rw [hdef]
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  have hproj : DifferentiableAt ℝ (fun y : Fin n → E ↦ y j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j).differentiableAt
  exact (hproj.hasFDerivAt.norm_sq.differentiableAt).const_mul (m j)

/-- The Fréchet derivative of the moment of inertia at `x` applied to `h` is
`2 * ∑ j, m j * ⟪x j, h j⟫`. -/
theorem fderiv_inertia_apply (m : Fin n → ℝ) (x h : Fin n → E) :
    fderiv ℝ (inertia m) x h = 2 * ∑ j, m j * ⟪x j, h j⟫ := by
  have hγ : HasDerivAt (fun τ : ℝ ↦ x + τ • h) h 0 := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const h)
  have h1 : HasDerivAt (fun τ : ℝ ↦ inertia m (x + τ • h)) (fderiv ℝ (inertia m) x h) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by simpa using (differentiableAt_inertia m x).hasFDerivAt) hγ
  have h2 : HasDerivAt (fun τ : ℝ ↦ inertia m (x + τ • h)) (2 * ∑ j, m j * ⟪x j, h j⟫) 0 := by
    simpa using hasDerivWithinAt_univ.1 (hasDerivWithinAt_inertia m hγ.hasDerivWithinAt)
  exact HasDerivAt.unique h1 h2

/-- The explicit Fréchet derivative of the moment of inertia at `x`. -/
theorem hasFDerivAt_inertia (m : Fin n → ℝ) (x : Fin n → E) :
    HasFDerivAt (inertia m)
      (∑ j, (2 * m j) • (innerSL ℝ (x j)).comp (ContinuousLinearMap.proj j)) x := by
  convert (differentiableAt_inertia m x).hasFDerivAt using 1
  ext h
  simp [fderiv_inertia_apply, mul_sum, mul_assoc]

/-- Away from collisions, the force function `U` is Fréchet differentiable. -/
theorem differentiableAt_forceFunction (m : Fin n → ℝ) {x : Fin n → E}
    (hx : Function.Injective x) : DifferentiableAt ℝ (forceFunction m) x := by
  have hdef : forceFunction (E := E) m =
      fun y : Fin n → E ↦ ∑ i, ∑ j ∈ Ioi i, m i * m j / ‖y i - y j‖ :=
    funext (forceFunction_def m)
  rw [hdef]
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j hj ↦ ?_
  have hne : x i - x j ≠ 0 := sub_ne_zero.2 (hx.ne (mem_Ioi.1 hj).ne)
  have hdiff : DifferentiableAt ℝ (fun y : Fin n → E ↦ y i - y j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i).differentiableAt.fun_sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j).differentiableAt
  simpa only [div_eq_mul_inv] using
    ((hdiff.norm ℝ hne).fun_inv (norm_ne_zero_iff.2 hne)).const_mul (m i * m j)

/-- Away from collisions, the Fréchet derivative of the force function `U` at `x` applied to `h`
is `∑ j, m j * ⟪newtonAccel m x j, h j⟫`. -/
theorem fderiv_forceFunction_apply (m : Fin n → ℝ) {x : Fin n → E}
    (hx : Function.Injective x) (h : Fin n → E) :
    fderiv ℝ (forceFunction m) x h = ∑ j, m j * ⟪newtonAccel m x j, h j⟫ := by
  have hγ : HasDerivAt (fun τ : ℝ ↦ x + τ • h) h 0 := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const h)
  have h1 : HasDerivAt (fun τ : ℝ ↦ forceFunction m (x + τ • h))
      (fderiv ℝ (forceFunction m) x h) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by simpa using (differentiableAt_forceFunction m hx).hasFDerivAt)
      hγ
  have h2 : HasDerivAt (fun τ : ℝ ↦ forceFunction m (x + τ • h))
      (∑ j, m j * ⟪h j, newtonAccel m x j⟫) 0 := by
    simpa using hasDerivWithinAt_univ.1
      (hasDerivWithinAt_forceFunction m hγ.hasDerivWithinAt (by simpa using hx))
  rw [HasDerivAt.unique h1 h2]
  exact sum_congr rfl fun j _ ↦ by rw [real_inner_comm]

/-- The explicit Fréchet derivative of the force function at a collision-free configuration `x`. -/
theorem hasFDerivAt_forceFunction (m : Fin n → ℝ) {x : Fin n → E}
    (hx : Function.Injective x) :
    HasFDerivAt (forceFunction m)
      (∑ j, m j • (innerSL ℝ (newtonAccel m x j)).comp (ContinuousLinearMap.proj j)) x := by
  convert (differentiableAt_forceFunction m hx).hasFDerivAt using 1
  ext h
  simp [fderiv_forceFunction_apply m hx]

/-- Lagrange-multiplier identity for a critical point of `U` on a level set `{I = const}` with
nonzero moment of inertia `I(x)`. -/
private theorem sum_mul_inner_add_smul_eq_zero_of_isCritical {m : Fin n → ℝ}
    {x : Fin n → E} (hx : Function.Injective x) (hI : inertia m x ≠ 0)
    (hcrit : ∀ h : Fin n → E,
      fderiv ℝ (inertia m) x h = 0 → fderiv ℝ (forceFunction m) x h = 0) (h : Fin n → E) :
    ∑ j, m j * ⟪newtonAccel m x j + (forceFunction m x / inertia m x) • x j, h j⟫ = 0 := by
  set α := (∑ j, m j * ⟪x j, h j⟫) / inertia m x
  have hker : fderiv ℝ (inertia m) x (h - α • x) = 0 := by
    rw [fderiv_inertia_apply]
    have hsub : ∑ j, m j * ⟪x j, (h - α • x) j⟫ = (∑ j, m j * ⟪x j, h j⟫) - α * inertia m x := by
      rw [inertia_def, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]; ring
    rw [hsub, div_mul_cancel₀ _ hI, sub_self, mul_zero]
  have hU0 := hcrit (h - α • x) hker
  rw [fderiv_forceFunction_apply m hx] at hU0
  have hE : ∑ j, m j * (α * ⟪newtonAccel m x j, x j⟫) = -(α * forceFunction m x) := by
    have : ∑ j, m j * (α * ⟪newtonAccel m x j, x j⟫) = α * ∑ j, m j * ⟪x j, newtonAccel m x j⟫ := by
      rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [real_inner_comm]; ring
    rw [this, sum_mul_inner_newtonAccel]; ring
  have hsplit : ∑ j, m j * ⟪newtonAccel m x j, (h - α • x) j⟫ =
      (∑ j, m j * ⟪newtonAccel m x j, h j⟫) + α * forceFunction m x := by
    rw [← sub_neg_eq_add, ← hE, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_right, real_inner_smul_right]; ring
  have hlhs : ∑ j, m j * ⟪newtonAccel m x j + (forceFunction m x / inertia m x) • x j, h j⟫ =
      (∑ j, m j * ⟪newtonAccel m x j, h j⟫) +
        (forceFunction m x / inertia m x) * ∑ j, m j * ⟪x j, h j⟫ := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [inner_add_left, real_inner_smul_left]; ring
  have hprod : forceFunction m x / inertia m x * ∑ j, m j * ⟪x j, h j⟫ = α * forceFunction m x := by
    simp only [α]; ring
  linarith

/-- **Variational characterisation of central configurations.** For `n ≥ 2` positive masses and a
collision-free configuration `x`, the derivative of `U` vanishes on the kernel of the derivative
of `I` at `x` (that is, `x` is a critical point of `U` on the ellipsoid of constant moment of
inertia) if and only if `x` has centre of mass `0` and is a central configuration. -/
theorem isCritical_iff_isCentralConfiguration (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    {x : Fin n → E} (hx : Function.Injective x) :
    (∀ h : Fin n → E, fderiv ℝ (inertia m) x h = 0 → fderiv ℝ (forceFunction m) x h = 0) ↔
      univ.centerMass m x = 0 ∧ ∃ lam, IsCentralConfiguration m x lam := by
  constructor
  · intro hcrit
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hm0 : ∀ k, 0 ≤ m k := fun k ↦ (hm k).le
    have hIpos : 0 < inertia m x := by
      simpa only [sub_zero] using inertia_sub_pos hm0 h01 (hm _) (hm _) hx 0
    have hlam_pos : 0 < forceFunction m x / inertia m x :=
      div_pos (forceFunction_pos hm0 h01 (hm _) (hm _) hx) hIpos
    set lam := forceFunction m x / inertia m x
    have hacc (j : Fin n) : newtonAccel m x j = -lam • x j := by
      classical
      have hsingle := sum_mul_inner_add_smul_eq_zero_of_isCritical hx hIpos.ne' hcrit
        (Pi.single j (newtonAccel m x j + lam • x j))
      rw [sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (by simp),
        Pi.single_eq_same, real_inner_self_eq_norm_sq] at hsingle
      have hn0 : ‖newtonAccel m x j + lam • x j‖ = 0 :=
        sq_eq_zero_iff.1 ((mul_eq_zero.1 hsingle).resolve_left (hm j).ne')
      rw [norm_eq_zero, add_eq_zero_iff_eq_neg] at hn0
      simpa [neg_smul] using hn0
    have hcm := centerMass_eq_zero_of_newtonAccel_eq hlam_pos.ne' hacc
    exact ⟨hcm, lam, ⟨hx, fun j ↦ by rw [hcm, sub_zero, hacc j]⟩⟩
  · rintro ⟨hcm, lam, hcc⟩ h hI
    rw [fderiv_inertia_apply] at hI
    rw [fderiv_forceFunction_apply m hx]
    have hsum0 : ∑ j, m j * ⟪x j, h j⟫ = 0 := (mul_eq_zero.1 hI).resolve_left two_ne_zero
    calc ∑ j, m j * ⟪newtonAccel m x j, h j⟫
        = -lam * ∑ j, m j * ⟪x j, h j⟫ := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [hcc.newtonAccel_eq j, hcm, sub_zero, real_inner_smul_left]
          ring
      _ = 0 := by rw [hsum0, mul_zero]

/-- **Variational characterisation on `{I = 1}`.** For `n ≥ 2` positive masses and a
collision-free configuration `x`, `x` is a critical point of `U` on the unit ellipsoid `{I = 1}`
if and only if `x` is a normalised central configuration (`I(x) = 1`, centre of mass `0`, and
central). -/
theorem isCritical_unitInertia_iff_isCentralConfiguration (hn : 2 ≤ n) {m : Fin n → ℝ}
    (hm : ∀ j, 0 < m j) {x : Fin n → E} (hx : Function.Injective x) :
    (inertia m x = 1 ∧
      ∀ h : Fin n → E, fderiv ℝ (inertia m) x h = 0 → fderiv ℝ (forceFunction m) x h = 0) ↔
      inertia m x = 1 ∧ univ.centerMass m x = 0 ∧ ∃ lam, IsCentralConfiguration m x lam :=
  and_congr_right fun _ ↦ isCritical_iff_isCentralConfiguration hn hm hx

/-! ### The regular simplex theorem -/

/-- Expanding `newtonAccel m x j + lam • (x j - c)` as a linear combination of the displacement
vectors `x i - x j`, when the total mass `M = ∑ k, m k` is nonzero. -/
theorem newtonAccel_add_smul_sub_centerMass {m : Fin n → ℝ} (hM : ∑ k, m k ≠ 0) (x : Fin n → E)
    (lam : ℝ) (j : Fin n) :
    newtonAccel m x j + lam • (x j - univ.centerMass m x) =
      ∑ i, (m i * (1 / ‖x i - x j‖ ^ 3 - lam / ∑ k, m k)) • (x i - x j) := by
  have hsub : x j - univ.centerMass m x = -((∑ k, m k)⁻¹ • ∑ i, m i • (x i - x j)) := by
    simp only [Finset.centerMass, smul_sub, sum_sub_distrib, ← sum_smul, smul_smul,
      inv_mul_cancel₀ hM, one_smul, neg_sub]
  rw [newtonAccel_def, hsub, smul_neg, smul_smul, smul_sum, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, ← sub_smul]
  congr 1
  ring

/-- Any equidistant configuration with nonzero total mass is a central configuration with constant
`(∑ k, m k) / a ^ 3` (no positivity or affine-independence hypothesis is needed). -/
theorem isCentralConfiguration_of_dist_eq {m : Fin n → ℝ} (hM : ∑ k, m k ≠ 0) {x : Fin n → E}
    {a : ℝ} (ha : 0 < a) (hdist : ∀ i j, i ≠ j → ‖x i - x j‖ = a) :
    IsCentralConfiguration m x ((∑ k, m k) / a ^ 3) where
  injective i j hij := by
    by_contra hne
    have := hdist i j hne
    rw [hij, sub_self, norm_zero] at this
    linarith
  newtonAccel_eq j := by
    rw [neg_smul, ← add_eq_zero_iff_eq_neg, newtonAccel_add_smul_sub_centerMass hM]
    refine sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [hdist i j hij, div_div_cancel_left₀ hM, one_div, sub_self, mul_zero, zero_smul]

/-- For an equidistant central configuration of `n ≥ 2` bodies with nonzero total mass, the constant
is uniquely `(∑ k, m k) / a ^ 3`. -/
theorem IsCentralConfiguration.eq_sum_div_pow_three_of_dist_eq (hn : 2 ≤ n) {m : Fin n → ℝ}
    (hM : ∑ k, m k ≠ 0) {x : Fin n → E} {lam a : ℝ} (hx : IsCentralConfiguration m x lam)
    (ha : 0 < a) (hdist : ∀ i j, i ≠ j → ‖x i - x j‖ = a) :
    lam = (∑ k, m k) / a ^ 3 := by
  have hcc := isCentralConfiguration_of_dist_eq hM ha hdist
  obtain ⟨j, hj⟩ := exists_sub_ne_zero_of_injective hn hx.injective (univ.centerMass m x)
  have heq := (hx.newtonAccel_eq j).symm.trans (hcc.newtonAccel_eq j)
  have hsub : (-lam + (∑ k, m k) / a ^ 3) • (x j - univ.centerMass m x) = 0 := by
    rw [add_smul, heq, neg_smul, neg_add_cancel]
  linarith [(smul_eq_zero.1 hsub).resolve_right hj]

/-- In an affinely independent central configuration with nonzero total mass, each off-diagonal
coefficient `m i * (1 / ‖x i - x j‖ ^ 3 - lam / M)` vanishes. -/
private theorem mul_inv_norm_cube_sub_eq_zero {m : Fin n → ℝ} (hM : ∑ k, m k ≠ 0)
    {x : Fin n → E} (hx : AffineIndependent ℝ x) {lam : ℝ}
    (hcc : IsCentralConfiguration m x lam) {i j : Fin n} (hij : i ≠ j) :
    m i * (1 / ‖x i - x j‖ ^ 3 - lam / ∑ k, m k) = 0 := by
  set M := ∑ l, m l
  set c : Fin n → E := fun k ↦ (m k * (1 / ‖x k - x j‖ ^ 3 - lam / M)) • (x k - x j)
  have h0 : ∑ k, c k = 0 := by
    rw [← newtonAccel_add_smul_sub_centerMass hM, hcc.newtonAccel_eq j, neg_smul, neg_add_cancel]
  have hsum : ∑ k : {k : Fin n // k ≠ j},
      (m k.val * (1 / ‖x k.val - x j‖ ^ 3 - lam / M)) • (x k.val - x j) = 0 := by
    rw [← h0, ← sum_erase_add univ c (mem_univ j)]
    have hcj : c j = 0 := by simp [c]
    rw [hcj, add_zero]
    exact (sum_subtype (univ.erase j) (fun k ↦ by simp) c).symm
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ x j).1 hx
  exact linearIndependent_iff'.1 hli univ
    (fun k ↦ m k.val * (1 / ‖x k.val - x j‖ ^ 3 - lam / M)) hsum ⟨i, hij⟩ (mem_univ _)

/-- **Regular simplex theorem (general mass condition).** For an affinely independent configuration
with nonzero total mass and at most one massless body (`i ≠ j → m i ≠ 0 ∨ m j ≠ 0`), `x` is
central if and only if all mutual distances are equal. -/
theorem isCentralConfiguration_iff_dist_eq_of_sum_ne_zero {m : Fin n → ℝ} (hM : ∑ k, m k ≠ 0)
    (hm : ∀ i j, i ≠ j → m i ≠ 0 ∨ m j ≠ 0) {x : Fin n → E} (hx : AffineIndependent ℝ x) :
    (∃ lam, IsCentralConfiguration m x lam) ↔ ∃ a > 0, ∀ i j, i ≠ j → ‖x i - x j‖ = a := by
  constructor
  · rintro ⟨lam, hcc⟩
    by_cases hn : 2 ≤ n
    · have hinv (i j : Fin n) (hij : i ≠ j) : 1 / ‖x i - x j‖ ^ 3 = lam / ∑ k, m k := by
        rcases hm i j hij with hi | hj
        · exact sub_eq_zero.1
            ((mul_eq_zero.1 (mul_inv_norm_cube_sub_eq_zero hM hx hcc hij)).resolve_left hi)
        · rw [norm_sub_rev]
          exact sub_eq_zero.1
            ((mul_eq_zero.1 (mul_inv_norm_cube_sub_eq_zero hM hx hcc hij.symm)).resolve_left hj)
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      set a := ‖x ⟨0, by omega⟩ - x ⟨1, by omega⟩‖
      have ha : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 (hcc.injective.ne h01))
      refine ⟨a, ha, fun i j hij ↦ ?_⟩
      have hcub : ‖x i - x j‖ ^ 3 = a ^ 3 := by
        have h1 : 1 / ‖x i - x j‖ ^ 3 = 1 / a ^ 3 := (hinv i j hij).trans (hinv _ _ h01).symm
        have hd : 0 < ‖x i - x j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hcc.injective.ne hij))
        field_simp [hd.ne', ha.ne'] at h1
        linarith
      exact (pow_left_inj₀ (norm_nonneg _) ha.le (by norm_num)).1 hcub
    · refine ⟨1, one_pos, fun i j hij ↦ absurd ?_ hij⟩
      omega
  · rintro ⟨a, ha, hdist⟩
    exact ⟨(∑ k, m k) / a ^ 3, isCentralConfiguration_of_dist_eq hM ha hdist⟩

/-- **The regular simplex theorem.** An affinely independent configuration of bodies with positive
masses is a central configuration if and only if all mutual distances are equal. -/
theorem isCentralConfiguration_iff_dist_eq {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    {x : Fin n → E} (hx : AffineIndependent ℝ x) :
    (∃ lam, IsCentralConfiguration m x lam) ↔ ∃ a > 0, ∀ i j, i ≠ j → ‖x i - x j‖ = a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ ⟨1, one_pos, fun i ↦ Fin.elim0 i⟩,
      fun _ ↦ ⟨0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hM : ∑ k, m k ≠ 0 := (sum_pos (fun k _ ↦ hm k) univ_nonempty).ne'
    exact isCentralConfiguration_iff_dist_eq_of_sum_ne_zero hM (fun i _ _ ↦ Or.inl (hm i).ne') hx

/-! ### Concrete checks and sharpness counterexamples -/

/-- Two bodies of masses `2` and `5` at distance `5` form a central configuration with constant
`7 / 125`. -/
example : IsCentralConfiguration (![2, 5] : Fin 2 → ℝ) (![0, 5] : Fin 2 → ℝ) (7 / 125) := by
  have hM : ∑ k : Fin 2, (![2, 5] : Fin 2 → ℝ) k ≠ 0 := by norm_num [Fin.sum_univ_two]
  convert isCentralConfiguration_of_dist_eq hM (x := (![0, 5] : Fin 2 → ℝ)) (a := 5) (by norm_num)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) using 1
  norm_num [Fin.sum_univ_two]

/-- Masses `1, 2, 3` at the vertices of an equilateral triangle of side `2` in `ℂ` form a central
configuration with constant `3 / 4 = M / a ^ 3`. -/
example : IsCentralConfiguration (![1, 2, 3] : Fin 3 → ℝ)
    (![0, 2, 1 + (√3 : ℝ) * Complex.I] : Fin 3 → ℂ) (3 / 4) := by
  set x : Fin 3 → ℂ := ![0, 2, 1 + (√3 : ℝ) * Complex.I]
  have hM : ∑ k : Fin 3, (![1, 2, 3] : Fin 3 → ℝ) k ≠ 0 := by norm_num [Fin.sum_univ_three]
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpm (s : ℝ) (hs : s * s = 3) : ‖(1 : ℂ) + s * Complex.I‖ = 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num [hs, h4]
  have hdist : ∀ i j : Fin 3, i ≠ j → ‖x i - x j‖ = 2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> dsimp [x]
    · norm_num
    · rw [zero_sub, norm_neg, hpm (√3) (Real.mul_self_sqrt (by norm_num))]
    · norm_num
    · rw [show (2 : ℂ) - (1 + (√3 : ℝ) * Complex.I) = 1 + ((-√3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, hpm (-√3) (by rw [neg_mul_neg, Real.mul_self_sqrt (by norm_num)])]
    · rw [sub_zero, hpm (√3) (Real.mul_self_sqrt (by norm_num))]
    · rw [show (1 : ℂ) + (√3 : ℝ) * Complex.I - 2 = -(1 + ((-√3 : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, norm_neg,
        hpm (-√3) (by rw [neg_mul_neg, Real.mul_self_sqrt (by norm_num)])]
  convert isCentralConfiguration_of_dist_eq hM (a := 2) (by norm_num) hdist using 1
  norm_num [Fin.sum_univ_three]

/-- Three equal masses at `-2, 0, 2` on `ℝ` form a central configuration with constant `5 / 32`,
which is not equidistant (sharpness of `AffineIndependent` in the regular simplex theorem). -/
example : IsCentralConfiguration (![1, 1, 1] : Fin 3 → ℝ) (![-2, 0, 2] : Fin 3 → ℝ) (5 / 32) ∧
    ¬ ∃ a > 0, ∀ i j : Fin 3, i ≠ j →
      ‖(![-2, 0, 2] : Fin 3 → ℝ) i - (![-2, 0, 2] : Fin 3 → ℝ) j‖ = a := by
  refine ⟨⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij,
    fun j ↦ ?_⟩, fun ⟨a, _, ha⟩ ↦ ?_⟩
  · have hcm : univ.centerMass (![1, 1, 1] : Fin 3 → ℝ) (![-2, 0, 2] : Fin 3 → ℝ) = 0 := by
      simp [Finset.centerMass, Fin.sum_univ_three]
    rw [hcm, sub_zero, newtonAccel_def, Fin.sum_univ_three]; fin_cases j <;> norm_num
  · have h01 := ha 0 1 (by decide); have h02 := ha 0 2 (by decide)
    norm_num at h01 h02; linarith

/-- Sharpness of nonnegative masses in `exists_isCentralConfiguration_of_homothetic`: masses
`1, -1/4, 1` at `0, 1, 2` feel zero acceleration, so `r(t) = 1 + t`, `r'(t) = 1` gives a
homothetic solution on `(-1, ∞)` with `r > 0`, yet the centre of mass is `1 ≠ 0`. -/
example :
    let m : Fin 3 → ℝ := ![1, -1 / 4, 1]
    let x₀ : Fin 3 → ℝ := ![0, 1, 2]
    IsSolutionOn m (fun t j ↦ (1 + t) • x₀ j) (fun _ j ↦ (1 : ℝ) • x₀ j) (Ioi (-1)) ∧
      univ.centerMass m x₀ ≠ 0 := by
  intro m x₀
  have h0 : ∀ j : Fin 3, newtonAccel m x₀ j = 0 := fun j ↦ by
    rw [newtonAccel_def, Fin.sum_univ_three]; fin_cases j <;> norm_num [m, x₀]
  refine ⟨⟨fun t ht i j hij ↦ ?_, fun t _ ↦ hasDerivWithinAt_pi.2 fun j ↦
    (HasDerivAt.smul_const ((hasDerivAt_id' t).const_add 1) (x₀ j)).hasDerivWithinAt,
    fun t ht ↦ ?_⟩, by simp only [Finset.centerMass, Fin.sum_univ_three, m, x₀]; norm_num⟩
  · have h1 := smul_right_injective ℝ (by linarith [mem_Ioi.1 ht] : 0 < 1 + t).ne' hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [x₀] at h1
  · convert hasDerivWithinAt_const t (Ioi (-1)) (fun j ↦ (1 : ℝ) • x₀ j) using 1
    ext j
    rw [newtonAccel_smul_of_pos m x₀ (by linarith [mem_Ioi.1 ht]), h0 j, smul_zero, Pi.zero_apply]

/-- Sharpness of `2 ≤ n` in `isCritical_iff_isCentralConfiguration`: one unit mass at `1 ∈ ℝ` has
`inertia = 1` and is critical (`U = 0`), yet its centre of mass is `1 ≠ 0`. -/
example :
    let m : Fin 1 → ℝ := ![1]
    let x : Fin 1 → ℝ := ![1]
    inertia m x = 1 ∧
      (∀ h : Fin 1 → ℝ, fderiv ℝ (inertia m) x h = 0 → fderiv ℝ (forceFunction m) x h = 0) ∧
      univ.centerMass m x ≠ 0 := by
  intro m x
  refine ⟨by simp [inertia_def, m, x], fun h _ ↦ ?_, by simp [Finset.centerMass, m, x]⟩
  rw [fderiv_forceFunction_apply m (Function.injective_of_subsingleton x)]
  simp [newtonAccel_def]

/-- Sharpness of positive masses in `isCritical_iff_isCentralConfiguration`: masses `1, 1, 0` at
`-1, 1, 5` in `ℝ` have centre of mass `0` and are critical (`dI = 0 → dU = 0`), yet are not
central. -/
example :
    let m : Fin 3 → ℝ := ![1, 1, 0]
    let x : Fin 3 → ℝ := ![-1, 1, 5]
    univ.centerMass m x = 0 ∧
      (∀ h : Fin 3 → ℝ, fderiv ℝ (inertia m) x h = 0 → fderiv ℝ (forceFunction m) x h = 0) ∧
      ¬ ∃ lam, IsCentralConfiguration m x lam := by
  intro m x
  have hinj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [x] at hij
  have hcm : univ.centerMass m x = 0 := by simp [Finset.centerMass, Fin.sum_univ_three, m, x]
  refine ⟨hcm, fun h hI ↦ ?_, ?_⟩
  · rw [fderiv_inertia_apply] at hI; rw [fderiv_forceFunction_apply m hinj]
    simp only [Fin.sum_univ_three, newtonAccel_def, m, x] at hI ⊢; norm_num at hI ⊢; linarith
  · rintro ⟨lam, hcc⟩
    have h0 := hcc.newtonAccel_eq 0; have h2 := hcc.newtonAccel_eq 2
    rw [hcm, sub_zero, newtonAccel_def, Fin.sum_univ_three] at h0 h2
    simp only [m, x] at h0 h2; norm_num at h0 h2; linarith

/-- Sharpness of nonzero total mass in `isCentralConfiguration_iff_dist_eq_of_sum_ne_zero`: masses
`1, -1` at `0, 1` in `ℝ` are affinely independent and equidistant, yet not central. -/
example :
    let m : Fin 2 → ℝ := ![1, -1]
    let x : Fin 2 → ℝ := ![0, 1]
    AffineIndependent ℝ x ∧ (∃ a > 0, ∀ i j : Fin 2, i ≠ j → ‖x i - x j‖ = a) ∧
      ¬ ∃ lam, IsCentralConfiguration m x lam := by
  intro m x
  refine ⟨?_, ⟨1, one_pos, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]⟩, ?_⟩
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ x 0, Fintype.linearIndependent_iff]
    intro g hsum ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · have h1 : g ⟨1, by decide⟩ • (x 1 - x 0) = 0 := by
        rw [← hsum, sum_eq_single ⟨1, by decide⟩
          (fun ⟨k, hk⟩ _ hne ↦ match k, hk, hne with
            | 0, hk, _ => absurd rfl hk
            | 1, _, hne => absurd rfl hne) (by simp)]
        rfl
      simpa [x] using h1
  · rintro ⟨lam, hcc⟩
    have h0 := hcc.newtonAccel_eq 0
    have hcm : univ.centerMass m x = 0 := by simp [Finset.centerMass, Fin.sum_univ_two, m]
    rw [hcm, sub_zero, newtonAccel_def, Fin.sum_univ_two] at h0
    simp only [m, x] at h0; norm_num at h0

/-- Sharpness of at-most-one-massless-body in `isCentralConfiguration_iff_dist_eq_of_sum_ne_zero`:
masses `1, 0, 0` at `0, 1, I` in `ℂ` are affinely independent and central with `lam = 1`, yet not
equidistant (`‖1 - I‖ = √2 ≠ 1`). -/
example :
    let m : Fin 3 → ℝ := ![1, 0, 0]
    let x : Fin 3 → ℂ := ![0, 1, Complex.I]
    AffineIndependent ℝ x ∧ IsCentralConfiguration m x 1 ∧
      ¬ ∃ a > 0, ∀ i j : Fin 3, i ≠ j → ‖x i - x j‖ = a := by
  intro m x
  have hcm : univ.centerMass m x = 0 := by simp [Finset.centerMass, Fin.sum_univ_three, m, x]
  refine ⟨?_, ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x, Complex.ext_iff],
    fun j ↦ by
      rw [hcm, sub_zero, newtonAccel_def, Fin.sum_univ_three]
      fin_cases j <;> simp [m, x]⟩, ?_⟩
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ x 0, Fintype.linearIndependent_iff]
    intro g hsum ⟨i, hi⟩
    have h1 : ∀ k : {k : Fin 3 // k ≠ 0}, k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ :=
      fun ⟨k, hk⟩ ↦ match k, hk with | 0, hk => absurd rfl hk | 1, _ => .inl rfl | 2, _ => .inr rfl
    have hre := congrArg Complex.re hsum; have him := congrArg Complex.im hsum
    simp only [Complex.re_sum, Complex.im_sum, Complex.zero_re, Complex.zero_im] at hre him
    fin_cases i
    · exact absurd rfl hi
    · rw [sum_eq_single ⟨1, by decide⟩ (fun k _ hne ↦
        (h1 k).elim (fun h ↦ absurd h hne) (fun h ↦ by simp [h, x])) (by simp)] at hre
      simpa [x] using hre
    · rw [sum_eq_single ⟨2, by decide⟩ (fun k _ hne ↦
        (h1 k).elim (fun h ↦ by simp [h, x]) (fun h ↦ absurd h hne)) (by simp)] at him
      simpa [x] using him
  · rintro ⟨a, _, ha⟩
    have h01 := ha 0 1 (by decide); have h12 := ha 1 2 (by decide)
    simp only [x, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      zero_sub, norm_neg, norm_one] at h01 h12
    have hsq := congrArg (· ^ 2) (h12.trans h01.symm)
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq; norm_num at hsq

end TauCeti.NBody
