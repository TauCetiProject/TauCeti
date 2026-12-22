/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.HighestWeightSystem.Basic

import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.LinearCombination

/-!
# Changing the signs of a highest-weight system

Let the `αᵢ` be linearly independent, `σᵢ` signs, and `pᵢ : Q → ℤ` additive with `pᵢ(αᵢ) = 2` and
`σᵢ^(pᵢ(αⱼ)) = σⱼ^(pⱼ(αᵢ))`. If the coefficients of the commutation relations of a highest-weight
system are `σᵢ^(t (pᵢ(μ) + a - b - t)) c'`, one can change the signs of the operators `Eᵢ^(a)` and
`Fᵢ^(b)`, separately on each graded piece, so that the coefficients become `c'`.

This compares highest-weight modules over quantized enveloping algebras at two parameters that
differ by a sign: the coefficient `[m choose t]` at `v = ±1` is `(±1)^(t (m - t))` times the integer
binomial coefficient.

## Main results

* `TauCeti.exists_signs_mul_eq_zpow`: the signs.
* `TauCeti.IsHighestWeightSystem.exists_signTwist`: the change of signs.
-/

public section

open Finset DirectSum

namespace TauCeti

variable {ι Q k M : Type*} [AddCommGroup Q] [Field k] [AddCommGroup M] [Module k M]

/-! ### The signs -/

section Signs

variable {α : ι → Q}

/-- For a linear order on `ι`, the sign `σᵢ^(pᵢ(αⱼ))` if `i < j`, and `1` otherwise. -/
private def orderSign [LinearOrder ι] (α : ι → Q) (σ : ι → kˣ) (p : ι → Q →+ ℤ) (i j : ι) : kˣ :=
  if i < j then σ i ^ p i (α j) else 1

private theorem orderSign_mul_orderSign [LinearOrder ι] {σ : ι → kˣ} (hσ : ∀ i, σ i ^ 2 = 1)
    {p : ι → Q →+ ℤ} (hp : ∀ i, p i (α i) = 2)
    (hsymm : ∀ i j, σ i ^ p i (α j) = σ j ^ p j (α i)) (i j : ι) :
    orderSign α σ p i j * orderSign α σ p j i = σ i ^ p i (α j) := by
  obtain h | rfl | h := lt_trichotomy i j
  · simp [orderSign, h, h.le]
  · simp only [hp, orderSign, lt_irrefl, ite_false, one_mul]
    exact_mod_cast (hσ i).symm
  · simp [orderSign, h, h.le, hsymm i j]

private theorem zpow_sq_eq_one {H : Type*} [CommGroup H] {x : H} (hx : x ^ 2 = 1) (z : ℤ) :
    (x ^ z) ^ 2 = 1 := by
  rw [← zpow_natCast, zpow_comm, zpow_natCast, hx, one_zpow]

private theorem orderSign_sq [LinearOrder ι] {σ : ι → kˣ} (hσ : ∀ i, σ i ^ 2 = 1)
    {p : ι → Q →+ ℤ} (i j : ι) : orderSign α σ p i j ^ 2 = 1 := by
  unfold orderSign
  split_ifs
  · exact zpow_sq_eq_one (hσ i) _
  · exact one_pow 2

private theorem prod_zpow_sq {H : Type*} [CommGroup H] {f : ι → H} (hf : ∀ j, f j ^ 2 = 1)
    (n : ι →₀ ℤ) : (n.prod fun j z => f j ^ z) ^ 2 = 1 := by
  rw [Finsupp.prod, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun j _ => zpow_sq_eq_one (hf j) _

/-- Let the `αᵢ` be linearly independent, `σᵢ² = 1`, `pᵢ(αᵢ) = 2` and `σᵢ^(pᵢ(αⱼ)) = σⱼ^(pⱼ(αᵢ))`.
There are sign-valued functions `eᵢ`, `hᵢ` on `Q` with product `σᵢ^(pᵢ - 1)` and signs `θᵢⱼ`,
`θᵢᵢ = 1`, such that `eᵢ` changes by `θᵢⱼ` and `hᵢ` by `θⱼᵢ` in the direction `αⱼ`. -/
theorem exists_signs_mul_eq_zpow (hα : LinearIndependent ℤ α) {σ : ι → kˣ} (hσ : ∀ i, σ i ^ 2 = 1)
    {p : ι → Q →+ ℤ} (hp : ∀ i, p i (α i) = 2)
    (hsymm : ∀ i j, σ i ^ p i (α j) = σ j ^ p j (α i)) :
    ∃ (e h : ι → Q → kˣ) (θ : ι → ι → kˣ), (∀ i, θ i i = 1) ∧ (∀ i j, θ i j ^ 2 = 1) ∧
      (∀ i j μ (z : ℤ), e i (μ + z • α j) = e i μ * θ i j ^ z) ∧
      (∀ i j μ (z : ℤ), h i (μ + z • α j) = h i μ * θ j i ^ z) ∧
      (∀ i μ, e i μ * h i μ = σ i ^ (p i μ - 1)) ∧ ∀ i μ, e i μ ^ 2 = 1 ∧ h i μ ^ 2 = 1 := by
  classical
  obtain ⟨_, -⟩ := exists_wellFoundedLT (α := ι)
  let S := Submodule.span ℤ (Set.range α)
  let r (μ : Q) : Q := (Submodule.Quotient.mk (p := S) μ).out
  have hr (μ : Q) : μ - r μ ∈ S :=
    (Submodule.Quotient.eq S).1 (Quotient.out_eq (Submodule.Quotient.mk (p := S) μ)).symm
  choose n hn using fun μ => (Finsupp.mem_span_range_iff_exists_finsupp).1 (hr μ)
  have hn' (μ : Q) : Finsupp.linearCombination ℤ α (n μ) = μ - r μ := hn μ
  have hradd (μ : Q) (j : ι) (z : ℤ) : r (μ + z • α j) = r μ := by
    refine congrArg Quotient.out ((Submodule.Quotient.eq S).2 ?_)
    rw [add_sub_cancel_left]
    exact S.smul_mem z (Submodule.subset_span ⟨j, rfl⟩)
  have hnadd (μ : Q) (j : ι) (z : ℤ) : n (μ + z • α j) = n μ + Finsupp.single j z := by
    refine hα ?_
    rw [map_add, hn', hn', hradd, Finsupp.linearCombination_single]
    abel
  let P (f : ι → kˣ) (n : ι →₀ ℤ) : kˣ := n.prod fun j z => f j ^ z
  have hP (f : ι → kˣ) (n n' : ι →₀ ℤ) : P f (n + n') = P f n * P f n' :=
    Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ => zpow_add _)
  have hPs (f : ι → kˣ) (j : ι) (z : ℤ) : P f (Finsupp.single j z) = f j ^ z :=
    Finsupp.prod_single_index (zpow_zero _)
  let θ := orderSign α σ p
  have hθ (i j : ι) : θ i j * θ j i = σ i ^ p i (α j) := orderSign_mul_orderSign hσ hp hsymm i j
  have hPθ (i : ι) (n : ι →₀ ℤ) : P (θ i) n * P (fun j => θ j i) n =
      σ i ^ p i (Finsupp.linearCombination ℤ α n) := by
    induction n using Finsupp.induction_linear with
    | zero => simp [P]
    | add n n' h h' => rw [hP, hP, mul_mul_mul_comm, h, h', map_add, map_add, zpow_add]
    | single j z =>
      rw [hPs, hPs, ← mul_zpow, hθ, Finsupp.linearCombination_single, map_zsmul, ← zpow_mul,
        smul_eq_mul, mul_comm z]
  have hθ2 (i j : ι) : θ i j ^ 2 = 1 := orderSign_sq hσ i j
  refine ⟨fun i μ => P (θ i) (n μ), fun i μ => σ i ^ (p i (r μ) - 1) * P (fun j => θ j i) (n μ), θ,
    fun i => by simp [θ, orderSign], hθ2, fun i j μ z => ?_, fun i j μ z => ?_,
    fun i μ => ?_, fun i μ => ⟨prod_zpow_sq (hθ2 i) _, ?_⟩⟩
  · dsimp only
    rw [hnadd, hP, hPs]
  · dsimp only
    rw [hnadd, hradd, hP, hPs, mul_assoc]
  · dsimp only
    rw [mul_left_comm, hPθ, hn', ← zpow_add, map_sub]
    congr 1
    ring
  · rw [mul_pow, prod_zpow_sq (fun j => hθ2 j i), zpow_sq_eq_one (hσ i), one_mul]

private theorem add_choose_two (a t : ℕ) :
    (a + t).choose 2 = a.choose 2 + t.choose 2 + a * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (a + t) 1, Nat.choose_succ_succ' t 1, ih,
      Nat.choose_one_right, Nat.choose_one_right]
    ring

private theorem two_mul_choose_two (t : ℕ) : 2 * (t.choose 2 : ℤ) = t * (t - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.choose_succ_succ' t 1, Nat.choose_one_right]
    push_cast
    linear_combination ih

private theorem cross_identity {H : Type*} [CommGroup H] {θ : H} (hθ : θ ^ 2 = 1) (e h σ τ : H)
    (a b : ℕ) :
    h ^ b * σ * ((e * θ ^ (-(b : ℤ))) ^ a * τ) = e ^ a * τ * ((h * θ ^ (a : ℤ)) ^ b * σ) := by
  have h1 : (θ ^ (-(b : ℤ))) ^ a = (θ ^ (a : ℤ)) ^ b := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← mul_inv_eq_one, ← zpow_neg,
      ← zpow_add, show -(b : ℤ) * a + -(a * b) = 2 * -(a * b) by ring, zpow_mul, zpow_ofNat, hθ,
      one_zpow]
  rw [mul_pow, mul_pow, h1]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- The identity of signs behind the change of the commutation relation of `Eᵢ^(a)` and
`Fᵢ^(b)`. -/
private theorem sign_identity {H : Type*} [CommGroup H] {σ e h : H} (hσ : σ ^ 2 = 1)
    {P : ℤ} (heh : e * h = σ ^ (P - 1)) (a b t : ℕ) :
    h ^ (b + t) * σ ^ (b + t).choose 2 * (e ^ (a + t) * σ ^ (a + t).choose 2) *
        σ ^ ((t : ℤ) * (P + (a + t : ℕ) - (b + t : ℕ) - t)) =
      e ^ a * σ ^ a.choose 2 * (h ^ b * σ ^ b.choose 2) := by
  have h1 : h ^ (b + t) * e ^ (a + t) = e ^ a * h ^ b * σ ^ ((P - 1) * t) := by
    rw [pow_add, pow_add, zpow_mul, ← heh, zpow_natCast, mul_pow]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h2 : σ ^ ((P - 1) * t) * σ ^ (b + t).choose 2 * σ ^ (a + t).choose 2 *
      σ ^ ((t : ℤ) * (P + (a + t : ℕ) - (b + t : ℕ) - t)) = σ ^ a.choose 2 * σ ^ b.choose 2 := by
    simp only [← zpow_natCast σ, ← zpow_add]
    have h3 : (P - 1) * t + ((b + t).choose 2 : ℕ) + ((a + t).choose 2 : ℕ) +
        (t : ℤ) * (P + (a + t : ℕ) - (b + t : ℕ) - t) =
        2 * (t * P - t + a * t) + ((a.choose 2 : ℕ) + (b.choose 2 : ℕ)) := by
      rw [add_choose_two, add_choose_two]
      push_cast
      linear_combination two_mul_choose_two t
    rw [h3, zpow_add, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul]
  calc _ = h ^ (b + t) * e ^ (a + t) * (σ ^ (b + t).choose 2 * σ ^ (a + t).choose 2 *
        σ ^ ((t : ℤ) * (P + (a + t : ℕ) - (b + t : ℕ) - t))) := by ac_rfl
    _ = e ^ a * h ^ b * (σ ^ ((P - 1) * t) * σ ^ (b + t).choose 2 * σ ^ (a + t).choose 2 *
        σ ^ ((t : ℤ) * (P + (a + t : ℕ) - (b + t : ℕ) - t))) := by rw [h1]; ac_rfl
    _ = _ := by rw [h2]; ac_rfl

end Signs

/-! ### Diagonal operators -/

section Diagonal

variable [DecidableEq Q] (G : InternalGrading k M Q)

/-- The operator acting on the piece of degree `μ` by the scalar `s μ`. -/
private noncomputable def diagonal (s : Q → k) : M →ₗ[k] M :=
  DirectSum.toModule k Q M (fun μ => s μ • (G.piece μ).subtype) ∘ₗ
    (decomposeLinearEquiv G.piece).toLinearMap

variable {G}

omit [AddCommGroup Q] in
private theorem diagonal_apply (s : Q → k) {μ : Q} {x : M} (hx : x ∈ G.piece μ) :
    diagonal G s x = s μ • x := by
  rw [diagonal, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
    decompose_of_mem _ hx, ← lof_eq_of k, toModule_lof, LinearMap.smul_apply,
    Submodule.subtype_apply]

omit [AddCommGroup Q] in
private theorem diagonal_one (x : M) : diagonal G (fun _ => 1) x = x := by
  induction x using DirectSum.Decomposition.inductionOn G.piece with
  | zero => exact map_zero _
  | homogeneous x => rw [diagonal_apply _ x.property, one_smul]
  | add x y hx hy => rw [map_add, hx, hy]

omit [AddCommGroup Q] in
/-- A graded subspace stable under `T ∘ s`, for a diagonal operator `s` with nonzero scalars, is
stable under `T`. -/
private theorem apply_mem_of_diagonal {N : Submodule k M}
    (hN : ∀ x ∈ N, ∀ μ, (decompose G.piece x μ : M) ∈ N) (T : M →ₗ[k] M) (s : Q → kˣ)
    (hT : ∀ x ∈ N, T (diagonal G (fun μ => (s μ : k)) x) ∈ N) {x : M} (hx : x ∈ N) : T x ∈ N := by
  classical
  rw [← sum_support_decompose G.piece x, map_sum]
  refine sum_mem fun μ _ => ?_
  have h1 := hT _ (hN x hx μ)
  rw [diagonal_apply _ (decompose G.piece x μ).property, map_smul] at h1
  exact (N.smul_mem_iff (s μ).ne_zero).1 h1

/-- The operators `Tᵢ^(n)` with the signs `sᵢ(μ)^n σᵢ^(n choose 2)` on the piece of degree `μ`. -/
private noncomputable def signTwist (G : InternalGrading k M Q) (σ : ι → kˣ) (s : ι → Q → kˣ)
    (T : ι → ℕ → M →ₗ[k] M) (i : ι) (n : ℕ) : M →ₗ[k] M :=
  T i n ∘ₗ diagonal G fun μ => ((s i μ ^ n * σ i ^ n.choose 2 : kˣ) : k)

omit [AddCommGroup Q] in
private theorem signTwist_apply (σ : ι → kˣ) (s : ι → Q → kˣ) (T : ι → ℕ → M →ₗ[k] M) (i : ι)
    (n : ℕ) {μ : Q} {x : M} (hx : x ∈ G.piece μ) :
    signTwist G σ s T i n x = ((s i μ ^ n * σ i ^ n.choose 2 : kˣ) : k) • T i n x := by
  rw [signTwist, LinearMap.comp_apply, diagonal_apply _ hx, map_smul]

omit [AddCommGroup Q] in
private theorem signTwist_zero (σ : ι → kˣ) (s : ι → Q → kˣ) {T : ι → ℕ → M →ₗ[k] M} {i : ι}
    (hT : ∀ x, T i 0 x = x) (x : M) : signTwist G σ s T i 0 x = x := by
  simp [signTwist, diagonal_one, hT]

end Diagonal

namespace IsHighestWeightSystem

variable [DecidableEq Q] {α : ι → Q} {c c' : ι → Q → ℕ → ℕ → ℕ → k} {G : InternalGrading k M Q}
  {E F : ι → ℕ → M →ₗ[k] M} {lam : Q} {m : M}

/-- **Change of signs.** Let `σᵢ` be signs and `pᵢ : Q → ℤ` additive with `pᵢ(αᵢ) = 2` and
`σᵢ^(pᵢ(αⱼ)) = σⱼ^(pⱼ(αᵢ))`, and let the `αᵢ` be linearly independent. A highest-weight system with
coefficients `σᵢ^(t (pᵢ(μ) + a - b - t)) c'` becomes one with coefficients `c'`, on the same graded
space with the same highest-weight vector, when `Eᵢ^(n)` and `Fᵢ^(n)` are multiplied on the piece of
degree `μ` by suitable signs `uᵢₙ(μ)` and `wᵢₙ(μ)`. -/
theorem exists_signTwist (hα : LinearIndependent ℤ α) {σ : ι → kˣ} (hσ : ∀ i, σ i ^ 2 = 1)
    {p : ι → Q →+ ℤ} (hp : ∀ i, p i (α i) = 2)
    (hsymm : ∀ i j, σ i ^ p i (α j) = σ j ^ p j (α i))
    (hc : ∀ i μ a b t, c i μ a b t =
      ((σ i ^ ((t : ℤ) * (p i μ + (a : ℕ) - (b : ℕ) - t)) : kˣ) : k) * c' i μ a b t)
    (hs : IsHighestWeightSystem α c G E F lam m) :
    ∃ (u w : ι → ℕ → Q → kˣ) (E' F' : ι → ℕ → M →ₗ[k] M),
      (∀ i n μ, u i n μ ^ 2 = 1 ∧ w i n μ ^ 2 = 1) ∧
      (∀ i n μ, ∀ x ∈ G.piece μ, E' i n x = (u i n μ : k) • E i n x ∧
        F' i n x = (w i n μ : k) • F i n x) ∧
      IsHighestWeightSystem α c' G E' F' lam m := by
  obtain ⟨e, h, θ, hθ, hθ2, he, hh, heh, hs2⟩ := exists_signs_mul_eq_zpow hα hσ hp hsymm
  let u (i : ι) (a : ℕ) (μ : Q) : kˣ := e i μ ^ a * σ i ^ a.choose 2
  let w (i : ι) (b : ℕ) (μ : Q) : kˣ := h i μ ^ b * σ i ^ b.choose 2
  have he' (i j : ι) (μ : Q) (b : ℕ) : e i (μ - b • α j) = e i μ * θ i j ^ (-(b : ℤ)) := by
    rw [← he, neg_smul, natCast_zsmul, sub_eq_add_neg]
  have hh' (i j : ι) (μ : Q) (a : ℕ) : h i (μ + a • α j) = h i μ * θ j i ^ (a : ℤ) := by
    rw [← hh, natCast_zsmul]
  let E' := signTwist G σ e E
  let F' := signTwist G σ h F
  have hE {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i : ι) (a : ℕ) :
      E' i a x = (u i a μ : k) • E i a x := signTwist_apply σ e E i a hx
  have hF {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i : ι) (b : ℕ) :
      F' i b x = (w i b μ : k) • F i b x := signTwist_apply σ h F i b hx
  have hEF {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i j : ι) (a b : ℕ) :
      E' i a (F' j b x) = ((w j b μ * u i a (μ - b • α j) : kˣ) : k) • E i a (F j b x) := by
    rw [hF hx, map_smul, hE (hs.f_mem hx j b), smul_smul, ← Units.val_mul]
  have hFE {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i j : ι) (a b : ℕ) :
      F' j b (E' i a x) = ((u i a μ * w j b (μ + a • α i) : kˣ) : k) • F j b (E i a x) := by
    rw [hE hx, map_smul, hF (hs.e_mem hx i a), smul_smul, ← Units.val_mul]
  refine ⟨u, w, E', F', fun i n μ => ⟨?_, ?_⟩, fun i n μ x hx => ⟨hE hx i n, hF hx i n⟩, ?_⟩
  · rw [mul_pow, pow_right_comm, (hs2 i μ).1, pow_right_comm, hσ, one_pow, one_pow, one_mul]
  · rw [mul_pow, pow_right_comm, (hs2 i μ).2, pow_right_comm, hσ, one_pow, one_pow, one_mul]
  refine ⟨fun i => signTwist_zero σ h (hs.f_zero i),
    fun i => signTwist_zero σ e (hs.e_zero i), ?_, ?_, ?_, ?_, hs.mem, hs.ne_zero, ?_, ?_⟩
  · exact fun hx i n => hE hx i n ▸ Submodule.smul_mem _ _ (hs.e_mem hx i n)
  · exact fun hx i n => hF hx i n ▸ Submodule.smul_mem _ _ (hs.f_mem hx i n)
  · intro μ x hx i j hij a b
    rw [hEF hx, hFE hx, hs.e_f_of_ne hx hij]
    congr 2
    simp only [u, w, he', hh']
    exact cross_identity (hθ2 i j) _ _ _ _ a b
  · intro μ x hx i a b
    rw [hEF hx, hs.e_f_self hx, smul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range, Nat.lt_succ_iff, le_min_iff] at ht
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ht.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ht.2
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hFE hx, smul_smul, smul_smul, hc, ← mul_assoc,
      ← Units.val_mul, mul_comm (c' _ _ _ _ _)]
    congr 3
    simp only [u, w, he', hh', hθ, one_zpow, mul_one]
    exact sign_identity (hσ i) (heh i μ) a b t
  · exact fun i n => by rw [hE hs.mem, hs.e_apply, smul_zero]
  · intro N hNE hNF hN
    exact hs.eq_bot_or_eq_top N
      (fun i n x hx => apply_mem_of_diagonal hN (E i n) (u i n) (hNE i n) hx)
      (fun i n x hx => apply_mem_of_diagonal hN (F i n) (w i n) (hNF i n) hx) hN

end IsHighestWeightSystem

end TauCeti
