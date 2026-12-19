/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Recurrence

/-!
# The minimal and maximal Jacobi operators

For real sequences `a b : ℕ → ℝ`, the Jacobi expression `τ` of
`TauCeti/Analysis/InnerProductSpace/Jacobi/Recurrence.lean` defines two operators on
`ℓ²(ℕ, ℂ)`. The *maximal operator* `T_max` is `τ` on `{u ∈ ℓ² : τ u ∈ ℓ²}`, and the *minimal
operator* `T_min` is its restriction to the span of the unit vectors `eₙ`, the finitely supported
sequences. This file proves that `T_min` is symmetric with adjoint `T_max`, and Green's formula
for `T_max`: the Wronskian `W(ū, v)ₙ` tends to `⟪T_max u, v⟫ - ⟪u, T_max v⟫`.

The inner product of `ℓ²(ℕ, ℂ)` is conjugate-linear in the first argument. Since `a` and `b` are
real, `τ` commutes with complex conjugation, so the Green sum of
`TauCeti.JacobiMatrix.sum_jacobiExpr_mul_sub` with `γ = ū` gives the partial sums of
`⟪τ u, v⟫ - ⟪u, τ v⟫`. Testing against `eₙ` gives `⟪y, τ eₙ⟫ = conj (τ y)ₙ` for every
`y ∈ ℓ²`, which identifies the adjoint of `T_min`.

## Main definitions

* `TauCeti.JacobiMatrix.jacobiMaxDomain`: the domain `{u ∈ ℓ² : τ u ∈ ℓ²}`.
* `TauCeti.JacobiMatrix.jacobiMax`: the maximal operator `T_max`.
* `TauCeti.JacobiMatrix.jacobiMin`: the minimal operator `T_min`.

## Main statements

* `TauCeti.JacobiMatrix.jacobiMin_domain`: the domain of `T_min` is the span of the unit
  vectors, and `T_min` is symmetric.
* `TauCeti.JacobiMatrix.adjoint_jacobiMin`: the adjoint of `T_min` is `T_max`.
* `TauCeti.JacobiMatrix.tendsto_wronskian`: Green's formula,
  `W(ū, v)ₙ → ⟪T_max u, v⟫ - ⟪u, T_max v⟫`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  (6.4), p. 123, and Proposition 6.5, pp. 123–124.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Graduate Texts in
  Mathematics 265, Springer, Dordrecht, 2012, (16.7)–(16.8), p. 368, and Proposition 16.7, p. 370.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate InnerProductSpace lp Topology

namespace TauCeti.JacobiMatrix

/-- The domain of the maximal Jacobi operator, `{u ∈ ℓ² : τ u ∈ ℓ²}`. -/
def jacobiMaxDomain (a b : ℕ → ℝ) : Submodule ℂ ℓ²(ℕ, ℂ) where
  carrier := {u | Memℓp (jacobiExpr a b ⇑u) 2}
  add_mem' {u v} hu hv := by
    change Memℓp (jacobiExpr a b ⇑(u + v)) 2
    rw [FunLike.coe_add, map_add]
    exact hu.add hv
  zero_mem' := by
    change Memℓp (jacobiExpr a b ⇑(0 : ℓ²(ℕ, ℂ))) 2
    rw [FunLike.coe_zero, map_zero]
    exact zero_memℓp
  smul_mem' c u hu := by
    change Memℓp (jacobiExpr a b ⇑(c • u)) 2
    rw [FunLike.coe_smul, map_smul]
    exact hu.const_smul c

/-- The maximal Jacobi operator `T_max u = τ u` on `{u ∈ ℓ² : τ u ∈ ℓ²}`. -/
def jacobiMax (a b : ℕ → ℝ) : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) where
  domain := jacobiMaxDomain a b
  toFun :=
    { toFun := fun u ↦ ⟨jacobiExpr a b ⇑(u : ℓ²(ℕ, ℂ)), u.property⟩
      map_add' u v := lp.ext <| by
        change jacobiExpr a b ⇑((u : ℓ²(ℕ, ℂ)) + v) =
          jacobiExpr a b ⇑(u : ℓ²(ℕ, ℂ)) + jacobiExpr a b ⇑(v : ℓ²(ℕ, ℂ))
        rw [FunLike.coe_add, map_add]
      map_smul' c u := lp.ext <| by
        change jacobiExpr a b ⇑(c • (u : ℓ²(ℕ, ℂ))) = c • jacobiExpr a b ⇑(u : ℓ²(ℕ, ℂ))
        rw [FunLike.coe_smul, map_smul] }

/-- The minimal Jacobi operator: the restriction of `T_max` to the finitely supported
sequences, the span of the unit vectors `eₙ` (Schmüdgen 2017, (6.4), p. 123). -/
def jacobiMin (a b : ℕ → ℝ) : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) :=
  (jacobiMax a b).domRestrict (Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)))

variable (a b : ℕ → ℝ)

/-- Membership in the maximal domain: `τ u ∈ ℓ²`. -/
theorem mem_jacobiMaxDomain {u : ℓ²(ℕ, ℂ)} :
    u ∈ jacobiMaxDomain a b ↔ Memℓp (jacobiExpr a b ⇑u) 2 :=
  Iff.rfl

/-- The maximal operator applies the Jacobi expression. -/
@[simp]
theorem coe_jacobiMax_apply (u : (jacobiMax a b).domain) :
    ⇑(jacobiMax a b u) = jacobiExpr a b ⇑(u : ℓ²(ℕ, ℂ)) := by
  rfl

/-- The domain of the maximal operator is `jacobiMaxDomain`. -/
theorem jacobiMax_domain : (jacobiMax a b).domain = jacobiMaxDomain a b := by
  rfl

/-! ### Finitely supported sequences -/

/-- The Jacobi expression commutes with complex conjugation, since `a` and `b` are real. -/
theorem jacobiExpr_conj_apply (u : ℕ → ℂ) (n : ℕ) :
    jacobiExpr a b (fun k ↦ conj (u k)) n = conj (jacobiExpr a b u n) := by
  cases n <;> simp

variable {a b} in
/-- If `u` vanishes from `N` on, then `τ u` vanishes from `N + 1` on. -/
theorem jacobiExpr_apply_eq_zero {u : ℕ → ℂ} {N : ℕ} (hu : ∀ k, N ≤ k → u k = 0) {n : ℕ}
    (hn : N + 1 ≤ n) : jacobiExpr a b u n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [hu m (by omega), hu (m + 1) (by omega), hu (m + 2) (by omega)]

/-- A sequence vanishing from some index on lies in `ℓ²`. -/
private theorem memℓp_two_of_forall_le {f : ℕ → ℂ} {N : ℕ} (hf : ∀ k, N ≤ k → f k = 0) :
    Memℓp f 2 :=
  (memℓp_zero <| (Set.finite_lt_nat N).subset fun k hk ↦ by
    by_contra h
    exact hk (hf k (not_lt.1 h))).of_exponent_ge bot_le

/-- The unit vector `eₙ` lies in the maximal domain. -/
theorem single_mem_jacobiMaxDomain (n : ℕ) : lp.single 2 n (1 : ℂ) ∈ jacobiMaxDomain a b :=
  memℓp_two_of_forall_le (N := n + 2) fun _ hk ↦ jacobiExpr_apply_eq_zero (N := n + 1)
    (fun j hj ↦ by simp [show j ≠ n by omega]) (by omega)

/-- The finitely supported sequences lie in the maximal domain. -/
theorem span_single_le_jacobiMaxDomain :
    Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) ≤ jacobiMaxDomain a b :=
  Submodule.span_le.2 <| Set.range_subset_iff.2 (single_mem_jacobiMaxDomain a b)

/-- An element of the span of the unit vectors vanishes from some index on. -/
theorem exists_forall_le_eq_zero_of_mem_span {u : ℓ²(ℕ, ℂ)}
    (hu : u ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ))) :
    ∃ N, ∀ k, N ≤ k → u k = 0 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨n, rfl⟩ := hv
    exact ⟨n + 1, fun k hk ↦ by simp [show k ≠ n by omega]⟩
  | zero => exact ⟨0, fun k _ ↦ rfl⟩
  | add v w _ _ hv hw =>
    obtain ⟨N, hN⟩ := hv
    obtain ⟨M, hM⟩ := hw
    exact ⟨max N M, fun k hk ↦ by
      simp [hN k (le_of_max_le_left hk), hM k (le_of_max_le_right hk)]⟩
  | smul c v _ hv =>
    obtain ⟨N, hN⟩ := hv
    exact ⟨N, fun k hk ↦ by simp [hN k hk]⟩

/-! ### Green's formula -/

/-- The Green sum with conjugated first argument:
`∑_{k ≤ n} (conj (τ u)ₖ vₖ - conj uₖ (τ v)ₖ) = W(ū, v)ₙ`. -/
theorem sum_conj_jacobiExpr_mul_sub (u v : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (conj (jacobiExpr a b u k) * v k - conj (u k) * jacobiExpr a b v k) =
      wronskian a (fun k ↦ conj (u k)) v n := by
  simp only [← sum_jacobiExpr_mul_sub a b, jacobiExpr_conj_apply]

/-- **Green's formula**: for `u, v` in the maximal domain,
`⟪T_max u, v⟫ − ⟪u, T_max v⟫ = lim W(ū, v)ₙ` (Schmüdgen 2017, Proposition 6.5, p. 124). -/
theorem tendsto_wronskian (u v : (jacobiMax a b).domain) :
    Tendsto (wronskian a (fun n ↦ conj ((u : ℓ²(ℕ, ℂ)) n)) ((v : ℓ²(ℕ, ℂ)) ·)) atTop
      (𝓝 (⟪jacobiMax a b u, (v : ℓ²(ℕ, ℂ))⟫_ℂ - ⟪(u : ℓ²(ℕ, ℂ)), jacobiMax a b v⟫_ℂ)) := by
  have h := ((lp.hasSum_inner (𝕜 := ℂ) (jacobiMax a b u) (v : ℓ²(ℕ, ℂ))).sub
    (lp.hasSum_inner (𝕜 := ℂ) (u : ℓ²(ℕ, ℂ)) (jacobiMax a b v))).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, coe_jacobiMax_apply, RCLike.inner_apply',
    sum_conj_jacobiExpr_mul_sub]

/-- `⟪T_max u, v⟫ = ⟪u, T_max v⟫` when `u` is finitely supported. -/
theorem inner_jacobiMax_eq_of_forall_le {u v : (jacobiMax a b).domain} {N : ℕ}
    (hu : ∀ k, N ≤ k → (u : ℓ²(ℕ, ℂ)) k = 0) :
    ⟪jacobiMax a b u, (v : ℓ²(ℕ, ℂ))⟫_ℂ = ⟪(u : ℓ²(ℕ, ℂ)), jacobiMax a b v⟫_ℂ := by
  refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_wronskian a b u v)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)))
  simp [wronskian_def, hu n hn, hu (n + 1) (by omega)]

/-- `⟪y, τ eₙ⟫ = conj (τ y)ₙ` for every `y ∈ ℓ²`. -/
theorem inner_jacobiMax_single (y : ℓ²(ℕ, ℂ)) (n : ℕ) :
    ⟪y, jacobiMax a b ⟨lp.single 2 n 1, single_mem_jacobiMaxDomain a b n⟩⟫_ℂ =
      conj (jacobiExpr a b ⇑y n) := by
  refine tendsto_nhds_unique ((lp.hasSum_inner (𝕜 := ℂ) y _).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)) (tendsto_const_nhds.congr' ((eventually_ge_atTop (n + 1)).mono
      fun N hN ↦ ?_))
  have h := sum_conj_jacobiExpr_mul_sub a b y (Pi.single n 1) N
  rw [sum_sub_distrib, sub_eq_iff_eq_add] at h
  simp only [Function.comp_apply, coe_jacobiMax_apply, lp.coeFn_single, RCLike.inner_apply']
  rw [eq_sub_of_add_eq' h.symm]
  simp [wronskian_def, Pi.single_apply, show N + 1 ≠ n by omega, show N ≠ n by omega,
    mem_range.2 (show n < N + 1 by omega)]

/-! ### The minimal operator and its adjoint -/

/-- An element of the domain of the minimal operator lies in the maximal domain. -/
theorem mem_jacobiMaxDomain_of_mem_jacobiMin_domain {u : ℓ²(ℕ, ℂ)}
    (hu : u ∈ (jacobiMin a b).domain) : u ∈ jacobiMaxDomain a b :=
  (Submodule.mem_inf.1 hu).2

/-- The minimal operator is the restriction of the maximal operator. -/
theorem jacobiMin_apply (x : (jacobiMin a b).domain) :
    jacobiMin a b x =
      jacobiMax a b ⟨x, mem_jacobiMaxDomain_of_mem_jacobiMin_domain a b x.property⟩ :=
  LinearPMap.domRestrict_apply rfl

/-- `⟪T_min x, y⟫ = ⟪x, T_max y⟫` for `x` in the domain of the minimal operator. -/
theorem inner_jacobiMin_apply (x : (jacobiMin a b).domain) (y : (jacobiMax a b).domain) :
    ⟪jacobiMin a b x, (y : ℓ²(ℕ, ℂ))⟫_ℂ = ⟪(x : ℓ²(ℕ, ℂ)), jacobiMax a b y⟫_ℂ := by
  obtain ⟨N, hN⟩ := exists_forall_le_eq_zero_of_mem_span (Submodule.mem_inf.1 x.property).1
  rw [jacobiMin_apply]
  exact inner_jacobiMax_eq_of_forall_le a b hN

/-- The finitely supported sequences lie in the maximal domain, so the minimal operator is
defined on all of them, and it is symmetric. -/
theorem jacobiMin_domain :
    (jacobiMin a b).domain = Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) ∧
      (jacobiMin a b).IsFormalAdjoint (jacobiMin a b) := by
  refine ⟨inf_eq_left.2 (span_single_le_jacobiMaxDomain a b), fun x y ↦ ?_⟩
  rw [jacobiMin_apply a b y]
  exact inner_jacobiMin_apply a b x ⟨y, mem_jacobiMaxDomain_of_mem_jacobiMin_domain a b y.property⟩

/-- The domain of the minimal operator is dense. -/
theorem dense_jacobiMin_domain : Dense ((jacobiMin a b).domain : Set ℓ²(ℕ, ℂ)) := by
  rw [(jacobiMin_domain a b).1]
  refine fun f ↦ mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top f)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun i _ ↦ ?_)
  convert Submodule.smul_mem _ (f i) (Submodule.subset_span (Set.mem_range_self i)) using 1
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- The adjoint of the minimal operator is the maximal operator (Schmüdgen 2017,
Proposition 6.5, p. 123; Schmüdgen 2012, Proposition 16.7, p. 370). -/
theorem adjoint_jacobiMin : (jacobiMin a b).adjoint = jacobiMax a b := by
  have hd := dense_jacobiMin_domain a b
  have key (y : (jacobiMin a b).adjoint.domain) :
      ⇑((jacobiMin a b).adjoint y) = jacobiExpr a b ⇑(y : ℓ²(ℕ, ℂ)) := by
    funext n
    apply (starRingEnd ℂ).injective
    have h := LinearPMap.adjoint_isFormalAdjoint hd y
      ⟨lp.single 2 n 1, (jacobiMin_domain a b).1 ▸ Submodule.subset_span ⟨n, rfl⟩⟩
    rwa [jacobiMin_apply, inner_jacobiMax_single, lp.inner_single_right, RCLike.inner_apply',
      mul_one] at h
  have hle : jacobiMax a b ≤ (jacobiMin a b).adjoint :=
    LinearPMap.IsFormalAdjoint.le_adjoint hd (inner_jacobiMin_apply a b)
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun y hy ↦ ?_)).symm
  change Memℓp (jacobiExpr a b ⇑y) 2
  rw [← key ⟨y, hy⟩]
  exact lp.memℓp _

end TauCeti.JacobiMatrix
