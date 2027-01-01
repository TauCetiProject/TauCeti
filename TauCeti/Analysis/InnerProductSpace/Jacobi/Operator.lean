/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Recurrence
public import TauCeti.Analysis.Normed.Lp.Finsupp
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# The minimal and maximal Jacobi operators on `ℓ²`

For real sequences `a b : ℕ → ℝ`, the Jacobi expression `τ` of
`TauCeti.JacobiMatrix.jacobiExpr` acts on all complex sequences. On the Hilbert space
`ℓ²(ℕ, ℂ)` it defines two partial linear maps: the *maximal operator* `T_max u = τ u` on
`{u ∈ ℓ² : τ u ∈ ℓ²}`, and the *minimal operator*, its restriction to the span of the unit
vectors `eₙ = lp.single 2 n 1`, that is, to the finitely supported sequences.

These are the operators through which the Hamburger moment problem of the Jacobi matrix is
studied: the minimal operator is symmetric with dense domain, its adjoint is the maximal
operator, and the boundary form `⟪T_max u, v⟫ - ⟪u, T_max v⟫` is the limit of the Wronskian.
Essential self-adjointness of the minimal operator, the deficiency subspaces and the self-adjoint
extensions are all read off from these facts.

## Main definitions

* `TauCeti.JacobiMatrix.jacobiMaxDomain`: the maximal domain `{u ∈ ℓ² : τ u ∈ ℓ²}`.
* `TauCeti.JacobiMatrix.jacobiMax`: the maximal Jacobi operator.
* `TauCeti.JacobiMatrix.jacobiMin`: the minimal Jacobi operator.

## Main statements

* `TauCeti.JacobiMatrix.jacobiMin_domain`: the domain of the minimal operator is the span of the
  unit vectors, that is, the finitely supported sequences
  (`TauCeti.JacobiMatrix.mem_jacobiMin_domain`), and `TauCeti.JacobiMatrix.dense_jacobiMin_domain`:
  it is dense.
* `TauCeti.JacobiMatrix.jacobiMin_isFormalAdjoint`: the minimal operator is symmetric.
* `TauCeti.JacobiMatrix.inner_jacobiMin_single`: `⟪T_min eₙ, v⟫ = (τ v)ₙ` for every `v ∈ ℓ²`.
* `TauCeti.JacobiMatrix.adjoint_jacobiMin`: the adjoint of the minimal operator is the maximal
  operator; in particular the maximal operator is closed (`jacobiMax_isClosed`).
* `TauCeti.JacobiMatrix.isClosable_jacobiMin`, `TauCeti.JacobiMatrix.closure_jacobiMin` and
  `TauCeti.JacobiMatrix.adjoint_closure_jacobiMin`: `T_min` is closable, its closure is `T_max†`,
  and the adjoint of its closure is `T_max`.
* `TauCeti.JacobiMatrix.tendsto_wronskian`: Green's formula, `W(ū, v)ₙ → ⟪T_max u, v⟫ -
  ⟪u, T_max v⟫` for `u, v` in the maximal domain.

All statements hold for arbitrary real sequences `a` and `b`; positivity of `a` is not needed.
The inner product of `ℓ²(ℕ, ℂ)` is conjugate-linear in its first argument.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  (6.4), p. 123, and Proposition 6.5, pp. 123–124.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Graduate Texts in
  Mathematics 265, Springer, Dordrecht, 2012, (16.7)–(16.8), p. 368, and Proposition 16.7,
  p. 370.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped InnerProductSpace lp ComplexConjugate

namespace TauCeti.JacobiMatrix

variable (a b : ℕ → ℝ)

/-! ### The maximal operator -/

/-- The domain of the maximal Jacobi operator: the sequences `u ∈ ℓ²` with `τ u ∈ ℓ²`. -/
def jacobiMaxDomain : Submodule ℂ ℓ²(ℕ, ℂ) where
  carrier := {u | Memℓp (jacobiExpr a b ⇑u) 2}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_add, map_add] at hu hv ⊢
    exact hu.add hv
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_zero, map_zero]
    exact zero_memℓp
  smul_mem' c u hu := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_smul, map_smul] at hu ⊢
    exact hu.const_smul c

@[simp]
theorem mem_jacobiMaxDomain {u : ℓ²(ℕ, ℂ)} :
    u ∈ jacobiMaxDomain a b ↔ Memℓp (jacobiExpr a b ⇑u) 2 :=
  Iff.rfl

/-- The maximal Jacobi operator `T_max u = τ u` on `{u ∈ ℓ² : τ u ∈ ℓ²}`. -/
def jacobiMax : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) where
  domain := jacobiMaxDomain a b
  toFun :=
    { toFun u := ⟨jacobiExpr a b ⇑(u : ℓ²(ℕ, ℂ)), u.property⟩
      map_add' u v := lp.ext <| by
        simp only [Submodule.coe_add, FunLike.coe_add, map_add, jacobiExpr_apply, lp.coe_mk]
      map_smul' c u := lp.ext <| by
        simp only [SetLike.val_smul, FunLike.coe_smul, map_smul, jacobiExpr_apply, lp.coe_mk,
          RingHom.id_apply] }

@[simp]
theorem jacobiMax_domain : (jacobiMax a b).domain = jacobiMaxDomain a b :=
  (rfl)

@[simp]
theorem coe_jacobiMax_apply (u : (jacobiMax a b).domain) :
    ⇑(jacobiMax a b u) = jacobiExpr a b ⇑(u : ℓ²(ℕ, ℂ)) :=
  (rfl)

/-- The unit vectors lie in the maximal domain, since `τ eₙ` is finitely supported. -/
theorem single_mem_jacobiMaxDomain (n : ℕ) : lp.single 2 n (1 : ℂ) ∈ jacobiMaxDomain a b := by
  rw [mem_jacobiMaxDomain]
  refine Function.HasFiniteSupport.memℓp ((range (n + 2)).finite_toSet.subset fun k hk ↦ ?_) 2
  by_contra h
  rw [coe_range, Set.mem_Iio, not_lt] at h
  exact hk (jacobiExpr_apply_eq_zero a b (fun k hk ↦ lp.single_apply_ne 2 n 1 hk.ne') h)

/-! ### The minimal operator -/

/-- The minimal Jacobi operator: the restriction of `T_max` to the span of the unit vectors
`eₙ = lp.single 2 n 1`, the finitely supported sequences. -/
def jacobiMin : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) :=
  (jacobiMax a b).domRestrict (Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)))

/-- The domain of the minimal operator is the span of the unit vectors. -/
theorem jacobiMin_domain :
    (jacobiMin a b).domain = Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) := by
  rw [jacobiMin, LinearPMap.domRestrict_domain, jacobiMax_domain, inf_eq_left]
  exact Submodule.span_le.2 <| Set.range_subset_iff.2 (single_mem_jacobiMaxDomain a b)

/-- The maximal operator extends the minimal operator. -/
theorem jacobiMin_le_jacobiMax : jacobiMin a b ≤ jacobiMax a b :=
  LinearPMap.domRestrict_le

/-- The minimal operator acts as the maximal operator on its domain. -/
theorem jacobiMin_apply (u : (jacobiMin a b).domain) :
    jacobiMin a b u = jacobiMax a b ⟨u, (jacobiMin_le_jacobiMax a b).1 u.property⟩ :=
  LinearPMap.apply_comp_inclusion (jacobiMin_le_jacobiMax a b) u

@[simp]
theorem coe_jacobiMin_apply (u : (jacobiMin a b).domain) :
    ⇑(jacobiMin a b u) = jacobiExpr a b ⇑(u : ℓ²(ℕ, ℂ)) := by
  rw [jacobiMin_apply, coe_jacobiMax_apply]

/-- The domain of the minimal operator is the submodule of finitely supported sequences. -/
@[simp]
theorem jacobiMin_domain_eq_finiteSupport :
    (jacobiMin a b).domain = lp.finiteSupport ℂ ℕ ℂ 2 := by
  rw [jacobiMin_domain, lp.span_range_single_one]

/-- A sequence lies in the domain of the minimal operator iff it is finitely supported. -/
theorem mem_jacobiMin_domain {u : ℓ²(ℕ, ℂ)} :
    u ∈ (jacobiMin a b).domain ↔ (⇑u).HasFiniteSupport := by
  rw [jacobiMin_domain_eq_finiteSupport, lp.mem_finiteSupport]

/-- The unit vectors lie in the domain of the minimal operator. -/
theorem single_mem_jacobiMin_domain (n : ℕ) : lp.single 2 n (1 : ℂ) ∈ (jacobiMin a b).domain := by
  rw [jacobiMin_domain]
  exact Submodule.subset_span ⟨n, rfl⟩

/-- The minimal operator is densely defined: the unit vectors span a dense subspace of `ℓ²`. -/
theorem dense_jacobiMin_domain : Dense ((jacobiMin a b).domain : Set ℓ²(ℕ, ℂ)) := by
  rw [jacobiMin_domain_eq_finiteSupport]
  exact lp.dense_finiteSupport ENNReal.ofNat_ne_top

/-! ### Symmetry and the adjoint -/

-- For `u` in the maximal domain vanishing beyond `N`, the inner product `⟪T u, v⟫` is a finite
-- sum against `τ v`, for every `v ∈ ℓ²`; this is where the formal symmetry of `τ` enters.
private theorem inner_jacobiMax_eq_sum (u : (jacobiMax a b).domain) {N : ℕ}
    (hu : ∀ k, N < k → (u : ℓ²(ℕ, ℂ)) k = 0) (v : ℓ²(ℕ, ℂ)) :
    ⟪jacobiMax a b u, v⟫_ℂ =
      ∑ k ∈ range (N + 2), conj ((u : ℓ²(ℕ, ℂ)) k) * jacobiExpr a b ⇑v k := by
  have hu' : ∀ k, N < k → conj ((u : ℓ²(ℕ, ℂ)) k) = 0 := fun k hk ↦ by rw [hu k hk, map_zero]
  rw [lp.inner_eq_sum_of_forall_notMem (s := range (N + 2)) (fun k hk ↦ by
      rw [mem_range, not_lt] at hk
      rw [coe_jacobiMax_apply, jacobiExpr_apply_eq_zero a b hu hk]) v,
    ← sum_jacobiExpr_mul_eq_sum_mul_jacobiExpr a b hu' ⇑v]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply', coe_jacobiMax_apply, jacobiExpr_conj_apply]

/-- The minimal operator is a formal adjoint of the maximal operator:
`⟪T_min u, v⟫ = ⟪u, T_max v⟫` for `u` finitely supported and `v` in the maximal domain. -/
theorem jacobiMin_isFormalAdjoint_jacobiMax :
    (jacobiMin a b).IsFormalAdjoint (jacobiMax a b) := by
  intro u v
  -- `u` is finitely supported, hence vanishes beyond some index `N`.
  obtain ⟨N, hN'⟩ := Set.Finite.bddAbove ((mem_jacobiMin_domain a b).1 u.property)
  have hN : ∀ k, N < k → (u : ℓ²(ℕ, ℂ)) k = 0 := fun k hk ↦
    Function.notMem_support.1 fun hk' ↦ (hN' hk').not_gt hk
  rw [jacobiMin_apply, inner_jacobiMax_eq_sum a b _ hN,
    lp.inner_eq_sum_of_forall_notMem (s := range (N + 2)) fun k hk ↦
      hN k (by rw [mem_range] at hk; omega)]
  exact sum_congr rfl fun k _ ↦ by rw [RCLike.inner_apply', coe_jacobiMax_apply]

/-- The minimal operator is symmetric. -/
theorem jacobiMin_isFormalAdjoint : (jacobiMin a b).IsFormalAdjoint (jacobiMin a b) := by
  intro u v
  rw [jacobiMin_isFormalAdjoint_jacobiMax a b u ⟨v, (jacobiMin_le_jacobiMax a b).1 v.property⟩,
    jacobiMin_apply]

/-- The minimal operator against a unit vector reads off the Jacobi expression:
`⟪T_min eₙ, v⟫ = (τ v)ₙ` for every `v ∈ ℓ²`, whether or not `τ v ∈ ℓ²`. -/
theorem inner_jacobiMin_single (n : ℕ) (v : ℓ²(ℕ, ℂ)) :
    ⟪jacobiMin a b ⟨lp.single 2 n 1, single_mem_jacobiMin_domain a b n⟩, v⟫_ℂ =
      jacobiExpr a b ⇑v n := by
  rw [jacobiMin_apply,
    inner_jacobiMax_eq_sum a b _ (N := n) fun k hk ↦ lp.single_apply_ne 2 n 1 hk.ne',
    sum_eq_single_of_mem n (mem_range.2 (by omega)) fun k _ hk ↦ ?_]
  · rw [lp.single_apply_self, map_one, one_mul]
  · rw [lp.single_apply_ne 2 n 1 hk, map_zero, zero_mul]

-- Every element of the adjoint domain is sent by the adjoint to `τ v`.
private theorem coe_adjoint_jacobiMin_apply (v : (jacobiMin a b).adjoint.domain) :
    ⇑((jacobiMin a b).adjoint v) = jacobiExpr a b ⇑(v : ℓ²(ℕ, ℂ)) := by
  funext n
  have h := LinearPMap.adjoint_isFormalAdjoint (dense_jacobiMin_domain a b) v
    ⟨_, single_mem_jacobiMin_domain a b n⟩
  rw [lp.inner_single_right, RCLike.inner_apply', mul_one, ← inner_conj_symm,
    inner_jacobiMin_single] at h
  simpa using congrArg conj h

/-- The adjoint of the minimal Jacobi operator is the maximal Jacobi operator (Schmüdgen 2017,
Proposition 6.5; Schmüdgen 2012, Proposition 16.7). -/
@[simp]
theorem adjoint_jacobiMin : (jacobiMin a b).adjoint = jacobiMax a b := by
  have hle := (jacobiMin_isFormalAdjoint_jacobiMax a b).le_adjoint (dense_jacobiMin_domain a b)
  refine LinearPMap.ext (le_antisymm (fun v hv ↦ ?_) hle.1) fun v hv hv' ↦ lp.ext ?_
  · rw [jacobiMax_domain, mem_jacobiMaxDomain, ← coe_adjoint_jacobiMin_apply a b ⟨v, hv⟩]
    exact lp.memℓp _
  · rw [coe_adjoint_jacobiMin_apply, coe_jacobiMax_apply]

/-- The maximal Jacobi operator is closed, being an adjoint. -/
theorem jacobiMax_isClosed : (jacobiMax a b).IsClosed :=
  adjoint_jacobiMin a b ▸ LinearPMap.adjoint_isClosed (dense_jacobiMin_domain a b)

/-- The minimal operator is closable. -/
theorem isClosable_jacobiMin : (jacobiMin a b).IsClosable :=
  LinearPMap.isClosable_of_dense_adjoint_domain (dense_jacobiMin_domain a b) <| by
    rw [adjoint_jacobiMin]
    exact (dense_jacobiMin_domain a b).mono (jacobiMin_le_jacobiMax a b).1

/-- The closure of the minimal operator is the adjoint of the maximal operator. -/
theorem closure_jacobiMin : (jacobiMin a b).closure = (jacobiMax a b).adjoint := by
  rw [← LinearPMap.adjoint_adjoint_eq_closure (isClosable_jacobiMin a b)
    (dense_jacobiMin_domain a b), adjoint_jacobiMin]

/-- The adjoint of the closure of the minimal operator is the maximal operator. -/
@[simp]
theorem adjoint_closure_jacobiMin : (jacobiMin a b).closure.adjoint = jacobiMax a b := by
  rw [LinearPMap.adjoint_closure (dense_jacobiMin_domain a b), adjoint_jacobiMin]

/-! ### Green's formula -/

/-- Green's formula: for `u, v` in the maximal domain, the Wronskian `W(ū, v)ₙ` converges to the
boundary form `⟪T_max u, v⟫ - ⟪u, T_max v⟫` (Schmüdgen 2017, Proposition 6.5, in the convention
that the inner product is conjugate-linear in its first argument). -/
theorem tendsto_wronskian (u v : (jacobiMax a b).domain) :
    Tendsto (wronskian a (fun n ↦ conj ((u : ℓ²(ℕ, ℂ)) n)) ((v : ℓ²(ℕ, ℂ)) ·)) atTop
      (𝓝 (⟪jacobiMax a b u, (v : ℓ²(ℕ, ℂ))⟫_ℂ - ⟪(u : ℓ²(ℕ, ℂ)), jacobiMax a b v⟫_ℂ)) := by
  have h₁ := (lp.hasSum_inner (𝕜 := ℂ) (jacobiMax a b u) (v : ℓ²(ℕ, ℂ))).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have h₂ := (lp.hasSum_inner (𝕜 := ℂ) (u : ℓ²(ℕ, ℂ)) (jacobiMax a b v)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  refine (h₁.sub h₂).congr fun n ↦ ?_
  rw [← sum_jacobiExpr_mul_sub a b, Function.comp_apply, Function.comp_apply,
    ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply', RCLike.inner_apply', coe_jacobiMax_apply, coe_jacobiMax_apply,
    jacobiExpr_conj_apply]

/-! ### Checks -/

-- Check: `T_max e₀ = b₀ e₀ + a₀ e₁`.
example : jacobiMax a b ⟨lp.single 2 0 1, single_mem_jacobiMaxDomain a b 0⟩ =
    (b 0 : ℂ) • lp.single 2 0 1 + (a 0 : ℂ) • lp.single 2 1 1 := by
  ext k
  rcases k with _ | _ | k <;> simp [lp.single_apply]

-- Check: `e₀` lies in the minimal domain.
example : lp.single 2 0 (1 : ℂ) ∈ (jacobiMin a b).domain :=
  single_mem_jacobiMin_domain a b 0

end TauCeti.JacobiMatrix
