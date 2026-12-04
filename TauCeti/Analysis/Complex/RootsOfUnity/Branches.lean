/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RootsOfUnity.Descent
public import TauCeti.GroupTheory.Perm.Cycle.Enumeration
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Topology.Connected.FiniteFamily

/-!
# Labelled branches permuted by a rotation, and their orbits

Let `u₁, …, u_m : ℂ → X` be branches listing an unordered `m`-tuple of points of `X` that depends
on `ζ` only through `ζⁿ`, such as the roots of a polynomial family at the parameter `x + ζⁿ`, or
the points of a curve in a symmetric power at `x + ζⁿ`. If the branches are continuous on a disc
`ball 0 ρ` and take distinct values off its centre, then the rotation `ζ ↦ c ζ` by an `n`-th root
of unity permutes them: there is a permutation `σ` of the labels with `u_(σʲ i)(ζ) = u_i(cʲ ζ)`
on the whole disc, centre included (`TauCeti.exists_perm_pow_apply_eq_of_map_eq`).

When `c` is a primitive `n`-th root of unity, the cycles of `σ` are the local branches of the
`m`-tuple at the centre. Along a cycle of length `k`, the branch `u_a` is invariant under the
rotations by the `(n / k)`-th roots of unity, so it factors through `ζ ↦ ζ^(n / k)` by its descent
`v = TauCeti.descendPow (n / k) u_a`:

* `k` divides `n` (`TauCeti.minimalPeriod_dvd_and_pos_and_div_ne_zero`), and `u_a` is invariant
  under the `(n / k)`-th roots of unity
  (`TauCeti.apply_rootsOfUnity_smul_eq_of_apply_pow_eq`);
* the `m`-tuple at `ζ` consists, with multiplicity, of the values of the descended branches at
  the `k`-th roots of `ζⁿ`, one cycle at a time
  (`TauCeti.map_univ_eq_sum_map_nthRoots_descendPow`);
* each `t ↦ (tᵏ, v(t))` is injective (`TauCeti.injOn_pow_descendPow`), and the descended branches
  of different cycles meet only over `t = 0` (`TauCeti.pow_descendPow_ne_of_not_sameCycle`).

These are the combinatorial steps of the normalization of such an `m`-tuple across a collision
at the centre. They are used for the roots of the Newton coefficient equation in
`TauCeti.Analysis.Complex.Wirtinger.Root.Normalization` and for holomorphic curves in a
symmetric power in `TauCeti.Geometry.Manifold.SymmetricPower.Puiseux`.
-/

public section

open Finset Metric Polynomial Set

namespace TauCeti

variable {X : Type*} {m n : ℕ} {ρ : ℝ} {c : ℂ} {u : Fin m → ℂ → X} {σ : Equiv.Perm (Fin m)}

/-- **Rotation permutes labelled branches.** Let `u_i` be continuous branches on `ball 0 ρ` with
values in a Hausdorff space, distinct off the centre, and suppose that rotating the parameter by
`c`, with `‖c‖ = 1`, does not change the unordered tuple of their values. Then there is a
permutation `σ` of the labels with `u_(σʲ i)(ζ) = u_i(cʲ ζ)` on the whole disc, centre
included. -/
theorem exists_perm_pow_apply_eq_of_map_eq [TopologicalSpace X] [T2Space X] (hρ : 0 < ρ)
    (hc : ‖c‖ = 1) (huc : ∀ i, ContinuousOn (u i) (ball 0 ρ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ)
    (hrot : ∀ ζ ∈ ball (0 : ℂ) ρ,
      univ.val.map (fun i ↦ u i (c * ζ)) = univ.val.map fun i ↦ u i ζ) :
    ∃ σ : Equiv.Perm (Fin m), ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ) := by
  classical
  have hcball (j : ℕ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) : c ^ j * ζ ∈ ball (0 : ℂ) ρ := by
    simpa [hc] using hζ
  set S := ball (0 : ℂ) ρ \ {0}
  have hSball : S ⊆ ball 0 ρ := sdiff_subset
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcS {ζ : ℂ} (hζ : ζ ∈ S) : c * ζ ∈ S :=
    ⟨by simpa using hcball 1 hζ.1, mul_ne_zero hc0 hζ.2⟩
  have := Subtype.preconnectedSpace
    (isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) (0 : ℂ) hρ
      |>.isConnected.isPreconnected)
  -- off the centre, each rotated branch is one of the branches
  have hmem (i : Fin m) (ζ : S) : u i (c * ζ) ∈ range fun j ↦ u j ζ := by
    have h : u i (c * ζ) ∈ univ.val.map fun j ↦ u j ζ := by
      rw [← hrot ζ ζ.property.1]
      exact Multiset.mem_map_of_mem _ (mem_univ_val i)
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 h
    exact ⟨j, hj⟩
  have hρ2 : ((ρ / 2 : ℝ) : ℂ) ∈ S :=
    ⟨by simp [abs_of_pos hρ]; linarith, by simpa using hρ.ne'⟩
  choose p hp using fun i ↦ hmem i ⟨_, hρ2⟩
  -- the punctured disc is connected and the branches are distinct there, so the label is constant
  have hS (i : Fin m) (ζ : ℂ) (hζ : ζ ∈ S) : u (p i) ζ = u i (c * ζ) :=
    congrFun (eq_of_continuous_mem_range (r := fun j (ζ : S) ↦ u j ζ)
      (f := fun ζ : S ↦ u i (c * ζ)) (fun j ↦ ((huc j).mono hSball).domRestrict)
      ((((huc i).comp (continuous_const_mul c).continuousOn fun _ hζ ↦ by
        simpa using hcball 1 hζ).mono hSball).domRestrict)
      (fun ζ j hj ↦ hinj ζ ζ.property.1 ζ.property.2 hj) (hmem i) (hp i)) ⟨ζ, hζ⟩
  -- the centre is in the closure of the punctured disc
  have hball (i : Fin m) : EqOn (u (p i)) (fun ζ ↦ u i (c * ζ)) (ball 0 ρ) :=
    EqOn.of_subset_closure (hS i) (huc _)
      ((huc i).comp (continuous_const_mul c).continuousOn fun _ hζ ↦ by
        simpa using hcball 1 hζ) hSball
      (by
        simp only [S, Set.sdiff_eq]
        exact (dense_compl_singleton (0 : ℂ)).open_subset_closure_inter isOpen_ball)
  have hpinj : Function.Injective p := fun i i' h ↦
    hinj _ (hcS hρ2).1 (hcS hρ2).2 (by simp only; rw [← hS i _ hρ2, ← hS i' _ hρ2, h])
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 hpinj), fun j ↦ ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    intro i ζ hζ
    rw [pow_succ, Equiv.Perm.mul_apply, ih _ ζ hζ, Equiv.ofBijective_apply,
      hball i (hcball j hζ), pow_succ', mul_assoc]

/-- Under a rotation of the labels as in `TauCeti.exists_perm_pow_apply_eq_of_map_eq`, by a
primitive `n`-th root of unity, every label comes back to itself after `n` rotations: the length
`k` of its cycle divides `n`, and `k` and `n / k` are positive. -/
theorem minimalPeriod_dvd_and_pos_and_div_ne_zero (hρ : 0 < ρ) (hc : IsPrimitiveRoot c n)
    (hn : n ≠ 0) (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) (i : Fin m) :
    Function.minimalPeriod σ i ∣ n ∧ 0 < Function.minimalPeriod σ i ∧
      n / Function.minimalPeriod σ i ≠ 0 := by
  have hζ : ((ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hk : Function.minimalPeriod σ i ∣ n :=
    (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := i)).1 <|
    hinj _ hζ (by simpa using hρ.ne') (a₁ := (σ ^ n) i) (a₂ := i) (by
      simp only
      rw [hσ n i _ hζ, hc.pow_eq_one, one_mul])
  have hk0 := Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hn)
  exact ⟨hk, hk0, (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hk) hk0).ne'⟩

/-- Two parameters `ζ ≠ 0` and `ζ'` with the same `n`-th power differ by a rotation `cʲ`; if the
labels `a` and `a'` carry the same value at them, then `σʲ` carries `a'` to `a`. -/
theorem exists_pow_apply_eq_and_eq_mul_of_apply_eq (hc : IsPrimitiveRoot c n) (hn : n ≠ 0)
    (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) {a a' : Fin m}
    {ζ ζ' : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) (hζ0 : ζ ≠ 0) (hpow : ζ' ^ n = ζ ^ n)
    (h : u a' ζ' = u a ζ) :
    ∃ j, (σ ^ j) a' = a ∧ ζ' = c ^ j * ζ := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨j, -, hj⟩ := hc.eq_pow_of_pow_eq_one (ξ := ζ' / ζ)
    (by rw [div_pow, hpow, div_self (pow_ne_zero _ hζ0)])
  have hζ' : ζ' = c ^ j * ζ := by rw [hj, div_mul_cancel₀ _ hζ0]
  refine ⟨j, hinj ζ hζ hζ0 (a₁ := (σ ^ j) a') (a₂ := a) ?_, hζ'⟩
  simp only
  rw [hσ j a' ζ hζ, ← hζ', h]

/-- **The branch of a cycle is invariant.** With `k` the length of the cycle of `a`, the branch
`u_a` is invariant under the rotations by the `(n / k)`-th roots of unity: they are the powers of
`cᵏ`, and `σᵏ` fixes `a`. So `u_a` descends through `ζ ↦ ζ^(n / k)` (`TauCeti.descendPow`). -/
theorem apply_rootsOfUnity_smul_eq_of_apply_pow_eq (hρ : 0 < ρ) (hc : IsPrimitiveRoot c n)
    (hn : n ≠ 0) (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) (a : Fin m)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) (ξ : rootsOfUnity (n / Function.minimalPeriod σ a) ℂ) :
    u a (ξ • ζ) = u a ζ := by
  obtain ⟨hk, -, hd⟩ := minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hn hσ hinj a
  have : NeZero (n / Function.minimalPeriod σ a) := ⟨hd⟩
  -- `ξ` is a power of the primitive `(n / k)`-th root of unity `cᵏ`
  obtain ⟨j, -, hj⟩ := (hc.pow (Nat.pos_of_ne_zero hn) (Nat.mul_div_cancel' hk).symm)
    |>.eq_pow_of_pow_eq_one (ξ := ((ξ : ℂˣ) : ℂ))
    (by rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ξ.prop, Units.val_one])
  rw [Subgroup.smul_def, Units.smul_def, smul_eq_mul, ← hj, ← pow_mul, ← hσ _ _ _ hζ,
    ← Equiv.Perm.smul_def, (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := a)
      (n := Function.minimalPeriod σ a * j)).2 (dvd_mul_right _ j)]

/-- The descended branch of `a` reads `u_a` on the disc `ball 0 ρⁿ`: each `t` there is `ζᵈ` for
some `ζ ∈ ball 0 ρ`, `d = n / k` with `k` the length of the cycle of `a`, and then `tᵏ = ζⁿ` and
the descended branch takes the value `u_a(ζ)` at `t`. -/
theorem exists_pow_eq_and_descendPow_eq (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : IsPrimitiveRoot c n)
    (hn : n ≠ 0) (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) (a : Fin m)
    [NeZero (n / Function.minimalPeriod σ a)] {t : ℂ} (ht : t ∈ ball (0 : ℂ) (ρ ^ n)) :
    ∃ ζ ∈ ball (0 : ℂ) ρ, ζ ^ (n / Function.minimalPeriod σ a) = t ∧
      t ^ Function.minimalPeriod σ a = ζ ^ n ∧
      descendPow (n / Function.minimalPeriod σ a) (u a) t = u a ζ := by
  have ht' : t ∈ (· ^ (n / Function.minimalPeriod σ a)) '' ball (0 : ℂ) ρ := by
    rw [image_pow_ball hρ.le]
    exact ball_subset_ball (pow_le_pow_of_le_one hρ.le hρ1 (Nat.div_le_self n _)) ht
  obtain ⟨ζ, hζ, rfl⟩ := ht'
  refine ⟨ζ, hζ, rfl, ?_,
    descendPow_pow (apply_rootsOfUnity_smul_eq_of_apply_pow_eq hρ hc hn hσ hinj a hζ)⟩
  rw [← pow_mul,
    Nat.div_mul_cancel (minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hn hσ hinj a).1]

/-- **Distinct descended branches do not meet off the centre, and each is injective.** If the
descended branches of labels `a` and `a'` take the same value at points `t ≠ 0` and `t'` of
`ball 0 ρⁿ` with `tᵏ = t'ᵏ'`, for the cycle lengths `k` and `k'`, then `a` and `a'` lie on the
same cycle of `σ`, and if `a = a'` then `t = t'`. -/
theorem sameCycle_and_eq_of_descendPow_eq (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc : IsPrimitiveRoot c n) (hn : n ≠ 0)
    (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ)
    [∀ i, NeZero (n / Function.minimalPeriod σ i)] {a a' : Fin m}
    {t t' : ℂ} (ht : t ∈ ball (0 : ℂ) (ρ ^ n)) (ht' : t' ∈ ball (0 : ℂ) (ρ ^ n)) (ht0 : t ≠ 0)
    (hpow : t' ^ Function.minimalPeriod σ a' = t ^ Function.minimalPeriod σ a)
    (h : descendPow (n / Function.minimalPeriod σ a') (u a') t' =
      descendPow (n / Function.minimalPeriod σ a) (u a) t) :
    σ.SameCycle a' a ∧ (a' = a → t' = t) := by
  obtain ⟨ζ, hζ, hζt, htζ, hvζ⟩ := exists_pow_eq_and_descendPow_eq hρ hρ1 hc hn hσ hinj a ht
  obtain ⟨ζ', -, hζt', htζ', hvζ'⟩ := exists_pow_eq_and_descendPow_eq hρ hρ1 hc hn hσ hinj a' ht'
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact ht0 ((pow_eq_zero_iff
      (minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hn hσ hinj a).2.1.ne').1
        (htζ.trans (zero_pow hn)))
  obtain ⟨j, hj, hζ'⟩ := exists_pow_apply_eq_and_eq_mul_of_apply_eq hc hn hσ hinj hζ hζ0
    (by rw [← htζ', hpow, htζ]) (by rw [← hvζ', ← hvζ, h])
  refine ⟨⟨j, by simpa using hj⟩, fun haa ↦ ?_⟩
  subst haa
  -- `σʲ` fixes `a`, so `j` is a multiple of the cycle length `k` and `cʲ` is a `d`-th root of 1
  obtain ⟨l, rfl⟩ : Function.minimalPeriod σ a' ∣ j :=
    (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := a')).1 hj
  set k := Function.minimalPeriod σ a'
  have hcl : (c ^ (k * l) * ζ) ^ (n / k) = (c ^ (k * (n / k))) ^ l * ζ ^ (n / k) := by ring
  rw [← hζt', ← hζt, hζ', hcl,
    Nat.mul_div_cancel' (minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hn hσ hinj a').1,
    hc.pow_eq_one, one_pow, one_mul]

/-- **The descended branch of a cycle is injective.** With `k` the length of the cycle of `a`, the
map `t ↦ (tᵏ, v(t))`, `v` the descended branch of `a`, is injective on `ball 0 ρⁿ`. -/
theorem injOn_pow_descendPow (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : IsPrimitiveRoot c n) (hn : n ≠ 0)
    (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ)
    [∀ i, NeZero (n / Function.minimalPeriod σ i)] (a : Fin m) :
    InjOn (fun t ↦ (t ^ Function.minimalPeriod σ a,
      descendPow (n / Function.minimalPeriod σ a) (u a) t)) (ball 0 (ρ ^ n)) := by
  intro t ht t' ht' htt'
  obtain ⟨hpow, hv⟩ := Prod.ext_iff.1 htt'
  rcases eq_or_ne t 0 with rfl | ht0
  · have hk0 := (minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hn hσ hinj a).2.1
    exact ((pow_eq_zero_iff hk0.ne').1 (hpow.symm.trans (zero_pow hk0.ne'))).symm
  exact ((sameCycle_and_eq_of_descendPow_eq hρ hρ1 hc hn hσ hinj ht ht' ht0 hpow.symm
    hv.symm).2 rfl).symm

/-- **Descended branches of distinct cycles meet only over the centre.** If `a` and `a'` lie on
distinct cycles of `σ`, of lengths `k` and `k'`, then the maps `t ↦ (tᵏ, v(t))` and
`t ↦ (tᵏ', v'(t))` of their descended branches take no common value at a point `t ≠ 0`. -/
theorem pow_descendPow_ne_of_not_sameCycle (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc : IsPrimitiveRoot c n) (hn : n ≠ 0)
    (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ)
    [∀ i, NeZero (n / Function.minimalPeriod σ i)] {a a' : Fin m} (haa' : ¬σ.SameCycle a' a)
    {t t' : ℂ} (ht : t ∈ ball (0 : ℂ) (ρ ^ n)) (ht' : t' ∈ ball (0 : ℂ) (ρ ^ n)) (ht0 : t ≠ 0) :
    (t ^ Function.minimalPeriod σ a, descendPow (n / Function.minimalPeriod σ a) (u a) t) ≠
      (t' ^ Function.minimalPeriod σ a', descendPow (n / Function.minimalPeriod σ a') (u a') t') :=
  fun htt' ↦ haa' (sameCycle_and_eq_of_descendPow_eq hρ hρ1 hc hn hσ hinj ht ht' ht0
    (Prod.ext_iff.1 htt').1.symm (Prod.ext_iff.1 htt').2.symm).1

/-- **The descended branches list the tuple.** For `ζ ∈ ball 0 ρ`, the values of the branches at
`ζ` are, with multiplicity, the values of the descended branches at the `k`-th roots of `ζⁿ`, over
the cycles of `σ` with representatives `q.out` and lengths `k`. -/
theorem map_univ_eq_sum_map_nthRoots_descendPow
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ))]
    (hρ : 0 < ρ) (hc : IsPrimitiveRoot c n) (hn : n ≠ 0)
    (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ)
    [∀ i, NeZero (n / Function.minimalPeriod σ i)] {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) :
    univ.val.map (fun i ↦ u i ζ) = ∑ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
      (nthRoots (Function.minimalPeriod σ q.out) (ζ ^ n)).map
        (descendPow (n / Function.minimalPeriod σ q.out) (u q.out)) := by
  have hsum {ι : Type} (s : Finset ι) (f : ι → X) :
      ∑ i ∈ s, ({f i} : Multiset X) = s.val.map f := by
    rw [sum_eq_multiset_sum, ← Multiset.sum_map_singleton (s.val.map f), Multiset.map_map,
      Function.comp_def]
  rw [← hsum, ← σ.sum_quotient_sameCycle_sum_range]
  refine sum_congr rfl fun q _ ↦ ?_
  have hk := (minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hn hσ hinj q.out).1
  set k := Function.minimalPeriod σ q.out
  have hnk : n = n / k * k := (Nat.div_mul_cancel hk).symm
  rw [(hc.pow (Nat.pos_of_ne_zero hn) hnk).nthRoots_eq (α := ζ ^ (n / k))
    (by rw [← pow_mul, ← hnk]), Multiset.map_map, hsum, range_val]
  refine Multiset.map_congr rfl fun j _ ↦ ?_
  have hcζ : c ^ j * ζ ∈ ball (0 : ℂ) ρ := by simpa [hc.norm'_eq_one hn] using hζ
  have hpow : (c ^ (n / k)) ^ j * ζ ^ (n / k) = (c ^ j * ζ) ^ (n / k) := by ring
  rw [Function.comp_apply, hpow,
    descendPow_pow (apply_rootsOfUnity_smul_eq_of_apply_pow_eq hρ hc hn hσ hinj _ hcζ),
    hσ j _ ζ hζ]

end TauCeti
