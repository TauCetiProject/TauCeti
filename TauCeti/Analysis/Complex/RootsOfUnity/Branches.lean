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
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Topology.Connected.FiniteFamily

/-!
# Labelled branches permuted by a rotation, and their orbits

Let `u₁, …, u_m : ℂ → X` be branches listing an unordered `m`-tuple of points of `X` that depends
on `ζ` only through `ζⁿ`, such as the roots of a polynomial family at the parameter `x + ζⁿ`, or
the points of a curve in a symmetric power at `x + ζⁿ`. If the branches are continuous on a disc
`ball 0 ρ` and take distinct values off its centre, then the rotation `ζ ↦ c ζ` by an `n`-th root
of unity permutes them: there is a permutation `σ` of the labels with `u_(σʲ i)(ζ) = u_i(cʲ ζ)`
on the whole disc, centre included (`TauCeti.exists_perm_pow_apply_eq_of_map_eq`,
`TauCeti.exists_perm_pow_apply_eq_of_map_eq_pow`). The same holds for branches on `U ×ˢ ball 0 ρ`
depending on a parameter in a preconnected set `U`
(`TauCeti.exists_perm_apply_eq_apply_mul_of_map_eq`). The base point of these connectedness
arguments is the real point `ρ / 2` of the punctured disc
(`TauCeti.ofReal_half_mem_ball_sdiff_zero`).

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

Together these give the normalization of such an `m`-tuple across a collision at the centre
(`TauCeti.eq_sum_map_nthRoots_descendPow`). It is used for the roots of the Newton coefficient
equation in `TauCeti.Analysis.Complex.Wirtinger.Root.Normalization` and for holomorphic curves in
a symmetric power in `TauCeti.Geometry.Manifold.SymmetricPower.Puiseux`; the parametrized
permutation is used for Puiseux splittings in `TauCeti.Analysis.Polynomial.Puiseux.Contact`.
-/

public section

open Finset Metric Polynomial Set

namespace TauCeti

variable {X : Type*} {m n : ℕ} {ρ : ℝ} {c : ℂ} {u : Fin m → ℂ → X} {σ : Equiv.Perm (Fin m)}

/-- For `0 < ρ`, the real point `ρ / 2` lies in the punctured disc of radius `ρ` about `0`. -/
theorem ofReal_half_mem_ball_sdiff_zero (hρ : 0 < ρ) :
    ((ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ \ {0} := by
  refine ⟨?_, by simpa using hρ.ne'⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

/-- **Rotation permutes labelled branches over a parameter set.** Let `u_i` be continuous branches
on `U ×ˢ ball 0 ρ`, for a preconnected `U`, with values in a Hausdorff space and distinct off
`U ×ˢ {0}`, and suppose that rotating the disc coordinate by `c`, with `‖c‖ = 1`, does not change
the unordered tuple of their values. Then there is a permutation `σ` of the labels with
`u_(σ i)(x, ζ) = u_i(x, c ζ)` on the whole of `U ×ˢ ball 0 ρ`, including `U ×ˢ {0}`. -/
theorem exists_perm_apply_eq_apply_mul_of_map_eq {E : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [T2Space X] {U : Set E} {u : Fin m → E × ℂ → X} (hU : IsPreconnected U)
    (hρ : 0 < ρ) (hc : ‖c‖ = 1) (huc : ∀ i, ContinuousOn (u i) (U ×ˢ ball 0 ρ))
    (hinj : ∀ b ∈ U ×ˢ (ball (0 : ℂ) ρ \ {0}), Function.Injective fun i ↦ u i b)
    (hrot : ∀ b ∈ U ×ˢ ball (0 : ℂ) ρ,
      univ.val.map (fun i ↦ u i (b.1, c * b.2)) = univ.val.map fun i ↦ u i b) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, ∀ b ∈ U ×ˢ ball (0 : ℂ) ρ, u (σ i) b = u i (b.1, c * b.2) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, by simp⟩
  set S := U ×ˢ (ball (0 : ℂ) ρ \ {0})
  set T := U ×ˢ ball (0 : ℂ) ρ
  set κ : E × ℂ → E × ℂ := fun b ↦ (b.1, c * b.2)
  have hST : S ⊆ T := prod_mono subset_rfl sdiff_subset
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hκT : MapsTo κ T T := mapsTo_prodMk_smul_ball hc
  have hκS : MapsTo κ S S := fun b hb ↦
    ⟨(hκT (hST hb)).1, (hκT (hST hb)).2, mul_ne_zero hc0 hb.2.2⟩
  have huκ (i : Fin m) : ContinuousOn (fun b ↦ u i (κ b)) T :=
    (huc i).comp (by fun_prop : Continuous κ).continuousOn hκT
  have := Subtype.preconnectedSpace (hU.prod
    (isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) (0 : ℂ) hρ
      |>.isConnected.isPreconnected))
  -- off `U ×ˢ {0}`, each rotated branch is one of the branches
  have hmem (i : Fin m) (b : S) : u i (κ b) ∈ range fun j ↦ u j b := by
    have h : u i (κ b) ∈ univ.val.map fun j ↦ u j b := by
      rw [← hrot b (hST b.property)]
      exact Multiset.mem_map_of_mem _ (mem_univ_val i)
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 h
    exact ⟨j, hj⟩
  have hb₀ : (x₀, ((ρ / 2 : ℝ) : ℂ)) ∈ S := ⟨hx₀, ofReal_half_mem_ball_sdiff_zero hρ⟩
  choose p hp using fun i ↦ hmem i ⟨_, hb₀⟩
  -- `S` is connected and the branches are distinct there, so the label is constant
  have hS (i : Fin m) : EqOn (u (p i)) (fun b ↦ u i (κ b)) S := fun b hb ↦
    congrFun (eq_of_continuous_mem_range (r := fun j (b : S) ↦ u j b)
      (f := fun b : S ↦ u i (κ b)) (fun j ↦ ((huc j).mono hST).domRestrict)
      ((huκ i).mono hST).domRestrict (fun b j hj ↦ hinj b b.property hj) (hmem i) (hp i))
      ⟨b, hb⟩
  -- `U ×ˢ {0}` is in the closure of `S`
  have hdense : T ⊆ closure S := by
    rw [closure_prod_eq, Set.sdiff_eq]
    exact prod_mono subset_closure
      ((dense_compl_singleton (0 : ℂ)).open_subset_closure_inter isOpen_ball)
  have hpinj : Function.Injective p := fun i i' h ↦ hinj _ (hκS hb₀)
    ((hS i hb₀).symm.trans ((congrArg (fun k ↦ u k _) h).trans (hS i' hb₀)))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 hpinj), fun i ↦
    (hS i).of_subset_closure (huc _) (huκ i) hST hdense⟩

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
  have hcball (j : ℕ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) : c ^ j * ζ ∈ ball (0 : ℂ) ρ := by
    simpa [hc] using hζ
  obtain ⟨σ, hσ⟩ := exists_perm_apply_eq_apply_mul_of_map_eq (U := (univ : Set Unit))
    (u := fun i b ↦ u i b.2) isPreconnected_univ hρ hc
    (fun i ↦ (huc i).comp continuous_snd.continuousOn fun _ hb ↦ hb.2)
    (fun b hb ↦ hinj b.2 hb.2.1 hb.2.2) fun b hb ↦ hrot b.2 hb.2
  have hσ' (i : Fin m) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) ρ) : u (σ i) ζ = u i (c * ζ) :=
    hσ i ((), ζ) ⟨trivial, hζ⟩
  refine ⟨σ, fun j ↦ ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    intro i ζ hζ
    rw [pow_succ, Equiv.Perm.mul_apply, ih _ ζ hζ, hσ' i _ (hcball j hζ), pow_succ', mul_assoc]

/-- **Rotation permutes branches listing a tuple of `ζⁿ`.** Let `u_i` be continuous branches on
`ball 0 ρ` with values in a Hausdorff space, distinct off the centre, listing a tuple `g(ζⁿ)` that
depends on `ζ` only through `ζⁿ`. Then the rotation by an `n`-th root of unity `c` permutes them:
there is a permutation `σ` of the labels with `u_(σʲ i)(ζ) = u_i(cʲ ζ)` on the whole disc. -/
theorem exists_perm_pow_apply_eq_of_map_eq_pow [TopologicalSpace X] [T2Space X]
    {g : ℂ → Multiset X} (hρ : 0 < ρ) (hc : c ^ n = 1) (hn : n ≠ 0)
    (huc : ∀ i, ContinuousOn (u i) (ball 0 ρ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ)
    (hg : ∀ ζ ∈ ball (0 : ℂ) ρ, g (ζ ^ n) = univ.val.map fun i ↦ u i ζ) :
    ∃ σ : Equiv.Perm (Fin m), ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ) :=
  have hc1 : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hc hn
  exists_perm_pow_apply_eq_of_map_eq hρ hc1 huc hinj fun ζ hζ ↦ by
    rw [← hg ζ hζ, ← hg _ (by simpa [hc1] using hζ), mul_pow, hc, one_mul]

/-- Under a rotation of the labels as in `TauCeti.exists_perm_pow_apply_eq_of_map_eq`, by a
primitive `n`-th root of unity, every label comes back to itself after `n` rotations: the length
`k` of its cycle divides `n`, and `k` and `n / k` are positive. -/
theorem minimalPeriod_dvd_and_pos_and_div_ne_zero (hρ : 0 < ρ) (hc : IsPrimitiveRoot c n)
    (hn : n ≠ 0) (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) (i : Fin m) :
    Function.minimalPeriod σ i ∣ n ∧ 0 < Function.minimalPeriod σ i ∧
      n / Function.minimalPeriod σ i ≠ 0 := by
  obtain ⟨hζ, hζ0⟩ := ofReal_half_mem_ball_sdiff_zero hρ
  have hk : Function.minimalPeriod σ i ∣ n :=
    (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := i)).1 <|
    hinj _ hζ hζ0 (a₁ := (σ ^ n) i) (a₂ := i) (by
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
  obtain ⟨ζ, hζ, rfl⟩ :=
    ball_subset_image_pow_ball hρ.le hρ1 (Nat.div_le_self n (Function.minimalPeriod σ a)) ht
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

/-- A `k`-th root of a point of the disc of radius `δⁿ` about `0`, for `0 ≤ δ ≤ 1` and
`0 < k ≤ n`, lies in the disc of radius `δ`. -/
theorem mem_ball_of_mem_nthRoots {δ : ℝ} {k : ℕ} {s τ : ℂ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hk : 0 < k) (hkn : k ≤ n) (hs : s ∈ ball (0 : ℂ) (δ ^ n)) (hτ : τ ∈ nthRoots k s) :
    τ ∈ ball (0 : ℂ) δ := by
  rw [mem_nthRoots hk] at hτ
  rw [mem_ball_zero_iff] at hs ⊢
  rw [← hτ, norm_pow] at hs
  exact (pow_lt_pow_iff_left₀ (norm_nonneg τ) hδ hk.ne').1
    (hs.trans_le (pow_le_pow_of_le_one hδ hδ1 hkn))

/-- **The normalization of a tuple listed by rotated branches.** Let the branches `u_i` list the
tuple `g(ζⁿ)` on `ball 0 ρ`, `0 < ρ ≤ 1`, with distinct values off the centre, and let the
rotation by a primitive `n`-th root of unity `c` act on their labels by `σ`. For a cycle `q` of
`σ`, with representative `q.out`, let `k_q` be its length and `v_q` the descended branch
`TauCeti.descendPow (n / k_q) u_(q.out)`. Then, for `0 < δ ≤ ρⁿ`:

* every `k_q` is positive, and the `k_q` sum to `m`;
* for `s ∈ ball 0 (δ ^ (m + 1))`, `g(s)` consists, with multiplicity, of the values `v_q(τ)` at
  the `k_q`-th roots `τ` of `s`, over all cycles `q`, and these roots lie in `ball 0 δ`;
* for `τ ∈ ball 0 δ`, `v_q(τ)` is a point of `g(τ ^ k_q)`;
* each `τ ↦ (τ ^ k_q, v_q(τ))` is injective on `ball 0 δ`, and those of distinct cycles meet
  only over `0`. -/
theorem eq_sum_map_nthRoots_descendPow [Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ))]
    {g : ℂ → Multiset X} {δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : IsPrimitiveRoot c n)
    (hn : n ≠ 0) (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ)
    [∀ i, NeZero (n / Function.minimalPeriod σ i)]
    (hg : ∀ ζ ∈ ball (0 : ℂ) ρ, g (ζ ^ n) = univ.val.map fun i ↦ u i ζ) (hδ : 0 < δ)
    (hδρ : δ ≤ ρ ^ n) :
    (∀ q : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < Function.minimalPeriod σ q.out) ∧
      ∑ q : Quotient (Equiv.Perm.SameCycle.setoid σ), Function.minimalPeriod σ q.out = m ∧
      (∀ s ∈ ball (0 : ℂ) (δ ^ (m + 1)), g s = ∑ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
        (nthRoots (Function.minimalPeriod σ q.out) s).map
          (descendPow (n / Function.minimalPeriod σ q.out) (u q.out))) ∧
      (∀ q : Quotient (Equiv.Perm.SameCycle.setoid σ), ∀ s ∈ ball (0 : ℂ) (δ ^ (m + 1)),
        ∀ τ ∈ nthRoots (Function.minimalPeriod σ q.out) s, τ ∈ ball (0 : ℂ) δ) ∧
      (∀ q : Quotient (Equiv.Perm.SameCycle.setoid σ), ∀ τ ∈ ball (0 : ℂ) δ,
        descendPow (n / Function.minimalPeriod σ q.out) (u q.out) τ ∈
          g (τ ^ Function.minimalPeriod σ q.out)) ∧
      (∀ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
        InjOn (fun τ ↦ (τ ^ Function.minimalPeriod σ q.out,
          descendPow (n / Function.minimalPeriod σ q.out) (u q.out) τ)) (ball 0 δ)) ∧
      ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid σ), q ≠ q' →
        ∀ τ ∈ ball (0 : ℂ) δ, ∀ τ' ∈ ball (0 : ℂ) δ, τ ≠ 0 →
          (τ ^ Function.minimalPeriod σ q.out,
            descendPow (n / Function.minimalPeriod σ q.out) (u q.out) τ) ≠
          (τ' ^ Function.minimalPeriod σ q'.out,
            descendPow (n / Function.minimalPeriod σ q'.out) (u q'.out) τ') := by
  have hk0 (i : Fin m) := (minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hn hσ hinj i).2.1
  have hδ1 : δ ≤ 1 := hδρ.trans (pow_le_one₀ hρ.le hρ1)
  have hδn : ball (0 : ℂ) δ ⊆ ball 0 (ρ ^ n) := ball_subset_ball hδρ
  refine ⟨fun q ↦ hk0 q.out, ?_, fun s hs ↦ ?_, fun q s hs τ hτ ↦ mem_ball_of_mem_nthRoots hδ.le
      hδ1 (hk0 q.out) (Function.minimalPeriod_le_card.trans_eq (Fintype.card_fin m)
        |>.trans m.le_succ) hs hτ,
    fun q τ hτ ↦ ?_, fun q ↦ (injOn_pow_descendPow hρ hρ1 hc hn hσ hinj q.out).mono hδn,
    fun q q' hqq' τ hτ τ' hτ' hτ0 ↦ pow_descendPow_ne_of_not_sameCycle hρ hρ1 hc hn hσ hinj
      (fun h ↦ hqq' (Quotient.out_equiv_out.1 h.symm)) (hδn hτ) (hδn hτ') hτ0⟩
  · -- the lengths of the cycles of `σ` sum to the number of labels
    simpa using σ.sum_quotient_sameCycle_sum_range fun _ ↦ (1 : ℕ)
  · -- each `s` near `0` is `ζⁿ` for some `ζ ∈ ball 0 ρ`
    have : NeZero n := ⟨hn⟩
    obtain ⟨ζ, hζ, rfl⟩ := ball_subset_image_pow_ball hρ.le hρ1 le_rfl
      (ball_subset_ball ((pow_le_of_le_one hδ.le hδ1 m.succ_ne_zero).trans hδρ) hs)
    rw [hg ζ hζ]
    exact map_univ_eq_sum_map_nthRoots_descendPow hρ hc hn hσ hinj hζ
  · obtain ⟨ζ, hζ, -, hτk, hvζ⟩ :=
      exists_pow_eq_and_descendPow_eq hρ hρ1 hc hn hσ hinj q.out (hδn hτ)
    rw [hvζ, hτk, hg ζ hζ]
    exact Multiset.mem_map_of_mem _ (mem_univ_val _)

end TauCeti
