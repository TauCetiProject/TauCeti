/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Analysis.Polynomial.MultipleRoots.ContDiff
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Root branches of constant multiplicity of the Newton coefficient equation

Let `b₁, …, b_m` be complex functions on a complex normed space `V`, and let `R(y)` be the multiset
of the `m` roots of `P_y(W) = Wᵐ - b₁(y) W^(m-1) + ⋯ + (-1)ᵐ b_m(y)`, so that `b_j(y) = e_j(R(y))`.
Suppose the `b_j` solve the equation of the elementary symmetric functions of `m` solutions of a
real Cauchy–Riemann operator `D_C = \bar∂ + ν W + μ \bar W`,

`\bar∂ b_j + j ν b_j + (∑_{w ∈ R} \bar w e_{j-1}(R ∖ w)) μ = 0`,  `1 ≤ j ≤ m`.

Where the roots are simple they are the values of `Cⁿ` branches solving `D_C v = 0`
(`TauCeti.exists_root_branches_conjWirtingerDeriv_add_add_eq_zero_of_nodup`). This file treats
repeated roots whose multiplicities do not change, as along a multiply covered component of the
limiting curve, where two roots coincide on a whole open set and the discriminant vanishes
identically.

* `TauCeti.conjWirtingerDeriv_esymm_map`: for differentiable functions `v_i`, indexed by a
  multiset `s` with repetitions,
  `\bar∂ e_{k+1}(v(s)) = ∑_{i ∈ s} e_k(v(s ∖ i)) \bar∂ v_i`.
* `TauCeti.conjWirtingerDeriv_add_add_eq_zero_of_eventually_eq_map`: if near `y` the roots are
  `R = v(s)` for differentiable `v_i` with distinct values `v_i(y)`, `i ∈ s`, then every `v_i`
  solves `D_C v_i = 0` at `y`. By the formula above, Euler's identity
  `∑_{i ∈ s} v_i e_k(v(s ∖ i)) = (k + 1) e_{k+1}(v(s))` (`Multiset.sum_map_mul_esymm_map_erase`) and
  the reindexing of `R ∖ v_i` as `v(s ∖ i)`, the equation reads
  `∑_{i ∈ s} e_{j-1}(v(s ∖ i)) D_C v_i = 0` for `1 ≤ j ≤ m`. This triangular system has only the
  zero solution, repetitions in `s` included
  (`Multiset.eq_zero_of_forall_sum_map_esymm_map_erase_smul_eq_zero`).
* `TauCeti.contDiffAt_and_eventually_conjWirtingerDeriv_add_add_eq_zero_of_eventually_eq_map`:
  if the `b_j` are `Cⁿ` at `x`, `n ≠ 0`, and near `x` the roots are `R(y) = {v_w(y) | w ∈ R(x)}`
  for branches `v_w` continuous at `x` with `v_w(x) = w`, then each branch is `Cⁿ` at `x` and solves
  `D_C v_w = 0` near `x`. A branch through a root `w` of multiplicity `k` is a root of
  multiplicity `k` of `P_y` for every `y` near `x`, since nearby the branches through distinct roots
  stay distinct; so it is `Cⁿ` by
  `TauCeti.Polynomial.contDiffAt_of_eventually_rootMultiplicity_eq`.
* `TauCeti.exists_root_branches_conjWirtingerDeriv_add_add_eq_zero_of_card_toFinset_le`: such
  branches exist as soon as no `P_y`, `y` near `x`, has more distinct roots than `P_x`, by the
  continuity of the roots with their multiplicities
  (`Polynomial.eventually_exists_bijOn_roots_toFinset`). When the roots of `P_x` are simple this
  holds automatically. In general it says that `x` is not a limit of points where a repeated root
  splits, and it holds at every point of a connected open set on which two roots coincide
  throughout and the others stay simple.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Finset Filter Topology ComplexConjugate Polynomial

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### The derivative of the elementary symmetric functions of a family -/

section Esymm

variable {ι : Type*}

/-- The elementary symmetric functions of differentiable functions are differentiable. -/
private theorem differentiableAt_esymm_map (s : Multiset ι) {v : ι → V → ℂ} {x : V}
    (hv : ∀ i ∈ s, DifferentiableAt ℝ (v i) x) (k : ℕ) :
    DifferentiableAt ℝ (fun y ↦ (s.map fun i ↦ v i y).esymm k) x := by
  induction s using Multiset.induction_on generalizing k with
  | empty => simp
  | cons i₁ t ih =>
    have ht : ∀ i ∈ t, DifferentiableAt ℝ (v i) x := fun i hi ↦ hv i (Multiset.mem_cons_of_mem hi)
    cases k with
    | zero => simp
    | succ k =>
      simp only [Multiset.map_cons, Multiset.esymm_cons]
      exact (ih ht (k + 1)).add ((hv i₁ (Multiset.mem_cons_self _ _)).mul (ih ht k))

/-- **The derivative of the elementary symmetric functions of a family.** For functions `v_i`
real differentiable at `x`, indexed by the elements of a multiset `s` counted with multiplicity,

`\bar∂ e_{k+1}(v(s)) = ∑_{i ∈ s} e_k(v(s ∖ i)) \bar∂ v_i`,

where `v(s)` is the multiset of the values `v_i(y)`, `i ∈ s`. The values need not be distinct. -/
theorem conjWirtingerDeriv_esymm_map [DecidableEq ι] (s : Multiset ι) {v : ι → V → ℂ} {x : V}
    (hv : ∀ i ∈ s, DifferentiableAt ℝ (v i) x) (k : ℕ) :
    conjWirtingerDeriv (fun y ↦ (s.map fun i ↦ v i y).esymm (k + 1)) x =
      (s.map fun i ↦ ((s.erase i).map fun u ↦ v u x).esymm k • conjWirtingerDeriv (v i) x).sum := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero]
    exact (differentiableAt_const _).conjWirtingerDeriv_eq_zero
  | cons i₁ t ih =>
    have ht : ∀ i ∈ t, DifferentiableAt ℝ (v i) x := fun i hi ↦ hv i (Multiset.mem_cons_of_mem hi)
    have hi₁ := hv i₁ (Multiset.mem_cons_self _ _)
    -- erasing `i ∈ t` from `i₁ :: t` keeps `i₁`
    have herase : (t.map fun i ↦ (((i₁ ::ₘ t).erase i).map fun u ↦ v u x).esymm k •
        conjWirtingerDeriv (v i) x) = t.map fun i ↦
          (v i₁ x ::ₘ (t.erase i).map fun u ↦ v u x).esymm k • conjWirtingerDeriv (v i) x :=
      Multiset.map_congr rfl fun i hi ↦ by
        rw [Multiset.erase_cons_tail_of_mem hi, Multiset.map_cons]
    have hsmul (c : ℂ) (g : ι → V →L⋆[ℂ] ℂ) : (t.map fun i ↦ c • g i).sum = c • (t.map g).sum := by
      rw [Multiset.smul_sum, Multiset.map_map]
      rfl
    have hadd : conjWirtingerDeriv (fun y ↦ (t.map fun i ↦ v i y).esymm (k + 1) +
        v i₁ y * (t.map fun i ↦ v i y).esymm k) x =
        conjWirtingerDeriv (fun y ↦ (t.map fun i ↦ v i y).esymm (k + 1)) x +
          conjWirtingerDeriv (fun y ↦ v i₁ y * (t.map fun i ↦ v i y).esymm k) x :=
      conjWirtingerDeriv_add (differentiableAt_esymm_map t ht _)
        (hi₁.mul (differentiableAt_esymm_map t ht _))
    simp only [Multiset.map_cons, Multiset.esymm_cons, Multiset.sum_cons, Multiset.erase_cons_head]
    rw [hadd, conjWirtingerDeriv_fun_mul hi₁ (differentiableAt_esymm_map t ht _), ih ht k, herase]
    cases k with
    | zero =>
      simp only [Multiset.esymm_zero, one_smul,
        (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero, smul_zero, zero_add]
      abel
    | succ k =>
      have hsplit : (t.map fun i ↦ (v i₁ x ::ₘ (t.erase i).map fun u ↦ v u x).esymm (k + 1) •
          conjWirtingerDeriv (v i) x) = t.map fun i ↦
            ((t.erase i).map fun u ↦ v u x).esymm (k + 1) • conjWirtingerDeriv (v i) x +
              v i₁ x • (((t.erase i).map fun u ↦ v u x).esymm k • conjWirtingerDeriv (v i) x) :=
        Multiset.map_congr rfl fun i _ ↦ by rw [Multiset.esymm_cons, add_smul, mul_smul]
      rw [hsplit, Multiset.sum_map_add, hsmul, ih ht k]
      abel

end Esymm

/-! ### Branches of constant multiplicity solve `D_C` -/

/-- **Root branches of constant multiplicity solve `D_C`, pointwise.** Let `b₁, …, b_m : V → ℂ`,
and near `y` let `b_j = e_j(R)` and `R(z) = v(s)` for a multiset `s` of `m` indices, counted with
multiplicity, and functions `v_i` real differentiable at `y` whose values `v_i(y)`, `i ∈ s`, are
distinct for distinct indices. If at `y` the `b_j` satisfy the equation of the elementary
symmetric functions of `m` solutions of `D_C = \bar∂ + ν W + μ \bar W`,

`\bar∂ b_j + j ν b_j + (∑_{w ∈ R} \bar w e_{j-1}(R ∖ w)) μ = 0`,  `1 ≤ j ≤ m`,

then `\bar∂ v_i(y) + v_i(y) ν + \bar v_i(y) μ = 0` for every `i ∈ s`. -/
theorem conjWirtingerDeriv_add_add_eq_zero_of_eventually_eq_map {ι : Type*}
    {m : ℕ} {b : ℕ → V → ℂ} {R : V → Multiset ℂ} {s : Multiset ι} {v : ι → V → ℂ} {y : V}
    (hs : Multiset.card s = m) (hbR : ∀ᶠ z in 𝓝 y, ∀ j ∈ Icc 1 m, b j z = (R z).esymm j)
    (hRv : ∀ᶠ z in 𝓝 y, R z = s.map fun i ↦ v i z) (hv : ∀ i ∈ s, DifferentiableAt ℝ (v i) y)
    (hinj : Set.InjOn (fun i ↦ v i y) {i | i ∈ s}) (ν μ : V →L⋆[ℂ] ℂ)
    (heq : ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ = 0)
    {i₀ : ι} (hi₀ : i₀ ∈ s) :
    conjWirtingerDeriv (v i₀) y + v i₀ y • ν + conj (v i₀ y) • μ = 0 := by
  classical
  refine Multiset.eq_zero_of_forall_sum_map_esymm_map_erase_smul_eq_zero (a := fun i ↦ v i y)
    hinj (f := fun i ↦ conjWirtingerDeriv (v i) y + v i y • ν + conj (v i y) • μ)
    (fun j hj ↦ ?_) hi₀
  have hj1 : j + 1 ∈ Icc 1 m := mem_Icc.2 ⟨by omega, by omega⟩
  -- Near `y`, `b_{j+1} = e_{j+1}(v(s))`.
  have hb : b (j + 1) =ᶠ[𝓝 y] fun z ↦ (s.map fun i ↦ v i z).esymm (j + 1) := by
    filter_upwards [hbR, hRv] with z hz hz'
    rw [hz (j + 1) hj1, hz']
  have h := heq (j + 1) hj1
  rw [hb.conjWirtingerDeriv_eq, conjWirtingerDeriv_esymm_map s hv, hb.self_of_nhds,
    Nat.add_sub_cancel, hRv.self_of_nhds] at h
  -- The coefficients of `ν` and `μ` as sums over the indices.
  have hν : ((j + 1 : ℕ) : ℂ) * (s.map fun i ↦ v i y).esymm (j + 1) =
      (s.map fun i ↦ ((s.erase i).map fun u ↦ v u y).esymm j * v i y).sum := by
    push_cast
    rw [← Multiset.sum_map_mul_esymm_map_erase s (fun i ↦ v i y) j]
    exact congrArg _ (Multiset.map_congr rfl fun i _ ↦ mul_comm _ _)
  have hμ : ((s.map fun i ↦ v i y).map fun w ↦
      conj w * ((s.map fun i ↦ v i y).erase w).esymm j).sum =
      (s.map fun i ↦ ((s.erase i).map fun u ↦ v u y).esymm j * conj (v i y)).sum := by
    rw [Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun i hi ↦ by
      rw [Function.comp_apply, ← Multiset.map_erase_of_mem _ _ hi, mul_comm])
  have hsmul (g : ι → ℂ) (w : V →L⋆[ℂ] ℂ) (t : Multiset ι) :
      (t.map fun i ↦ g i • w).sum = (t.map g).sum • w := by
    induction t using Multiset.induction_on with
    | empty => simp only [Multiset.map_zero, Multiset.sum_zero]; module
    | cons i t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; module
  rw [hν, hμ] at h
  simp only [smul_add, Multiset.sum_map_add, smul_smul, hsmul]
  linear_combination (norm := module) h

/-- Near a point where `b_j = e_j(R)` for multisets `R` of `m` points, the coefficients of
`∏_{w ∈ R} (X - w)` are `± b_j` and `1`, hence `Cⁿ` when the `b_j` are. -/
private theorem contDiffAt_coeff_prod_X_sub_C {n : WithTop ℕ∞} {m : ℕ} {b : ℕ → V → ℂ}
    {R : V → Multiset ℂ} {x : V} (hb : ∀ j ∈ Icc 1 m, ContDiffAt ℝ n (b j) x)
    (hR : ∀ᶠ y in 𝓝 x, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j) {i : ℕ}
    (hi : i ≤ m) : ContDiffAt ℝ n (fun y ↦ ((R y).map fun u ↦ X - C u).prod.coeff i) x := by
  by_cases hmi : m - i = 0
  · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hR] with y hy
    rw [Multiset.prod_X_sub_C_coeff _ (hy.1 ▸ hi), hy.1, hmi, pow_zero, Multiset.esymm_zero,
      one_mul]
  · have hj : m - i ∈ Icc 1 m := mem_Icc.2 ⟨by omega, by omega⟩
    refine (contDiffAt_const (c := ((-1 : ℂ) ^ (m - i))).mul (hb _ hj)).congr_of_eventuallyEq ?_
    filter_upwards [hR] with y hy
    rw [Multiset.prod_X_sub_C_coeff _ (hy.1 ▸ hi), hy.1, hy.2 _ hj]

/-- **Root branches of constant multiplicity are `Cⁿ` and solve `D_C`.** Let `V` be complete, let
`b₁, …, b_m : V → ℂ` be `Cⁿ` at `x`, `n ≠ 0`, with `b_j(y) = e_j(R(y))` for multisets `R(y)` of `m`
points near `x`, solving near `x` the equation of the elementary symmetric functions of `m`
solutions of `D_C = \bar∂ + ν W + μ \bar W`. Suppose that near `x` the roots are listed by branches
through the roots of `P_x`, `R(y) = {v_w(y) | w ∈ R(x)}` with the multiplicities of `R(x)`, each
`v_w` continuous at `x` with `v_w(x) = w`. Then every branch is `Cⁿ` at `x` and solves
`\bar∂ v_w + v_w ν + \bar v_w μ = 0` near `x`. -/
theorem contDiffAt_and_eventually_conjWirtingerDeriv_add_add_eq_zero_of_eventually_eq_map
    [CompleteSpace V] {n : WithTop ℕ∞} (hn : n ≠ 0) {m : ℕ} {b : ℕ → V → ℂ}
    {R : V → Multiset ℂ} {x : V} (hb : ∀ j ∈ Icc 1 m, ContDiffAt ℝ n (b j) x)
    (hR : ∀ᶠ y in 𝓝 x, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (ν μ : V → V →L⋆[ℂ] ℂ)
    (heq : ∀ᶠ y in 𝓝 x, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    {v : ℂ → V → ℂ} (hvx : ∀ w ∈ R x, v w x = w) (hvc : ∀ w ∈ R x, ContinuousAt (v w) x)
    (hRv : ∀ᶠ y in 𝓝 x, R y = (R x).map fun w ↦ v w y) :
    ∀ w ∈ R x, ContDiffAt ℝ n (v w) x ∧
      ∀ᶠ y in 𝓝 x, conjWirtingerDeriv (v w) y + v w y • ν y + conj (v w y) • μ y = 0 := by
  classical
  -- Near `x`, the branches through distinct roots of `P_x` stay distinct.
  have hinj : ∀ᶠ y in 𝓝 x, Set.InjOn (fun w ↦ v w y) {w | w ∈ R x} := by
    have h : ∀ᶠ y in 𝓝 x, ∀ w ∈ (R x).toFinset, ∀ w' ∈ (R x).toFinset,
        w ≠ w' → v w y - v w' y ≠ 0 := by
      refine (eventually_all_finset _).2 fun w hw ↦ (eventually_all_finset _).2 fun w' hw' ↦ ?_
      rw [Multiset.mem_toFinset] at hw hw'
      by_cases hww : w = w'
      · exact Eventually.of_forall fun _ h ↦ (h hww).elim
      · refine (((hvc w hw).sub (hvc w' hw')).eventually_ne ?_).mono fun _ h _ ↦ h
        rwa [Pi.sub_apply, hvx w hw, hvx w' hw', sub_ne_zero]
    filter_upwards [h] with y hy w hw w' hw' hvw
    by_contra hww
    exact hy w (Multiset.mem_toFinset.2 hw) w' (Multiset.mem_toFinset.2 hw') hww (sub_eq_zero.2 hvw)
  -- The branch through `w` is a root of `P_y` of the multiplicity of `w` in `R(x)`.
  have hmult : ∀ w ∈ R x, ∀ᶠ y in 𝓝 x,
      ((R y).map fun u ↦ X - C u).prod.rootMultiplicity (v w y) = (R x).count w := by
    intro w hw
    filter_upwards [hRv, hinj] with y hy hyinj
    rw [← count_roots, roots_multiset_prod_X_sub_C, hy,
      Multiset.count_map_eq_count (fun u ↦ v u y) _ hyinj w hw]
  have hdeg : ∀ᶠ y in 𝓝 x, ((R y).map fun u ↦ X - C u).prod.natDegree ≤ m := by
    filter_upwards [hR] with y hy
    rw [natDegree_multiset_prod_X_sub_C_eq_card, hy.1]
  have hC : ∀ w ∈ R x, ContDiffAt ℝ n (v w) x := fun w hw ↦
    TauCeti.Polynomial.contDiffAt_of_eventually_rootMultiplicity_eq hn
      (fun _ hi ↦ contDiffAt_coeff_prod_X_sub_C hb hR hi) hdeg (hvc w hw)
      (Multiset.count_pos.2 hw) (hmult w hw)
  -- Near `x` every branch is differentiable, and the pointwise statement applies.
  have h1 : (1 : WithTop ℕ∞) ≤ n := ENat.one_le_iff_ne_zero_withTop.2 hn
  have hd : ∀ᶠ y in 𝓝 x, ∀ w ∈ (R x).toFinset, DifferentiableAt ℝ (v w) y :=
    (eventually_all_finset _).2 fun w hw ↦
      (((hC w (Multiset.mem_toFinset.1 hw)).of_le h1).eventually (by simp)).mono fun y hy ↦
        hy.differentiableAt one_ne_zero
  intro w hw
  refine ⟨hC w hw, ?_⟩
  filter_upwards [hR.eventually_nhds, hRv.eventually_nhds, heq, hinj, hd] with y hyR hyRv hy
    hyinj hyd
  exact conjWirtingerDeriv_add_add_eq_zero_of_eventually_eq_map hR.self_of_nhds.1
    (hyR.mono fun _ h ↦ h.2) hyRv (fun u hu ↦ hyd u (Multiset.mem_toFinset.2 hu)) hyinj (ν y)
    (μ y) hy hw

/-- **Root branches where the number of distinct roots is locally maximal.** Let `V` be complete,
let `b₁, …, b_m : V → ℂ` be `Cⁿ` at `x`, `n ≠ 0`, with `b_j(y) = e_j(R(y))` for multisets `R(y)` of
`m` points near `x`, solving near `x` the equation of the elementary symmetric functions of `m`
solutions of `D_C = \bar∂ + ν W + μ \bar W`. Suppose that no `R(y)`, `y` near `x`, has more distinct
points than `R(x)`. Then there are functions `v w`, one through each root `w ∈ R(x)`, which are `Cⁿ`
at `x`, solve `D_C (v w) = 0` near `x`, and list the roots near `x` with their multiplicities:
`R(y) = {v w (y) | w ∈ R(x)}`. Repeated roots of `P_x` stay repeated with the same multiplicity, as
along a multiply covered component, and their branches solve `D_C` like the simple ones. -/
theorem exists_root_branches_conjWirtingerDeriv_add_add_eq_zero_of_card_toFinset_le
    [CompleteSpace V] {n : WithTop ℕ∞} (hn : n ≠ 0) {m : ℕ} {b : ℕ → V → ℂ}
    {R : V → Multiset ℂ} {x : V} (hb : ∀ j ∈ Icc 1 m, ContDiffAt ℝ n (b j) x)
    (hR : ∀ᶠ y in 𝓝 x, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ᶠ y in 𝓝 x, (R y).toFinset.card ≤ (R x).toFinset.card) (ν μ : V → V →L⋆[ℂ] ℂ)
    (heq : ∀ᶠ y in 𝓝 x, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) :
    ∃ v : ℂ → V → ℂ, (∀ w ∈ R x, v w x = w ∧ ContDiffAt ℝ n (v w) x ∧
      ∀ᶠ y in 𝓝 x, conjWirtingerDeriv (v w) y + v w y • ν y + conj (v w y) • μ y = 0) ∧
      ∀ᶠ y in 𝓝 x, R y = (R x).map fun w ↦ v w y := by
  classical
  set F : V → ℂ[X] := fun y ↦ ((R y).map fun u ↦ X - C u).prod with hF
  have hdeg : ∀ᶠ y in 𝓝 x, (F y).degree = m := by
    filter_upwards [hR] with y hy
    rw [hF, degree_eq_natDegree
      (monic_multiset_prod_of_monic _ _ fun u _ ↦ monic_X_sub_C u).ne_zero,
      natDegree_multiset_prod_X_sub_C_eq_card, hy.1]
  -- By the continuity of the roots, branches through the roots of `P_x` list the roots of `P_y`.
  obtain ⟨v, hv, hRv⟩ := Polynomial.exists_continuousAt_roots_eq_map_of_card_toFinset_le
    (fun _ hi ↦ (contDiffAt_coeff_prod_X_sub_C hb hR hi).continuousAt) hdeg
    (by simpa only [hF, roots_multiset_prod_X_sub_C] using hcard)
  simp only [roots_multiset_prod_X_sub_C] at hv hRv
  have hmain := contDiffAt_and_eventually_conjWirtingerDeriv_add_add_eq_zero_of_eventually_eq_map
    hn hb hR ν μ heq (fun w hw ↦ (hv w hw).1) (fun w hw ↦ (hv w hw).2) hRv
  exact ⟨v, fun w hw ↦ ⟨(hv w hw).1, hmain w hw⟩, hRv⟩

end TauCeti
