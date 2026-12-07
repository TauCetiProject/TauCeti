/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Root.Branch
public import TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Polynomial.Puiseux.PowerSubstitution
import TauCeti.Analysis.Complex.Wirtinger.Root.Multiple
import TauCeti.Topology.Separation.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import TauCeti.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Complex.RootsOfUnity.Branches
import TauCeti.Analysis.Complex.RootsOfUnity.Quotient
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Root branches of the Newton coefficient equation through a collision

Let `b₁, …, b_m` be `C¹` complex functions on a disc `ball x r` in `ℂ`, with `b_j(y) = e_j(R(y))`
for the multiset `R(y)` of the `m` roots of

`P_y(W) = Wᵐ - b₁(y) W^(m-1) + ⋯ + (-1)ᵐ b_m(y)`,

and suppose that they solve the equation of the elementary symmetric functions of `m` solutions of
`D_C = \bar∂ + ν W + μ \bar W`,

`\bar∂ b_j + j ν b_j + (∑_{w ∈ R} \bar w e_{j-1}(R ∖ w)) μ = 0`,  `1 ≤ j ≤ m`,

with continuous `(0,1)`-forms `ν`, `μ`. Where the number of distinct roots is locally constant,
the root multigraph `{(y, w) : P_y(w) = 0}` is a union of graphs of solutions of `D_C` with
constant multiplicities
(`TauCeti.exists_root_branches_conjWirtingerDeriv_add_add_eq_zero_of_card_toFinset_le`). This file
treats a point `x` where roots may collide, assuming the roots have the same number `d` of distinct
values on the rest of the disc, and parametrizes the roots there by continuous weak solutions of
the pulled-back equation. Repeated roots are allowed: along a multiply covered component of the
limiting curve two roots coincide on the whole disc, and `d < m`.

After the substitution `y = x + ζⁿ`, `n = d!`, the distinct roots become `d` continuous functions
`u_i` on a disc about `ζ = 0`, with multiplicities `lᵢ ≥ 1`
(`TauCeti.exists_root_branches_hasWeakConjWirtingerDerivOn`):

* `R(x + ζⁿ) = ∑ᵢ lᵢ • {u_i(ζ)}` for every `ζ` in the disc, including `ζ = 0`, where the `u_i(0)`
  are the roots of `P_x` with the multiplicities `lᵢ` added up over equal values, and the
  `u_i(ζ)` are distinct for `ζ ≠ 0`;
* off `ζ = 0` each `u_i` is `C¹` and solves the pulled-back equation
  `\bar∂u + \overline{n ζ^(n-1)} (u ν(x + ζⁿ) + \bar u μ(x + ζⁿ)) = 0`;
* across `ζ = 0` each `u_i` is a continuous distributional solution of the same equation
  (`TauCeti.HasWeakConjWirtingerDerivOn`), whose coefficient is continuous on the whole disc.

So near the collision the root multigraph is the union of the images of finitely many continuous
maps `ζ ↦ (x + ζⁿ, u_i(ζ))` of a disc, each a distributional solution of a real-linear
Cauchy–Riemann equation with continuous coefficients, the kind of equation treated by the
similarity principle (`TauCeti.exists_similarity_of_hasWeakConjWirtingerDerivOn`).

**Branch multiplicities.** The rotation `ζ ↦ c ζ` by a primitive `n`-th root of unity `c` fixes
`x + ζⁿ`, so it permutes the branches together with their multiplicities:
`u_(σ i)(ζ) = u_i(c ζ)` and `l_(σ i) = l_i` for a permutation `σ` of the labels, the same on the
whole disc because the branches are distinct off the centre
(`TauCeti.exists_perm_pow_apply_eq_of_map_eq`, applied to the labelled branches `(u_i, l_i)`).
Along a cycle of `σ` of length `k`, the branch `u_a` is invariant under the rotations by the
`(n / k)`-th roots of unity, so it factors as `u_a(ζ) = v(ζ^(n / k))` through its descent
`v = TauCeti.descendPow (n / k) u_a`, which is continuous because `ζ ↦ ζ^(n / k)` is an open map
(`TauCeti.continuousOn_descendPow`). These functions are the local branches of the root
multigraph at `x`, with the cycle lengths `k` as sheet numbers and the `l` as root multiplicities
(`TauCeti.exists_eq_sum_map_nthRoots_hasWeakConjWirtingerDerivOn`):

* the sheet numbers sum to `d` and the products `l k` to `m`, and for `s` near `0` the roots
  `R(x + s)` are, with multiplicity, the values `v(t)` at the `k`-th roots `t` of `s`
  (`Polynomial.nthRoots`), each taken `l` times, over all branches;
* each branch `t ↦ (x + tᵏ, v(t))` is injective on its disc, and distinct branches meet only over
  `y = x`;
* each `v` is `C¹` off `t = 0` and solves `\bar∂v + \overline{k t^(k-1)} (v ν(x + tᵏ) +
  \bar v μ(x + tᵏ)) = 0` there, and it solves the same equation distributionally across `t = 0`.

So near the collision the root multigraph is the union of the images of finitely many injective
continuous maps `t ↦ (x + tᵏ, v(t))` of discs, disjoint off the fibre over `x`: its normalization
there, with a multiplicity on each disc. When `ν` and `μ` are Hölder continuous, the branches are
`C¹` across the centre as well (`TauCeti.exists_eq_sum_map_nthRoots_contDiffOn`, in
`TauCeti.Analysis.Complex.Wirtinger.Root.Regularity`).

The proof first extends the distinct roots over the punctured disc across the centre, with
constant multiplicities (`TauCeti.Polynomial.exists_continuousOn_prod_X_sub_C_add_pow`). Off the
centre a branch agrees with the `C¹` branch through its root given by
`TauCeti.exists_root_branches_conjWirtingerDeriv_add_add_eq_zero_of_card_toFinset_le`, which it
follows by continuity (`TauCeti.eventually_apply_eq_of_eventually_exists_mem`), and the chain rule
`TauCeti.conjWirtingerDeriv_comp_eq_conj_smul` pulls its equation back along `ζ ↦ x + ζⁿ`.
The continuous branch acquires no point mass at the centre
(`TauCeti.HasWeakConjWirtingerDerivOn.of_diff_singleton`).

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Finset Filter Metric Polynomial Topology ComplexConjugate MeasureTheory

namespace TauCeti

variable {m : ℕ} {b : ℕ → ℂ → ℂ} {x : ℂ} {r : ℝ} {R : ℂ → Multiset ℂ}

/-- The coefficients of `∏_{w ∈ R(y)} (X - w)` are `±b_j(y)` or `±1`, hence continuous where the
`b_j` are. -/
private theorem continuousOn_coeff_prod_X_sub_C
    (hb : ∀ j ∈ Icc 1 m, ContinuousOn (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    {k : ℕ} (hk : k ≤ m) :
    ContinuousOn (fun y ↦ ((R y).map fun w ↦ X - C w).prod.coeff k) (ball x r) := by
  by_cases hmk : m - k = 0
  · refine continuousOn_const (c := (-1 : ℂ) ^ (m - k)).congr fun y hy ↦ ?_
    obtain ⟨hcard, -⟩ := hR y hy
    rw [Multiset.prod_X_sub_C_coeff (R y) (hcard ▸ hk), hcard, hmk]
    simp [Multiset.esymm]
  · refine ((continuousOn_const (c := (-1 : ℂ) ^ (m - k))).mul
      (hb (m - k) (mem_Icc.2 ⟨by omega, by omega⟩))).congr fun y hy ↦ ?_
    obtain ⟨hcard, hbR⟩ := hR y hy
    rw [Pi.mul_apply, Multiset.prod_X_sub_C_coeff (R y) (hcard ▸ hk), hcard,
      hbR (m - k) (mem_Icc.2 ⟨by omega, by omega⟩)]

/-- **A root branch off the collision solves the pulled-back equation.** Let `u` be continuous at
`ζ ≠ 0`, with `u(z)` a root of `P_(x + zⁿ)` for `z` near `ζ`, and let the roots have the same number
`d` of distinct values at every point of `ball x r` other than `x`. Then `u` is `C¹` at `ζ` and
solves `\bar∂u + \overline{n ζ^(n-1)} (u ν(x + ζⁿ) + \bar u μ(x + ζⁿ)) = 0` there, the pullback of
`D_C u = 0` along `ζ ↦ x + ζⁿ`. -/
private theorem contDiffAt_and_conjWirtingerDeriv_add_smul_eq_zero {n d : ℕ}
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) (ν μ : ℂ → ℂ →L⋆[ℂ] ℂ)
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    {u : ℂ → ℂ} {ζ : ℂ} (hζ : x + ζ ^ n ∈ ball x r) (hζ0 : ζ ≠ 0) (hu : ContinuousAt u ζ)
    (hroot : ∀ᶠ z in 𝓝 ζ, u z ∈ R (x + z ^ n)) :
    ContDiffAt ℝ 1 u ζ ∧ conjWirtingerDeriv u ζ +
      conj (n * ζ ^ (n - 1)) • (u ζ • ν (x + ζ ^ n) + conj (u ζ) • μ (x + ζ ^ n)) = 0 := by
  classical
  set h : ℂ → ℂ := fun z ↦ x + z ^ n
  have hne : h ζ ≠ x := by simpa [h] using pow_ne_zero n hζ0
  have hnhds : ball x r ∈ 𝓝 (h ζ) := isOpen_ball.mem_nhds hζ
  have hnhds' : ball x r \ {x} ∈ 𝓝 (h ζ) :=
    (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hζ, hne⟩
  -- the `C¹` branches through the roots of `P_(h ζ)`, which list the nearby roots
  obtain ⟨v, hv, hRv⟩ := exists_root_branches_conjWirtingerDeriv_add_add_eq_zero_of_card_toFinset_le
    one_ne_zero (fun j hj ↦ (hb j hj).contDiffAt hnhds) (eventually_of_mem hnhds hR)
    (eventually_of_mem hnhds' fun y hy ↦ by rw [hcard y hy.1 hy.2, hcard _ hζ hne]) ν μ
    (eventually_of_mem hnhds heq)
  have hhc : Continuous h := by fun_prop
  -- near `ζ`, the root `u` is the branch through `u ζ` composed with `h`
  have hmem : ∀ᶠ z in 𝓝 ζ, ∃ w ∈ (R (h ζ)).toFinset, v w (h z) = u z := by
    filter_upwards [hroot, (hhc.tendsto ζ).eventually hRv] with z hz hzR
    obtain ⟨w, hw, hwe⟩ := Multiset.mem_map.1 (hzR ▸ hz)
    exact ⟨w, Multiset.mem_toFinset.2 hw, hwe⟩
  have huζ : u ζ ∈ R (h ζ) := hroot.self_of_nhds
  obtain ⟨hvζ, hvc, hveq⟩ := hv (u ζ) huζ
  have huv : u =ᶠ[𝓝 ζ] v (u ζ) ∘ h :=
    (eventually_apply_eq_of_eventually_exists_mem (f := fun w z ↦ v w (h z))
      (fun w hw ↦ ⟨(hv w (Multiset.mem_toFinset.1 hw)).1,
        (hv w (Multiset.mem_toFinset.1 hw)).2.1.continuousAt.comp_of_eq hhc.continuousAt rfl⟩)
      hu hmem).mono fun _ h ↦ h.symm
  have hderiv : HasDerivAt h (n * ζ ^ (n - 1)) ζ := (hasDerivAt_pow n ζ).const_add x
  refine ⟨(hvc.comp ζ (by fun_prop)).congr_of_eventuallyEq huv, ?_⟩
  -- the chain rule pulls `\bar∂v` back along `h`
  have hpull : conjWirtingerDeriv u ζ =
      conj (n * ζ ^ (n - 1)) • conjWirtingerDeriv (v (u ζ)) (h ζ) := by
    rw [huv.conjWirtingerDeriv_eq]
    exact conjWirtingerDeriv_comp_eq_conj_smul (hvc.differentiableAt one_ne_zero) hderiv
  -- the equation of the branch at `h ζ`, where its value is `u ζ`
  have hv' : conjWirtingerDeriv (v (u ζ)) (h ζ) = -(u ζ • ν (h ζ) + conj (u ζ) • μ (h ζ)) := by
    have h0 := hveq.self_of_nhds
    rw [hvζ] at h0
    exact eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans h0)
  rw [hpull, hv']
  module

/-- The roots of `∏_{w ∈ R(y)} (X - w)` continue across the collision at `x` after the substitution
`y = x + ζⁿ`, `d! ∣ n`, as `d` continuous branches, distinct off the centre, listing them with
constant multiplicities, when off `x` the roots take `d` distinct values. -/
private theorem exists_continuousOn_root_branches {n d : ℕ} {R' : ℝ}
    (hb : ∀ j ∈ Icc 1 m, ContinuousOn (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) (hn : n ≠ 0) (hR'n : R' ^ n ≤ r)
    (hdvd : d.factorial ∣ n) :
    ∃ (u : Fin d → ℂ → ℂ) (l : Fin d → ℕ), (∀ i, 0 < l i) ∧
      (∀ i, ContinuousOn (u i) (ball 0 R')) ∧
      (∀ ζ ∈ ball (0 : ℂ) R', R (x + ζ ^ n) = ∑ i, l i • {u i ζ}) ∧
      ∀ ζ ∈ ball (0 : ℂ) R', ζ ≠ 0 → Function.Injective fun i ↦ u i ζ := by
  have hmonic (y : ℂ) : ((R y).map fun w ↦ X - C w).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun w _ ↦ monic_X_sub_C w
  obtain ⟨u, l, hl, huc, hroots, hinj⟩ := Polynomial.exists_continuousOn_prod_X_sub_C_add_pow
    (F := fun y ↦ ((R y).map fun w ↦ X - C w).prod) (c := x) (d := m)
    (fun k hk ↦ continuousOn_coeff_prod_X_sub_C hb hR hk) (fun y _ ↦ hmonic y)
    (fun y hy ↦ by
      rw [natDegree_multiset_prod_of_monic _ (by simp [monic_X_sub_C]), Multiset.map_map]
      simp [(hR y hy).1])
    (fun y hy hyx ↦ by rw [roots_multiset_prod_X_sub_C]; exact hcard y hy hyx)
    hn hR'n hdvd
  exact ⟨u, l, hl, huc, fun ζ hζ ↦ by simpa using hroots ζ hζ, hinj⟩

/-- A continuous function on `ball 0 R'` that solves the pulled-back equation classically off the
centre solves it distributionally on `ball 0 (R' / 2)`, centre included: there its coefficient is
bounded and the centre is removable. -/
private theorem hasWeakConjWirtingerDerivOn_ball_half {n : ℕ} {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ}
    (hν : ContinuousOn ν (ball x r)) (hμ : ContinuousOn μ (ball x r)) {R' : ℝ} (hR' : 0 < R')
    (hpow : Set.MapsTo (fun ζ : ℂ ↦ x + ζ ^ n) (ball 0 R') (ball x r)) {u : ℂ → ℂ}
    (hu : ContinuousOn u (ball 0 R'))
    (hcl : ∀ ζ ∈ ball (0 : ℂ) R', ζ ≠ 0 → ContDiffAt ℝ 1 u ζ ∧ conjWirtingerDeriv u ζ +
      conj (n * ζ ^ (n - 1)) • (u ζ • ν (x + ζ ^ n) + conj (u ζ) • μ (x + ζ ^ n)) = 0) :
    HasWeakConjWirtingerDerivOn volume ⟨ball 0 (R' / 2), isOpen_ball⟩ u fun ζ ↦
      -(conj (n * ζ ^ (n - 1)) * (u ζ * ν (x + ζ ^ n) 1 + conj (u ζ) * μ (x + ζ ^ n) 1)) := by
  set g : ℂ → ℂ := fun ζ ↦ -(conj (n * ζ ^ (n - 1)) * (u ζ * ν (x + ζ ^ n) 1 +
    conj (u ζ) * μ (x + ζ ^ n) 1))
  have hρ : ball (0 : ℂ) (R' / 2) ⊆ ball 0 R' := ball_subset_ball (half_le_self hR'.le)
  -- the coefficient is continuous on `ball 0 R'`, hence bounded on the closed half disc
  have hgc : ContinuousOn g (ball 0 R') := by
    have hν' := (continuous_eval_const 1).comp_continuousOn
      (hν.comp (Continuous.continuousOn (by fun_prop)) hpow)
    have hμ' := (continuous_eval_const 1).comp_continuousOn
      (hμ.comp (Continuous.continuousOn (by fun_prop)) hpow)
    exact ((Continuous.continuousOn (by fun_prop)).mul ((hu.mul hν').add
      ((Complex.continuous_conj.comp_continuousOn hu).mul hμ'))).neg
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (R' / 2)).exists_bound_of_continuousOn
    (hgc.mono (closedBall_subset_ball (half_lt_self hR')))
  have hg : MemLp g ⊤ (volume.restrict (ball 0 (R' / 2))) :=
    memLp_top_of_bound ((hgc.mono hρ).aestronglyMeasurable measurableSet_ball) M
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ hM z (ball_subset_closedBall hz))
  refine HasWeakConjWirtingerDerivOn.of_diff_singleton (Ω := ⟨ball 0 (R' / 2), isOpen_ball⟩)
    (z₀ := 0) (p := ⊤) (q := 1) isBounded_ball (by norm_num) (hu.mono hρ) hg ?_
  -- off the centre, the classical equation is the distributional one
  refine (hasWeakConjWirtingerDerivOn_of_contDiffOn
    (Ω := ⟨ball (0 : ℂ) (R' / 2) \ {0}, isOpen_ball.sdiff isClosed_singleton⟩) fun z hz ↦
      (hcl z (hρ hz.1) hz.2).1.contDiffWithinAt).congr_ae_deriv
    ((ae_restrict_iff' ((isOpen_ball.sdiff isClosed_singleton).measurableSet)).2
      (Eventually.of_forall fun z (hz : z ∈ ball (0 : ℂ) (R' / 2) \ {0}) ↦ ?_))
  have h1 := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (hcl z (hρ hz.1) hz.2).2
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul] at h1
  simp only [g]
  linear_combination h1

/-- **Normalization of the root multigraph across a collision.** Let `b₁, …, b_m` be `C¹` on the
disc `ball x r`, `r > 0`, with `b_j(y) = e_j(R(y))` for multisets `R(y)` of `m` points which have
the same number `d` of distinct points for every `y ≠ x`, and let them solve the equation of the
elementary symmetric functions of `m` solutions of `D_C = \bar∂ + ν W + μ \bar W` with continuous
`ν`, `μ`. Put `n = d!`. Then there are `ρ > 0`, functions `u₁, …, u_d`, continuous on `ball 0 ρ`,
and multiplicities `l₁, …, l_d ≥ 1` such that

* `R(x + ζⁿ) = ∑ᵢ lᵢ • {u_i(ζ)}` for `ζ ∈ ball 0 ρ`, with the `u_i(ζ)` distinct for `ζ ≠ 0`;
* for `ζ ≠ 0` each `u_i` is `C¹` at `ζ` and solves the pulled-back equation
  `\bar∂u + \overline{n ζ^(n-1)} (u ν(x + ζⁿ) + \bar u μ(x + ζⁿ)) = 0`;
* each `u_i` solves the same equation distributionally on the whole disc `ball 0 ρ`, centre
  included, in the normalized form `\bar∂u(1) = -\overline{n ζ^(n-1)} (u ν(x + ζⁿ)(1) + \bar u
  μ(x + ζⁿ)(1))`.

When the roots are simple off `x`, `d = m` and every `lᵢ` is one. -/
theorem exists_root_branches_hasWeakConjWirtingerDerivOn (hr : 0 < r)
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    {d : ℕ} (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ}
    (hν : ContinuousOn ν (ball x r)) (hμ : ContinuousOn μ (ball x r))
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) :
    ∃ ρ > 0, ∃ (u : Fin d → ℂ → ℂ) (l : Fin d → ℕ), (∀ i, 0 < l i) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ, R (x + ζ ^ d.factorial) = ∑ i, l i • {u i ζ}) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) ∧
      (∀ i, ContinuousOn (u i) (ball 0 ρ)) ∧
      (∀ i, ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → ContDiffAt ℝ 1 (u i) ζ ∧
        conjWirtingerDeriv (u i) ζ + conj (d.factorial * ζ ^ (d.factorial - 1)) •
          (u i ζ • ν (x + ζ ^ d.factorial) + conj (u i ζ) • μ (x + ζ ^ d.factorial)) = 0) ∧
      ∀ i, HasWeakConjWirtingerDerivOn volume ⟨ball 0 ρ, isOpen_ball⟩ (u i) fun ζ ↦
        -(conj (d.factorial * ζ ^ (d.factorial - 1)) * (u i ζ * ν (x + ζ ^ d.factorial) 1 +
          conj (u i ζ) * μ (x + ζ ^ d.factorial) 1)) := by
  set n := d.factorial
  have hn : n ≠ 0 := d.factorial_ne_zero
  -- a disc `ball 0 R'` mapped into `ball x r` by `ζ ↦ x + ζⁿ`
  set R' := min 1 r
  have hR' : 0 < R' := lt_min one_pos hr
  have hR'n : R' ^ n ≤ r :=
    (pow_le_of_le_one hR'.le (min_le_left _ _) hn).trans (min_le_right _ _)
  have hpow : Set.MapsTo (fun ζ : ℂ ↦ x + ζ ^ n) (ball 0 R') (ball x r) := fun ζ hζ ↦ by
    simpa [mem_ball_iff_norm] using mapsTo_pow_ball_zero hn hR'n hζ
  obtain ⟨u, l, hl, huc, hroots, hinj⟩ := exists_continuousOn_root_branches
    (fun j hj ↦ (hb j hj).continuousOn) hR hcard hn hR'n dvd_rfl
  -- off the centre, each branch solves the pulled-back equation classically
  have hcl (i : Fin d) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) R') (hζ0 : ζ ≠ 0) :=
    contDiffAt_and_conjWirtingerDeriv_add_smul_eq_zero hb hR hcard ν μ heq (hpow hζ) hζ0
      ((huc i).continuousAt (isOpen_ball.mem_nhds hζ))
      (eventually_of_mem (isOpen_ball.mem_nhds hζ) fun z hz ↦ by
        rw [hroots z hz]
        exact Multiset.mem_sum.2 ⟨i, mem_univ i, Multiset.mem_nsmul.2 ⟨(hl i).ne',
          Multiset.mem_singleton_self _⟩⟩)
  have hρ : ball (0 : ℂ) (R' / 2) ⊆ ball 0 R' := ball_subset_ball (half_le_self hR'.le)
  exact ⟨R' / 2, half_pos hR', u, l, hl, fun ζ hζ ↦ hroots ζ (hρ hζ),
    fun ζ hζ ↦ hinj ζ (hρ hζ), fun i ↦ (huc i).mono hρ, fun i ζ hζ hζ0 ↦ hcl i ζ (hρ hζ) hζ0,
    fun i ↦ hasWeakConjWirtingerDerivOn_ball_half hν hμ hR' hpow (huc i) (hcl i)⟩

/-! ### The branches grouped into orbits of the rotation -/

section Orbits

variable {n d : ℕ} {ρ : ℝ} {c : ℂ} {u : Fin d → ℂ → ℂ} {l : Fin d → ℕ} {σ : Equiv.Perm (Fin d)}


/-- **The descended branches solve the pulled-back equation.** Let `u_i` be continuous branches
on `ball 0 ρ`, `0 < ρ ≤ min 1 r`, listing the roots `R(x + ζⁿ)` of the Newton coefficient
equation with positive multiplicities `l i`, distinct off the centre, with the roots taking `d`
distinct values off `x` and the labels rotated by `σ`. Then the descent `v` of `u_a` through
`ζ ↦ ζ^(n / k)`, for a label `a` whose cycle has length `k`, is continuous on `ball 0 ρⁿ`; off
`t = 0` it is `C¹` and solves `\bar∂v + \overline{k t^(k-1)} (v ν(x + tᵏ) + \bar v μ(x + tᵏ)) = 0`,
and it solves the same equation distributionally on `ball 0 (ρⁿ / 2)`, centre included. -/
private theorem descendPow_hasWeakConjWirtingerDerivOn
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ}
    (hν : ContinuousOn ν (ball x r)) (hμ : ContinuousOn μ (ball x r))
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρr : ρ ≤ r) (hc : IsPrimitiveRoot c n) (hn : n ≠ 0)
    (huc : ∀ i, ContinuousOn (u i) (ball 0 ρ)) (hl : ∀ i, 0 < l i)
    (hroots : ∀ ζ ∈ ball (0 : ℂ) ρ, R (x + ζ ^ n) = ∑ i, l i • {u i ζ})
    (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) (a : Fin d)
    [NeZero (n / Function.minimalPeriod σ a)] :
    letI v := descendPow (n / Function.minimalPeriod σ a) (u a)
    letI k := Function.minimalPeriod σ a
    ContinuousOn v (ball 0 (ρ ^ n)) ∧
      (∀ t ∈ ball (0 : ℂ) (ρ ^ n), t ≠ 0 → ContDiffAt ℝ 1 v t ∧
        conjWirtingerDeriv v t + conj (k * t ^ (k - 1)) •
          (v t • ν (x + t ^ k) + conj (v t) • μ (x + t ^ k)) = 0) ∧
      HasWeakConjWirtingerDerivOn volume ⟨ball 0 (ρ ^ n / 2), isOpen_ball⟩ v
        fun t ↦ -(conj (k * t ^ (k - 1)) *
          (v t * ν (x + t ^ k) 1 + conj (v t) * μ (x + t ^ k) 1)) := by
  obtain ⟨-, hk0, -⟩ := minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hn hσ hinj a
  -- continuity: the branch `u_a` descends along the quotient map `ζ ↦ ζᵈ`
  have hvc :
      ContinuousOn (descendPow (n / Function.minimalPeriod σ a) (u a)) (ball 0 (ρ ^ n)) := by
    exact (continuousOn_descendPow isOpen_ball (huc a) fun ζ hζ ↦
      apply_rootsOfUnity_smul_eq_of_apply_pow_eq hρ hc hn hσ hinj a hζ).mono
      (ball_subset_image_pow_ball hρ.le hρ1 (Nat.div_le_self n (Function.minimalPeriod σ a)))
  -- each value of the descended branch is a root
  have hmem : ∀ t ∈ ball (0 : ℂ) (ρ ^ n), descendPow (n / Function.minimalPeriod σ a) (u a) t ∈
      R (x + t ^ Function.minimalPeriod σ a) := fun t ht ↦ by
    obtain ⟨ζ, hζ, -, htk, hvζ⟩ := exists_pow_eq_and_descendPow_eq hρ hρ1 hc hn hσ hinj a ht
    rw [hvζ, htk, hroots ζ hζ]
    exact Multiset.mem_sum.2 ⟨a, mem_univ a, Multiset.mem_nsmul.2 ⟨(hl a).ne',
      Multiset.mem_singleton_self _⟩⟩
  have hpow : Set.MapsTo (fun t : ℂ ↦ x + t ^ Function.minimalPeriod σ a) (ball 0 (ρ ^ n))
      (ball x r) := fun t ht ↦ by
    have hle : (ρ ^ n) ^ Function.minimalPeriod σ a ≤ r :=
      (pow_le_of_le_one (by positivity) (pow_le_one₀ hρ.le hρ1) hk0.ne').trans
        ((pow_le_of_le_one hρ.le hρ1 hn).trans hρr)
    simpa [mem_ball_iff_norm] using mapsTo_pow_ball_zero hk0.ne' hle ht
  have hcl := fun t (ht : t ∈ ball (0 : ℂ) (ρ ^ n)) (ht0 : t ≠ 0) ↦
    contDiffAt_and_conjWirtingerDeriv_add_smul_eq_zero hb hR hcard ν μ heq
      (hpow ht) ht0 (hvc.continuousAt (isOpen_ball.mem_nhds ht))
      (eventually_of_mem (isOpen_ball.mem_nhds ht) hmem)
  exact ⟨hvc, hcl, hasWeakConjWirtingerDerivOn_ball_half hν hμ (by positivity) hpow hvc hcl⟩

/-- The setting of the orbit branches: for `n = d!` there are continuous branches `u_i` on
`ball 0 ρ`, `0 < ρ ≤ min 1 r`, listing the roots `R(x + ζⁿ)` with positive multiplicities `l i`,
distinct off the centre, and a permutation `σ` of their labels through which the rotation
`ζ ↦ c ζ` by a primitive `n`-th root of unity `c` acts: `u_(σʲ i)(ζ) = u_i(cʲ ζ)` and
`l_(σʲ i) = l_i`. The labelled branches `(u_i, l_i)` list the values of a function `g` of `ζⁿ`:
off `0`, the distinct roots of `R(x + ζⁿ)` labelled with their multiplicities. -/
private theorem exists_perm_root_branches (hr : 0 < r)
    (hb : ∀ j ∈ Icc 1 m, ContinuousOn (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ρ ≤ r ∧ ∃ c : ℂ, IsPrimitiveRoot c d.factorial ∧
      ∃ (u : Fin d → ℂ → ℂ) (l : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
        (g : ℂ → Multiset (ℂ × ℕ)), (∀ i, 0 < l i) ∧ (∀ i, ContinuousOn (u i) (ball 0 ρ)) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ, R (x + ζ ^ d.factorial) = ∑ i, l i • {u i ζ}) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ, g (ζ ^ d.factorial) = univ.val.map fun i ↦ (u i ζ, l i)) ∧
      ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, (u ((σ ^ j) i) ζ, l ((σ ^ j) i)) = (u i (c ^ j * ζ), l i) := by
  classical
  set n := d.factorial
  have hn : n ≠ 0 := d.factorial_ne_zero
  set ρ := min 1 r
  have hρ : 0 < ρ := lt_min one_pos hr
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρn : ρ ^ n ≤ r := (pow_le_of_le_one hρ.le hρ1 hn).trans (min_le_right _ _)
  obtain ⟨u, l, hl, huc, hroots, hinj⟩ :=
    exists_continuousOn_root_branches hb hR hcard hn hρn dvd_rfl
  -- the distinct roots labelled with their multiplicities, as a function of `ζⁿ`
  set g : ℂ → Multiset (ℂ × ℕ) := fun y ↦ if y = 0 then univ.val.map fun i ↦ (u i 0, l i)
    else (R (x + y)).toFinset.val.map fun w ↦ (w, (R (x + y)).count w)
  have hg : ∀ ζ ∈ ball (0 : ℂ) ρ, g (ζ ^ n) = univ.val.map fun i ↦ (u i ζ, l i) := by
    intro ζ hζ
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · simp [g, zero_pow hn]
    · -- the distinct roots are the `u i ζ`, with multiplicities `l i`
      have ha := hinj ζ hζ hζ0
      have hset : (∑ i, l i • ({u i ζ} : Multiset ℂ)).toFinset = univ.image fun i ↦ u i ζ := by
        ext w
        simp [Multiset.mem_sum, Multiset.mem_nsmul, (hl _).ne', eq_comm]
      have hcount (i : Fin d) : (∑ j, l j • ({u j ζ} : Multiset ℂ)).count (u i ζ) = l i := by
        simp [Multiset.count_sum', Multiset.count_singleton, ha.eq_iff]
      simp only [g, pow_ne_zero n hζ0, ite_false, hroots ζ hζ, hset,
        Finset.image_val_of_injOn ha.injOn, Multiset.map_map, Function.comp_def, hcount]
  have hc := Complex.isPrimitiveRoot_exp n hn
  obtain ⟨σ, hσ⟩ := exists_perm_pow_apply_eq_of_map_eq_pow (u := fun i ζ ↦ (u i ζ, l i)) hρ
    hc.pow_eq_one hn (fun i ↦ (huc i).prodMk continuousOn_const)
    (fun ζ hζ hζ0 _ _ h ↦ hinj ζ hζ hζ0 (congrArg Prod.fst h)) hg
  exact ⟨ρ, hρ, hρ1, min_le_right _ _, _, hc, u, l, σ, g, hl, huc, hroots, hinj, hg, hσ⟩

open scoped Classical in
/-- **The roots near the collision, with multiplicities.** In the setting of the orbit branches,
for `s` near `0` the roots `R(x + s)` are the values of the descended branches at the `kₐ`-th
roots of `s`, each taken with the multiplicity `lₐ` of its branch. The labelled branches
`(u_i, l_i)` are distinct off the centre, so the orbits of the rotation on them list the labelled
values `g s`, and expanding each label gives `R(x + s)`. -/
private theorem eq_sum_nsmul_map_nthRoots_descendPow [∀ i, NeZero (n / Function.minimalPeriod σ i)]
    {g : ℂ → Multiset (ℂ × ℕ)} {δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : IsPrimitiveRoot c n)
    (hn : n ≠ 0) (hroots : ∀ ζ ∈ ball (0 : ℂ) ρ, R (x + ζ ^ n) = ∑ i, l i • {u i ζ})
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ)
    (hg : ∀ ζ ∈ ball (0 : ℂ) ρ, g (ζ ^ n) = univ.val.map fun i ↦ (u i ζ, l i))
    (hσ' : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, (u ((σ ^ j) i) ζ, l ((σ ^ j) i)) = (u i (c ^ j * ζ), l i))
    (hδ : 0 < δ) (hδρ : δ ≤ ρ ^ n) (hδ1 : δ ≤ 1) (s : ℂ) (hs : s ∈ ball (0 : ℂ) (δ ^ (d + 1))) :
    R (x + s) = ∑ q : Quotient (Equiv.Perm.SameCycle.setoid σ), l q.out •
      (nthRoots (Function.minimalPeriod σ q.out) s).map
        (descendPow (n / Function.minimalPeriod σ q.out) (u q.out)) := by
  classical
  have hinj' : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ (u i ζ, l i) :=
    fun ζ hζ hζ0 _ _ h ↦ hinj ζ hζ hζ0 (congrArg Prod.fst h)
  obtain ⟨-, -, hcov, -⟩ := eq_sum_map_nthRoots_descendPow (u := fun i ζ ↦ (u i ζ, l i)) hρ hρ1
    hc hn hσ' hinj' hg hδ hδρ
  have hdesc (q : Fin d) : descendPow (n / Function.minimalPeriod σ q) (fun ζ ↦ (u q ζ, l q)) =
      fun t ↦ (descendPow (n / Function.minimalPeriod σ q) (u q) t, l q) := by
    funext t
    simp only [descendPow_apply]
  have : NeZero n := ⟨hn⟩
  -- `s` is an `n`-th power `ζⁿ`, and `R(x + ζⁿ)` expands the labelled values `g (ζⁿ)`
  have hδn : δ ^ (d + 1) ≤ ρ ^ n := (pow_le_of_le_one hδ.le hδ1 (Nat.succ_ne_zero d)).trans hδρ
  have hR' : R (x + s) = ((g s).map fun p : ℂ × ℕ ↦ p.2 • ({p.1} : Multiset ℂ)).sum := by
    obtain ⟨ζ, hζ, rfl⟩ := ball_subset_image_pow_ball hρ.le hρ1 le_rfl (ball_subset_ball hδn hs)
    rw [hg ζ hζ, hroots ζ hζ, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  -- expanding each labelled value `(v t, k)` into `k` copies of `v t`
  rw [hR', hcov s hs, ← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom,
    map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [hdesc, Multiset.coe_sumAddMonoidHom, Multiset.coe_mapAddMonoidHom, Multiset.map_map,
    Function.comp_def, Multiset.sum_map_nsmul]
  rw [show (fun t ↦ ({descendPow (n / Function.minimalPeriod σ q.out) (u q.out) t} :
      Multiset ℂ)) = (fun w ↦ {w}) ∘ descendPow (n / Function.minimalPeriod σ q.out) (u q.out)
      from rfl, ← Multiset.map_map, Multiset.sum_map_singleton]

/-- **Normalization of the root multigraph across a collision, with branch multiplicities.** Let
`b₁, …, b_m` be `C¹` on the disc `ball x r`, `r > 0`, with `b_j(y) = e_j(R(y))` for multisets
`R(y)` of `m` points which have the same number `d` of distinct points for every `y ≠ x`, and let
them solve the equation of the elementary symmetric functions of `m` solutions of
`D_C = \bar∂ + ν W + μ \bar W` with continuous `ν`, `μ`. Then near `x` the root multigraph
`{(y, w) : w ∈ R(y)}` is parametrized by finitely many local branches `t ↦ (x + t^(kₐ), vₐ(t))` on
a disc `ball 0 δ`, with sheet numbers `kₐ ≥ 1` summing to `d` and root multiplicities `lₐ ≥ 1`:

* for `s` in a disc `ball 0 ε`, `R(x + s)` is, with multiplicity, the multiset of the values
  `vₐ(t)` at the `kₐ`-th roots `t` of `s`, each taken `lₐ` times, over all branches `a`, and these
  roots lie in `ball 0 δ`;
* each branch parametrization `t ↦ (t^(kₐ), vₐ(t))` is injective on `ball 0 δ`, and the
  parametrizations of distinct branches meet only over `s = 0`;
* each branch lies over the disc: `t ↦ x + t^(kₐ)` maps `ball 0 δ` into `ball x r`;
* each `vₐ` is continuous on `ball 0 δ`, and off `t = 0` it is `C¹` and solves the pulled-back
  equation `\bar∂v + \overline{kₐ t^(kₐ-1)} (v ν(x + t^(kₐ)) + \bar v μ(x + t^(kₐ))) = 0`;
* each `vₐ` solves the same equation distributionally on the whole disc `ball 0 δ`, centre
  included.

The branches are the orbits of the rotation `ζ ↦ e^(2πi/d!) ζ` on the `d` branches of
`TauCeti.exists_root_branches_hasWeakConjWirtingerDerivOn`, and `kₐ` is the length of an orbit:
the number of sheets of the root multigraph over `ball x ε` that come together at `x` along the
branch `a`. Along a multiply covered component two roots coincide off `x` as well, and `lₐ` is
their common multiplicity there. When the roots are simple off `x`, `d = m` and every `lₐ` is
one. -/
theorem exists_eq_sum_map_nthRoots_hasWeakConjWirtingerDerivOn (hr : 0 < r)
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ}
    (hν : ContinuousOn ν (ball x r)) (hμ : ContinuousOn μ (ball x r))
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (k l : ι → ℕ) (v : ι → ℂ → ℂ), ∃ ε > 0, ∃ δ > 0,
      (∀ a, 0 < k a) ∧ (∀ a, 0 < l a) ∧ ∑ a, k a = d ∧ ∑ a, l a * k a = m ∧
      (∀ s ∈ ball (0 : ℂ) ε, R (x + s) = ∑ a, l a • (nthRoots (k a) s).map (v a)) ∧
      (∀ a, ∀ s ∈ ball (0 : ℂ) ε, ∀ t ∈ nthRoots (k a) s, t ∈ ball (0 : ℂ) δ) ∧
      (∀ a, Set.InjOn (fun t ↦ (t ^ k a, v a t)) (ball 0 δ)) ∧
      (∀ a a', a ≠ a' → ∀ t ∈ ball (0 : ℂ) δ, ∀ t' ∈ ball (0 : ℂ) δ, t ≠ 0 →
        (t ^ k a, v a t) ≠ (t' ^ k a', v a' t')) ∧
      (∀ a, Set.MapsTo (fun t ↦ x + t ^ k a) (ball 0 δ) (ball x r)) ∧
      (∀ a, ContinuousOn (v a) (ball 0 δ)) ∧
      (∀ a, ∀ t ∈ ball (0 : ℂ) δ, t ≠ 0 → ContDiffAt ℝ 1 (v a) t ∧
        conjWirtingerDeriv (v a) t + conj (k a * t ^ (k a - 1)) •
          (v a t • ν (x + t ^ k a) + conj (v a t) • μ (x + t ^ k a)) = 0) ∧
      ∀ a, HasWeakConjWirtingerDerivOn volume ⟨ball 0 δ, isOpen_ball⟩ (v a) fun t ↦
        -(conj (k a * t ^ (k a - 1)) * (v a t * ν (x + t ^ k a) 1 +
          conj (v a t) * μ (x + t ^ k a) 1)) := by
  classical
  have hn : d.factorial ≠ 0 := d.factorial_ne_zero
  obtain ⟨ρ, hρ, hρ1, hρr, c, hc, u, l, σ, g, hl, huc, hroots, hinj, hg, hσ'⟩ :=
    exists_perm_root_branches hr (fun j hj ↦ (hb j hj).continuousOn) hR hcard
  set n := d.factorial
  have hσ (j : ℕ) (i : Fin d) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) ρ) :=
    congrArg Prod.fst (hσ' j i ζ hζ)
  -- the descended branches on `ball 0 δ`, `δ = ρⁿ / 2`
  have hper (i : Fin d) := minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hn hσ hinj i
  have (i : Fin d) : NeZero (n / Function.minimalPeriod σ i) := ⟨(hper i).2.2⟩
  set δ := ρ ^ n / 2
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (half_le_self (by positivity)).trans (pow_le_one₀ hρ.le hρ1)
  have hδρ : ball (0 : ℂ) δ ⊆ ball 0 (ρ ^ n) := ball_subset_ball (half_le_self (by positivity))
  -- the branches lie over `ball x r`, since `δ ≤ 1` and `δ ≤ ρⁿ ≤ ρ ≤ r`
  have hδr (i : Fin d) : δ ^ Function.minimalPeriod σ i ≤ r :=
    (pow_le_of_le_one hδ.le hδ1 (hper i).2.1.ne').trans ((half_le_self (by positivity)).trans
      ((pow_le_of_le_one hρ.le hρ1 hn).trans hρr))
  have hbr (a : Fin d) := descendPow_hasWeakConjWirtingerDerivOn hb hR hcard hν hμ heq hρ hρ1
    hρr hc hn huc hl hroots hσ hinj a
  -- the geometry of the branches, from their values
  obtain ⟨hk0, hsum, -, hball, -, hinjOn, hdisj⟩ :=
    eq_sum_map_nthRoots_descendPow (g := fun y ↦ (g y).map Prod.fst) hρ hρ1 hc hn hσ hinj
      (fun ζ hζ ↦ by simp [hg ζ hζ, Function.comp_def]) hδ
      (half_le_self (by positivity))
  have hRs := eq_sum_nsmul_map_nthRoots_descendPow hρ hρ1 hc hn hroots hinj hg hσ' hδ
    (half_le_self (by positivity)) hδ1
  -- every `nthRoots k s` has `k` points, so the multiplicities add up to `m`
  have hlk : ∑ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
      l q.out * Function.minimalPeriod σ q.out = m := by
    have h := congrArg Multiset.card (hRs 0 (mem_ball_self (by positivity)))
    simp only [add_zero, Multiset.card_sum, Multiset.card_nsmul, Multiset.card_map, nthRoots,
      IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C] at h
    rw [← h, (hR x (mem_ball_self hr)).1]
  exact ⟨Quotient (Equiv.Perm.SameCycle.setoid σ), inferInstance,
    fun q ↦ Function.minimalPeriod σ q.out, fun q ↦ l q.out,
    fun q ↦ descendPow (n / Function.minimalPeriod σ q.out) (u q.out),
    δ ^ (d + 1), by positivity, δ, hδ, hk0, fun q ↦ hl q.out, hsum, hlk, hRs,
    hball, hinjOn, hdisj,
    fun q t ht ↦ by
      simpa [mem_ball_iff_norm] using mapsTo_pow_ball_zero (hk0 q).ne' (hδr q.out) ht,
    fun q ↦ (hbr q.out).1.mono hδρ,
    fun q t ht ↦ (hbr q.out).2.1 t (hδρ ht), fun q ↦ (hbr q.out).2.2⟩

end Orbits

end TauCeti
