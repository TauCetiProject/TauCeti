/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Root.Branch
public import TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Root.Multiple
import TauCeti.Topology.Algebra.Polynomial.Basic
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Limit
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Polynomial.Puiseux.PowerSubstitution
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

with continuous `(0,1)`-forms `ν`, `μ`. Where the roots are simple, the root multigraph
`{(y, w) : P_y(w) = 0}` is a union of graphs of solutions of `D_C`
(`TauCeti.exists_root_branch_conjWirtingerDeriv_add_add_eq_zero`), and so it is where the number
of distinct roots is locally maximal, with constant multiplicities
(`TauCeti.exists_root_branches_conjWirtingerDeriv_add_add_eq_zero_of_card_toFinset_le`). This file
treats a point `x` where roots may collide, assuming that the roots have the same number `d` of
distinct values at every other point of the disc, and parametrizes the roots there by continuous
weak solutions of the pulled-back equation. Roots may be repeated throughout the disc, as along a
multiply covered component of the limiting curve, where two roots coincide on an open set.

After the substitution `y = x + ζⁿ`, `n = m!`, the distinct roots become `d` continuous functions
`u_i` on a disc about `ζ = 0`, with constant multiplicities `N_i`
(`TauCeti.exists_root_branches_hasWeakConjWirtingerDerivOn`):

* `R(x + ζⁿ) = ∑ N_i {u_i(ζ)}` for every `ζ` in the disc, including `ζ = 0`, and the `u_i(ζ)` are
  distinct for `ζ ≠ 0`;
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
`(u_(σ i)(ζ), N_(σ i)) = (u_i(c ζ), N_i)` for a permutation `σ` of the labels, the same on the
whole disc because the distinct roots are distinct off the centre
(`TauCeti.exists_perm_pow_apply_eq_of_map_eq`). Along a cycle of `σ` of length `k`, the branch `u_a`
is invariant under the rotations by the `(n / k)`-th roots of unity, so it factors as
`u_a(ζ) = v(ζ^(n / k))` through its descent `v = TauCeti.descendPow (n / k) u_a`, which is
continuous because `ζ ↦ ζ^(n / k)` is an open map (`TauCeti.continuousOn_descendPow`). These
functions are the local branches of the root multigraph at `x`, with the cycle lengths `k` as sheet
numbers and the `N_a` as multiplicities
(`TauCeti.exists_eq_sum_map_nthRoots_hasWeakConjWirtingerDerivOn`):

* `∑ N k = m`, and for `s` near `0` the roots `R(x + s)` are, with multiplicity, `N` times the
  values `v(t)` at the `k`-th roots `t` of `s` (`Polynomial.nthRoots`), summed over the branches;
* each branch `t ↦ (x + tᵏ, v(t))` is injective on its disc, and distinct branches meet only over
  `y = x`;
* each `v` is `C¹` off `t = 0` and solves `\bar∂v + \overline{k t^(k-1)} (v ν(x + tᵏ) +
  \bar v μ(x + tᵏ)) = 0` there, and it solves the same equation distributionally across `t = 0`.

So near the collision the root multigraph is the union of the images of finitely many injective
continuous maps `t ↦ (x + tᵏ, v(t))` of discs, disjoint off the fibre over `x`, with
multiplicities: its normalization there. When `ν` and `μ` are Hölder continuous, the branches are
`C¹` across the centre as well (`TauCeti.exists_eq_sum_map_nthRoots_contDiffOn`, in
`TauCeti.Analysis.Complex.Wirtinger.Root.Regularity`).

The proof follows the distinct roots. Off the centre they are the roots of the separable
polynomial `∏_{w ∈ R(y)} (X - w)` with `d` roots, whose coefficients are continuous since near
each point the roots are listed by branches of constant multiplicity; after the substitution these
roots are continuous on the punctured disc
(`TauCeti.Polynomial.exists_continuousOn_prod_X_sub_C_add_pow_of_ne`) and extend across the
centre by their limits (`TauCeti.Polynomial.exists_continuousOn_isRoot_of_continuousOn`). Their
multiplicities are locally constant on the connected punctured disc, hence constant, and the
roots at the centre are the limits of the roots nearby
(`TauCeti.Polynomial.eq_prod_X_sub_C_of_continuousAt`). Off the centre a branch agrees with the
`C¹` branch of constant multiplicity through its value
(`TauCeti.exists_root_branches_conjWirtingerDeriv_add_add_eq_zero_of_card_toFinset_le`), and the
chain rule `TauCeti.conjWirtingerDeriv_comp_eq_conj_smul` pulls its equation back along
`ζ ↦ x + ζⁿ`. The continuous branch acquires no point mass at the centre
(`TauCeti.HasWeakConjWirtingerDerivOn.of_diff_singleton`). The rotation acts on the branches
labelled by their multiplicities, values in `ℂ × ℕ`, which stay distinct off the centre.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Finset Filter Metric Polynomial Topology ComplexConjugate MeasureTheory

namespace TauCeti

variable {m d : ℕ} {b : ℕ → ℂ → ℂ} {x : ℂ} {r : ℝ} {R : ℂ → Multiset ℂ}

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

/-- The substitution `ζ ↦ x + ζⁿ` maps `ball 0 R'` into `ball x r` when `R' ^ n ≤ r`. -/
private theorem mapsTo_add_pow_ball {n : ℕ} {R' : ℝ} (hn : n ≠ 0) (hR'n : R' ^ n ≤ r) :
    Set.MapsTo (fun ζ : ℂ ↦ x + ζ ^ n) (ball 0 R') (ball x r) := fun _ hζ ↦ by
  simpa [mem_ball_iff_norm] using mapsTo_pow_ball_zero hn hR'n hζ

/-- After the substitution `y = x + ζⁿ`, the coefficients of `∏_{w ∈ R(x + ζⁿ)} (X - w)` are
continuous at the centre `ζ = 0`. -/
private theorem continuousAt_coeff_prod_X_sub_C_add_pow {n : ℕ} {R' : ℝ}
    (hb : ∀ j ∈ Icc 1 m, ContinuousOn (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hn : n ≠ 0) (hR' : 0 < R') (hR'n : R' ^ n ≤ r) {k : ℕ} (hk : k ≤ m) :
    ContinuousAt (fun ζ : ℂ ↦ ((R (x + ζ ^ n)).map fun w ↦ X - C w).prod.coeff k) 0 :=
  ((continuousOn_coeff_prod_X_sub_C hb hR hk).continuousAt
    (isOpen_ball.mem_nhds (mapsTo_add_pow_ball hn hR'n (mem_ball_self hR')))).comp_of_eq
    (f := fun ζ : ℂ ↦ x + ζ ^ n) (by fun_prop) rfl

/-- Near a point `y₀ ≠ x` of the disc, when the roots have the same number `d` of distinct values
at every point of the disc other than `x`, they are listed by branches of constant multiplicity
through the roots of `P_(y₀)`, each `C¹` at `y₀` and solving `D_C` near `y₀`. -/
private theorem exists_root_branches_of_ne
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) (ν μ : ℂ → ℂ →L⋆[ℂ] ℂ)
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    {y₀ : ℂ} (hy₀ : y₀ ∈ ball x r \ {x}) :
    ∃ v : ℂ → ℂ → ℂ, (∀ w ∈ R y₀, v w y₀ = w ∧ ContDiffAt ℝ 1 (v w) y₀ ∧
      ∀ᶠ y in 𝓝 y₀, conjWirtingerDeriv (v w) y + v w y • ν y + conj (v w y) • μ y = 0) ∧
      ∀ᶠ y in 𝓝 y₀, R y = (R y₀).map fun w ↦ v w y := by
  have hnhds : ball x r \ {x} ∈ 𝓝 y₀ := (isOpen_ball.sdiff isClosed_singleton).mem_nhds hy₀
  exact exists_root_branches_conjWirtingerDeriv_add_add_eq_zero_of_card_toFinset_le one_ne_zero
    (fun j hj ↦ (hb j hj).contDiffAt (isOpen_ball.mem_nhds hy₀.1))
    (eventually_of_mem hnhds fun y hy ↦ hR y hy.1)
    (eventually_of_mem hnhds fun y hy ↦
      ((hcard y hy.1 hy.2).trans (hcard y₀ hy₀.1 hy₀.2).symm).le)
    ν μ (eventually_of_mem hnhds fun y hy ↦ heq y hy.1)

/-- Near a point `y₀ ≠ x` where the roots are listed by branches `v w` through the roots of
`P_(y₀)`, the branches through distinct roots stay distinct, since the roots keep `d` distinct
values. -/
private theorem eventually_injOn_root_branches
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) {y₀ : ℂ}
    (hy₀ : y₀ ∈ ball x r \ {x}) {v : ℂ → ℂ → ℂ}
    (hRv : ∀ᶠ y in 𝓝 y₀, R y = (R y₀).map fun w ↦ v w y) :
    ∀ᶠ y in 𝓝 y₀, Set.InjOn (fun w ↦ v w y) {w | w ∈ R y₀} := by
  classical
  have hnhds : ball x r \ {x} ∈ 𝓝 y₀ := (isOpen_ball.sdiff isClosed_singleton).mem_nhds hy₀
  filter_upwards [hRv, hnhds] with y hy hyU
  have h := (Finset.card_image_iff (s := (R y₀).toFinset) (f := fun w ↦ v w y)).1 (by
    rw [← Multiset.toFinset_map, ← hy, hcard y hyU.1 hyU.2, hcard y₀ hy₀.1 hy₀.2])
  rwa [Multiset.coe_toFinset] at h

/-- **A continuous root follows a branch.** If near `y₀` the roots are listed by branches `v w`
through the roots `w ∈ R(y₀)`, continuous at `y₀` with `v w (y₀) = w`, then a function `u`
continuous at `ζ`, whose values `u(z)` are roots in `R(h(z))` for a map `h` continuous at `ζ` with
`h(ζ) = y₀`, is near `ζ` the branch through `u(ζ)` composed with `h`. -/
private theorem eventuallyEq_root_branch {y₀ : ℂ} {v : ℂ → ℂ → ℂ}
    (hv : ∀ w ∈ R y₀, v w y₀ = w ∧ ContinuousAt (v w) y₀)
    (hRv : ∀ᶠ y in 𝓝 y₀, R y = (R y₀).map fun w ↦ v w y) {h u : ℂ → ℂ} {ζ : ℂ}
    (hh : ContinuousAt h ζ) (hhζ : h ζ = y₀) (hu : ContinuousAt u ζ)
    (hroot : ∀ᶠ z in 𝓝 ζ, u z ∈ R (h z)) : u =ᶠ[𝓝 ζ] fun z ↦ v (u ζ) (h z) := by
  classical
  subst hhζ
  -- the branches through the other roots of `P_(h ζ)` stay away from `u`
  have hsep : ∀ᶠ z in 𝓝 ζ, ∀ w ∈ (R (h ζ)).toFinset, w ≠ u ζ → v w (h z) ≠ u z := by
    refine (eventually_all_finset _).2 fun w hw ↦ ?_
    obtain ⟨hvw, hvc⟩ := hv w (Multiset.mem_toFinset.1 hw)
    by_cases hwu : w = u ζ
    · exact Eventually.of_forall fun _ h' ↦ (h' hwu).elim
    · refine (((hvc.comp hh).sub hu).eventually_ne ?_).mono fun z hz _ ↦ sub_ne_zero.1 hz
      simpa [hvw, sub_eq_zero] using hwu
  filter_upwards [hroot, hh.eventually hRv, hsep] with z hzR hzRv hzsep
  rw [hzRv] at hzR
  obtain ⟨w, hw, hwz⟩ := Multiset.mem_map.1 hzR
  by_cases hwu : w = u ζ
  · subst hwu
    exact hwz.symm
  · exact (hzsep w (Multiset.mem_toFinset.2 hw) hwu hwz).elim

/-- **A root branch off the collision solves the pulled-back equation.** Let the roots have the
same number `d` of distinct values at every point of `ball x r` other than `x`, let `u` be
continuous at `ζ ≠ 0`, with `u(z)` a root of `P_(x + zⁿ)` for `z` near `ζ`, and let
`x + ζⁿ ∈ ball x r`. Then `u` is `C¹` at `ζ` and solves
`\bar∂u + \overline{n ζ^(n-1)} (u ν(x + ζⁿ) + \bar u μ(x + ζⁿ)) = 0` there, the pullback of
`D_C u = 0` along `ζ ↦ x + ζⁿ`. The root `u(ζ)` may be repeated. -/
private theorem contDiffAt_and_conjWirtingerDeriv_add_smul_eq_zero {n : ℕ}
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) (ν μ : ℂ → ℂ →L⋆[ℂ] ℂ)
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    {u : ℂ → ℂ} {ζ : ℂ} (hζ : x + ζ ^ n ∈ ball x r) (hζ0 : ζ ≠ 0) (hu : ContinuousAt u ζ)
    (hroot : ∀ᶠ z in 𝓝 ζ, u z ∈ R (x + z ^ n)) :
    ContDiffAt ℝ 1 u ζ ∧ conjWirtingerDeriv u ζ +
      conj (n * ζ ^ (n - 1)) • (u ζ • ν (x + ζ ^ n) + conj (u ζ) • μ (x + ζ ^ n)) = 0 := by
  set h : ℂ → ℂ := fun z ↦ x + z ^ n
  have hne : h ζ ≠ x := by simpa [h] using pow_ne_zero n hζ0
  -- the branch through the root `u ζ` of `P_(h ζ)`, whatever its multiplicity
  obtain ⟨v, hv, hRv⟩ := exists_root_branches_of_ne hb hR hcard ν μ heq ⟨hζ, hne⟩
  obtain ⟨hvu, hvc, hveq⟩ := hv (u ζ) hroot.self_of_nhds
  have huv : u =ᶠ[𝓝 ζ] v (u ζ) ∘ h := eventuallyEq_root_branch
    (fun w hw ↦ ⟨(hv w hw).1, (hv w hw).2.1.continuousAt⟩) hRv (by fun_prop) rfl hu hroot
  have hderiv : HasDerivAt h (n * ζ ^ (n - 1)) ζ := (hasDerivAt_pow n ζ).const_add x
  refine ⟨(hvc.comp ζ (by fun_prop)).congr_of_eventuallyEq huv, ?_⟩
  -- the chain rule pulls `\bar∂v` back along `h`
  have hpull : conjWirtingerDeriv u ζ =
      conj (n * ζ ^ (n - 1)) • conjWirtingerDeriv (v (u ζ)) (h ζ) := by
    rw [huv.conjWirtingerDeriv_eq]
    exact conjWirtingerDeriv_comp_eq_conj_smul (hvc.differentiableAt one_ne_zero) hderiv
  -- the equation of the branch at `h ζ`, where it takes the value `u ζ`
  have hv' : conjWirtingerDeriv (v (u ζ)) (h ζ) = -(u ζ • ν (h ζ) + conj (u ζ) • μ (h ζ)) := by
    have h₀ := hveq.self_of_nhds
    rw [hvu] at h₀
    exact eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans h₀)
  rw [hpull, hv']
  module

/-- Off `x`, the coefficients of the polynomial `∏_{w ∈ R(y)} (X - w)` whose roots are the
distinct roots are continuous, since near each `y₀ ≠ x` its roots are the branches through the
distinct roots of `P_(y₀)`. -/
private theorem continuousOn_coeff_prod_toFinset
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) (ν μ : ℂ → ℂ →L⋆[ℂ] ℂ)
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) (k : ℕ) :
    ContinuousOn (fun y ↦ (∏ w ∈ (R y).toFinset, (X - C w)).coeff k) (ball x r \ {x}) := by
  classical
  intro y₀ hy₀
  obtain ⟨v, hv, hRv⟩ := exists_root_branches_of_ne hb hR hcard ν μ heq hy₀
  have hprod : (fun y ↦ (∏ w ∈ (R y₀).toFinset, (X - C (v w y))).coeff k) =ᶠ[𝓝 y₀]
      fun y ↦ (∏ w ∈ (R y).toFinset, (X - C w)).coeff k := by
    filter_upwards [hRv, eventually_injOn_root_branches hcard hy₀ hRv] with y hy hinj
    rw [hy, Multiset.toFinset_map, Finset.prod_image fun w hw w' hw' ↦
      hinj (Multiset.mem_toFinset.1 hw) (Multiset.mem_toFinset.1 hw')]
  have hc : ContinuousAt (fun y (w : (R y₀).toFinset) ↦ v w y) y₀ :=
    continuousAt_pi.2 fun w ↦ (hv w (Multiset.mem_toFinset.1 w.property)).2.1.continuousAt
  have hcoeff := (Polynomial.continuous_coeff_prod_X_sub_C
    (Finset.univ : Finset (R y₀).toFinset) k).continuousAt.comp hc
  refine ((hcoeff.congr (Eventually.of_forall fun y ↦ ?_)).congr hprod).continuousWithinAt
  exact congrArg (fun p : ℂ[X] ↦ p.coeff k)
    (Finset.prod_coe_sort (R y₀).toFinset fun w ↦ X - C (v w y))
/-- **Root branches extend across the centre.** Let `v_i` be continuous on the punctured disc
`ball 0 R' \ {0}`, `R' > 0`, with values roots of `P_(x + ζⁿ)`, where `ζ ↦ x + ζⁿ` maps `ball 0 R'`
into `ball x r` and the `b_j` are continuous on `ball x r`. Then each `v_i` converges at the centre
to a root of `P_x`, so it extends to a function `u_i` continuous on `ball 0 R'` with values roots
of `P_(x + ζⁿ)`. -/
private theorem exists_continuousOn_extend_root_branches {n : ℕ} {R' : ℝ} {v : Fin d → ℂ → ℂ}
    (hb : ∀ j ∈ Icc 1 m, ContinuousOn (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hn : n ≠ 0) (hR' : 0 < R') (hR'n : R' ^ n ≤ r)
    (hvc : ∀ i, ContinuousOn (v i) (ball 0 R' \ {0}))
    (hmemv : ∀ ζ ∈ ball (0 : ℂ) R' \ {0}, ∀ i, v i ζ ∈ R (x + ζ ^ n)) :
    ∃ u : Fin d → ℂ → ℂ, (∀ i, ContinuousOn (u i) (ball 0 R')) ∧
      (∀ ζ ∈ ball (0 : ℂ) R', ∀ i, u i ζ ∈ R (x + ζ ^ n)) ∧ ∀ i ζ, ζ ≠ 0 → u i ζ = v i ζ := by
  have hpow := mapsTo_add_pow_ball (x := x) hn hR'n
  -- the polynomials `P_y` after the substitution, continuous at the centre
  set P : ℂ → ℂ[X] := fun ζ ↦ ((R (x + ζ ^ n)).map fun w ↦ X - C w).prod with hP
  have hPne (ζ : ℂ) : P ζ ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun w _ ↦ monic_X_sub_C w).ne_zero
  have hG : ∀ k ≤ m, ContinuousAt (fun ζ ↦ (P ζ).coeff k) 0 := fun _ hk ↦
    continuousAt_coeff_prod_X_sub_C_add_pow hb hR hn hR' hR'n hk
  have hGdeg : ∀ᶠ ζ in 𝓝 (0 : ℂ), (P ζ).degree = m :=
    eventually_of_mem (ball_mem_nhds 0 hR') fun ζ hζ ↦ by
      rw [degree_eq_natDegree (hPne ζ), hP, natDegree_multiset_prod_X_sub_C_eq_card,
        (hR _ (hpow hζ)).1]
  -- each branch converges at the centre to a root; extend it by its limit
  obtain ⟨u, huc, hu0, hu⟩ := Polynomial.exists_continuousOn_isRoot_of_continuousOn
    (by simp [Complex.rank_real_complex]) hG hGdeg hR' hvc fun i ζ hζ ↦
      (mem_roots (hPne ζ)).1 <| by
        rw [hP, roots_multiset_prod_X_sub_C]
        exact hmemv ζ hζ i
  refine ⟨u, huc, fun ζ hζ i ↦ ?_, hu⟩
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · have h := (mem_roots (hPne 0)).2 (hu0 i)
    rwa [hP, roots_multiset_prod_X_sub_C] at h
  · rw [hu i ζ hζ0]
    exact hmemv ζ ⟨hζ, hζ0⟩ i

/-- **The distinct roots continue across the collision.** If the roots have `d` distinct values at
every point of `ball x r` other than `x`, then after the substitution `y = x + ζⁿ`, `d! ∣ n`, there
are `d` functions `u_i`, continuous on `ball 0 R'`, whose values are roots of `P_(x + ζⁿ)` and
which list the distinct roots off the centre. -/
private theorem exists_continuousOn_distinct_root_branches {n : ℕ} {R' : ℝ}
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) (ν μ : ℂ → ℂ →L⋆[ℂ] ℂ)
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    (hn : n ≠ 0) (hR' : 0 < R') (hR'n : R' ^ n ≤ r) (hdvd : d.factorial ∣ n) :
    ∃ u : Fin d → ℂ → ℂ, (∀ i, ContinuousOn (u i) (ball 0 R')) ∧
      (∀ ζ ∈ ball (0 : ℂ) R', ∀ i, u i ζ ∈ R (x + ζ ^ n)) ∧
      ∀ ζ ∈ ball (0 : ℂ) R', ζ ≠ 0 →
        (R (x + ζ ^ n)).toFinset.val = univ.val.map fun i ↦ u i ζ := by
  classical
  -- off the centre, the distinct roots are continuous after the substitution
  obtain ⟨v, hvc, hvF, -⟩ := TauCeti.Polynomial.exists_continuousOn_prod_X_sub_C_add_pow_of_ne
    (F := fun y ↦ ∏ w ∈ (R y).toFinset, (X - C w))
    (fun k _ ↦ continuousOn_coeff_prod_toFinset hb hR hcard ν μ heq k)
    (fun y _ ↦ monic_prod_of_monic _ _ fun w _ ↦ monic_X_sub_C w)
    (fun y hy ↦ by
      rw [natDegree_prod_of_monic _ _ fun w _ ↦ monic_X_sub_C w]
      simp [hcard y hy.1 hy.2])
    (fun y _ ↦ separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h ↦ h) hn hR'n hdvd
  have hset (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) R' \ {0}) :
      (R (x + ζ ^ n)).toFinset.val = univ.val.map fun i ↦ v i ζ := by
    have h := congrArg Polynomial.roots (hvF ζ hζ)
    have hmap : (univ.val.map fun i ↦ X - C (v i ζ)) =
        (univ.val.map fun i ↦ v i ζ).map fun w ↦ X - C w := by
      simp only [Multiset.map_map, Function.comp_def]
    rwa [roots_prod_X_sub_C, Finset.prod_eq_multiset_prod, hmap,
      roots_multiset_prod_X_sub_C] at h
  have hmemv (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) R' \ {0}) (i : Fin d) : v i ζ ∈ R (x + ζ ^ n) := by
    rw [← Multiset.mem_toFinset, ← Finset.mem_val, hset ζ hζ]
    exact Multiset.mem_map_of_mem _ (mem_univ_val i)
  obtain ⟨u, huc, hmem, hu⟩ := exists_continuousOn_extend_root_branches
    (fun j hj ↦ (hb j hj).continuousOn) hR hn hR' hR'n hvc hmemv
  refine ⟨u, huc, hmem, fun ζ hζ hζ0 ↦ ?_⟩
  simpa only [hu _ _ hζ0] using hset ζ ⟨hζ, hζ0⟩

/-- **The multiplicities of the branches are constant off the centre.** For branches `u_i`
continuous on `ball 0 R'` whose values are roots of `P_(x + ζⁿ)`, the multiplicity of `u_i(ζ)` in
`R(x + ζⁿ)` does not depend on `ζ ≠ 0`: near each point of the connected punctured disc the
branch follows a root branch of constant multiplicity. -/
private theorem exists_count_eq {n : ℕ} {R' : ℝ} {u : Fin d → ℂ → ℂ}
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) (ν μ : ℂ → ℂ →L⋆[ℂ] ℂ)
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    (hn : n ≠ 0) (hR' : 0 < R') (hR'n : R' ^ n ≤ r) (huc : ∀ i, ContinuousOn (u i) (ball 0 R'))
    (hmem : ∀ ζ ∈ ball (0 : ℂ) R', ∀ i, u i ζ ∈ R (x + ζ ^ n)) :
    ∃ N : Fin d → ℕ, ∀ i, ∀ ζ ∈ ball (0 : ℂ) R' \ {0}, (R (x + ζ ^ n)).count (u i ζ) = N i := by
  classical
  set S := ball (0 : ℂ) R' \ {0}
  have hpow (ζ : ℂ) (hζ : ζ ∈ S) : x + ζ ^ n ∈ ball x r \ {x} :=
    ⟨mapsTo_add_pow_ball hn hR'n hζ.1, by simpa using pow_ne_zero n hζ.2⟩
  -- the multiplicity of each branch is locally constant off the centre
  have hloc (i : Fin d) (ζ₁ : ℂ) (hζ₁ : ζ₁ ∈ S) :
      ∀ᶠ z in 𝓝 ζ₁, (R (x + z ^ n)).count (u i z) = (R (x + ζ₁ ^ n)).count (u i ζ₁) := by
    obtain ⟨v, hv, hRv⟩ := exists_root_branches_of_ne hb hR hcard ν μ heq (hpow ζ₁ hζ₁)
    have hh : ContinuousAt (fun z : ℂ ↦ x + z ^ n) ζ₁ := by fun_prop
    have huv := eventuallyEq_root_branch (fun w hw ↦ ⟨(hv w hw).1, (hv w hw).2.1.continuousAt⟩)
      hRv hh rfl ((huc i).continuousAt (isOpen_ball.mem_nhds hζ₁.1))
      (eventually_of_mem (isOpen_ball.mem_nhds hζ₁.1) fun z hz ↦ hmem z hz i)
    filter_upwards [huv, hh.eventually hRv,
      hh.eventually (eventually_injOn_root_branches hcard (hpow ζ₁ hζ₁) hRv)] with z hz hzR hzinj
    rw [hz, hzR, Multiset.count_map_eq_count _ _ hzinj _ (hmem ζ₁ hζ₁.1 i)]
  -- the punctured disc is connected, so each multiplicity is constant there
  have hS : IsPreconnected S := (isPathConnected_ball_sdiff_singleton
    (by simp [Complex.rank_real_complex]) (0 : ℂ) hR').isConnected.isPreconnected
  have hζ₀ : ((R' / 2 : ℝ) : ℂ) ∈ S := ofReal_half_mem_ball_sdiff_zero hR'
  refine ⟨fun i ↦ (R (x + ((R' / 2 : ℝ) : ℂ) ^ n)).count (u i ((R' / 2 : ℝ) : ℂ)),
    fun i ζ hζ ↦ hS.constant (f := fun z ↦ (R (x + z ^ n)).count (u i z))
      (fun ζ₁ hζ₁ ↦ ?_) hζ hζ₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, nhds_discrete ℕ, tendsto_pure]
  exact hloc i ζ₁ hζ₁

/-- Listing `a_i` once for each point of `Fin (N_i)`, through any enumeration `e` of the sigma type
`Σ i, Fin (N_i)`, gives the multiset `∑ N_i {a_i}`. -/
private theorem map_univ_val_fst_equiv_eq_sum_replicate {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {N : ι → ℕ} (e : κ ≃ Σ i, Fin (N i)) (a : ι → α) :
    (univ.val.map fun j ↦ a (e j).1) = ∑ i, Multiset.replicate (N i) (a i) :=
  calc univ.val.map (fun j ↦ a (e j).1) = ∑ j, {a (e j).1} := by
        simpa [sum_eq_multiset_sum, -sum_map_val] using
          (Multiset.sum_map_singleton (univ.val.map fun j ↦ a (e j).1)).symm
    _ = ∑ p : Σ i, Fin (N i), {a p.1} := e.sum_comp fun p ↦ {a p.1}
    _ = ∑ i, Multiset.replicate (N i) (a i) := by
        simp [Fintype.sum_sigma, Multiset.nsmul_singleton]

/-- **The roots at the centre, with multiplicity.** If `u_i` are continuous on `ball 0 R'`,
`R' > 0`, and off the centre `R(x + ζⁿ)` lists each `u_i(ζ)` with multiplicity `N_i`, then so does
`R(x)` with the values `u_i(0)`: the roots depend continuously on the coefficients. -/
private theorem eq_sum_replicate_zero {n : ℕ} {R' : ℝ} {u : Fin d → ℂ → ℂ} {N : Fin d → ℕ}
    (hb : ∀ j ∈ Icc 1 m, ContinuousOn (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hn : n ≠ 0) (hR' : 0 < R') (hR'n : R' ^ n ≤ r) (huc : ∀ i, ContinuousOn (u i) (ball 0 R'))
    (hoff : ∀ ζ ∈ ball (0 : ℂ) R' \ {0}, R (x + ζ ^ n) = ∑ i, Multiset.replicate (N i) (u i ζ)) :
    R x = ∑ i, Multiset.replicate (N i) (u i 0) := by
  classical
  -- the roots listed with repetitions by `Fin M`
  set e := (Fintype.equivFin (Σ i, Fin (N i))).symm
  have hlist (a : Fin d → ℂ) := map_univ_val_fst_equiv_eq_sum_replicate e a
  have hpow := mapsTo_add_pow_ball (x := x) hn hR'n
  have hζ₀ := ofReal_half_mem_ball_sdiff_zero hR'
  have hM : Fintype.card (Σ i, Fin (N i)) = m := by
    have h := congrArg Multiset.card ((hlist fun i ↦ u i _).trans (hoff _ hζ₀).symm)
    rwa [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      (hR _ (hpow hζ₀.1)).1] at h
  set P : ℂ → ℂ[X] := fun ζ ↦ ((R (x + ζ ^ n)).map fun w ↦ X - C w).prod with hP
  have hprod (a : Fin d → ℂ) :
      ((∑ i, Multiset.replicate (N i) (a i)).map fun w ↦ X - C w).prod =
        ∏ j, (X - C (a (e j).1)) := by
    rw [← hlist, Multiset.map_map, Finset.prod_eq_multiset_prod]
    simp only [Function.comp_def]
  -- the factorization off the centre passes to the limit
  have h0 := Polynomial.eq_prod_X_sub_C_of_continuousAt (F := P) (c := 0)
    (u := fun j ζ ↦ u (e j).1 ζ)
    (fun _ hk ↦ continuousAt_coeff_prod_X_sub_C_add_pow hb hR hn hR' hR'n (hM ▸ hk))
    (eventually_of_mem (ball_mem_nhds 0 hR') fun ζ hζ ↦ by
      rw [hP, natDegree_multiset_prod_X_sub_C_eq_card, (hR _ (hpow hζ)).1, hM])
    (fun j ↦ (huc _).continuousAt (ball_mem_nhds 0 hR')) (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds 0 hR')] with ζ hζ0 hζ
      rw [hP]
      dsimp only
      rw [hoff ζ ⟨hζ, hζ0⟩, hprod])
  have h := congrArg Polynomial.roots (h0.trans (hprod fun i ↦ u i 0).symm)
  rwa [hP, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C, zero_pow hn, add_zero] at h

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

/-- A value `a_i` of positive multiplicity `N_i` lies in `∑ N_j {a_j}`. -/
private theorem mem_sum_replicate_of_pos {ι α : Type*} [Fintype ι] {N : ι → ℕ} {a : ι → α}
    {i : ι} (hN : 0 < N i) : a i ∈ ∑ j, Multiset.replicate (N j) (a j) :=
  Multiset.mem_sum.2 ⟨i, mem_univ i, Multiset.mem_replicate.2 ⟨hN.ne', rfl⟩⟩

/-- The number `d` of distinct roots off `x` is at most the number `m` of roots. -/
private theorem le_of_card_toFinset_eq_of_ne (hr : 0 < r)
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) : d ≤ m := by
  have hy : x + ((r / 2 : ℝ) : ℂ) ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hyx : x + ((r / 2 : ℝ) : ℂ) ≠ x := by simpa using hr.ne'
  rw [← hcard _ hy hyx, ← (hR _ hy).1]
  exact Multiset.toFinset_card_le _

/-- **Constant-multiplicity root branches through a collision.** If the roots have `d` distinct
values at every point of `ball x r` other than `x`, then after the substitution `y = x + ζⁿ`,
`d! ∣ n`, there are `d` functions `u_i`, continuous on `ball 0 R'` and distinct off the centre, and
multiplicities `N_i ≥ 1` with `R(x + ζⁿ) = ∑ N_i {u_i(ζ)}` on the whole disc, centre included. Off
the centre, labelling each distinct root by its multiplicity lists the pairs `(u_i(ζ), N_i)`. -/
private theorem exists_continuousOn_root_branches {n : ℕ} {R' : ℝ}
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) (ν μ : ℂ → ℂ →L⋆[ℂ] ℂ)
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    (hn : n ≠ 0) (hR' : 0 < R') (hR'n : R' ^ n ≤ r) (hdvd : d.factorial ∣ n) :
    ∃ (u : Fin d → ℂ → ℂ) (N : Fin d → ℕ), (∀ i, 0 < N i) ∧
      (∀ i, ContinuousOn (u i) (ball 0 R')) ∧
      (∀ ζ ∈ ball (0 : ℂ) R', R (x + ζ ^ n) = ∑ i, Multiset.replicate (N i) (u i ζ)) ∧
      (∀ ζ ∈ ball (0 : ℂ) R', ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) ∧
      ∀ ζ ∈ ball (0 : ℂ) R', ζ ≠ 0 →
        (R (x + ζ ^ n)).toFinset.val.map (fun w ↦ (w, (R (x + ζ ^ n)).count w)) =
          univ.val.map fun i ↦ (u i ζ, N i) := by
  classical
  obtain ⟨u, huc, hmem, hset⟩ :=
    exists_continuousOn_distinct_root_branches hb hR hcard ν μ heq hn hR' hR'n hdvd
  obtain ⟨N, hN⟩ := exists_count_eq hb hR hcard ν μ heq hn hR' hR'n huc hmem
  -- off the centre, `R(x + ζⁿ)` lists each distinct root `u_i(ζ)` with its multiplicity `N_i`
  have hoff (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) R' \ {0}) :
      R (x + ζ ^ n) = ∑ i, Multiset.replicate (N i) (u i ζ) := by
    conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq (R (x + ζ ^ n))]
    rw [Finset.sum_eq_multiset_sum, hset ζ hζ.1 hζ.2, Multiset.map_map,
      ← Finset.sum_eq_multiset_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Function.comp_apply, hN i ζ hζ, Multiset.nsmul_singleton]
  have hζ₀ := ofReal_half_mem_ball_sdiff_zero hR'
  refine ⟨u, N, fun i ↦ ?_, huc, fun ζ hζ ↦ ?_, fun ζ hζ hζ0 ↦ ?_, fun ζ hζ hζ0 ↦ ?_⟩
  · rw [← hN i _ hζ₀]
    exact Multiset.count_pos.2 (hmem _ hζ₀.1 i)
  · rcases eq_or_ne ζ 0 with rfl | hζ0
    · rw [zero_pow hn, add_zero]
      exact eq_sum_replicate_zero (fun j hj ↦ (hb j hj).continuousOn) hR hn hR' hR'n huc hoff
    · exact hoff ζ ⟨hζ, hζ0⟩
  · have hnd := (R (x + ζ ^ n)).toFinset.nodup
    rw [hset ζ hζ hζ0] at hnd
    exact fun i j hij ↦ Multiset.inj_on_of_nodup_map hnd i (mem_univ_val i) j (mem_univ_val j) hij
  · rw [hset ζ hζ hζ0, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ by simp [hN i ζ ⟨hζ, hζ0⟩]

/-- **Normalization of the root multigraph across a collision, branch by branch.** Let
`b₁, …, b_m` be `C¹` on the disc `ball x r`, `r > 0`, with `b_j(y) = e_j(R(y))` for multisets
`R(y)` of `m` points having the same number `d` of distinct points for every `y ≠ x`, and let them
solve the equation of the elementary symmetric functions of `m` solutions of
`D_C = \bar∂ + ν W + μ \bar W` with continuous `ν`, `μ`. Put `n = m!`. Then there are `ρ > 0`,
functions `u₁, …, u_d`, continuous on `ball 0 ρ`, and multiplicities `N₁, …, N_d ≥ 1` such that

* `R(x + ζⁿ) = ∑ N_i {u_i(ζ)}` for `ζ ∈ ball 0 ρ`, and the `u_i(ζ)` are distinct for `ζ ≠ 0`;
* for `ζ ≠ 0` each `u_i` is `C¹` at `ζ` and solves the pulled-back equation
  `\bar∂u + \overline{n ζ^(n-1)} (u ν(x + ζⁿ) + \bar u μ(x + ζⁿ)) = 0`;
* each `u_i` solves the same equation distributionally on the whole disc `ball 0 ρ`, centre
  included, in the normalized form `\bar∂u(1) = -\overline{n ζ^(n-1)} (u ν(x + ζⁿ)(1) + \bar u
  μ(x + ζⁿ)(1))`.

Repeated roots are allowed: a root of multiplicity `N` throughout the punctured disc, as along a
multiply covered component, is one branch `u_i` with `N_i = N`. -/
theorem exists_root_branches_hasWeakConjWirtingerDerivOn (hr : 0 < r)
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ}
    (hν : ContinuousOn ν (ball x r)) (hμ : ContinuousOn μ (ball x r))
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) :
    ∃ ρ > 0, ∃ (u : Fin d → ℂ → ℂ) (N : Fin d → ℕ), (∀ i, 0 < N i) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ,
        R (x + ζ ^ m.factorial) = ∑ i, Multiset.replicate (N i) (u i ζ)) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) ∧
      (∀ i, ContinuousOn (u i) (ball 0 ρ)) ∧
      (∀ i, ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → ContDiffAt ℝ 1 (u i) ζ ∧
        conjWirtingerDeriv (u i) ζ + conj (m.factorial * ζ ^ (m.factorial - 1)) •
          (u i ζ • ν (x + ζ ^ m.factorial) + conj (u i ζ) • μ (x + ζ ^ m.factorial)) = 0) ∧
      ∀ i, HasWeakConjWirtingerDerivOn volume ⟨ball 0 ρ, isOpen_ball⟩ (u i) fun ζ ↦
        -(conj (m.factorial * ζ ^ (m.factorial - 1)) * (u i ζ * ν (x + ζ ^ m.factorial) 1 +
          conj (u i ζ) * μ (x + ζ ^ m.factorial) 1)) := by
  set n := m.factorial
  have hn : n ≠ 0 := m.factorial_ne_zero
  -- a disc `ball 0 R'` mapped into `ball x r` by `ζ ↦ x + ζⁿ`
  set R' := min 1 r
  have hR' : 0 < R' := lt_min one_pos hr
  have hR'n : R' ^ n ≤ r :=
    (pow_le_of_le_one hR'.le (min_le_left _ _) hn).trans (min_le_right _ _)
  have hpow := mapsTo_add_pow_ball (x := x) hn hR'n
  obtain ⟨u, N, hN, huc, hroots, hinj, -⟩ := exists_continuousOn_root_branches hb hR hcard ν μ heq
    hn hR' hR'n (Nat.factorial_dvd_factorial (le_of_card_toFinset_eq_of_ne hr hR hcard))
  -- off the centre, each branch solves the pulled-back equation classically
  have hcl (i : Fin d) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) R') (hζ0 : ζ ≠ 0) :=
    contDiffAt_and_conjWirtingerDeriv_add_smul_eq_zero hb hR hcard ν μ heq (hpow hζ) hζ0
      ((huc i).continuousAt (isOpen_ball.mem_nhds hζ))
      (eventually_of_mem (isOpen_ball.mem_nhds hζ) fun z hz ↦ by
        rw [hroots z hz]
        exact mem_sum_replicate_of_pos (hN i))
  have hρ : ball (0 : ℂ) (R' / 2) ⊆ ball 0 R' := ball_subset_ball (half_le_self hR'.le)
  exact ⟨R' / 2, half_pos hR', u, N, hN, fun ζ hζ ↦ hroots ζ (hρ hζ),
    fun ζ hζ ↦ hinj ζ (hρ hζ), fun i ↦ (huc i).mono hρ, fun i ζ hζ hζ0 ↦ hcl i ζ (hρ hζ) hζ0,
    fun i ↦ hasWeakConjWirtingerDerivOn_ball_half hν hμ hR' hpow (huc i) (hcl i)⟩


/-! ### The branches grouped into orbits of the rotation -/

section Orbits

variable {n : ℕ} {ρ : ℝ} {c : ℂ} {u : Fin d → ℂ → ℂ} {N : Fin d → ℕ} {σ : Equiv.Perm (Fin d)}

/-- Branches with distinct values off the centre keep distinct values when labelled by their
multiplicities. -/
private theorem injective_labelled_of_injective
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) :
    ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ (u i ζ, N i) :=
  fun ζ hζ hζ0 ↦ (hinj ζ hζ hζ0).of_comp (f := Prod.fst)

/-- **The descended branches solve the pulled-back equation.** Let `u_i` be continuous branches
on `ball 0 ρ`, `0 < ρ ≤ min 1 r`, whose values are roots `u_i(ζ) ∈ R(x + ζⁿ)`, labelled by
multiplicities `N_i`, with the labelled values `(u_i(ζ), N_i)` distinct off the centre and rotated
by `σ`, where the roots have `d` distinct values off `x`. Then the descent `v` of `u_a` through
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
    (huc : ∀ i, ContinuousOn (u i) (ball 0 ρ))
    (hmem : ∀ ζ ∈ ball (0 : ℂ) ρ, ∀ i, u i ζ ∈ R (x + ζ ^ n))
    (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ,
      (u ((σ ^ j) i) ζ, N ((σ ^ j) i)) = (u i (c ^ j * ζ), N i))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ (u i ζ, N i)) (a : Fin d)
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
  obtain ⟨-, hk0, -⟩ :=
    minimalPeriod_dvd_and_pos_and_div_ne_zero (u := fun i ζ ↦ (u i ζ, N i)) hρ hc hn hσ hinj a
  -- continuity: the branch `u_a` descends along the quotient map `ζ ↦ ζᵈ`
  have hvc :
      ContinuousOn (descendPow (n / Function.minimalPeriod σ a) (u a)) (ball 0 (ρ ^ n)) :=
    (continuousOn_descendPow isOpen_ball (huc a) fun ζ hζ ξ ↦ congrArg Prod.fst
      (apply_rootsOfUnity_smul_eq_of_apply_pow_eq (u := fun i ζ ↦ (u i ζ, N i)) hρ hc hn hσ
        hinj a hζ ξ)).mono
      (ball_subset_image_pow_ball hρ.le hρ1 (Nat.div_le_self n (Function.minimalPeriod σ a)))
  -- each value of the descended branch is a root
  have hmem' : ∀ t ∈ ball (0 : ℂ) (ρ ^ n), descendPow (n / Function.minimalPeriod σ a) (u a) t ∈
      R (x + t ^ Function.minimalPeriod σ a) := fun t ht ↦ by
    obtain ⟨ζ, hζ, -, htk, hvζ⟩ := exists_pow_eq_and_descendPow_eq
      (u := fun i ζ ↦ (u i ζ, N i)) hρ hρ1 hc hn hσ hinj a ht
    have hv : descendPow (n / Function.minimalPeriod σ a) (u a) t = u a ζ := by
      simpa only [descendPow_prodMk_const] using congrArg Prod.fst hvζ
    rw [hv, htk]
    exact hmem ζ hζ a
  have hpow : Set.MapsTo (fun t : ℂ ↦ x + t ^ Function.minimalPeriod σ a) (ball 0 (ρ ^ n))
      (ball x r) := mapsTo_add_pow_ball hk0.ne'
    ((pow_le_of_le_one (by positivity) (pow_le_one₀ hρ.le hρ1) hk0.ne').trans
      ((pow_le_of_le_one hρ.le hρ1 hn).trans hρr))
  have hcl := fun t (ht : t ∈ ball (0 : ℂ) (ρ ^ n)) (ht0 : t ≠ 0) ↦
    contDiffAt_and_conjWirtingerDeriv_add_smul_eq_zero hb hR hcard ν μ heq
      (hpow ht) ht0 (hvc.continuousAt (isOpen_ball.mem_nhds ht))
      (eventually_of_mem (isOpen_ball.mem_nhds ht) hmem')
  exact ⟨hvc, hcl, hasWeakConjWirtingerDerivOn_ball_half hν hμ (by positivity) hpow hvc hcl⟩

/-- The setting of the orbit branches: for `n = m!` there are continuous branches `u_i` on
`ball 0 ρ`, `0 < ρ ≤ min 1 r`, distinct off the centre, and multiplicities `N_i ≥ 1` with
`R(x + ζⁿ) = ∑ N_i {u_i(ζ)}`; a tuple `g(ζⁿ)` of the labelled values `(u_i(ζ), N_i)` that depends
on `ζ` only through `ζⁿ`; and a permutation `σ` of the labels through which the rotation
`ζ ↦ c ζ` by a primitive `n`-th root of unity `c` acts:
`(u_(σʲ i)(ζ), N_(σʲ i)) = (u_i(cʲ ζ), N_i)`. -/
private theorem exists_perm_root_branches (hr : 0 < r)
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) (ν μ : ℂ → ℂ →L⋆[ℂ] ℂ)
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ρ ≤ r ∧ ∃ c : ℂ, IsPrimitiveRoot c m.factorial ∧
      ∃ (u : Fin d → ℂ → ℂ) (N : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
        (g : ℂ → Multiset (ℂ × ℕ)), (∀ i, 0 < N i) ∧ (∀ i, ContinuousOn (u i) (ball 0 ρ)) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ,
        R (x + ζ ^ m.factorial) = ∑ i, Multiset.replicate (N i) (u i ζ)) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ, g (ζ ^ m.factorial) = univ.val.map fun i ↦ (u i ζ, N i)) ∧
      ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ,
        (u ((σ ^ j) i) ζ, N ((σ ^ j) i)) = (u i (c ^ j * ζ), N i) := by
  classical
  set n := m.factorial
  have hn : n ≠ 0 := m.factorial_ne_zero
  set ρ := min 1 r
  have hρ : 0 < ρ := lt_min one_pos hr
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρn : ρ ^ n ≤ r := (pow_le_of_le_one hρ.le hρ1 hn).trans (min_le_right _ _)
  obtain ⟨u, N, hN, huc, hroots, hinj, hlab⟩ := exists_continuousOn_root_branches hb hR hcard ν μ
    heq hn hρ hρn (Nat.factorial_dvd_factorial (le_of_card_toFinset_eq_of_ne hr hR hcard))
  -- the labelled roots, as a function of `ζⁿ`: off the centre, each distinct root with its
  -- multiplicity
  set g : ℂ → Multiset (ℂ × ℕ) := fun s ↦ if s = 0 then univ.val.map fun i ↦ (u i 0, N i) else
    (R (x + s)).toFinset.val.map fun w ↦ (w, (R (x + s)).count w)
  have hg (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) ρ) : g (ζ ^ n) = univ.val.map fun i ↦ (u i ζ, N i) := by
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · simp [g, zero_pow hn]
    · have hζn : ζ ^ n ≠ 0 := pow_ne_zero n hζ0
      simpa only [g, hζn, ↓reduceIte] using hlab ζ hζ hζ0
  have hc := Complex.isPrimitiveRoot_exp n hn
  obtain ⟨σ, hσ⟩ := exists_perm_pow_apply_eq_of_map_eq_pow (u := fun i ζ ↦ (u i ζ, N i)) (g := g)
    hρ hc.pow_eq_one hn (fun i ↦ (huc i).prodMk continuousOn_const)
    (injective_labelled_of_injective hinj) hg
  exact ⟨ρ, hρ, hρ1, min_le_right _ _, _, hc, u, N, σ, g, hN, huc, hroots, hinj, hg, hσ⟩

/-- **The roots near `x` through the descended branches.** In the setting of
`exists_perm_root_branches`, for `0 < δ ≤ ρⁿ` and `s ∈ ball 0 (δ ^ (d + 1))`, `R(x + s)` is the sum
over the cycles `q` of `σ` of `N_q` times the values of the descended branch `v_q` at the
`k_q`-th roots of `s`, where `k_q` is the length of `q`. -/
private theorem eq_sum_nsmul_map_nthRoots_descendPow {g : ℂ → Multiset (ℂ × ℕ)} {δ : ℝ}
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ))]
    [∀ i, NeZero (n / Function.minimalPeriod σ i)] (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc : IsPrimitiveRoot c n) (hn : n ≠ 0)
    (hroots : ∀ ζ ∈ ball (0 : ℂ) ρ, R (x + ζ ^ n) = ∑ i, Multiset.replicate (N i) (u i ζ))
    (hg : ∀ ζ ∈ ball (0 : ℂ) ρ, g (ζ ^ n) = univ.val.map fun i ↦ (u i ζ, N i))
    (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ,
      (u ((σ ^ j) i) ζ, N ((σ ^ j) i)) = (u i (c ^ j * ζ), N i))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ (u i ζ, N i))
    (hδ : 0 < δ) (hδρ : δ ≤ ρ ^ n) {s : ℂ} (hs : s ∈ ball (0 : ℂ) (δ ^ (d + 1))) :
    R (x + s) = ∑ q : Quotient (Equiv.Perm.SameCycle.setoid σ), N q.out •
      (nthRoots (Function.minimalPeriod σ q.out) s).map
        (descendPow (n / Function.minimalPeriod σ q.out) (u q.out)) := by
  classical
  have : NeZero n := ⟨hn⟩
  have hδ1 : δ ≤ 1 := hδρ.trans (pow_le_one₀ hρ.le hρ1)
  obtain ⟨-, -, hcov, -⟩ := eq_sum_map_nthRoots_descendPow (u := fun i ζ ↦ (u i ζ, N i))
    (g := g) hρ hρ1 hc hn hσ hinj hg hδ hδρ
  -- the descended labelled branches carry the multiplicities, their roots the descended roots
  -- replicating each labelled value `(w, N_q)` of the branch `q` by its label
  have hexp (S : Finset (Quotient (Equiv.Perm.SameCycle.setoid σ))) :
      ((∑ q ∈ S, (nthRoots (Function.minimalPeriod σ q.out) s).map
        (descendPow (n / Function.minimalPeriod σ q.out) fun ζ ↦ (u q.out ζ, N q.out))).map
          fun p ↦ Multiset.replicate p.2 p.1).sum =
        ∑ q ∈ S, N q.out • (nthRoots (Function.minimalPeriod σ q.out) s).map
          (descendPow (n / Function.minimalPeriod σ q.out) (u q.out)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert q S hq ih =>
      rw [Finset.sum_insert hq, Finset.sum_insert hq, Multiset.map_add, Multiset.sum_add, ih]
      congr 1
      rw [← Multiset.sum_map_singleton (Multiset.map (descendPow _ (u q.out)) _),
        ← Multiset.sum_map_nsmul, Multiset.map_map, Multiset.map_map]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun t _ ↦ ?_)
      simp [descendPow_prodMk_const, Multiset.nsmul_singleton]
  obtain ⟨ζ, hζ, rfl⟩ := ball_subset_image_pow_ball hρ.le hρ1 le_rfl
    (ball_subset_ball ((pow_le_of_le_one hδ.le hδ1 d.succ_ne_zero).trans hδρ) hs)
  have hRg : R (x + ζ ^ n) = ((g (ζ ^ n)).map fun p ↦ Multiset.replicate p.2 p.1).sum := by
    rw [hroots ζ hζ, hg ζ hζ, Multiset.map_map, Finset.sum_eq_multiset_sum]
    simp only [Function.comp_def]
  rw [hRg, hcov _ hs, hexp]

/-- **Distinct descended branches meet only over `0`.** In the setting of
`exists_perm_root_branches`, for `0 < δ ≤ ρⁿ`, the descended branches `t ↦ (t^(k_q), v_q(t))` of
distinct cycles `q ≠ q'` of `σ` take distinct values at every `t ≠ 0` of `ball 0 δ`: over
`tᵏ ≠ 0` their values are distinct roots, since the labelled roots `(w, N)` over a point are
determined by `w`. -/
private theorem pow_descendPow_ne_of_ne {g : ℂ → Multiset (ℂ × ℕ)} {δ : ℝ}
    [∀ i, NeZero (n / Function.minimalPeriod σ i)] (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc : IsPrimitiveRoot c n) (hn : n ≠ 0)
    (hg : ∀ ζ ∈ ball (0 : ℂ) ρ, g (ζ ^ n) = univ.val.map fun i ↦ (u i ζ, N i))
    (hσ : ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ,
      (u ((σ ^ j) i) ζ, N ((σ ^ j) i)) = (u i (c ^ j * ζ), N i))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Function.Injective fun i ↦ u i ζ)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ ^ n) {q q' : Quotient (Equiv.Perm.SameCycle.setoid σ)}
    (hqq' : q ≠ q') {t t' : ℂ} (ht : t ∈ ball (0 : ℂ) δ) (ht' : t' ∈ ball (0 : ℂ) δ)
    (ht0 : t ≠ 0) :
    (t ^ Function.minimalPeriod σ q.out,
        descendPow (n / Function.minimalPeriod σ q.out) (u q.out) t) ≠
      (t' ^ Function.minimalPeriod σ q'.out,
        descendPow (n / Function.minimalPeriod σ q'.out) (u q'.out) t') := by
  classical
  have : NeZero n := ⟨hn⟩
  have hδ1 : δ ≤ 1 := hδρ.trans (pow_le_one₀ hρ.le hρ1)
  have hinjU := injective_labelled_of_injective (N := N) hinj
  obtain ⟨hk0, -, -, -, hval, -, hdisj⟩ := eq_sum_map_nthRoots_descendPow
    (u := fun i ζ ↦ (u i ζ, N i)) (g := g) hρ hρ1 hc hn hσ hinjU hg hδ hδρ
  intro h
  simp only [Prod.mk.injEq] at h
  -- write `tᵏ = ζⁿ` with `ζ ≠ 0`
  have hs : t ^ Function.minimalPeriod σ q.out ∈ ball (0 : ℂ) (ρ ^ n) := by
    rw [mem_ball_zero_iff, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg t) ((mem_ball_zero_iff.1 ht).le.trans hδ1)
      (hk0 q).ne').trans_lt ((mem_ball_zero_iff.1 ht).trans_le hδρ)
  obtain ⟨ζ, hζ, hζs⟩ := ball_subset_image_pow_ball hρ.le hρ1 le_rfl hs
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact ht0 (pow_eq_zero_iff (hk0 q).ne' |>.1 (hζs.symm.trans (zero_pow hn)))
  -- the labelled values of both branches are labelled roots over `ζⁿ`, with the same root
  have hV := hval q t ht
  have hV' := hval q' t' ht'
  rw [← hζs, hg ζ hζ] at hV
  rw [← h.1, ← hζs, hg ζ hζ] at hV'
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hV
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 hV'
  have hi1 := congrArg Prod.fst hi
  have hj1 := congrArg Prod.fst hj
  simp only [descendPow_prodMk_const] at hi1 hj1
  obtain rfl : i = j := hinj ζ hζ hζ0 (hi1.trans (h.2.trans hj1.symm))
  exact hdisj q q' hqq' t ht t' ht' ht0 (Prod.ext h.1 (hi.symm.trans hj))

/-- **Normalization of the root multigraph across a collision, with branch multiplicities.** Let
`b₁, …, b_m` be `C¹` on the disc `ball x r`, `r > 0`, with `b_j(y) = e_j(R(y))` for multisets
`R(y)` of `m` points having the same number `d` of distinct points for every `y ≠ x`, and let them
solve the equation of the elementary symmetric functions of `m` solutions of
`D_C = \bar∂ + ν W + μ \bar W` with continuous `ν`, `μ`. Then near `x` the root multigraph
`{(y, w) : w ∈ R(y)}` is parametrized by finitely many local branches `t ↦ (x + t^(kₐ), vₐ(t))` on a
disc `ball 0 δ`, with sheet numbers `kₐ ≥ 1` and multiplicities `Nₐ ≥ 1`, `∑ Nₐ kₐ = m`:

* for `s` in a disc `ball 0 ε`, `R(x + s)` is, with multiplicity, `Nₐ` times the multiset of the
  values `vₐ(t)` at the `kₐ`-th roots `t` of `s`, summed over the branches `a`, and these roots lie
  in `ball 0 δ`;
* each branch parametrization `t ↦ (t^(kₐ), vₐ(t))` is injective on `ball 0 δ`, and the
  parametrizations of distinct branches meet only over `s = 0`;
* each branch lies over the disc: `t ↦ x + t^(kₐ)` maps `ball 0 δ` into `ball x r`;
* each `vₐ` is continuous on `ball 0 δ`, and off `t = 0` it is `C¹` and solves the pulled-back
  equation `\bar∂v + \overline{kₐ t^(kₐ-1)} (v ν(x + t^(kₐ)) + \bar v μ(x + t^(kₐ))) = 0`;
* each `vₐ` solves the same equation distributionally on the whole disc `ball 0 δ`, centre
  included.

The branches are the orbits of the rotation `ζ ↦ e^(2πi/m!) ζ` on the `d` branches of
`TauCeti.exists_root_branches_hasWeakConjWirtingerDerivOn`; `kₐ` is the length of an orbit, the
number of sheets of the root multigraph over `ball x ε` that come together at `x` along the branch
`a`, and `Nₐ` is the multiplicity of the roots along it, which is more than one along a multiply
covered component. -/
theorem exists_eq_sum_map_nthRoots_hasWeakConjWirtingerDerivOn (hr : 0 < r)
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ}
    (hν : ContinuousOn ν (ball x r)) (hμ : ContinuousOn μ (ball x r))
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (k N : ι → ℕ) (v : ι → ℂ → ℂ), ∃ ε > 0, ∃ δ > 0,
      (∀ a, 0 < k a) ∧ (∀ a, 0 < N a) ∧ ∑ a, N a * k a = m ∧
      (∀ s ∈ ball (0 : ℂ) ε, R (x + s) = ∑ a, N a • (nthRoots (k a) s).map (v a)) ∧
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
  have hn : m.factorial ≠ 0 := m.factorial_ne_zero
  obtain ⟨ρ, hρ, hρ1, hρr, c, hc, u, N, σ, g, hN, huc, hroots, hinj, hg, hσ⟩ :=
    exists_perm_root_branches hr hb hR hcard ν μ heq
  set n := m.factorial
  have hinjU := injective_labelled_of_injective (N := N) hinj
  -- the descended branches on `ball 0 δ`, `δ = ρⁿ / 2`
  have hper (i : Fin d) := minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hn hσ hinjU i
  have (i : Fin d) : NeZero (n / Function.minimalPeriod σ i) := ⟨(hper i).2.2⟩
  set δ := ρ ^ n / 2
  have hδ : 0 < δ := by positivity
  have hδρn : δ ≤ ρ ^ n := half_le_self (by positivity)
  have hδ1 : δ ≤ 1 := hδρn.trans (pow_le_one₀ hρ.le hρ1)
  have hδρ : ball (0 : ℂ) δ ⊆ ball 0 (ρ ^ n) := ball_subset_ball hδρn
  -- the branches lie over `ball x r`, since `δ ≤ 1` and `δ ≤ ρⁿ ≤ ρ ≤ r`
  have hδr (i : Fin d) : δ ^ Function.minimalPeriod σ i ≤ r :=
    (pow_le_of_le_one hδ.le hδ1 (hper i).2.1.ne').trans
      (hδρn.trans ((pow_le_of_le_one hρ.le hρ1 hn).trans hρr))
  have hmem (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) ρ) (i : Fin d) : u i ζ ∈ R (x + ζ ^ n) := by
    rw [hroots ζ hζ]
    exact mem_sum_replicate_of_pos (hN i)
  have hbr (a : Fin d) := descendPow_hasWeakConjWirtingerDerivOn hb hR hcard hν hμ heq hρ hρ1
    hρr hc hn huc hmem hσ hinjU a
  obtain ⟨hk0, -, -, hball, -, hinjOn, -⟩ :=
    eq_sum_map_nthRoots_descendPow (g := g) hρ hρ1 hc hn hσ hinjU hg hδ hδρn
  have hRs (s : ℂ) (hs : s ∈ ball (0 : ℂ) (δ ^ (d + 1))) :=
    eq_sum_nsmul_map_nthRoots_descendPow hρ hρ1 hc hn hroots hg hσ hinjU hδ hδρn hs
  refine ⟨Quotient (Equiv.Perm.SameCycle.setoid σ), inferInstance,
    fun q ↦ Function.minimalPeriod σ q.out, fun q ↦ N q.out,
    fun q ↦ descendPow (n / Function.minimalPeriod σ q.out) (u q.out),
    δ ^ (d + 1), by positivity, δ, hδ, hk0, fun q ↦ hN q.out, ?_, hRs, hball,
    fun q t ht t' ht' h ↦ hinjOn q ht ht' ?_,
    fun q q' hqq' t ht t' ht' ht0 ↦ pow_descendPow_ne_of_ne hρ hρ1 hc hn hg hσ hinj hδ hδρn hqq'
      ht ht' ht0,
    fun q ↦ mapsTo_add_pow_ball (hk0 q).ne' (hδr q.out),
    fun q ↦ (hbr q.out).1.mono hδρ,
    fun q t ht ↦ (hbr q.out).2.1 t (hδρ ht), fun q ↦ (hbr q.out).2.2⟩
  · -- counting the roots over `x`
    have h := congrArg Multiset.card (hRs 0 (mem_ball_self (by positivity)))
    rw [add_zero, (hR x (mem_ball_self hr)).1] at h
    simpa [Multiset.card_sum, nthRoots_zero_right] using h.symm
  · -- the labelled branches carry constant labels
    simpa only [Prod.mk.injEq, descendPow_prodMk_const, and_true] using h

end Orbits

end TauCeti
