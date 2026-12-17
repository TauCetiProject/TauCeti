/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Order
import Mathlib.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Meromorphic.TrailingCoefficient
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Order

/-!
# Even elliptic functions with poles on the period lattice

An even elliptic function with poles only on its period lattice, of order at most `2 * n`,
is a polynomial of degree at most `n` in the Weierstrass `℘` function. This supplies the
polynomial coordinate for quotients of even theta sections. Values of meromorphic functions
at removable singularities on the lattice are not used in the representation.

Each step subtracts a multiple of `℘ ^ (n + 1)` to cancel the leading pole; the parity of the
order (`TauCeti.even_of_meromorphicOrderAt_eq_of_even`) keeps the bound even, and a function with
no pole is constant (`PeriodPair.exists_eqOn_const_of_periodic`).

For an elliptic function in the sense of `PeriodPair.IsEllipticFunction`, whose values at
removable singularities are arbitrary, the conclusion holds off a discrete set
(`PeriodPair.IsEllipticFunction.exists_eventuallyEq_eval_weierstrassP_of_even`): the meromorphic
normal form of the function, which agrees with it off a discrete set, is analytic off the lattice
and periodic (`Function.Periodic.toMeromorphicNFOn_univ`). The degree of the polynomial is half the
order of the function (`PeriodPair.IsEllipticFunction.exists_polynomial_of_even`; Freitag and Busam,
*Complex Analysis*, 2nd ed., Springer, 2009, Proposition V.3.1, p. 268).

Adapted from Tau Ceti PR #50388 by sqrt-of-2.

The pole cancellation argument is classical; see Ahlfors, *Complex Analysis*, 3rd ed.,
Chapter 7 (Elliptic Functions). It is intended for the polynomial step of
`New.CMLattice.exists_rescale_theta_eq_pow_mul_aeval` in
`grh/src/New/Derivatives/FormalGroup/FrobeniusCongruence.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

open Filter Polynomial
open scoped Topology

public section

namespace PeriodPair

variable (L : PeriodPair)

/-- Subtracting a suitable multiple of `℘^(n+1)` raises the lower bound on the order at zero
of a germ invariant under negation from `-2(n+1)` to `-2n`. -/
private theorem exists_meromorphicOrderAt_sub_weierstrassP_pow_ge {f : ℂ → ℂ}
    (he : ∀ᶠ z in 𝓝[≠] 0, f (-z) = f z) {n : ℕ}
    (hn : (↑(-2 * (n + 1 : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt f 0) :
    ∃ c : ℂ, (↑(-2 * (n : ℤ)) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ f z - c * L.weierstrassP z ^ (n + 1)) 0 := by
  by_cases hf : MeromorphicAt f 0
  case neg =>
    refine ⟨0, ?_⟩
    simpa only [zero_mul, sub_zero, meromorphicOrderAt_of_not_meromorphicAt hf, ← WithTop.coe_zero,
      WithTop.coe_le_coe] using (show -2 * (n : ℤ) ≤ 0 by omega)
  let W : ℂ → ℂ := fun z ↦ L.weierstrassP z ^ (n + 1)
  have hW : MeromorphicAt W 0 := (L.meromorphic_weierstrassP 0).fun_pow (n + 1)
  have hord : meromorphicOrderAt W 0 = (↑(-2 * (n + 1 : ℤ)) : WithTop ℤ) := by
    dsimp only [W]
    rw [fun_meromorphicOrderAt_pow (L.meromorphic_weierstrassP 0),
      L.order_weierstrassP 0 (zero_mem L.lattice), mul_comm, ← Nat.cast_succ]
    push_cast [WithTop.coe_ofNat]
    simp
  have hW' : meromorphicOrderAt W 0 ≠ ⊤ := hord.trans_ne WithTop.coe_ne_top
  have hdiv := hf.fun_div hW
  have hn' : 0 ≤ meromorphicOrderAt (fun z ↦ f z / W z) 0 := by
    rw [fun_meromorphicOrderAt_div hf hW,
      ← LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top hW']
    apply (LinearOrderedAddCommGroupWithTop.sub_le_sub_iff_left_of_ne_top hW').mpr
    rwa [hord]
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hdiv hn'
  refine ⟨c, ?_⟩
  have hd : 0 < meromorphicOrderAt (fun z ↦ f z / W z - c) 0 :=
    (tendsto_zero_iff_meromorphicOrderAt_pos (hdiv.fun_sub analyticAt_const.meromorphicAt)).mp
      (by simpa using hc.sub_const c)
  have hEq : (fun z ↦ f z - c * W z) =ᶠ[𝓝[≠] 0] fun z ↦ (f z / W z - c) * W z := by
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hW).mp hW'] with z hz
    rw [sub_mul, div_mul_cancel₀ _ hz]
  have hgt : (↑(-2 * (n + 1 : ℤ)) : WithTop ℤ) <
      meromorphicOrderAt (fun z ↦ f z - c * W z) 0 := by
    rw [meromorphicOrderAt_congr hEq,
      fun_meromorphicOrderAt_mul (hdiv.fun_sub analyticAt_const.meromorphicAt) hW, hord]
    simpa only [zero_add] using WithTop.add_lt_add_right WithTop.coe_ne_top hd
  have he' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (-z) - c * W (-z) = f z - c * W z :=
    he.mono fun z hz ↦ by simp [W, hz, L.weierstrassP_neg]
  cases hcase : meromorphicOrderAt (fun z ↦ f z - c * W z) 0 with
  | top => simp
  | coe k =>
    obtain ⟨j, hj⟩ := TauCeti.even_of_meromorphicOrderAt_eq_of_even he' hcase
    rw [hcase, WithTop.coe_lt_coe] at hgt
    exact WithTop.coe_le_coe.mpr (by omega)

/-- A function analytic and periodic off `L.lattice` whose meromorphic germ at zero is even
and has pole order at most `2 * n` is a polynomial in `℘` of degree at most `n` off the lattice. -/
theorem exists_eval_weierstrassP_of_even {f : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ) (h₀ : MeromorphicAt f 0)
    (hper : ∀ l : L.lattice, Set.EqOn (fun z ↦ f (z + l)) f (L.lattice : Set ℂ)ᶜ)
    (he : ∀ᶠ z in 𝓝[≠] 0, f (-z) = f z) {n : ℕ}
    (hn : (↑(-2 * (n : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt f 0) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ Set.EqOn f (fun z ↦ P.eval (L.weierstrassP z))
      (L.lattice : Set ℂ)ᶜ := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c, hc⟩ := L.exists_eqOn_const_of_periodic ha h₀ hper (by simpa using hn)
    exact ⟨C c, by simp, fun z hz ↦ (hc hz).trans (eval_C.symm)⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := L.exists_meromorphicOrderAt_sub_weierstrassP_pow_ge he
      (by simpa only [Nat.cast_succ] using hn)
    let g : ℂ → ℂ := fun z ↦ f z - c * L.weierstrassP z ^ (n + 1)
    have hga : AnalyticOnNhd ℂ g (L.lattice : Set ℂ)ᶜ := fun z hz ↦
      (ha z hz).sub (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP z hz).pow _))
    have hgm : MeromorphicAt g 0 :=
      h₀.fun_sub (analyticAt_const.meromorphicAt.fun_mul ((L.meromorphic_weierstrassP 0).fun_pow _))
    have hgp (l : L.lattice) : Set.EqOn (fun z ↦ g (z + l)) g (L.lattice : Set ℂ)ᶜ :=
      fun z hz ↦ by simp [g, hper l hz]
    have hge : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g (-z) = g z :=
      he.mono fun z hz ↦ by simp [g, hz, L.weierstrassP_neg]
    obtain ⟨P, hP, hp⟩ := ih hga hgm hgp hge hc
    refine ⟨P + C c * X ^ (n + 1), ?_, fun z hz ↦ ?_⟩
    · exact natDegree_add_le_of_degree_le (hP.trans (Nat.le_succ n))
        (natDegree_C_mul_X_pow_le c _)
    · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      have h := hp hz
      exact (sub_eq_iff_eq_add).mp h

namespace IsEllipticFunction

variable {L}

/-- An elliptic function whose germ at `0` is even and which has no poles off the lattice agrees
off a discrete set with a polynomial in `℘`. -/
theorem exists_eventuallyEq_eval_weierstrassP_of_even {f : ℂ → ℂ} (hf : L.IsEllipticFunction f)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (-z) = f z)
    (hpole : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z) :
    ∃ P : ℂ[X], f =ᶠ[codiscrete ℂ] fun z ↦ P.eval (L.weierstrassP z) := by
  have hmo : MeromorphicOn f Set.univ := meromorphicOn_univ.2 hf.meromorphic
  -- the normal form `F` of `f` is analytic off the lattice and periodic
  set F := toMeromorphicNFOn f Set.univ
  have hfF : f =ᶠ[codiscrete ℂ] F := toMeromorphicNFOn_eqOn_codiscrete hmo
  have hnf (z : ℂ) : MeromorphicNFAt F z :=
    meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ z)
  have hord (z : ℂ) : meromorphicOrderAt F z = meromorphicOrderAt f z :=
    meromorphicOrderAt_toMeromorphicNFOn hmo (Set.mem_univ z)
  have ha : AnalyticOnNhd ℂ F (L.lattice : Set ℂ)ᶜ := fun z hz ↦
    (hnf z).meromorphicOrderAt_nonneg_iff_analyticAt.1 ((hord z).symm ▸ hpole z hz)
  have hper (l : L.lattice) : Set.EqOn (fun z ↦ F (z + l)) F (L.lattice : Set ℂ)ᶜ := fun z _ ↦
    (hf.periodic l l.property).toMeromorphicNFOn_univ z
  -- the germ of `F` at `0` is even, since that of `f` is and `f` agrees with `F` near `0`
  have h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = F z := nhdsNE_le_codiscrete 0 hfF
  have hneg : Tendsto (fun z : ℂ ↦ -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have h := ((Homeomorph.neg ℂ).map_punctured_nhds_eq 0).le
    rw [Homeomorph.coe_neg, neg_zero] at h
    exact h
  have he' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F (-z) = F z := by
    filter_upwards [h₀, hneg.eventually h₀, he] with z hz hz' hze
    rw [← hz', hze, hz]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (↑(-2 * (n : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt F 0 := by
    cases meromorphicOrderAt F 0 with
    | top => exact ⟨0, le_top⟩
    | coe k => exact ⟨k.natAbs, WithTop.coe_le_coe.2 (by omega)⟩
  obtain ⟨P, -, hP⟩ := L.exists_eval_weierstrassP_of_even ha (hnf 0).meromorphicAt hper he' hn
  refine ⟨P, hfF.trans ?_⟩
  filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.2 L.eventually_notMem_lattice] with z hz
    using hP hz

/-- **Even elliptic functions with poles on the lattice** (Freitag-Busam Proposition V.3.1). An
elliptic function whose germ at `0` is even and which has no poles off the lattice agrees off a
discrete set with `p(℘)` for a polynomial `p` with `2 deg p` equal to the order of `f`. -/
theorem exists_polynomial_of_even {f : ℂ → ℂ} (hf : L.IsEllipticFunction f)
    (heven : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (-z) = f z)
    (hpole : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z) :
    ∃ p : ℂ[X], (f =ᶠ[codiscrete ℂ] fun z ↦ p.eval (L.weierstrassP z)) ∧
      2 * p.natDegree = L.ellipticOrder f := by
  obtain ⟨p, hp⟩ := hf.exists_eventuallyEq_eval_weierstrassP_of_even heven hpole
  exact ⟨p, hp, by rw [L.ellipticOrder_congr hp, ellipticOrder_eval_weierstrassP]⟩

end IsEllipticFunction

end PeriodPair
