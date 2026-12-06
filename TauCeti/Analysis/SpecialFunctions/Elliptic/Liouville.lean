/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
public import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Liouville's first theorem for elliptic functions

An elliptic function without poles is constant off a discrete set
(`PeriodPair.IsEllipticFunction.exists_eventuallyEq_const`; Whittaker–Watson §20.12 (IV), p. 431;
Freitag–Busam Theorem V.1.3, p. 253). Its normal form, which removes the removable singularities,
is entire and periodic, hence has compact range and is constant by Liouville's theorem.

Consequences:

* an elliptic function without zeros is constant off a discrete set
  (`PeriodPair.IsEllipticFunction.exists_eventuallyEq_const_of_meromorphicOrderAt_nonpos`);
* two elliptic functions, neither vanishing off a discrete set, with the same divisor differ by
  a nonzero constant factor
  (`PeriodPair.IsEllipticFunction.exists_eventuallyEq_const_mul_of_divisor_eq`; Freitag–Busam
  Exercise V.1.5 (b), p. 260; Lawden §8.11, p. 230);
* two elliptic functions with the same principal parts, that is, whose difference has no poles,
  differ by a constant (`PeriodPair.IsEllipticFunction.exists_eventuallyEq_add_const`;
  Freitag–Busam Exercise V.1.5 (a), p. 260; Lawden §8.11, p. 230).

Identities between meromorphic functions are stated on the filter `Filter.codiscrete ℂ`, that
is, off a closed discrete set, since raw values at poles are junk.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §20.12.
* E. Freitag and R. Busam, *Complex Analysis*, Chapter V.1.
* D. F. Lawden, *Elliptic Functions and Applications*, §8.11.
-/

public section

open Filter Set Topology

namespace PeriodPair.IsEllipticFunction

variable {L : PeriodPair} {f g : ℂ → ℂ}

/-- **Liouville's first theorem.** An elliptic function whose order is nonnegative at every
point, that is, without poles, is constant off a discrete set. -/
theorem exists_eventuallyEq_const (hf : L.IsEllipticFunction f)
    (hpole : ∀ z, 0 ≤ meromorphicOrderAt f z) :
    ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf.meromorphic
  -- the normal form `F` of `f` is entire
  set F := toMeromorphicNFOn f univ
  have hF : Differentiable ℂ F := fun z ↦ by
    have hnf := meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ z)
    refine (hnf.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_).differentiableAt
    rw [meromorphicOrderAt_toMeromorphicNFOn hmo (mem_univ z)]
    exact hpole z
  have hFc : Continuous F := hF.continuous
  have hFf (z : ℂ) : F =ᶠ[𝓝[≠] z] f := hmo.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  -- `F` is periodic: `F (z + l)` and `F z` are limits of the same values of `f`
  have hper (z l : ℂ) (hl : l ∈ L.lattice) : F (z + l) = F z := by
    have hc : Continuous fun w : ℂ ↦ w + l := by fun_prop
    have ht : Tendsto (· + l) (𝓝[≠] z) (𝓝[≠] (z + l)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hc.tendsto z).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun w hw ↦ by simpa)
    have heq : (fun w ↦ F (w + l)) =ᶠ[𝓝[≠] z] F := by
      filter_upwards [ht.eventually (hFf (z + l)), hFf z] with w h1 h2
      rw [h1, h2, hf.periodic l hl w]
    exact tendsto_nhds_unique
      ((((by fun_prop : Continuous fun w ↦ F (w + l)).tendsto z).mono_left
        nhdsWithin_le_nhds).congr' heq) ((hFc.tendsto z).mono_left nhdsWithin_le_nhds)
  -- an entire periodic function has compact range, so it is constant
  have hbdd := IsZLattice.isCompact_range_of_periodic L.lattice F hFc hper
  refine ⟨F 0, ?_⟩
  filter_upwards [(toMeromorphicNFOn_eqOn_codiscrete hmo : f =ᶠ[codiscreteWithin univ] F)]
    with z hz
  rw [hz]
  exact hF.apply_eq_apply_of_bounded hbdd.isBounded z 0

/-- An elliptic function whose order is nonpositive at every point, that is, without zeros, is
constant off a discrete set. -/
theorem exists_eventuallyEq_const_of_meromorphicOrderAt_nonpos (hf : L.IsEllipticFunction f)
    (hzero : ∀ z, meromorphicOrderAt f z ≤ 0) :
    ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  obtain ⟨c, hc⟩ := hf.inv.exists_eventuallyEq_const fun z ↦ by
    have hz := hzero z
    rw [meromorphicOrderAt_inv]
    cases h : meromorphicOrderAt f z with
    | top => simp
    | coe m =>
      rw [h] at hz
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg]
      exact WithTop.coe_le_coe.2 (neg_nonneg.2 (WithTop.coe_le_coe.1 hz))
  refine ⟨c⁻¹, ?_⟩
  filter_upwards [hc] with z hz
  rw [← hz, Pi.inv_apply, inv_inv]

/-- Two elliptic functions whose difference has no poles, that is, with the same principal parts
at every pole, differ by a constant off a discrete set. -/
theorem exists_eventuallyEq_add_const (hf : L.IsEllipticFunction f)
    (hg : L.IsEllipticFunction g) (hpole : ∀ z, 0 ≤ meromorphicOrderAt (f - g) z) :
    ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun z ↦ g z + c := by
  obtain ⟨c, hc⟩ := (hf.sub hg).exists_eventuallyEq_const hpole
  refine ⟨c, ?_⟩
  filter_upwards [hc] with z hz
  rw [← hz, Pi.sub_apply, add_sub_cancel]

/-- Two elliptic functions, neither vanishing off a discrete set, with the same divisor differ by
a nonzero constant factor off a discrete set. -/
theorem exists_eventuallyEq_const_mul_of_divisor_eq
    (hf : L.IsEllipticFunction f) (hg : L.IsEllipticFunction g)
    (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) (hg0 : ¬ g =ᶠ[codiscrete ℂ] 0)
    (hd : MeromorphicOn.divisor f univ = MeromorphicOn.divisor g univ) :
    ∃ c : ℂ, c ≠ 0 ∧ f =ᶠ[codiscrete ℂ] fun z ↦ c * g z := by
  have htop {h : ℂ → ℂ} (hh : L.IsEllipticFunction h) (hh0 : ¬ h =ᶠ[codiscrete ℂ] 0) (z : ℂ) :
      meromorphicOrderAt h z ≠ ⊤ := fun h' ↦
    hh0 (hh.meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.1 ⟨z, h'⟩)
  -- `f / g` has order `0` everywhere
  have hord (z : ℂ) : 0 ≤ meromorphicOrderAt (f * g⁻¹) z := by
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (htop hf hf0 z)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (htop hg hg0 z)
    have hmn : m = n := by
      have := congrArg (· z) hd
      simpa only [MeromorphicOn.divisor_apply (meromorphicOn_univ.2 hf.meromorphic) (mem_univ z),
        MeromorphicOn.divisor_apply (meromorphicOn_univ.2 hg.meromorphic) (mem_univ z), ← hm,
        ← hn, WithTop.untop₀_coe] using this
    rw [meromorphicOrderAt_mul (hf.meromorphic z) (hg.meromorphic z).inv, meromorphicOrderAt_inv,
      ← hm, ← hn, hmn, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add,
      add_neg_cancel, WithTop.coe_zero]
  obtain ⟨c, hc⟩ := (hf.mul hg.inv).exists_eventuallyEq_const hord
  have hfg : f =ᶠ[codiscrete ℂ] fun z ↦ c * g z := by
    filter_upwards [hc, MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
      (meromorphicOn_univ.2 hg.meromorphic) fun z _ ↦ htop hg hg0 z] with z hz hgz
    rw [← hz, Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right₀ hgz]
  refine ⟨c, fun h0 ↦ hf0 ?_, hfg⟩
  filter_upwards [hfg] with z hz
  rw [hz, h0, zero_mul, Pi.zero_apply]

end PeriodPair.IsEllipticFunction
