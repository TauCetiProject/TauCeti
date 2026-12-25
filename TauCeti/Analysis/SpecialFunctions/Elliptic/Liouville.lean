/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
public import Mathlib.Analysis.Meromorphic.Divisor
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Parallelogram.Boundary
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.RCLike
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Meromorphic.NormalForm

/-!
# Liouville's first and second theorems for elliptic functions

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

**Liouville's second theorem**: the residues of an elliptic function in a half-open period
parallelogram add up to `0` (`PeriodPair.IsEllipticFunction.finsum_residue_eq_zero`;
Whittaker–Watson §20.12 (III), p. 431; Lang, *Elliptic Functions*, Chapter 1, §1, Theorem 1,
p. 6; Freitag–Busam Theorem V.1.4, p. 256). Residues are periodic, so the sum does not depend on
the corner of the parallelogram; for a corner whose frontier avoids the poles, the residue theorem
expresses the sum through the contour integral along the boundary, in which the integrals along
opposite edges cancel by periodicity. The same holds for the sum over any finite subset of the
parallelogram that contains its poles
(`PeriodPair.IsEllipticFunction.sum_residue_eq_zero_of_forall_notMem`).

Identities between meromorphic functions are stated on the filter `Filter.codiscrete ℂ`, that
is, off a closed discrete set, since raw values at poles are junk.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §20.12.
* S. Lang, *Elliptic Functions*, Chapter 1, §1.
* E. Freitag and R. Busam, *Complex Analysis*, Chapter V.1.
* D. F. Lawden, *Elliptic Functions and Applications*, §8.11.
-/

public section

open Filter Set Complex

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
  -- `F` is periodic, since taking the normal form commutes with translation
  have hper (z l : ℂ) (hl : l ∈ L.lattice) : F (z + l) = F z :=
    (hf.periodic l hl).toMeromorphicNFOn_univ z
  -- an entire periodic function has compact range, so it is constant
  have hbdd := IsZLattice.isCompact_range_of_periodic L.lattice F hF.continuous hper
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
    rw [meromorphicOrderAt_inv]
    rcases (hzero z).lt_or_eq with h | h
    · exact (LinearOrderedAddCommGroupWithTop.neg_pos.2 (.inl h)).le
    · simp [h]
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
  -- `f / g` has order `0` everywhere, since `f` and `g` have the same finite orders
  have hord (z : ℂ) : 0 ≤ meromorphicOrderAt (f / g) z := by
    have hfg : meromorphicOrderAt f z = meromorphicOrderAt g z := by
      have := congrArg (· z) hd
      simp only [MeromorphicOn.divisor_apply (meromorphicOn_univ.2 hf.meromorphic) (mem_univ z),
        MeromorphicOn.divisor_apply (meromorphicOn_univ.2 hg.meromorphic) (mem_univ z)] at this
      rw [← WithTop.coe_untop₀_of_ne_top (htop hf hf0 z), this,
        WithTop.coe_untop₀_of_ne_top (htop hg hg0 z)]
    rw [div_eq_mul_inv, meromorphicOrderAt_mul (hf.meromorphic z) (hg.meromorphic z).inv,
      meromorphicOrderAt_inv, hfg,
      LinearOrderedAddCommGroupWithTop.add_neg_cancel_iff_ne_top.2 (htop hg hg0 z)]
  obtain ⟨c, hc⟩ := (hf.div hg).exists_eventuallyEq_const hord
  have hfg : f =ᶠ[codiscrete ℂ] fun z ↦ c * g z := by
    filter_upwards [hc, MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
      (meromorphicOn_univ.2 hg.meromorphic) fun z _ ↦ htop hg hg0 z] with z hz hgz
    rw [← hz, Pi.div_apply, div_mul_cancel₀ _ hgz]
  refine ⟨c, fun h0 ↦ hf0 ?_, hfg⟩
  filter_upwards [hfg] with z hz
  rw [hz, h0, zero_mul, Pi.zero_apply]

/-- **Liouville's second theorem.** The residues of an elliptic function in a period
parallelogram add up to `0`. -/
theorem finsum_residue_eq_zero (hf : L.IsEllipticFunction f) (a : ℂ) :
    ∑ᶠ z ∈ L.periodParallelogram a, TauCeti.Contour.residue f z = 0 := by
  have hg : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f z :=
    (meromorphicOn_univ.2 hf.meromorphic).analyticAt_mem_codiscreteWithin
  -- Residues are periodic, so the sum does not depend on the corner: choose one whose frontier
  -- avoids the poles.
  obtain ⟨b, hb⟩ := L.exists_frontier_periodParallelogram_subset hg
  rw [L.finsum_mem_periodParallelogram_eq (fun l hl z ↦ by
    rw [← TauCeti.Contour.residue_comp_add_const, funext (hf.periodic l hl)]) a b]
  -- The contour integral along the boundary vanishes by periodicity.
  have h := L.integral_parallelogramPolygon_eq_finsum_residue hg hb
  rw [L.integral_parallelogramPolygon_eq_zero (fun z hz ↦ (hb hz).continuousAt.continuousWithinAt)
    (hf.periodic _ L.ω₁_mem_lattice) (hf.periodic _ L.ω₂_mem_lattice), eq_comm,
    smul_eq_zero] at h
  -- The factor `2πi · sign (Im (ω₂ / ω₁))` is nonzero.
  refine h.resolve_left (mul_ne_zero (by simp [Real.pi_ne_zero]) ?_)
  rcases L.im_ω₂_div_ω₁_ne_zero.lt_or_gt with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

/-- The residues of an elliptic function at the points of a finite subset of a period parallelogram
that contains all its poles there add up to `0`. -/
theorem sum_residue_eq_zero_of_forall_notMem (hf : L.IsEllipticFunction f) {a : ℂ} {t : Finset ℂ}
    (ht : ↑t ⊆ L.periodParallelogram a)
    (hpole : ∀ z ∈ L.periodParallelogram a, z ∉ t → 0 ≤ meromorphicOrderAt f z) :
    ∑ z ∈ t, TauCeti.Contour.residue f z = 0 := by
  rw [← hf.finsum_residue_eq_zero a, finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_) ht]
  by_contra hzt
  exact hz.2 (TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg (hf.meromorphic z)
    (hpole z hz.1 hzt))

end PeriodPair.IsEllipticFunction
