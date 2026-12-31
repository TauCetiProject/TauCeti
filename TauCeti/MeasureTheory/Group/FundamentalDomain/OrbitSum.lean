/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.Algebra.Exact.Basic
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.MeasureTheory.Group.FundamentalDomain.Unfolding

/-!
# Unfolding a sum over a set on which a group acts freely

Let a group `G` act freely on a set `X`, and let it act on a measure space `α` through a
homomorphism `ℓ` with finite kernel and countable image to an additive group acting on `α`, the
elements of the image preserving the measure. Let `f : X → α → E` satisfy
`f (g • x) a = f x (ℓ(g) + a)`. Suppose that for `x` in a set of representatives of the `G`-orbits
each `f x` is integrable, and that the integrals of `‖f x‖` over the whole space are summable over
these representatives. Then for a fundamental domain `s` of the image of `ℓ`, the integrals over
`s` of all the `f x` add up to `|ker ℓ|` times the sum of the integrals over the whole space of the
`f x` for the representatives `x`:

`∑ x, ∫ a in s, f x a = |ker ℓ| ∑ q : G \ X, ∫ a, f x_q a`.

This is how an integral over a torus `L \ V` of a sum over lattice points unfolds to a sum over
the orbits of a group of units of integrals over the whole space, as in Hecke's integral
representation of the zeta functions of ideal classes. The unfolding of the orbit sum of a single
function is `MeasureTheory.IsAddFundamentalDomain.integral_eq_setIntegral_tsum`.

## Main results

* `MeasureTheory.IsAddFundamentalDomain.hasSum_setIntegral_comp_vadd`: the integrals over `s` of the
  translates by `ℓ(g)`, over all `g`, of an integrable function add up to `|ker ℓ|` times its
  integral.
* `MeasureTheory.IsAddFundamentalDomain.summable_setIntegral_norm_of_smul`: the integrals over `s`
  of all the `‖f x‖` are summable, when `f x` is integrable for each orbit representative `x` and
  the integrals of `‖f x‖` over the whole space are summable over the representatives.
* `MeasureTheory.IsAddFundamentalDomain.hasSum_setIntegral_of_smul`: the unfolding formula
  displayed above, under the same integrability and summability conditions.
-/

public section

open MeasureTheory

namespace MeasureTheory.IsAddFundamentalDomain

/-- The bijection of `ker ℓ × range ℓ` with the source `G` of a homomorphism `ℓ` given by a choice
of preimages: the element of `(k, v)` has image `v`. -/
private theorem exists_ker_prod_range_equiv {G H : Type*} [Group G] [AddGroup H]
    (ℓ : Additive G →+ H) : ∃ e : ℓ.ker × ℓ.range ≃ G, ∀ p, ℓ (.ofMul (e p)) = p.2 := by
  have hex : Function.Exact ℓ.ker.subtype ℓ.rangeRestrict :=
    ℓ.exact_subtype_ker_map.codRestrict ℓ.range _
  let e := hex.equivProd ℓ.ker.subtype_injective ℓ.rangeRestrict_surjective
  refine ⟨(Equiv.prodComm _ _).trans (e.symm.trans Additive.toMul), fun p ↦ ?_⟩
  exact congrArg Subtype.val
    (hex.apply_equivProd_symm ℓ.ker.subtype_injective ℓ.rangeRestrict_surjective p.swap)

variable {G H α E : Type*} [Group G] [AddGroup H] [AddAction H α] [MeasurableSpace α]
  {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : Additive G →+ H}
  [MeasurableConstVAdd ℓ.range α] [VAddInvariantMeasure ℓ.range α μ]
  [Countable ℓ.range] [Finite ℓ.ker] {s : Set α}

/-- **Unfolding through a homomorphism with finite kernel.** Let `s` be a fundamental domain of the
image of `ℓ : G → H`. The integrals over `s` of the translates by `ℓ(g)`, `g ∈ G`, of an integrable
function `h` add up to `|ker ℓ| ∫ h`. -/
theorem hasSum_setIntegral_comp_vadd (hs : IsAddFundamentalDomain ℓ.range s μ)
    {h : α → E} (hh : Integrable h μ) :
    HasSum (fun g : G ↦ ∫ a in s, h (ℓ (.ofMul g) +ᵥ a) ∂μ) (Nat.card ℓ.ker • ∫ a, h a ∂μ) := by
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE, hasSum_zero]
  cases nonempty_fintype ℓ.ker
  obtain ⟨e, he⟩ := exists_ker_prod_range_equiv ℓ
  have hsum : Summable fun v : ℓ.range ↦ ‖∫ a in s, h (v +ᵥ a) ∂μ‖ :=
    (hs.summable_setIntegral_norm_vadd hh).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_integral_le_integral_norm _
  have hI : HasSum (fun v : ℓ.range ↦ ∫ a in s, h (v +ᵥ a) ∂μ) (∫ a, h a ∂μ) := by
    rw [hs.integral_eq_tsum'' h hh]
    exact hsum.of_norm.hasSum
  -- The summand at `e (k, v)` is the integral of the translate by `v`, whatever `k` is.
  rw [← e.hasSum_iff]
  simpa only [Function.comp_def, he, AddSubgroup.vadd_def, one_smul, Finset.sum_const,
    Finset.card_univ, nsmul_one, Nat.cast_smul_eq_nsmul, ← Nat.card_eq_fintype_card] using
    (hasSum_fintype fun _ : ℓ.ker ↦ (1 : ℝ)).smul_of_summable_norm hI .of_finite hsum

variable {X : Type*} [MulAction G X] [IsCancelSMul G X] {f : X → α → E}

/-- The contribution of one orbit to the unfolded sum, in the coordinates `(q, g) ↦ g • x_q` that
list `X` by the orbits and `G`. -/
private theorem hasSum_setIntegral_orbit (hs : IsAddFundamentalDomain ℓ.range s μ)
    (hf : ∀ (g : G) x a, f (g • x) a = f x (ℓ (.ofMul g) +ᵥ a))
    (q : MulAction.orbitRel.Quotient G X) (hint : Integrable (f q.out) μ) :
    HasSum (fun g : G ↦ ∫ a in s, f ((MulAction.selfEquivOrbitsQuotientProd
      (IsCancelSMul.stabilizer_eq_bot (G := G) (α := X))).symm (q, g)) a ∂μ)
      (Nat.card ℓ.ker • ∫ a, f q.out a ∂μ) := by
  simp only [MulAction.selfEquivOrbitsQuotientProd_symm_apply, hf]
  exact hs.hasSum_setIntegral_comp_vadd hint

omit [NormedSpace ℝ E] in
/-- **Absolute summability of an unfolded sum.** Let `G` act freely on `X`, and let
`f (g • x) a = f x (ℓ(g) + a)`. If for representatives `x` of the `G`-orbits `f x` is integrable and
the integrals of `‖f x‖` over the whole space are summable, then the integrals of `‖f x‖` over a
fundamental domain `s` of the image of `ℓ` are summable over all `x`. -/
theorem summable_setIntegral_norm_of_smul (hs : IsAddFundamentalDomain ℓ.range s μ)
    (hf : ∀ (g : G) x a, f (g • x) a = f x (ℓ (.ofMul g) +ᵥ a))
    (hint : ∀ q : MulAction.orbitRel.Quotient G X, Integrable (f q.out) μ)
    (hsum : Summable fun q : MulAction.orbitRel.Quotient G X ↦ ∫ a, ‖f q.out a‖ ∂μ) :
    Summable fun x ↦ ∫ a in s, ‖f x a‖ ∂μ := by
  have hG (q : MulAction.orbitRel.Quotient G X) := hs.hasSum_setIntegral_orbit
    (f := fun x a ↦ ‖f x a‖) (fun g x a ↦ congrArg norm (hf g x a)) q (hint q).norm
  refine (MulAction.selfEquivOrbitsQuotientProd
    (IsCancelSMul.stabilizer_eq_bot (G := G) (α := X))).symm.summable_iff.mp ?_
  refine (summable_prod_of_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).mpr
    ⟨fun q ↦ (hG q).summable, ?_⟩
  exact (hsum.const_smul (Nat.card ℓ.ker)).congr fun q ↦ (hG q).tsum_eq.symm

/-- **Unfolding a sum over a set with a free action.** Let `G` act freely on `X`, let `s` be a
fundamental domain of the image of `ℓ : G → H`, and let `f (g • x) a = f x (ℓ(g) + a)`. If for
representatives `x` of the `G`-orbits `f x` is integrable and the integrals of `‖f x‖` over the
whole space are summable, then `∑ x, ∫ a in s, f x a = |ker ℓ| ∑ q : G \ X, ∫ a, f x_q a`. -/
theorem hasSum_setIntegral_of_smul (hs : IsAddFundamentalDomain ℓ.range s μ)
    (hf : ∀ (g : G) x a, f (g • x) a = f x (ℓ (.ofMul g) +ᵥ a))
    (hint : ∀ q : MulAction.orbitRel.Quotient G X, Integrable (f q.out) μ)
    (hsum : Summable fun q : MulAction.orbitRel.Quotient G X ↦ ∫ a, ‖f q.out a‖ ∂μ) :
    HasSum (fun x ↦ ∫ a in s, f x a ∂μ)
      (Nat.card ℓ.ker • ∑' q : MulAction.orbitRel.Quotient G X, ∫ a, f q.out a ∂μ) := by
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE, hasSum_zero]
  have hX := ((hs.summable_setIntegral_norm_of_smul hf hint hsum).of_norm_bounded
    fun x ↦ norm_integral_le_integral_norm (f x)).hasSum
  have hq := (hsum.of_norm_bounded fun q ↦ norm_integral_le_integral_norm (f q.out)).hasSum
  have hprod := (MulAction.selfEquivOrbitsQuotientProd
    (IsCancelSMul.stabilizer_eq_bot (G := G) (α := X))).symm.hasSum_iff.mpr hX
  rw [(hq.const_smul (Nat.card ℓ.ker)).unique
    (hprod.prod_fiberwise fun q ↦ hs.hasSum_setIntegral_orbit hf q (hint q))]
  exact hX

end MeasureTheory.IsAddFundamentalDomain
