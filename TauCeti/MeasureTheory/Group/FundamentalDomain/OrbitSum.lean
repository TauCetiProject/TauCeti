/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Unfolding a sum over a set on which a group acts freely

Let a group `G` act freely on a set `X`, and let it act on a measure space `α` through a
homomorphism `ℓ` with finite kernel and countable image to an additive group of measure-preserving
transformations. Let `f : X → α → E` satisfy `f (g • x) a = f x (ℓ(g) + a)`. For a fundamental
domain `s` of the image of `ℓ`, the integrals over `s` of all the `f x` add up to `|ker ℓ|` times
the sum of the integrals over the whole space of the `f x`, for `x` in a set of representatives of
the `G`-orbits:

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
  of all the `‖f x‖` are summable, when those over the whole space are summable over orbit
  representatives.
* `MeasureTheory.IsAddFundamentalDomain.hasSum_setIntegral_of_smul`: the unfolding formula
  displayed above.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.IsAddFundamentalDomain

variable {G H α E : Type*} [Group G] [AddGroup H] [AddAction H α] [MeasurableSpace α]
  [MeasurableConstVAdd H α] {μ : Measure α} [VAddInvariantMeasure H α μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ℓ : Additive G →+ H} [Countable ℓ.range] [Finite ℓ.ker] {s : Set α}

omit [NormedSpace ℝ E] in
/-- For a fundamental domain `s` of a countable group `L`, the integrals over `s` of the
translates of an integrable function are absolutely summable. -/
private theorem summable_setIntegral_norm_vadd {L : Type*} [AddGroup L] [AddAction L α]
    [MeasurableConstVAdd L α] [VAddInvariantMeasure L α μ] [Countable L]
    (hs : IsAddFundamentalDomain L s μ) {h : α → E} (hh : Integrable h μ) :
    Summable fun v : L ↦ ∫ a in s, ‖h (v +ᵥ a)‖ ∂μ := by
  have hm (v : L) : AEStronglyMeasurable (fun a ↦ h (v +ᵥ a)) (μ.restrict s) :=
    (hh.1.comp_quasiMeasurePreserving
      (measurePreserving_vadd v μ).quasiMeasurePreserving).restrict
  simp_rw [fun v ↦ integral_norm_eq_lintegral_eNorm (hm v)]
  refine ENNReal.summable_toReal ?_
  rw [← hs.lintegral_eq_tsum'' fun a ↦ ‖h a‖ₑ]
  exact hh.2.ne

/-- **Unfolding through a homomorphism with finite kernel.** Let `s` be a fundamental domain of the
image of `ℓ : G → H`. The integrals over `s` of the translates by `ℓ(g)`, `g ∈ G`, of an integrable
function `h` add up to `|ker ℓ| ∫ h`. -/
theorem hasSum_setIntegral_comp_vadd (hs : IsAddFundamentalDomain ℓ.range s μ)
    {h : α → E} (hh : Integrable h μ) :
    HasSum (fun g : G ↦ ∫ a in s, h (ℓ (.ofMul g) +ᵥ a) ∂μ) (Nat.card ℓ.ker • ∫ a, h a ∂μ) := by
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE, hasSum_zero]
  cases nonempty_fintype ℓ.ker
  -- Choose preimages `σ v`, so that `(k, v) ↦ σ v + k` lists `G` by the kernel and the image.
  choose σ hσ using fun v : ℓ.range ↦ v.property
  let e : ℓ.ker × ℓ.range → G := fun p ↦ (σ p.2 + p.1.val).toMul
  have he (p) : ℓ (.ofMul (e p)) = p.2 := by
    rw [ofMul_toMul, map_add, hσ, AddMonoidHom.mem_ker.mp p.1.property, add_zero]
  have hbij : Function.Bijective e := by
    refine ⟨fun p q hpq ↦ ?_, fun g ↦ ?_⟩
    · have h₂ : p.2 = q.2 := Subtype.ext (by rw [← he p, ← he q, hpq])
      have h₁ : σ p.2 + p.1.val = σ q.2 + q.1.val := Additive.toMul.injective hpq
      rw [h₂] at h₁
      exact Prod.ext (Subtype.ext (add_left_cancel h₁)) h₂
    · refine ⟨(⟨-σ ⟨ℓ (.ofMul g), ⟨_, rfl⟩⟩ + .ofMul g, ?_⟩, ⟨ℓ (.ofMul g), ⟨_, rfl⟩⟩), ?_⟩
      · rw [AddMonoidHom.mem_ker, map_add, map_neg, hσ, neg_add_cancel]
      · simp only [e, add_neg_cancel_left, toMul_ofMul]
  set I : ℓ.range → E := fun v ↦ ∫ a in s, h (v +ᵥ a) ∂μ
  have hI : HasSum I (∫ a, h a ∂μ) := by
    rw [hs.integral_eq_tsum'' h hh]
    exact ((summable_setIntegral_norm_vadd hs hh).of_norm_bounded
      fun _ ↦ norm_integral_le_integral_norm _).hasSum
  refine (Equiv.ofBijective e hbij).hasSum_iff.mp ?_
  have heq : (fun g : G ↦ ∫ a in s, h (ℓ (.ofMul g) +ᵥ a) ∂μ) ∘ Equiv.ofBijective e hbij =
      fun p ↦ I p.2 := by
    funext p
    simp only [Function.comp_apply, Equiv.ofBijective_apply, he, I, AddSubgroup.vadd_def]
  rw [heq]
  have hsum : Summable fun p : ℓ.ker × ℓ.range ↦ I p.2 :=
    .of_norm <| (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun _ ↦ ((summable_setIntegral_norm_vadd hs hh).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun _ ↦ norm_integral_le_integral_norm _), .of_finite⟩
  convert hsum.hasSum using 1
  rw [(hsum.hasSum.prod_fiberwise fun _ ↦ hI).unique (hasSum_fintype _), Finset.sum_const,
    Finset.card_univ, Nat.card_eq_fintype_card]

variable {X : Type*} [MulAction G X] [IsCancelSMul G X] {f : X → α → E}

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
  set J : X → ℝ := fun x ↦ ∫ a in s, ‖f x a‖ ∂μ with hJ
  have hJ₀ (x : X) : 0 ≤ J x := integral_nonneg fun _ ↦ norm_nonneg _
  have hG (q : MulAction.orbitRel.Quotient G X) :
      HasSum (fun g : G ↦ J (g • q.out)) (Nat.card ℓ.ker • ∫ a, ‖f q.out a‖ ∂μ) := by
    simp only [hJ, hf]
    exact hs.hasSum_setIntegral_comp_vadd (hint q).norm
  clear_value J
  -- List `X` by the orbits and `G`.
  set e := (MulAction.selfEquivOrbitsQuotientProd
    (IsCancelSMul.stabilizer_eq_bot (G := G) (α := X))).symm
  have he : J ∘ e = fun p ↦ J (p.2 • p.1.out) := funext fun p ↦ congrArg J <|
    MulAction.selfEquivOrbitsQuotientProd_symm_apply IsCancelSMul.stabilizer_eq_bot p.1 p.2
  rw [← e.summable_iff, he, summable_prod_of_nonneg fun _ ↦ hJ₀ _]
  exact ⟨fun q ↦ (hG q).summable,
    (hsum.const_smul (Nat.card ℓ.ker)).congr fun q ↦ (hG q).tsum_eq.symm⟩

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
  set I : X → E := fun x ↦ ∫ a in s, f x a ∂μ with hI
  have hG (q : MulAction.orbitRel.Quotient G X) :
      HasSum (fun g : G ↦ I (g • q.out)) (Nat.card ℓ.ker • ∫ a, f q.out a ∂μ) := by
    simp only [hI, hf]
    exact hs.hasSum_setIntegral_comp_vadd (hint q)
  clear_value I
  set e := (MulAction.selfEquivOrbitsQuotientProd
    (IsCancelSMul.stabilizer_eq_bot (G := G) (α := X))).symm
  have he : I ∘ e = fun p ↦ I (p.2 • p.1.out) := funext fun p ↦ congrArg I <|
    MulAction.selfEquivOrbitsQuotientProd_symm_apply IsCancelSMul.stabilizer_eq_bot p.1 p.2
  have hprod := e.hasSum_iff.mpr hX
  rw [he] at hprod
  rw [(hq.const_smul (Nat.card ℓ.ker)).unique (hprod.prod_fiberwise hG)]
  exact hX

end MeasureTheory.IsAddFundamentalDomain
