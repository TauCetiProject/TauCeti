/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Span
public import TauCeti.NumberTheory.Height.Subspace.Basic

import TauCeti.Analysis.ExteriorPower.Plucker
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Volume
import TauCeti.NumberTheory.Height.NumberField

/-!
# The height of the span of an approximation domain

Let `K` be a number field, and let `V(Q) = approxSpan S₀ L c Q` be the span of the approximation
domain `approxDomain S₀ L c Q`, for forms `L v` linearly independent at every infinite place and
at every place of `S₀`. Write `cMax v = ⨆ i, c v i` for the largest exponent at the place `v`, and

```text
W = ∑ v | ∞, mult v · cMax v + ∑ v ∈ S₀, cMax v.
```

The height of `V(Q)` grows at most like a power of the level: there is `C > 0`, depending only on
`K`, `S₀` and the forms, such that for every exponent family `c` and every `Q ≥ 1`

```text
relativeSubspaceHeight V(Q) ≤ C · Q ^ (dim V(Q) · W).
```

The argument: `V(Q)` has a basis `y` drawn from the domain. At an infinite place, or at a place of
`S₀`, the coordinates of each `y b` are bounded by a constant times `Q ^ cMax v`, because the forms
there are independent; so every Plücker coordinate of `y`, a minor of order `dim V(Q)`, is bounded
by a constant times `Q ^ (dim V(Q) · cMax v)`. At the other finite places the `y b` are integral,
hence so are their Plücker coordinates, and the height of the Plücker point is at most the product
of its local sup norms over the infinite places `v` (counted with multiplicity `v.mult`) and `S₀`.

In the proof of the Subspace Theorem this bound holds at every level, without any hypothesis on
the weight of `c`. It is the upper half of the two-sided estimate for the height of a hyperplane
`V(Q)` (`dim V(Q) = #ι - 1`). For exponent families whose weight `W` stays bounded (for instance a
fixed `c`), together with Northcott's theorem for subspaces, it leaves only finitely many candidate
subspaces `V(Q)` at bounded levels. The constant does not depend on `c`, so the bound is uniform
over families of exponents moving with the level.

## Main results

* `LinearIndependent.mulHeight_plucker_le_prod_of_mem_approxDomain`: integrality outside `S₀`
  bounds the multiplicative height of the Plücker coordinates of a linearly independent family in
  `approxDomain S₀ L c Q` by the product of its local Plücker sup norms over the infinite places
  `v` (counted with multiplicity `v.mult`) and `S₀`.
* `TauCeti.NumberField.exists_forall_relativeSubspaceLogHeight_approxSpan_le`: the logarithmic
  upper bound `h(V(Q)) ≤ dim V(Q) · W · log Q + C₆`.
* `TauCeti.NumberField.exists_forall_relativeSubspaceHeight_approxSpan_le`: the multiplicative
  bound above, derived from the logarithmic form.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Lemma 7.5.21, upper bound.
* J.-H. Evertse and H. P. Schlickewei, *A quantitative version of the absolute subspace theorem*,
  J. reine angew. Math. 548 (2002), Lemma 12.3.
* A version of this bound is formalized in Ralf Stephan's
  `DiophantineApproximation/SubspaceHeightBounds.lean` in `rwst/Subspace-Theorems`, snapshot
  `09835cb` (Apache 2.0).
-/

public section

open Module NumberField Height Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [LinearOrder ι]

namespace LinearIndependent

open TauCeti TauCeti.NumberField

/-- For linearly independent points in `approxDomain S₀ L c Q`, integrality outside `S₀` bounds the
multiplicative height of `plucker x` by the product of local Plücker sup norms over the infinite
places `v` (counted with multiplicity `v.mult`) and `S₀`. -/
theorem mulHeight_plucker_le_prod_of_mem_approxDomain [Finite ι]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {p : ℕ} {x : Fin p → ι → K}
    (hx : LinearIndependent K x) (hxr : ∀ r, x r ∈ approxDomain S₀ L c Q) :
    mulHeight (plucker x) ≤
      (∏ v : InfinitePlace K, (⨆ s, v (plucker x s)) ^ v.mult) *
        ∏ v ∈ S₀, ⨆ s, v (plucker x s) :=
  NumberField.mulHeight_le_prod_of_forall_le_one S₀ ((plucker_ne_zero_iff x).mpr hx) fun v hv s ↦
    (v.val.plucker_le_prod_iSup v.add_le x s).trans <|
      Finset.prod_le_one₀ (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _) fun r _ ↦
        Real.iSup_le (fun j ↦ (mem_approxDomain.mp (hxr r)).2.2 v hv j) zero_le_one

end LinearIndependent

namespace TauCeti.NumberField

/-- Uniform multiplicative height upper bound on the Plücker coordinates of any linearly
independent family drawn from `approxDomain S₀ L c Q` (`Q ≥ 1`). -/
private theorem exists_one_le_forall_mulHeight_plucker_le [Finite ι]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (c : AbsoluteValue K ℝ → ι → ℝ) ⦃Q : ℝ⦄, 1 ≤ Q →
      ∀ {p : ℕ} {x : Fin p → ι → K},
        LinearIndependent K x → (∀ r, x r ∈ approxDomain S₀ L c Q) →
        mulHeight (plucker x) ≤
          C * Q ^ ((p : ℝ) *
            (∑ v : InfinitePlace K, (v.mult : ℝ) * (⨆ i, c v.val i) +
              ∑ v ∈ S₀, ⨆ i, c v.val i)) := by
  have := Fintype.ofFinite ι
  have hspan (v : AbsoluteValue K ℝ) (hv : LinearIndependent K (L v)) :
      Submodule.span K (Set.range (L v)) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank' (by simp [Subspace.dual_finrank_eq])
  choose A hA1 hA using fun v : InfinitePlace K ↦
    v.val.exists_one_le_forall_iSup_plucker_le (hspan v.val (hLinf v))
  choose B hB1 hB using fun v : S₀ ↦
    v.val.val.exists_one_le_forall_iSup_plucker_le (hspan v.val.val (hLfin v.val v.property))
  refine ⟨(∏ v : InfinitePlace K, A v ^ v.mult) * ∏ v : S₀, B v,
    one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun v _ ↦ one_le_pow₀ (hA1 v))
      (Finset.one_le_prod₀ fun v _ ↦ hB1 v),
    fun c Q hQ p x hx hxr ↦ ?_⟩
  have hnn (v : AbsoluteValue K ℝ) : 0 ≤ ⨆ s, v (plucker x s) :=
    Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hrpow_le (e : ι → ℝ) (i : ι) : Q ^ e i ≤ Q ^ (⨆ j, e j) :=
    have : Nonempty ι := ⟨i⟩; Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le i le_rfl)
  calc mulHeight (plucker x)
      ≤ (∏ v : InfinitePlace K, (⨆ s, v (plucker x s)) ^ v.mult) *
          ∏ v ∈ S₀, ⨆ s, v (plucker x s) :=
        hx.mulHeight_plucker_le_prod_of_mem_approxDomain hxr
    _ ≤ (∏ v : InfinitePlace K, (A v * (Q ^ (⨆ i, c v.val i)) ^ p) ^ v.mult) *
          ∏ v : S₀, B v * (Q ^ (⨆ i, c v.val.val i)) ^ p := by
        rw [← S₀.prod_coe_sort]
        exact mul_le_mul
          (Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (hnn v.val) _) fun v _ ↦
            pow_le_pow_left₀ (hnn v.val) (hA v (by positivity) fun r i ↦
              ((mem_approxDomain.mp (hxr r)).1 v i).trans (hrpow_le (c v.val) i)) v.mult)
          (Finset.prod_le_prod₀ (fun v _ ↦ hnn v.val.val) fun v _ ↦
            hB v (by positivity) fun r i ↦
              ((mem_approxDomain.mp (hxr r)).2.1 v.val v.property i).trans
                (hrpow_le (c v.val.val) i))
          (Finset.prod_nonneg fun v _ ↦ hnn v.val.val)
          (Finset.prod_nonneg fun v _ ↦ pow_nonneg (mul_nonneg (zero_le_one.trans (hA1 v))
            (by positivity)) _)
    _ = ((∏ v : InfinitePlace K, A v ^ v.mult) * ∏ v : S₀, B v) *
          Q ^ ((p : ℝ) * (∑ v : InfinitePlace K, (v.mult : ℝ) * (⨆ i, c v.val i) +
            ∑ v ∈ S₀, ⨆ i, c v.val i)) := by
        have hwt : approxWeight (ι := Fin p) S₀ (fun v _ ↦ ⨆ i, c v i) =
            (p : ℝ) * (∑ v : InfinitePlace K, (v.mult : ℝ) * (⨆ i, c v.val i) +
              ∑ v ∈ S₀, ⨆ i, c v.val i) := by
          simp only [approxWeight_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add, Finset.mul_sum, mul_left_comm]
        rw [← hwt, rpow_approxWeight (ι := Fin p) S₀ _ (zero_lt_one.trans_le hQ)]
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← S₀.prod_coe_sort]
        ring

/-- **Upper bound on the height of `approxSpan`** at every level `Q ≥ 1`: for forms `L` linearly
independent at every infinite place and every place of `S₀`, there exists `C₆ ≥ 0` (independent of
`c` and `Q`) such that `(approxSpan S₀ L c Q).relativeSubspaceLogHeight` is bounded by
`finrank K (approxSpan S₀ L c Q)` times the weighted sum of local maximum exponents times `log Q`,
plus `C₆`. -/
theorem exists_forall_relativeSubspaceLogHeight_approxSpan_le [Finite ι]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) :
    ∃ C₆ : ℝ, 0 ≤ C₆ ∧ ∀ (c : AbsoluteValue K ℝ → ι → ℝ) ⦃Q : ℝ⦄, 1 ≤ Q →
      (approxSpan S₀ L c Q).relativeSubspaceLogHeight ≤
        (finrank K (approxSpan S₀ L c Q) : ℝ) *
          (∑ v : InfinitePlace K, (v.mult : ℝ) * (⨆ i, c v.val i) +
            ∑ v ∈ S₀, ⨆ i, c v.val i) * Real.log Q + C₆ := by
  cases nonempty_fintype ι
  obtain ⟨C, hC1, hC⟩ := exists_one_le_forall_mulHeight_plucker_le hLinf hLfin
  refine ⟨Real.log C, Real.log_nonneg hC1, fun c Q hQ ↦ ?_⟩
  obtain ⟨x, hxr, hx_span, hx_li⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (approxDomain S₀ L c Q)
  have hV_eq : Submodule.span K (Set.range x) = approxSpan S₀ L c Q :=
    hx_span.trans (approxSpan_eq_span S₀ L c Q).symm
  have hmul := hC c hQ hx_li hxr
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  rw [← hV_eq, Submodule.relativeSubspaceLogHeight_span_range hx_li, logHeight_eq_log_mulHeight,
    hx_span]
  refine (Real.log_le_log (mulHeight_pos _) hmul).trans_eq ?_
  rw [Real.log_mul hC0.ne' (Real.rpow_pos_of_pos hQ0 _).ne', Real.log_rpow hQ0]
  ring

/-- **The height of the span of an approximation domain** (Bombieri–Gubler, Lemma 7.5.21, upper
bound). For forms linearly independent at every infinite place and at every place of `S₀`, there
is `C > 0`, depending only on `K`, `S₀` and the forms, such that for every exponent family `c` and
every level `Q ≥ 1` the relative height of `V(Q) = approxSpan S₀ L c Q` is at most
`C * Q ^ (dim V(Q) * W)`, where `W = ∑ v | ∞, mult v · cMax v + ∑ v ∈ S₀, cMax v` and
`cMax v = ⨆ i, c v i`. -/
theorem exists_forall_relativeSubspaceHeight_approxSpan_le [Finite ι]
    {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}, 1 ≤ Q →
      relativeSubspaceHeight (approxSpan S₀ L c Q) ≤
        C * Q ^ ((finrank K (approxSpan S₀ L c Q) : ℝ) *
          (∑ v : InfinitePlace K, (v.mult : ℝ) * (⨆ i, c v.val i) + ∑ v ∈ S₀, ⨆ i, c v.val i)) := by
  obtain ⟨C₆, -, h⟩ := exists_forall_relativeSubspaceLogHeight_approxSpan_le hLInf hLFin
  refine ⟨Real.exp C₆, Real.exp_pos _, fun c Q hQ ↦ ?_⟩
  have hlog := h c hQ
  rw [relativeSubspaceLogHeight_eq_log_relativeSubspaceHeight] at hlog
  have hQpos : 0 < Q := by linarith
  rw [← Real.log_le_log_iff (relativeSubspaceHeight_pos _) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_rpow hQpos]
  linarith

end TauCeti.NumberField
