/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
import TauCeti.LinearAlgebra.Submodule.Basic

/-!
# The number of subspaces of a given dimension, and of complements, over a finite field

For a finite division ring `K` with `q` elements and a finite `K`-vector space `V` of dimension
`n`, the number of `k`-dimensional subspaces of `V` is the Gaussian binomial coefficient
`[n k]_q`, evaluated at the integer `q` (not at its image in `K`). For `k > n` both sides are `0`.

The linearly independent `k`-tuples of `V` are counted by `card_linearIndependent`; sending a
tuple to its span partitions them according to the `k`-dimensional subspace they span, and the
tuples spanning a given subspace `W` are exactly the linearly independent `k`-tuples of `W`
(`Submodule.linearIndependentSpanEqEquiv`). The count follows from the product formula
`TauCeti.gaussianBinomial_mul_prod_pow_sub_pow`.

A `k`-dimensional subspace `p` of an `n`-dimensional vector space over a field with `q` elements
has `q ^ (k (n - k))` complements. The complements correspond to the projections onto `p`
(`Submodule.isComplEquivProj`), and these form a coset of the space of linear maps to `p` that
vanish on `p`, which has dimension `k (n - k)`.

## Main results

* `TauCeti.card_submodule_finrank_eq_gaussianBinomial`: the number of `k`-dimensional subspaces
  of `V` is `[finrank K V k]_q`.
* `TauCeti.sum_submodule_apply_finrank`: a sum over all subspaces of a function of the dimension,
  grouped by dimension, with a form for values in a semiring in
  `TauCeti.sum_submodule_apply_finrank_eq_sum_mul`.
* `TauCeti.card_submodule_le_finrank_eq_gaussianBinomial`: the number of subspaces of dimension
  `dim U + k` containing a subspace `U` is `[dim V - dim U, k]_q`.
* `Submodule.natCard_isCompl`: a subspace `p` of `E` has `q ^ (dim p (dim E - dim p))`
  complements.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Proposition 1.7.2.
-/

public section

open Finset Module Submodule

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

/-- **The number of `k`-dimensional subspaces** of a finite vector space `V` over a finite
division ring `K` with `q` elements is the Gaussian binomial coefficient `[finrank K V k]_q`. -/
theorem card_submodule_finrank_eq_gaussianBinomial (k : ℕ) :
    Nat.card {W : Submodule K V // finrank K W = k} =
      gaussianBinomial (Fintype.card K) (finrank K V) k := by
  classical
  have := Fintype.ofFinite V
  set q := Fintype.card K
  set n := finrank K V
  rcases lt_or_ge n k with hnk | hkn
  · rw [gaussianBinomial_eq_zero_of_lt _ hnk, Nat.card_eq_zero]
    exact .inl ⟨fun W ↦ (W.val.finrank_le.trans_lt hnk).ne W.property⟩
  let Sub := {W : Submodule K V // finrank K W = k}
  let span' : {s : Fin k → V // LinearIndependent K s} → Sub := fun s ↦
    ⟨span K (Set.range s.val), by rw [finrank_span_eq_card s.property, Fintype.card_fin]⟩
  -- Every subspace in the image is spanned by as many tuples as there are independent
  -- `k`-tuples in a `k`-dimensional space.
  have hfiber (W : Sub) : Nat.card {s // span' s = W} = ∏ i : Fin k, (q ^ k - q ^ i.val) := by
    rw [Nat.card_congr ((Equiv.subtypeEquivRight fun s ↦ Subtype.ext_iff).trans
        (W.val.linearIndependentSpanEqEquiv (W.property.trans (Fintype.card_fin k).symm))),
      card_linearIndependent W.property.ge, W.property]
  have hcount : Nat.card Sub * ∏ i : Fin k, (q ^ k - q ^ i.val) =
      ∏ i : Fin k, (q ^ n - q ^ i.val) := by
    rw [← card_linearIndependent hkn, Nat.card_congr (Equiv.sigmaFiberEquiv span').symm,
      Nat.card_sigma, sum_congr rfl fun W _ ↦ hfiber W]
    simp [Nat.card_eq_fintype_card]
  have hq : 1 < q := Fintype.one_lt_card
  have hpos : 0 < ∏ i : Fin k, (q ^ k - q ^ i.val) :=
    prod_pos fun i _ ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq i.isLt)
  refine Nat.eq_of_mul_eq_mul_right hpos (hcount.trans ?_)
  -- Compare with the product formula for the Gaussian coefficient in `ℤ`.
  have key := gaussianBinomial_mul_prod_pow_sub_pow (q : ℤ) n k
  rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range] at key
  have hG : ((gaussianBinomial q n k : ℕ) : ℤ) = gaussianBinomial (q : ℤ) n k :=
    map_gaussianBinomial (Nat.castRingHom ℤ) q n k
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, hG, Nat.cast_prod_pow_sub_pow hq.le, Nat.cast_prod_pow_sub_pow hq.le]
  exact key.symm

/-- **Summation over subspaces by dimension.** For a vector space `V` of dimension `n` with finitely
many subspaces over a division ring `K`, and `q = Nat.card K`, summing `g (dim W)` over the
subspaces `W` of `V` gives `∑_{k ≤ n} [n k]_q • g k`. If `K` is infinite, then `q = 0` and
`n ≤ 1`. -/
theorem sum_submodule_apply_finrank {K V M : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommMonoid M] [Fintype (Submodule K V)] (g : ℕ → M) :
    ∑ W : Submodule K V, g (finrank K W) =
      ∑ k ∈ range (finrank K V + 1), gaussianBinomial (Nat.card K) (finrank K V) k • g k := by
  classical
  rcases finite_or_infinite K with _ | _
  · have := Fintype.ofFinite K
    have : Finite V := finite_of_finite_submodule (K := K)
    rw [← sum_fiberwise_of_maps_to' (t := range (finrank K V + 1))
      (g := fun W : Submodule K V ↦ finrank K W) fun W _ ↦ mem_range_succ_iff.2 W.finrank_le]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_const, Nat.card_eq_fintype_card, ← card_submodule_finrank_eq_gaussianBinomial,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  · -- `V` is spanned by one vector `v`, so its subspaces are `⊥` and `⊤`.
    obtain ⟨v, hv⟩ := exists_span_singleton_eq_top_of_finite_submodule K V
    rcases eq_or_ne v 0 with rfl | hv0
    · have : Subsingleton (Submodule K V) :=
        subsingleton_of_bot_eq_top (by rw [← hv, span_zero_singleton])
      have : Subsingleton V := (subsingleton_iff K).1 this
      rw [Fintype.sum_subsingleton _ ⊥]
      simp [finrank_zero_of_subsingleton (R := K) (M := V)]
    · have h1 : finrank K V = 1 := (finrank_eq_one_iff_of_ne_zero v hv0).2 hv
      have : IsSimpleOrder (Submodule K V) :=
        (isSimpleModule_iff _ _).1 (isSimpleModule_iff_finrank_eq_one.2 h1)
      rw [Fintype.sum_eq_add ⊥ ⊤ bot_ne_top fun U hU ↦
        ((eq_bot_or_eq_top U).elim hU.1 hU.2).elim]
      simp [h1, sum_range_succ]

/-- `TauCeti.sum_submodule_apply_finrank` for a function `g` with values in a semiring `R`, where
the Gaussian binomial coefficients can be evaluated in `R`:
`∑_W g (dim W) = ∑_{k ≤ n} [n k]_q * g k`. -/
theorem sum_submodule_apply_finrank_eq_sum_mul {K V R : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Semiring R] [Fintype (Submodule K V)] (g : ℕ → R) :
    ∑ W : Submodule K V, g (finrank K W) =
      ∑ k ∈ range (finrank K V + 1), gaussianBinomial (Nat.card K : R) (finrank K V) k * g k := by
  rw [sum_submodule_apply_finrank]
  refine sum_congr rfl fun k _ ↦ ?_
  have h := map_gaussianBinomial (Nat.castRingHom R) (Nat.card K) (finrank K V) k
  simp only [eq_natCast] at h
  rw [nsmul_eq_mul, h]

/-- **The number of subspaces of a given dimension containing a fixed subspace.** The subspaces of
`V` containing `U` of dimension `dim U + k` correspond to the `k`-dimensional subspaces of `V ⧸ U`
(`Submodule.comapMkQRelIso`), so there are `[dim V - dim U, k]_q` of them. -/
theorem card_submodule_le_finrank_eq_gaussianBinomial (U : Submodule K V) (k : ℕ) :
    Nat.card {W : Submodule K V // U ≤ W ∧ finrank K W = finrank K U + k} =
      gaussianBinomial (Fintype.card K) (finrank K V - finrank K U) k := by
  -- `dim (W'.comap U.mkQ) = dim W' + dim U` for every subspace `W'` of `V ⧸ U`
  have hcomap (W' : Submodule K (V ⧸ U)) :
      finrank K (W'.comap U.mkQ) = finrank K W' + finrank K U := by
    rw [LinearMap.finrank_comap_of_surjective U.mkQ_surjective, ker_mkQ]
  let e : {W' : Submodule K (V ⧸ U) // finrank K W' = k} ≃
      {W : Submodule K V // U ≤ W ∧ finrank K W = finrank K U + k} :=
    ((comapMkQRelIso U).toEquiv.subtypeEquiv
      (p := fun W' : Submodule K (V ⧸ U) ↦ finrank K W' = k)
      (q := fun W : Set.Ici U ↦ finrank K W.val = finrank K U + k) fun W' ↦ by
        -- `comapMkQRelIso U W'` is `W'.comap U.mkQ`
        change _ ↔ finrank K (W'.comap U.mkQ) = _
        rw [hcomap]
        omega).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (U ≤ ·) fun W ↦ finrank K W = finrank K U + k)
  have : Finite (V ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  rw [← Nat.card_congr e, card_submodule_finrank_eq_gaussianBinomial,
    ← finrank_quotient_add_finrank U, Nat.add_sub_cancel]

end TauCeti

namespace Submodule

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- **The number of complements of a subspace.** Over a field with `q` elements, a subspace `p`
of a finite-dimensional space `E` has `q ^ (dim p (dim E - dim p))` complements. Over an infinite
field `Nat.card K = 0`, and both sides vanish unless `p` is `⊥` or `⊤`. -/
theorem natCard_isCompl (p : Submodule K E) :
    Nat.card {q : Submodule K E // IsCompl p q} =
      Nat.card K ^ (finrank K p * (finrank K E - finrank K p)) := by
  obtain ⟨q₀, hq₀⟩ := p.exists_isCompl
  set f₀ := p.projectionOnto q₀ hq₀
  have hf₀ (x : p) : f₀ x = x := projectionOnto_apply_left hq₀ x
  -- restriction of maps `E → p` to `p`
  set r : (E →ₗ[K] p) →ₗ[K] p →ₗ[K] p := LinearMap.lcomp K p p.subtype
  have hr : Function.Surjective r := fun g ↦ ⟨g ∘ₗ f₀, by ext x; simp [r, hf₀]⟩
  -- the projections onto `p` form the coset `f₀ + ker r`
  let e : {f : E →ₗ[K] p // ∀ x : p, f x = x} ≃ LinearMap.ker r :=
    { toFun f := ⟨f - f₀, by ext x; simp [r, f.property x, hf₀]⟩
      invFun g := ⟨g + f₀, fun x ↦ by
        have hg : (g : E →ₗ[K] p) x = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp g.property) x
        simp [hg, hf₀]⟩
      left_inv f := by ext; simp
      right_inv g := by ext; simp }
  have hrank := LinearMap.finrank_range_add_finrank_ker r
  rw [LinearMap.range_eq_top.mpr hr, finrank_top, finrank_linearMap, finrank_linearMap] at hrank
  rw [Nat.card_congr (p.isComplEquivProj.trans e), Module.natCard_eq_pow_finrank (K := K),
    Nat.mul_sub, mul_comm (finrank K p) (finrank K E)]
  congr 1
  omega

end Submodule
