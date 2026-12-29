/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.ChowRing.Basic

import TauCeti.Order.Chain

/-!
# The top degree of the Chow ring of a matroid

Let `M` be a matroid with finitely many flats and `R` a commutative ring. This file shows that each
graded piece of the Chow ring `A(M)` (`Matroid.ChowRing M R`) is spanned by products of a flag
monomial and a power of `α`: the degree-`d` piece is spanned by the classes
`x_{F₁} ⋯ x_{F_k} α ^ (d - k)` for the chains `F₁ < ⋯ < F_k` of flats with `k ≤ d`.

The point is that the span of these classes is stable under multiplication by every generator
`x_G`. If `G` is not in the chain, then `x_G` either extends the chain or kills its monomial. If `G`
is in the chain, pick an element `i ∈ G` lying in no flat of the chain below `G`, and write `α` as
the sum of the classes `x_F` of the flats `F` containing `i`. In the product of `α` with the chain
monomial, every flat `F ≠ G` with a nonzero contribution either lies outside the chain or lies in it
strictly above `G`. This expresses `x_G` times the chain monomial through `α` times the same
monomial, chain monomials with a flat inserted, and products with flats of the chain closer to its
top, which are handled by descending induction on `G`.

In a matroid of rank at most `r + 1`, Adiprasito–Huh–Katz Proposition 5.8
(`Matroid.ChowRing.prod_x_mul_alpha_pow_eq_alpha_pow` and
`Matroid.ChowRing.prod_x_mul_alpha_pow_eq_zero`) evaluates each of these spanning classes in degree
`r` as `α ^ r` or `0`. Hence the degree-`r` piece of `A(M)` is spanned by `α ^ r`, and the pieces
of degree at least the rank of `M` vanish, apart from degree zero. In particular, for a loopless
matroid of rank `r + 1`, a linear map on the degree-`r` piece is determined by its value at
`α ^ r`, so there is at most one degree map sending `α ^ r` to `1`. Its existence, which amounts to
`α ^ r` having infinite order in the integral Chow ring, is not proved here.

## Main results

* `Matroid.ChowRing.chowGrading_eq_span_prod_x_mul_alpha_pow`: each graded piece of `A(M)` is
  spanned by flag monomials times powers of `α`.
* `Matroid.ChowRing.chowGrading_eq_span_alpha_pow`: in a matroid of rank at most `r + 1`, the
  degree-`r` piece of `A(M)` is spanned by `α ^ r`.
* `Matroid.ChowRing.chowGrading_eq_bot`: the pieces of positive degree at least the rank of `M`
  vanish.

## References

* K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
  188 (2018), 381–452, §5 (Propositions 5.5 and 5.8: generation of the top degree by flag
  monomials, and flag monomials times powers of `α`).
-/

public section

open MvPolynomial Finset

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Matroid.ChowRing

variable {α : Type*} {M : Matroid α} {R : Type*} [CommRing R]

/-- The products `x_C α ^ (d - |C|)` of the monomial of a chain `C` of at most `d` flats and a power
of `α`, which span the degree-`d` piece of the Chow ring. -/
private def flagMonomials (d : ℕ) : Set (M.ChowRing R) :=
  {a | ∃ C : Finset M.Flat, IsChain (· ≤ ·) (C : Set M.Flat) ∧ #C ≤ d ∧
    a = (∏ F ∈ C, x F) * alpha ^ (d - #C)}

open scoped Classical in
/-- Multiplying the monomial of a chain `C` by `x_G` for a flat `G` outside `C` either gives `0`,
when `G` is incomparable with some flat of `C`, or the monomial of the chain `C ∪ {G}`. -/
private theorem prod_x_mul_x_eq_zero_or {C : Finset M.Flat} (hC : IsChain (· ≤ ·) (C : Set M.Flat))
    {G : M.Flat} (hG : G ∉ C) :
    (∏ F ∈ C, x F) * x G = (0 : M.ChowRing R) ∨
      IsChain (· ≤ ·) ((insert G C : Finset M.Flat) : Set M.Flat) ∧
        (∏ F ∈ C, x F) * x G = ∏ F ∈ insert G C, (x F : M.ChowRing R) := by
  by_cases h : ∀ H ∈ C, H ≤ G ∨ G ≤ H
  · refine .inr ⟨?_, by rw [prod_insert hG, mul_comm]⟩
    rw [coe_insert]
    exact hC.insert fun H hH _ ↦ (h H hH).symm
  · push Not at h
    obtain ⟨H, hH, hHG, hGH⟩ := h
    rw [← mul_prod_erase C _ hH, mul_right_comm, x_mul_x_eq_zero_of_not_le_of_not_le hHG hGH,
      zero_mul]
    exact .inl rfl

/-- For a chain `C` of at most `d` flats and a flat `G` outside `C`, the product of `x_G` with
`x_C α ^ (d - |C|)` lies in the span of the degree-`(d + 1)` flag monomials. -/
private theorem prod_x_mul_x_mul_alpha_pow_mem_of_notMem {d : ℕ} {C : Finset M.Flat}
    (hC : IsChain (· ≤ ·) (C : Set M.Flat)) (hd : #C ≤ d) {G : M.Flat} (hG : G ∉ C) :
    (∏ F ∈ C, x F) * x G * alpha ^ (d - #C) ∈
      Submodule.span R (flagMonomials (M := M) (R := R) (d + 1)) := by
  classical
  rcases prod_x_mul_x_eq_zero_or (R := R) hC hG with h | ⟨hC', h⟩
  · rw [h, zero_mul]
    exact zero_mem _
  · refine Submodule.subset_span ⟨_, hC', ?_, ?_⟩
    · rw [card_insert_of_notMem hG]
      omega
    · rw [h, card_insert_of_notMem hG, show d + 1 - (#C + 1) = d - #C by omega]

/-- For a chain `C` and a flat `G ≠ ⊥`, some nonloop of `G` lies in no flat of `C` strictly below
`G`. -/
private theorem exists_isNonloop_forall_notMem {C : Finset M.Flat}
    (hC : IsChain (· ≤ ·) (C : Set M.Flat)) {G : M.Flat} (hG : G ≠ ⊥) :
    ∃ i ∈ G, M.IsNonloop i ∧ ∀ F ∈ C, F < G → i ∉ F := by
  -- Take an element of `G` outside the largest flat of `C` below `G`, or outside the flat of loops.
  have hS : IsChain (· ≤ ·) (insert ⊥ {F ∈ (C : Set M.Flat) | F < G}) :=
    (hC.mono (Set.sep_subset _ _)).insert fun _ _ _ ↦ .inl bot_le
  obtain ⟨g, hgS, hg⟩ := hS.exists_isGreatest ((C.finite_toSet.sep _).insert ⊥)
    (Set.insert_nonempty _ _)
  have hgG : g < G := by
    rcases hgS with rfl | ⟨-, hgG⟩
    exacts [bot_lt_iff_ne_bot.2 hG, hgG]
  obtain ⟨i, hiG, hig⟩ := exists_mem_notMem_of_lt hgG
  refine ⟨i, hiG, isNonloop_of_not_isLoop (G.coe_subset_ground hiG) fun hi ↦ ?_,
    fun F hF hFG hiF ↦ hig (hg (Set.mem_insert_of_mem _ ⟨hF, hFG⟩) hiF)⟩
  exact hig (hg (Set.mem_insert _ _) (Flat.mem_bot.2 hi))

/-- For a chain `C` of at most `d` flats and a flat `G` of `C`, the product of `x_G` with
`x_C α ^ (d - |C|)` lies in the span of the degree-`(d + 1)` flag monomials. -/
private theorem prod_x_mul_x_mul_alpha_pow_mem_of_mem [Finite M.Flat] {d : ℕ}
    {C : Finset M.Flat} (hC : IsChain (· ≤ ·) (C : Set M.Flat)) (hd : #C ≤ d) {G : M.Flat}
    (hG : G ∈ C) :
    (∏ F ∈ C, x F) * x G * alpha ^ (d - #C) ∈
      Submodule.span R (flagMonomials (M := M) (R := R) (d + 1)) := by
  -- Descending induction on `G`, through the linear relation at an element of `G` lying in no flat
  -- of `C` below `G`.
  induction G using WellFoundedGT.induction with
  | _ G ih =>
  by_cases hbot : G = ⊥
  · rw [hbot, x_bot, mul_zero, zero_mul]
    exact zero_mem _
  obtain ⟨i, hiG, hi, hiC⟩ := exists_isNonloop_forall_notMem hC hbot
  -- Split `α = ∑_{i ∈ F} x_F` as `x_G` plus the sum over the flats `F ≠ G` containing `i`.
  have hα : (alpha : M.ChowRing R) = x G + ∑ᶠ F ∈ {F : M.Flat | i ∈ F ∧ F ≠ G}, x F := by
    rw [alpha_eq_finsum hi, ← finsum_mem_insert _ (by simp) (Set.toFinite _)]
    congr 1
    ext F
    by_cases hF : F = G <;> simp [hF, hiG]
  have heq : (∏ F ∈ C, x F) * x G * alpha ^ (d - #C) =
      (∏ F ∈ C, (x F : M.ChowRing R)) * alpha ^ (d + 1 - #C) -
      ∑ᶠ F ∈ {F : M.Flat | i ∈ F ∧ F ≠ G}, (∏ F ∈ C, x F) * x F * alpha ^ (d - #C) := by
    rw [eq_sub_iff_add_eq, show d + 1 - #C = d - #C + 1 by omega, pow_succ', hα,
      ← finsum_mem_mul' _ _ (Set.toFinite _), ← mul_finsum_mem' _ _ (Set.toFinite _)]
    ring
  rw [heq]
  refine sub_mem (Submodule.subset_span ⟨C, hC, by omega, rfl⟩) <|
    finsum_mem_induction (· ∈ Submodule.span R _) (zero_mem _) (fun _ _ ↦ add_mem)
      fun F ⟨hiF, hFG⟩ ↦ ?_
  by_cases hFC : F ∈ C
  · -- A flat of `C` containing `i` lies above `G`, as `i` is in no flat of `C` below `G`.
    refine ih F ((hC.total hG hFC).elim (fun h ↦ h.lt_of_ne' hFG) fun h ↦ ?_) hFC
    exact absurd hiF (hiC F hFC (h.lt_of_ne hFG))
  · exact prod_x_mul_x_mul_alpha_pow_mem_of_notMem hC hd hFC

/-- The span of the degree-`d` flag monomials is mapped into the span of the degree-`(d + 1)` flag
monomials by multiplication by any generator `x_G`. -/
private theorem x_mul_mem_span [Finite M.Flat] {d : ℕ} (G : M.Flat) {z : M.ChowRing R}
    (hz : z ∈ Submodule.span R (flagMonomials (M := M) (R := R) d)) :
    x G * z ∈ Submodule.span R (flagMonomials (M := M) (R := R) (d + 1)) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨C, hC, hd, rfl⟩ := hz
    rw [mul_left_comm, ← mul_assoc]
    by_cases hG : G ∈ C
    · exact prod_x_mul_x_mul_alpha_pow_mem_of_mem hC hd hG
    · exact prod_x_mul_x_mul_alpha_pow_mem_of_notMem hC hd hG
  | zero => simp
  | add a b _ _ ha hb =>
    rw [mul_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ha

/-- Multiplication by `x_G ^ n` maps the span of the degree-`d` flag monomials into the span of
the degree-`(d + n)` flag monomials. -/
private theorem x_pow_mul_mem_span [Finite M.Flat] (G : M.Flat) (n : ℕ) {d : ℕ}
    {z : M.ChowRing R} (hz : z ∈ Submodule.span R (flagMonomials (M := M) (R := R) d)) :
    x G ^ n * z ∈ Submodule.span R (flagMonomials (M := M) (R := R) (d + n)) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact x_mul_mem_span G ih

/-- Multiplication by the class of a monomial of degree `n` maps the span of the degree-`d` flag
monomials into the span of the degree-`(d + n)` flag monomials. -/
private theorem mk_monomial_mul_mem_span [Finite M.Flat]
    (v : {F : M.Flat // F ≠ ⊥ ∧ F ≠ ⊤} →₀ ℕ) {d : ℕ} {z : M.ChowRing R}
    (hz : z ∈ Submodule.span R (flagMonomials (M := M) (R := R) d)) :
    Ideal.Quotient.mk (M.chowIdeal R).toIdeal (monomial v 1) * z ∈
      Submodule.span R (flagMonomials (M := M) (R := R) (d + v.degree)) := by
  induction v using Finsupp.induction generalizing d z with
  | zero => simpa using hz
  | single_add F n v _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, mk_X, mul_assoc, map_add, Finsupp.degree_single,
      add_comm n, ← add_assoc]
    exact x_pow_mul_mem_span _ n (ih hz)

/-- Each graded piece of the Chow ring is contained in the span of the flag monomials of its
degree. -/
private theorem chowGrading_le_span [Finite M.Flat] (d : ℕ) :
    M.chowGrading R d ≤ Submodule.span R (flagMonomials (M := M) (R := R) d) := by
  intro a ha
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).1 ha
  have h1 : (1 : M.ChowRing R) ∈ Submodule.span R (flagMonomials (M := M) (R := R) 0) :=
    Submodule.subset_span ⟨∅, by simp, by simp, by simp⟩
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun v hv ↦ ?_
  have hv : v.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.1 hv)
  rw [← mul_one (p.coeff v), ← smul_eq_mul, ← smul_monomial, ← Ideal.Quotient.mkₐ_eq_mk R,
    map_smul, Ideal.Quotient.mkₐ_eq_mk]
  refine Submodule.smul_mem _ _ ?_
  simpa [hv] using mk_monomial_mul_mem_span v h1

/-- The flag monomials of degree `d` lie in the degree-`d` piece of the Chow ring. -/
private theorem span_flagMonomials_le (d : ℕ) :
    Submodule.span R (flagMonomials (M := M) (R := R) d) ≤ M.chowGrading R d := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨C, -, hd, rfl⟩
  have h := SetLike.mul_mem_graded
    (SetLike.prod_mem_graded (M.chowGrading R) (fun _ ↦ 1) x (F := C) fun F _ ↦ x_mem_chowGrading F)
    (SetLike.pow_mem_graded (d - #C) alpha_mem_chowGrading)
  rwa [sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, Nat.add_sub_cancel' hd] at h

/-- **Flag monomials and powers of `α` span the Chow ring.** In a matroid with finitely many flats,
the degree-`d` piece of the Chow ring is spanned by the products `x_{F₁} ⋯ x_{F_k} α ^ (d - k)` for
the chains `F₁ < ⋯ < F_k` of flats with `k ≤ d`. -/
theorem chowGrading_eq_span_prod_x_mul_alpha_pow [Finite M.Flat] (d : ℕ) :
    M.chowGrading R d = Submodule.span R {a | ∃ C : Finset M.Flat,
      IsChain (· ≤ ·) (C : Set M.Flat) ∧ #C ≤ d ∧ a = (∏ F ∈ C, x F) * alpha ^ (d - #C)} :=
  le_antisymm (chowGrading_le_span d) (span_flagMonomials_le d)

/-- In a matroid of rank at most `d + 1`, the product of the monomial of a chain `C` of at most `d`
flats and `α ^ (d - |C|)` is a multiple of `α ^ d`: it is `α ^ d` or `0` by AHK Proposition 5.8. -/
private theorem prod_x_mul_alpha_pow_mem_span_alpha_pow [Finite M.Flat] {d : ℕ}
    (hr : M.eRank ≤ d + 1) {C : Finset M.Flat} (hC : IsChain (· ≤ ·) (C : Set M.Flat))
    (hd : #C ≤ d) : (∏ F ∈ C, x F) * alpha ^ (d - #C) ∈ R ∙ (alpha ^ d : M.ChowRing R) := by
  obtain ⟨f, hf⟩ := hC.exists_orderEmbedding_fin_map_eq
  have hprod : ∏ m, x (f m) = ∏ F ∈ C, (x F : M.ChowRing R) := by
    conv_rhs => rw [← hf]
    rw [prod_map, RelEmbedding.coe_toEmbedding]
  rw [← hprod]
  by_cases h : ∀ m, M.eRk (f m) = m + 1
  · rw [prod_x_mul_alpha_pow_eq_alpha_pow hr f.monotone h hd]
    exact Submodule.mem_span_singleton_self _
  · push Not at h
    rw [prod_x_mul_alpha_pow_eq_zero hr f.strictMono h]
    exact zero_mem _

/-- **The top degree of the Chow ring is spanned by `α ^ r`** (AHK, Propositions 5.5 and 5.8). In
a matroid with finitely many flats and rank at most `r + 1`, the degree-`r` piece of the Chow ring
is spanned by `α ^ r`. In particular a linear map on it is determined by its value at `α ^ r`. -/
theorem chowGrading_eq_span_alpha_pow [Finite M.Flat] {r : ℕ} (hr : M.eRank ≤ r + 1) :
    M.chowGrading R r = R ∙ (alpha ^ r : M.ChowRing R) := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · rw [chowGrading_eq_span_prod_x_mul_alpha_pow, Submodule.span_le]
    rintro _ ⟨C, hC, hd, rfl⟩
    exact prod_x_mul_alpha_pow_mem_span_alpha_pow hr hC hd
  · simpa using SetLike.pow_mem_graded r (alpha_mem_chowGrading (M := M) (R := R))

/-- **Vanishing above the top degree.** In a matroid with finitely many flats, the pieces of the
Chow ring of positive degree at least the rank of the matroid vanish. -/
theorem chowGrading_eq_bot [Finite M.Flat] {d : ℕ} (hd : d ≠ 0) (h : M.eRank ≤ d) :
    M.chowGrading R d = ⊥ := by
  rw [chowGrading_eq_span_alpha_pow (h.trans le_self_add), alpha_pow_eq_zero hd h,
    Submodule.span_singleton_eq_bot.2 rfl]

end Matroid.ChowRing
