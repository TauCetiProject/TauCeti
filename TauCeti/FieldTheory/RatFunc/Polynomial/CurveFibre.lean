/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The fibres of the curve `G(y) = H(x)`

Let `L` be a field and `G ∘ A = H ∘ B` an equation between polynomials over `L`, with `deg A` and
`deg B` coprime. The map `t ↦ (B(t), A(t))` parametrizes the curve `G(y) = H(x)`. This file
describes its fibres with multiplicities, in every characteristic. The values `A(t)` at the roots
`t` of `B - x`, counted with multiplicity, are among the roots of `G - H(x)` if `G` is not constant.
If `deg G = deg B` and `B - x` splits, then they are all the roots.

For a point `(x, y)` with `G(y) = H(x)`, let `r` be the multiplicity of `y` as a root of `G - G(y)`
and `s` that of `x` as a root of `H - H(x)`. For each `t` over this point, let `e_A(t)` and `e_B(t)`
be the multiplicities of `t` as a root of `A - y` and of `B - x`. Then `r e_A(t) = s e_B(t)`, the
`e_B(t)` add up to `r` if `deg G = deg B` and `B - x` splits, and there are at most `gcd(r, s)` such
points `t`. Exchanging `(G, A)` and `(H, B)` shows that the `e_A(t)` add up to `s` if
`deg H = deg A` and `A - y` splits.

## Main results

* `Polynomial.map_eval_roots_sub_C_le_roots_of_comp_eq` and
  `Polynomial.map_eval_roots_sub_C_eq_roots_of_comp_eq`: the values of `A` at the roots of `B - x`
  are among the roots of `G - H(x)`, and are all of them if `deg G = deg B` and `B - x` splits.
* `Polynomial.rootMultiplicity_mul_eq_of_comp_eq`: the relation `r e_A(t) = s e_B(t)`.
* `Polynomial.sum_rootMultiplicity_eq_of_comp_eq`: the `e_B(t)` over `(x, y)` add up to `r`.
* `Polynomial.card_filter_roots_le_gcd_of_comp_eq`: there are at most `gcd(r, s)` points over
  `(x, y)`.

## Implementation notes

The product of `Y - A(t)` over the roots `t` of `B - x` is, up to a constant, the resultant of
`B(T) - x` and `Y - A(T)` with respect to `T`, so it is the value at `X = x` of a polynomial in
`L[X][Y]`. That polynomial has degree `deg B` in `Y` and vanishes at `(B(T), A(T))`. A nonzero
polynomial of smaller degree in `Y` cannot vanish there, because its terms have distinct degrees in
`T`. So it divides `G(Y) - H(X)`. Neither the irreducibility of `G(Y) - H(X)` nor the separability
of `B` is used.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4, Lemma 9, pp. 32–33.

The statements on the fibres are adapted from B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), file `POLY/Composition/RittWildFibre.lean`, which assumes
that `L` is algebraically closed and `B' ≠ 0`. The use of the resultant is from there; the
comparison with `G(Y) - H(X)` is different.
-/

public section

open Polynomial
open scoped Finset

namespace Polynomial

/-- Let `P` split over a field, with leading coefficient `a` and roots `θ`, and let `deg Q ≤ n`.
The resultant of `P(T)` and `Y - Q(T)` with respect to `T`, for the formal degrees `deg P` and `n`,
is `a ^ n ∏ (Y - Q(θ))`. -/
private theorem resultant_map_C_X_sub_map_C {K : Type*} [Field K] {P Q : K[X]} (hP : P.Splits)
    {n : ℕ} (hQ : Q.natDegree ≤ n) :
    resultant (P.map C) (C X - Q.map C) P.natDegree n =
      C (P.leadingCoeff ^ n) * (P.roots.map fun θ ↦ X - C (Q.eval θ)).prod := by
  have hd : (C X - Q.map C : K[X][X]).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans <|
      max_le (by rw [natDegree_C]; exact Nat.zero_le n) (natDegree_map_le.trans hQ)
  have h := resultant_eq_prod_eval (P.map C) _ _ hd (hP.map C)
  rw [natDegree_map_eq_of_injective C_injective] at h
  rw [h, leadingCoeff_map_of_injective C_injective, hP.roots_map_of_injective C_injective,
    Multiset.map_map, C_pow]
  congr 3
  funext θ
  simp

variable {L : Type*} [Field L]

/-- The resultant of `B(T) - X` and `Y - A(T)` with respect to `T`, a polynomial in `Y` over
`L[X]`, divided by a constant so that its value at `X = x` is the product of `Y - A(θ)` over the
roots `θ` of `B - x` (`Polynomial.map_fibrePolynomial`). -/
private noncomputable def fibrePolynomial (A B : L[X]) : L[X][X] :=
  C (C (B.leadingCoeff ^ A.natDegree)⁻¹) *
    resultant (B.map (C.comp C) - C (C X)) (C X - A.map (C.comp C)) B.natDegree A.natDegree

/-- At a point `X = s` of an extension over which `B - s` splits, `fibrePolynomial A B` is the
product of `Y - A(θ)` over the roots `θ` of `B - s`. -/
private theorem map_fibrePolynomial {A B : L[X]} (hB : 0 < B.natDegree) {K : Type*} [Field K]
    [Algebra L K] {s : K} (hs : (B.map (algebraMap L K) - C s).Splits) :
    (fibrePolynomial A B).map (aeval s : L[X] →ₐ[L] K).toRingHom =
      (((B.map (algebraMap L K) - C s).roots.map fun θ ↦ aeval θ A).map fun a ↦ X - C a).prod := by
  have hPd : (B.map (algebraMap L K) - C s).natDegree = B.natDegree := by
    rw [natDegree_sub_C, natDegree_map]
  have hPl : (B.map (algebraMap L K) - C s).leadingCoeff = algebraMap L K B.leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_map]
    exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 (by rwa [natDegree_map]))
  have h := resultant_map_C_X_sub_map_C hs (natDegree_map_le (f := algebraMap L K) (p := A))
  rw [hPd, hPl] at h
  simp only [eval_map_algebraMap] at h
  have hφ : (mapRingHom (aeval s : L[X] →ₐ[L] K).toRingHom).comp (C.comp C) =
      (C : K →+* K[X]).comp (algebraMap L K) := RingHom.ext fun a ↦ by simp
  have hf : (B.map (C.comp C) - C (C X) : L[X][X][X]).map
      (mapRingHom (aeval s : L[X] →ₐ[L] K).toRingHom) = (B.map (algebraMap L K) - C s).map C := by
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hφ, map_C,
      map_C, coe_mapRingHom, map_C]
    simp
  have hg : (C X - A.map (C.comp C) : L[X][X][X]).map
      (mapRingHom (aeval s : L[X] →ₐ[L] K).toRingHom) =
        C X - (A.map (algebraMap L K)).map C := by
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hφ, map_C, coe_mapRingHom,
      map_X]
  have hb : (algebraMap L K B.leadingCoeff) ^ A.natDegree ≠ 0 :=
    pow_ne_zero _ ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hB)))
  rw [fibrePolynomial, Polynomial.map_mul, ← coe_mapRingHom, ← resultant_map_map, hf, hg, h,
    coe_mapRingHom, map_C, ← mul_assoc, ← C_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
    map_inv₀, map_pow, inv_mul_cancel₀ hb, C_1, one_mul, Multiset.map_map, Function.comp_def]

/-- If `deg A` and `deg B` are coprime, then `A` satisfies no nontrivial polynomial relation of
degree less than `deg B` with coefficients in `L[B]`: the terms have distinct degrees. -/
private theorem eq_zero_of_eval₂_compRingHom_eq_zero {A B : L[X]}
    (hcop : A.natDegree.Coprime B.natDegree) {D : L[X][X]} (hD : D.natDegree < B.natDegree)
    (h : D.eval₂ (compRingHom B) A = 0) : D = 0 := by
  have hdeg {i : ℕ} (hi : (D.coeff i).comp B * A ^ i ≠ 0) :
      ((D.coeff i).comp B * A ^ i).degree =
        ((D.coeff i).natDegree * B.natDegree + i * A.natDegree : ℕ) := by
    rw [degree_eq_natDegree hi, natDegree_mul (left_ne_zero_of_mul hi) (right_ne_zero_of_mul hi),
      natDegree_comp, natDegree_pow]
  rw [eval₂_eq_sum_range] at h
  simp only [coe_compRingHom_apply] at h
  have hsup := degree_sum_eq_of_disjoint (fun i ↦ (D.coeff i).comp B * A ^ i)
    (Finset.range (D.natDegree + 1)) fun i hi j hj hij heq ↦ hij ?_
  · rw [h, degree_zero, eq_comm, Finset.sup_eq_bot_iff] at hsup
    by_contra hD0
    have hi : D.coeff D.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hD0
    have hiD := hsup _ (Finset.self_mem_range_succ _)
    rw [degree_eq_bot, mul_eq_zero] at hiD
    have hBC (b : L) : B ≠ C b := by
      rintro rfl
      simp at hD
    rcases hiD with h0 | h0
    · rcases comp_eq_zero_iff.1 h0 with h0 | h0
      · exact hi h0
      · exact hBC _ h0.2
    · obtain ⟨rfl, hi0⟩ := pow_eq_zero_iff'.1 h0
      rw [natDegree_zero, Nat.coprime_zero_left] at hcop
      lia
  · obtain ⟨hiD, hi0⟩ := hi
    obtain ⟨hjD, hj0⟩ := hj
    have hiD := Finset.mem_range_succ_iff.1 hiD
    have hjD := Finset.mem_range_succ_iff.1 hjD
    have heq : (D.coeff i).natDegree * B.natDegree + i * A.natDegree =
        (D.coeff j).natDegree * B.natDegree + j * A.natDegree := by
      exact_mod_cast (hdeg hi0).symm.trans (heq.trans (hdeg hj0))
    have hmod : i * A.natDegree ≡ j * A.natDegree [MOD B.natDegree] := by
      simpa [Nat.ModEq] using congrArg (· % B.natDegree) heq
    exact (Nat.ModEq.cancel_right_of_coprime hcop.symm hmod).eq_of_lt_of_lt
      (hiD.trans_lt hD) (hjD.trans_lt hD)

/-- If `G ∘ A = H ∘ B` with `deg A` and `deg B` coprime, then `fibrePolynomial A B` divides
`G(Y) - H(X)`. -/
private theorem fibrePolynomial_dvd {G A H B : L[X]} (hcop : A.natDegree.Coprime B.natDegree)
    (hB : 0 < B.natDegree) (hcomp : G.comp A = H.comp B) :
    fibrePolynomial A B ∣ G.map C - C H := by
  -- the generic point `(w, A(θ))` of the curve, with `w = B(θ)`
  let K := AlgebraicClosure (RatFunc L)
  let θ : K := algebraMap (RatFunc L) K RatFunc.X
  have hθ : Transcendental L θ :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc L) K).injective).2 RatFunc.transcendental_X
  set w := aeval θ B
  set φ : L[X] →+* K := (aeval w : L[X] →ₐ[L] K).toRingHom
  have hφ : φ = (aeval θ : L[X] →ₐ[L] K).toRingHom.comp (compRingHom B) :=
    RingHom.ext fun P ↦ by simp [φ, w, aeval_comp]
  have hφinj : Function.Injective φ := transcendental_iff_injective.1 <|
    hθ.aeval B hB.ne'
      (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hB)))
  have hmap := map_fibrePolynomial (A := A) hB
    (IsAlgClosed.splits (B.map (algebraMap L K) - C w))
  have hmonic : (fibrePolynomial A B).Monic := by
    refine hφinj.monic_map_iff.2 ?_
    rw [hmap]
    exact monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg : (fibrePolynomial A B).natDegree = B.natDegree := by
    rw [← hmonic.natDegree_map φ, hmap, natDegree_multiset_prod_X_sub_C_eq_card,
      Multiset.card_map, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_sub_C,
      natDegree_map]
  have hP0 : B.map (algebraMap L K) - C w ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rwa [natDegree_sub_C, natDegree_map])
  have hroot : (fibrePolynomial A B).eval₂ φ (aeval θ A) = 0 := by
    rw [← eval_map, hmap, eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨aeval θ A, Multiset.mem_map_of_mem _ ?_, ?_⟩)
    · rw [mem_roots hP0, IsRoot, eval_sub, eval_map_algebraMap, eval_C, sub_self]
    · simp
  have hq : (G.map C - C H).eval₂ φ (aeval θ A) = 0 := by
    have hC : φ.comp C = algebraMap L K := RingHom.ext fun a ↦ by simp [φ]
    have hH : φ H = aeval θ (H.comp B) := by simp [hφ]
    rw [eval₂_sub, eval₂_map, eval₂_C, hC, hH, ← aeval_def, ← aeval_comp, hcomp, sub_self]
  refine (modByMonic_eq_zero_iff_dvd hmonic).1
    (eq_zero_of_eval₂_compRingHom_eq_zero hcop ?_ (transcendental_iff_injective.1 hθ ?_))
  · rw [← hdeg]
    exact natDegree_modByMonic_lt _ hmonic fun h1 ↦ by
      rw [h1, natDegree_one] at hdeg
      exact hB.ne hdeg
  · rw [map_zero]
    refine (hom_eval₂ _ _ (aeval θ : L[X] →ₐ[L] K).toRingHom _).trans ?_
    rw [← hφ]
    exact (eval₂_modByMonic_eq_self_of_root hroot).trans hq

/-- **The fibres of `G(y) = H(x)`**, one inclusion: let `G ∘ A = H ∘ B` with `deg A` and `deg B`
coprime and `G` not constant. Then the values of `A` at the roots of `B - x`, counted with
multiplicity, are among the roots of `G - H(x)`. -/
theorem map_eval_roots_sub_C_le_roots_of_comp_eq {G A H B : L[X]}
    (hcop : A.natDegree.Coprime B.natDegree) (hG : 0 < G.natDegree)
    (hcomp : G.comp A = H.comp B) (x : L) :
    (B - C x).roots.map A.eval ≤ (G - C (H.eval x)).roots := by
  classical
  rcases Nat.eq_zero_or_pos B.natDegree with hB | hB
  · obtain ⟨b, rfl⟩ := natDegree_eq_zero.1 hB
    rw [← C_sub, roots_C, Multiset.map_zero]
    exact Multiset.zero_le _
  -- the inclusion holds over an algebraic closure `K` of `L`
  let K := AlgebraicClosure L
  set ι := algebraMap L K
  have hι : Function.Injective ι := ι.injective
  have hBx : (B - C x).map ι = B.map ι - C (ι x) := by rw [Polynomial.map_sub, map_C]
  have hGx : (G - C (H.eval x)).map ι ≠ 0 :=
    (Polynomial.map_ne_zero_iff hι).2 (ne_zero_of_natDegree_gt (by rwa [natDegree_sub_C]))
  have h := Polynomial.map_dvd (aeval (ι x) : L[X] →ₐ[L] K).toRingHom
    (fibrePolynomial_dvd hcop hB hcomp)
  have hq : (G.map C - C H).map (aeval (ι x) : L[X] →ₐ[L] K).toRingHom =
      (G - C (H.eval x)).map ι := by
    have hφ : (aeval (ι x) : L[X] →ₐ[L] K).toRingHom.comp C = ι := RingHom.ext fun a ↦ by simp [ι]
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_map, hφ, map_C, map_C]
    simp [ι, aeval_algebraMap_apply]
  rw [map_fibrePolynomial hB (IsAlgClosed.splits _), hq,
    Multiset.prod_X_sub_C_dvd_iff_le_roots hGx, ← hBx] at h
  -- compare the numbers of times that `y` occurs
  refine Multiset.le_iff_count.2 fun y ↦ ?_
  rw [← Multiset.count_map_eq_count' ι _ hι, count_roots, eq_rootMultiplicity_map hι,
    ← count_roots, Multiset.map_map]
  refine Multiset.count_le_of_le _ (le_trans ?_ h)
  have hle := Multiset.map_le_map (f := fun θ ↦ aeval θ A) (map_roots_le_of_injective (B - C x) hι)
  rw [Multiset.map_map] at hle
  simpa only [Function.comp_def, ι, aeval_algebraMap_apply, coe_aeval_eq_eval] using hle

/-- **The fibres of `G(y) = H(x)`** (Schinzel, §1.4, Lemma 9): let `G ∘ A = H ∘ B` with `deg A` and
`deg B` coprime and `deg G = deg B`. If `B - x` splits, then the values of `A` at its roots, counted
with multiplicity, are the roots of `G - H(x)`, counted with multiplicity. -/
theorem map_eval_roots_sub_C_eq_roots_of_comp_eq {G A H B : L[X]}
    (hcop : A.natDegree.Coprime B.natDegree) (hGB : G.natDegree = B.natDegree)
    (hcomp : G.comp A = H.comp B) {x : L} (hx : (B - C x).Splits) :
    (B - C x).roots.map A.eval = (G - C (H.eval x)).roots := by
  rcases Nat.eq_zero_or_pos B.natDegree with hB | hB
  · obtain ⟨b, rfl⟩ := natDegree_eq_zero.1 hB
    obtain ⟨g, rfl⟩ := natDegree_eq_zero.1 (hGB.trans hB)
    simp only [← C_sub, roots_C, Multiset.map_zero]
  refine Multiset.eq_of_le_of_card_le
    (map_eval_roots_sub_C_le_roots_of_comp_eq hcop (hGB ▸ hB) hcomp x) ?_
  rw [Multiset.card_map, ← hx.natDegree_eq_card_roots, natDegree_sub_C, ← hGB]
  exact (card_roots' _).trans_eq natDegree_sub_C

/-- Multiplicities multiply under composition: the multiplicity of `t` as a root of
`G ∘ A - G(A(t))` is that of `A(t)` as a root of `G - G(A(t))` times that of `t` as a root of
`A - A(t)`. -/
private theorem rootMultiplicity_comp_sub_C (G A : L[X]) (t : L) :
    (G.comp A - C (G.eval (A.eval t))).rootMultiplicity t =
      (G - C (G.eval (A.eval t))).rootMultiplicity (A.eval t) *
        (A - C (A.eval t)).rootMultiplicity t := by
  set c := G.eval (A.eval t)
  have hcomp : G.comp A - C c = (G - C c).comp A := by rw [sub_comp, C_comp]
  by_cases hG : G - C c = 0
  · rw [hcomp, hG, zero_comp, rootMultiplicity_zero, rootMultiplicity_zero, zero_mul]
  by_cases hA : A - C (A.eval t) = 0
  · rw [hA, rootMultiplicity_zero, mul_zero, hcomp, sub_eq_zero.1 hA, comp_C,
      show (G - C c).eval (A.eval t) = 0 by simp [c], C_0, rootMultiplicity_zero]
  obtain ⟨g, hg, hgy⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hG (A.eval t)
  obtain ⟨h, hh, hht⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hA t
  set r := (G - C c).rootMultiplicity (A.eval t)
  set k := (A - C (A.eval t)).rootMultiplicity t
  have hu : (h ^ r * g.comp A).eval t ≠ 0 := by
    rw [eval_mul, eval_pow, eval_comp]
    exact mul_ne_zero (pow_ne_zero _ fun h0 ↦ hht (dvd_iff_isRoot.2 h0))
      fun h0 ↦ hgy (dvd_iff_isRoot.2 h0)
  have hfac : G.comp A - C c = (h ^ r * g.comp A) * (X - C t) ^ (r * k) := by
    rw [hcomp, hg, mul_comp, pow_comp, sub_comp, X_comp, C_comp, hh, mul_pow, ← pow_mul,
      mul_comm k r]
    ring
  rw [hfac, rootMultiplicity_mul_X_sub_C_pow fun h0 ↦ hu (by rw [h0, eval_zero]),
    rootMultiplicity_eq_zero hu, zero_add]

/-- **Multiplicities over a point of `G(y) = H(x)`**: if `G ∘ A = H ∘ B`, then for every `t` the
multiplicity of `A(t)` as a root of `G - G(A(t))` times that of `t` as a root of `A - A(t)` equals
the multiplicity of `B(t)` as a root of `H - H(B(t))` times that of `t` as a root of
`B - B(t)`. -/
theorem rootMultiplicity_mul_eq_of_comp_eq {G A H B : L[X]} (hcomp : G.comp A = H.comp B) (t : L) :
    (G - C (G.eval (A.eval t))).rootMultiplicity (A.eval t) *
        (A - C (A.eval t)).rootMultiplicity t =
      (H - C (H.eval (B.eval t))).rootMultiplicity (B.eval t) *
        (B - C (B.eval t)).rootMultiplicity t := by
  rw [← rootMultiplicity_comp_sub_C, ← rootMultiplicity_comp_sub_C, hcomp, ← eval_comp,
    ← eval_comp, hcomp]

/-- The number of times that `y` occurs among the values of `A` at the roots of `P`. -/
private theorem count_map_eval_roots [DecidableEq L] (P A : L[X]) (y : L) :
    (P.roots.map A.eval).count y =
      ∑ t ∈ P.roots.toFinset with A.eval t = y, P.rootMultiplicity t := by
  rw [Multiset.count_map, ← Multiset.toFinset_sum_count_eq, Multiset.toFinset_filter]
  refine Finset.sum_congr (by simp only [eq_comm]) fun t ht ↦ ?_
  rw [Multiset.count_filter_of_pos (p := fun a ↦ y = A.eval a) (Finset.mem_filter.1 ht).2.symm,
    count_roots]

/-- **The multiplicities over a point `(x, y)` add up**: let `G ∘ A = H ∘ B` with `deg A` and
`deg B` coprime and `deg G = deg B`, and let `B - x` split. Then the multiplicities of the roots
`t` of `B - x` with `A(t) = y` add up to the multiplicity of `y` as a root of `G - H(x)`. -/
theorem sum_rootMultiplicity_eq_of_comp_eq [DecidableEq L] {G A H B : L[X]}
    (hcop : A.natDegree.Coprime B.natDegree) (hGB : G.natDegree = B.natDegree)
    (hcomp : G.comp A = H.comp B) {x : L} (hx : (B - C x).Splits) (y : L) :
    ∑ t ∈ (B - C x).roots.toFinset with A.eval t = y, (B - C x).rootMultiplicity t =
      (G - C (H.eval x)).rootMultiplicity y := by
  rw [← count_map_eval_roots, map_eval_roots_sub_C_eq_roots_of_comp_eq hcop hGB hcomp hx,
    count_roots]

/-- **The number of points over a point `(x, y)`**: let `G ∘ A = H ∘ B` with `deg A` and `deg B`
coprime and `G` not constant. Then at most `gcd(r, s)` roots `t` of `B - x` satisfy `A(t) = y`,
where `r` is the multiplicity of `y` as a root of `G - H(x)` and `s` that of `x` as a root of
`H - H(x)`. -/
theorem card_filter_roots_le_gcd_of_comp_eq [DecidableEq L] {G A H B : L[X]}
    (hcop : A.natDegree.Coprime B.natDegree) (hG : 0 < G.natDegree)
    (hcomp : G.comp A = H.comp B) (x y : L) :
    #{t ∈ (B - C x).roots.toFinset | A.eval t = y} ≤
      ((G - C (H.eval x)).rootMultiplicity y).gcd ((H - C (H.eval x)).rootMultiplicity x) := by
  set r := (G - C (H.eval x)).rootMultiplicity y with hr
  set s := (H - C (H.eval x)).rootMultiplicity x with hs
  have hsum : ∑ t ∈ (B - C x).roots.toFinset with A.eval t = y,
      (B - C x).rootMultiplicity t ≤ r := by
    rw [← count_map_eval_roots, hr, ← count_roots]
    exact Multiset.count_le_of_le y (map_eval_roots_sub_C_le_roots_of_comp_eq hcop hG hcomp x)
  set T := {t ∈ (B - C x).roots.toFinset | A.eval t = y}
  rcases T.eq_empty_or_nonempty with h0 | ⟨t₀, ht₀⟩
  · rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  have hpos {t : L} (ht : t ∈ T) : 0 < (B - C x).rootMultiplicity t := by
    rw [← count_roots]
    exact Multiset.count_pos.2 (Multiset.mem_toFinset.1 (Finset.mem_filter.1 ht).1)
  have hr0 : 0 < r := (hpos ht₀).trans_le <| (Finset.single_le_sum
    (f := fun t ↦ (B - C x).rootMultiplicity t) (fun _ _ ↦ Nat.zero_le _) ht₀).trans hsum
  have hg : 0 < r.gcd s := Nat.gcd_pos_of_pos_left _ hr0
  -- every multiplicity in the sum is a positive multiple of `r / gcd(r, s)`
  have hle (t : L) (ht : t ∈ T) : r / r.gcd s ≤ (B - C x).rootMultiplicity t := by
    obtain ⟨htB, htA⟩ := Finset.mem_filter.1 ht
    have hBt : B.eval t = x := by
      simpa [sub_eq_zero] using isRoot_of_mem_roots (Multiset.mem_toFinset.1 htB)
    have hGt : G.eval y = H.eval x := by rw [← htA, ← eval_comp, hcomp, eval_comp, hBt]
    have hrs := rootMultiplicity_mul_eq_of_comp_eq hcomp t
    rw [hBt, htA, hGt, ← hr, ← hs] at hrs
    exact Nat.le_of_dvd (hpos ht) ((Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left r s) hg).2
      (Nat.dvd_gcd_mul_iff_dvd_mul.2 (Dvd.intro _ hrs)))
  refine Nat.le_of_mul_le_mul_right (c := r / r.gcd s) ?_ (Nat.div_gcd_pos_of_pos_left s hr0)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left r s), ← smul_eq_mul]
  exact (Finset.card_nsmul_le_sum _ _ _ hle).trans hsum

end Polynomial
