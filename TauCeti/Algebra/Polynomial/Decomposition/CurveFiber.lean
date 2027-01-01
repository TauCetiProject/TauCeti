/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Data.Nat.GCD
import TauCeti.RingTheory.Polynomial.Tschirnhaus

/-!
# The fibres of the curve `G(y) = H(x)`

Let `L` be an integral domain and `G ∘ A = H ∘ B` an equation over `L`, with `deg A` and
`deg B` coprime. The map `t ↦ (B(t), A(t))` takes values on the curve `G(y) = H(x)`. This file
describes its fibres with multiplicities, in every characteristic. The values `A(t)` at the roots
`t` of `B - x`, counted with multiplicity, are among the roots of `G - H(x)` if `G` is not constant.
If `deg G = deg B` and `B - x` splits, then they are all the roots.

For a point `(x, y)` with `G(y) = H(x)`, let `r` be the multiplicity of `y` as a root of `G - G(y)`
and `s` that of `x` as a root of `H - H(x)`. For each `t` over this point, let `e_A(t)` and `e_B(t)`
be the multiplicities of `t` as a root of `A - y` and of `B - x`.
We use the relation `r e_A(t) = s e_B(t)`
(`Polynomial.rootMultiplicity_mul_eq_of_comp_eq` from `TauCeti.Algebra.Polynomial.Roots`)
to prove the bound on the number of points in the fibre.
The `e_B(t)` add up to `r` if `deg G = deg B` and `B - x` splits.
If `G` is nonconstant, there are at most `gcd(r, s)` points in the fibre.
Exchanging `(G, A)` and `(H, B)` shows that the `e_A(t)` sum to `s`
if `deg H = deg A` and `A - y` splits.

## Main results

* `Polynomial.map_eval_roots_sub_C_le_roots_of_comp_eq` and
  `Polynomial.map_eval_roots_sub_C_eq_roots_of_comp_eq`: the values of `A` at the roots of `B - x`
  are among the roots of `G - H(x)` for nonconstant `G`. Equality holds if `deg G = deg B` and
  `B - x` splits.
* `Polynomial.sum_rootMultiplicity_eq_of_comp_eq`: the `e_B(t)` over `(x, y)` add up to `r`
  if `deg G = deg B` and `B - x` splits.
* `Polynomial.card_filter_roots_le_gcd_of_comp_eq`: there are at most `gcd(r, s)` points over
  `(x, y)` if `G` is nonconstant.

## Implementation notes

We work over an algebraic closure `K` of the fraction field. For nonconstant `B`, take the
Tschirnhaus transform of the monic normalization of `B(T) - X` by `A(T)`. This resultant in
`K[X][Y]` specializes at `X = x` to the product of `Y - A(t)` over the roots of `B - x` in `K`.
That polynomial has degree `deg B` in `Y` and vanishes at `(B(T), A(T))`. A nonzero
polynomial of smaller degree in `Y` cannot vanish there, because its terms have distinct degrees in
`T`. Thus the transform divides `G(Y) - H(X)`. Neither irreducibility of `G(Y) - H(X)` nor
separability of `B` is used.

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

/-- For nonconstant `B`, the Tschirnhaus transform of the monic normalization of `B - x`
by `A` divides `G - H(x)` whenever the inner degrees are coprime and the composites agree. -/
private theorem tschirnhausPolynomial_sub_C_dvd_of_comp_eq
    {K : Type*} [Field K] {G A H B : K[X]}
    (hcop : A.natDegree.Coprime B.natDegree) (hB : 0 < B.natDegree)
    (hcomp : G.comp A = H.comp B) (x : K) :
    tschirnhausPolynomial (C B.leadingCoeff⁻¹ * (B - C x)) A ∣ G - C (H.eval x) := by
  have hb := inv_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hB))
  let P : K[X][X] := C (C B.leadingCoeff⁻¹) * (B.map C - C X)
  have hP : P.Monic := by
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_map_of_injective C_injective, ← C_mul]
    · simp [leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hB)]
    exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by
      rwa [natDegree_map_eq_of_injective C_injective]))
  let N := tschirnhausPolynomial P (A.map C)
  have hm : N.Monic := monic_tschirnhausPolynomial hP (A.map C)
  have hd : N.natDegree = B.natDegree := by
    rw [natDegree_tschirnhausPolynomial hP, natDegree_C_mul (C_ne_zero.mpr hb),
      natDegree_sub_C, natDegree_map_eq_of_injective C_injective]
  have hC : (compRingHom B).comp C = C := RingHom.ext fun a ↦ by simp
  have hroot : N.eval₂ (compRingHom B) A = 0 := by
    rw [← eval_map, map_tschirnhausPolynomial hP]
    have hr : (P.map (compRingHom B)).IsRoot X := by
      simp [IsRoot, P, Polynomial.map_map, hC, eval_map, eval₂_C_X]
    have ht := isRoot_tschirnhausPolynomial (hP.map (compRingHom B)).ne_zero hr
      ((A.map C).map (compRingHom B))
    simpa [IsRoot, Polynomial.map_map, hC, eval_map, eval₂_C_X] using ht
  have hdvd : N ∣ G.map C - C H := by
    refine (modByMonic_eq_zero_iff_dvd hm).mp
      (eq_zero_of_eval₂_compRingHom_eq_zero hcop ?_ ?_)
    · rw [← hd]
      exact natDegree_modByMonic_lt _ hm (fun h ↦ hB.ne (by rw [← hd, h, natDegree_one]))
    rw [eval₂_modByMonic_eq_self_of_root hroot, eval₂_sub, eval₂_map, hC, eval₂_C]
    simpa only [coe_compRingHom_apply, Polynomial.comp] using sub_eq_zero.mpr hcomp
  have h := Polynomial.map_dvd (evalRingHom x) hdvd
  have he : (evalRingHom x).comp C = RingHom.id K := RingHom.ext fun a ↦ by simp
  rw [map_tschirnhausPolynomial hP] at h
  simpa [P, Polynomial.map_map, he] using h

variable {L : Type*} [CommRing L] [IsDomain L]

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
  let K := AlgebraicClosure (FractionRing L)
  let ι := (algebraMap (FractionRing L) K).comp (algebraMap L (FractionRing L))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing L) K).injective.comp (IsFractionRing.injective L _)
  have h : ((B - C x).map ι).roots.map (A.map ι).eval ≤ ((G - C (H.eval x)).map ι).roots := by
    simp only [Polynomial.map_sub, map_C, ← eval_map_apply ι x (p := H)]
    have hB' : 0 < (B.map ι).natDegree := by rwa [natDegree_map_eq_of_injective hι]
    have hdvd := tschirnhausPolynomial_sub_C_dvd_of_comp_eq (A := A.map ι)
      (G := G.map ι) (H := H.map ι) (by simpa only [natDegree_map_eq_of_injective hι] using hcop)
      hB' (by simp only [← map_comp, hcomp]) (ι x)
    have hG' : G.map ι - C ((H.map ι).eval (ι x)) ≠ 0 :=
      ne_zero_of_natDegree_gt (by rwa [natDegree_sub_C, natDegree_map_eq_of_injective hι])
    have hle := roots.le_of_dvd hG' hdvd
    have hb := inv_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hB'))
    rwa [roots_tschirnhausPolynomial (IsAlgClosed.splits _), roots_C_mul _ hb] at hle
  refine Multiset.le_iff_count.2 fun y ↦ ?_
  rw [← Multiset.count_map_eq_count' ι _ hι, count_roots, eq_rootMultiplicity_map hι,
    ← count_roots, Multiset.map_map]
  refine Multiset.count_le_of_le _ (le_trans ?_ h)
  simpa only [Multiset.map_map, Function.comp_def, eval_map_apply] using
    Multiset.map_le_map (f := (A.map ι).eval) (map_roots_le_of_injective (B - C x) hι)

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

/-- **The multiplicities over a point `(x, y)` add up**: let `G ∘ A = H ∘ B` with `deg A` and
`deg B` coprime and `deg G = deg B`, and let `B - x` split. Then the multiplicities of the roots
`t` of `B - x` with `A(t) = y` add up to the multiplicity of `y` as a root of `G - H(x)`. -/
theorem sum_rootMultiplicity_eq_of_comp_eq [DecidableEq L] {G A H B : L[X]}
    (hcop : A.natDegree.Coprime B.natDegree) (hGB : G.natDegree = B.natDegree)
    (hcomp : G.comp A = H.comp B) {x : L} (hx : (B - C x).Splits) (y : L) :
    ∑ t ∈ (B - C x).roots.toFinset with A.eval t = y, (B - C x).rootMultiplicity t =
      (G - C (H.eval x)).rootMultiplicity y := by
  rw [← count_map_roots_eq_sum_rootMultiplicity _ A.eval,
    map_eval_roots_sub_C_eq_roots_of_comp_eq hcop hGB hcomp hx,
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
    rw [← count_map_roots_eq_sum_rootMultiplicity _ A.eval, hr, ← count_roots]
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
  -- every multiplicity in the sum is a positive multiple of `r / gcd(r, s)`
  have hle (t : L) (ht : t ∈ T) : r / r.gcd s ≤ (B - C x).rootMultiplicity t := by
    obtain ⟨htB, htA⟩ := Finset.mem_filter.1 ht
    have hBt : B.eval t = x := by
      simpa [sub_eq_zero] using isRoot_of_mem_roots (Multiset.mem_toFinset.1 htB)
    have hGt : G.eval y = H.eval x := by rw [← htA, ← eval_comp, hcomp, eval_comp, hBt]
    have hrs := rootMultiplicity_mul_eq_of_comp_eq hcomp t
    rw [hBt, htA, hGt, ← hr, ← hs] at hrs
    exact Nat.le_of_dvd (hpos ht) ((Nat.dvd_mul_left_iff_div_gcd_dvd hr0.ne').mp (Dvd.intro _ hrs))
  refine Nat.le_of_mul_le_mul_right (c := r / r.gcd s) ?_ (Nat.div_gcd_pos_of_pos_left s hr0)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left r s), ← smul_eq_mul]
  exact (Finset.card_nsmul_le_sum _ _ _ hle).trans hsum

end Polynomial
