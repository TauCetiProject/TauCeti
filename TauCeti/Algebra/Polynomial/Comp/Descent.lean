/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree
public import TauCeti.Algebra.Polynomial.Indecomposable
public import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.Algebra.Ring.GeomSum

/-!
# Descent of polynomial decompositions

When the degree of a polynomial is nonzero in the coefficient field, extending that field
preserves indecomposability. This allows one to test indecomposability over an algebraic
closure, as in the study of the monodromy of a polynomial.

Suppose a monic right component `h` of degree `s` has a highest coefficient outside the base
field, at index `i > 0`. Choose a polynomial `q` over the base field matching `h` above `i`.
For an outer polynomial `g` of degree `r`, the coefficient at `(r - 1) * s + i` in
`g.comp h - C g.leadingCoeff * q ^ r` recovers the leading coefficient of `h - q` up to
the invertible factor `g.leadingCoeff * r`. This contradicts the choice of `i`.

## Main results

* `Polynomial.mem_lifts_of_comp_mem_lifts_left` and
  `Polynomial.mem_lifts_of_comp_mem_lifts_right` descend the two components separately.
* `Polynomial.exists_eq_comp_of_map_eq_comp_map`: over a field, the outer component descends if
  the inner one is a nonconstant polynomial over the base field, monic or not.
* `Polynomial.Indecomposable.map` preserves indecomposability along field embeddings.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, §1.3, Theorem 6, p. 20.
* For a prior formalization of the statement see Bastiaan Braams, lean-POLY, revision
  `41d413c`, `POLY/Composition/Engstrom.lean`. The proof here uses direct coefficient descent.
* For the descent of an outer component over a nonconstant inner one see also Schinzel, §1.4,
  Lemma 2, pp. 25–27, and in the same revision of lean-POLY `POLY/Composition/Descent.lean`, a prior
  formalization for outer components of degree one.
-/

public section

namespace Polynomial

/-- For monic `h` and `q` of degree `s` differing by a polynomial of positive degree `i`,
the coefficient of `g.comp h - C g.leadingCoeff * q ^ g.natDegree` at
`(g.natDegree - 1) * s + i` depends only on the leading terms of `g` and `h - q`. -/
theorem coeff_comp_sub_C_mul_pow_of_isMonicOfDegree {R : Type*} [Ring R] (g : R[X])
    {h q : R[X]} {s : ℕ} (hh : h.IsMonicOfDegree s) (hq : q.IsMonicOfDegree s)
    (he : 0 < (h - q).natDegree) :
    (g.comp h - C g.leadingCoeff * q ^ g.natDegree).coeff
        ((g.natDegree - 1) * s + (h - q).natDegree) =
      g.leadingCoeff * (g.natDegree * (h - q).leadingCoeff) := by
  have hlow : (g.eraseLead.comp h).natDegree ≤ (g.natDegree - 1) * s :=
    natDegree_comp_le.trans (Nat.mul_le_mul g.eraseLead_natDegree_le hh.natDegree_eq.le)
  have hexp : g.comp h = g.eraseLead.comp h + C g.leadingCoeff * h ^ g.natDegree := by
    conv_lhs => rw [← g.eraseLead_add_monomial_natDegree_leadingCoeff]
    rw [add_comp, monomial_comp]
  have hz := coeff_eq_zero_of_natDegree_lt (hlow.trans_lt (Nat.lt_add_of_pos_right he))
  rw [hexp, add_sub_assoc, ← mul_sub, coeff_add, hz, zero_add, coeff_C_mul]
  congr 1
  rw [← TauCeti.sum_range_pow_mul_sub_mul_pow, finsetSum_coeff]
  calc
    _ = ∑ _ ∈ Finset.range g.natDegree, (h - q).leadingCoeff := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ g.natDegree - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      have hd : (h ^ i * (h - q)).natDegree + (q ^ (g.natDegree - 1 - i)).natDegree =
          (g.natDegree - 1) * s + (h - q).natDegree := by
        rw [(hh.monic.pow i).natDegree_mul' (ne_zero_of_natDegree_gt he),
          hh.monic.natDegree_pow, hq.monic.natDegree_pow, hh.natDegree_eq, hq.natDegree_eq,
          Nat.add_right_comm, ← Nat.add_mul, Nat.add_sub_of_le hle]
      rw [← hd, coeff_mul_degree_add_degree, leadingCoeff_monic_mul (hh.monic.pow i),
        (hq.monic.pow _).leadingCoeff, mul_one]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- If a composite and its nonconstant monic right component lift along a ring map, the
outer polynomial lifts as well. -/
theorem mem_lifts_of_comp_mem_lifts_left {R S : Type*} [Ring R] [Ring S] {φ : R →+* S}
    {g h : S[X]} (hc : g.comp h ∈ lifts φ) (hh : h ∈ lifts φ) (hm : h.Monic)
    (hd : h.natDegree ≠ 0) : g ∈ lifts φ := by
  by_contra hg
  obtain ⟨q, hq, hn, -⟩ := exists_leadingCoeff_sub_notMem_range_of_notMem_lifts hg
  have hcomp : q.comp h ∈ lifts φ := by
    obtain ⟨a, rfl⟩ := (mem_lifts _).mp hq
    obtain ⟨b, rfl⟩ := (mem_lifts _).mp hh
    exact (mem_lifts _).mpr ⟨a.comp b, map_comp _ _ _⟩
  have hl : (g - q).comp h ∈ lifts φ := by
    rw [sub_comp, lifts_iff_liftsRing]
    exact (liftsRing φ).sub_mem ((lifts_iff_liftsRing _ _).mp hc)
      ((lifts_iff_liftsRing _ _).mp hcomp)
  apply hn
  rw [← hm.leadingCoeff_comp hd (g - q), ← coeff_natDegree]
  exact (lifts_iff_coeff_lifts _).mp hl _

/-- A monic right component with constant coefficient in the base division ring descends
whenever the composite does and the outer degree is nonzero in the target ring. -/
theorem mem_lifts_of_comp_mem_lifts_right {F K : Type*} [DivisionRing F] [Ring K]
    {φ : F →+* K} {g h : K[X]} (hc : g.comp h ∈ lifts φ)
    (hh : h.Monic) (h0 : h.coeff 0 ∈ Set.range φ) (hg : (g.natDegree : K) ≠ 0) :
    h ∈ lifts φ := by
  by_contra hn
  obtain ⟨q, hq, hbad, hmin⟩ := exists_leadingCoeff_sub_notMem_range_of_notMem_lifts hn
  have he : 0 < (h - q).natDegree := by
    by_contra! hz
    apply hbad
    rw [← coeff_natDegree, Nat.eq_zero_of_le_zero hz, coeff_sub]
    exact φ.range.sub_mem h0 ((lifts_iff_coeff_lifts _).mp hq 0)
  have : Nontrivial K := ⟨_, _, hg⟩
  have hm : h.IsMonicOfDegree h.natDegree := ⟨rfl, hh⟩
  have hlt : (h - q).natDegree < h.natDegree := by
    have hle := hmin _ (X_pow_mem_lifts φ h.natDegree)
    exact (natDegree_lt_iff_degree_lt (ne_zero_of_natDegree_gt he)).mpr
      (hle.trans_lt (hm.degree_sub_lt (isMonicOfDegree_X_pow K _)))
  have hqm : q.IsMonicOfDegree h.natDegree := by
    simpa only [sub_sub_cancel] using hm.sub hlt
  have hlc : g.leadingCoeff ∈ Set.range φ := by
    rw [← hh.leadingCoeff_comp (he.trans hlt).ne' g, ← coeff_natDegree]
    exact (lifts_iff_coeff_lifts _).mp hc _
  have ht := (lifts φ).mul_mem (C'_mem_lifts hlc) ((lifts φ).pow_mem hq g.natDegree)
  have hl := (liftsRing φ).sub_mem ((lifts_iff_liftsRing _ _).mp hc)
    ((lifts_iff_liftsRing _ _).mp ht)
  have hx := (lifts_iff_coeff_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hl)
    ((g.natDegree - 1) * h.natDegree + (h - q).natDegree)
  rw [coeff_comp_sub_C_mul_pow_of_isMonicOfDegree g hm hqm he] at hx
  obtain ⟨a, ha⟩ := hlc
  obtain ⟨b, hb⟩ := hx
  have hne : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun e ↦ hg (by simp [e])
  have hu : a * (g.natDegree : F) ≠ 0 := by
    exact mul_ne_zero (fun e ↦ hne (by rw [← ha, e, map_zero]))
      (fun e ↦ hg (by rw [← map_natCast φ, e, map_zero]))
  have hinv : φ (a * g.natDegree)⁻¹ * (g.leadingCoeff * g.natDegree) = 1 := by
    simpa only [map_mul, map_natCast, ha, map_one] using congrArg φ (inv_mul_cancel₀ hu)
  apply hbad
  refine ⟨(a * g.natDegree)⁻¹ * b, ?_⟩
  rw [map_mul, hb, ← mul_assoc g.leadingCoeff, ← mul_assoc, hinv, one_mul]

variable {F : Type*} [Field F]

/-- **Outer components descend**: let `φ : F → K` be a homomorphism from a field to a nontrivial
commutative ring. If the image over `K` of a polynomial `p` over `F` is `u ∘ q` with `q` nonconstant
over `F`, then `u` has coefficients in `F`, and `p = u ∘ q` over `F`. Unlike in
`Polynomial.mem_lifts_of_comp_mem_lifts_left`, the inner component need not be monic. -/
theorem exists_eq_comp_of_map_eq_comp_map {K : Type*} [CommRing K] [Nontrivial K] {φ : F →+* K}
    {p q : F[X]} {u : K[X]} (hq : q.natDegree ≠ 0) (h : p.map φ = u.comp (q.map φ)) :
    ∃ u' : F[X], u'.map φ = u ∧ p = u'.comp q := by
  -- make `q` monic by a linear map `l`, and move the inverse of `l` into the outer component
  obtain ⟨l, hl, hm, -⟩ := exists_natDegree_eq_one_monic_comp hq
  obtain ⟨k, -, -, hkl⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  have hkl' : (k.map φ).comp (l.map φ) = X := by rw [← map_comp, hkl, map_X]
  have hc : p.map φ = (u.comp (k.map φ)).comp ((l.comp q).map φ) := by
    rw [h, map_comp, comp_assoc, ← comp_assoc (k.map φ), hkl', X_comp]
  obtain ⟨w, hw⟩ := (mem_lifts _).mp <| mem_lifts_of_comp_mem_lifts_left
    ((mem_lifts _).mpr ⟨p, hc⟩) ((mem_lifts _).mpr ⟨_, rfl⟩) (hm.map φ)
    (by rwa [hm.natDegree_map, natDegree_comp, hl, one_mul])
  have hwu : (w.comp l).map φ = u := by rw [map_comp, hw, comp_assoc, hkl', comp_X]
  exact ⟨w.comp l, hwu, map_injective φ φ.injective (by rw [h, map_comp, hwu])⟩

/-- **Absolute indecomposability** (Schinzel, Theorem 6). An indecomposable polynomial
whose degree is nonzero in its field of coefficients stays indecomposable under any field
embedding. -/
theorem Indecomposable.map {K : Type*} [Field K] {f : F[X]} (hf : f.Indecomposable)
    (hdeg : (f.natDegree : F) ≠ 0) (φ : F →+* K) : (f.map φ).Indecomposable := by
  refine indecomposable_iff.mpr ⟨?_, fun g h heq ↦ ?_⟩
  · rw [natDegree_map_eq_of_injective φ.injective]
    exact hf.two_le_natDegree
  by_cases hh : h.natDegree = 0
  · exact Or.inr (by omega)
  obtain ⟨l, hl, hm, hz⟩ := exists_natDegree_eq_one_monic_comp hh
  obtain ⟨k, hk, -, hkl⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  have he : f.map φ = (g.comp k).comp (l.comp h) := by
    rw [comp_assoc, ← comp_assoc k, hkl, X_comp, heq]
  have hc := (mem_lifts _).mpr ⟨f, he⟩
  have hn : ((g.comp k).natDegree : K) ≠ 0 := by
    have hne := (map_ne_zero_iff φ φ.injective).mpr hdeg
    rw [map_natCast, ← natDegree_map_eq_of_injective φ.injective f, he, natDegree_comp,
      Nat.cast_mul] at hne
    exact left_ne_zero_of_mul hne
  have hi := mem_lifts_of_comp_mem_lifts_right hc hm ⟨0, by rw [map_zero, hz]⟩ hn
  have hd : (l.comp h).natDegree ≠ 0 := by simpa [natDegree_comp, hl] using hh
  have ho := mem_lifts_of_comp_mem_lifts_left hc hi hm hd
  obtain ⟨a, ha⟩ := (mem_lifts _).mp ho
  obtain ⟨b, hb⟩ := (mem_lifts _).mp hi
  have hab : f = a.comp b := map_injective φ φ.injective (by rw [map_comp, ha, hb, he])
  have hsmall := hf.natDegree_le_one_or_natDegree_le_one hab
  rw [← natDegree_map_eq_of_injective φ.injective a,
    ← natDegree_map_eq_of_injective φ.injective b, ha, hb] at hsmall
  simpa only [natDegree_comp, hk, hl, mul_one, one_mul] using hsmall

end Polynomial
