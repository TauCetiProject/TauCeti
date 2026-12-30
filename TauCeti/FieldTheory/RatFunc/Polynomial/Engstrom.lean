/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Polynomial.Luroth
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.FieldTheory.Relrank
import TauCeti.Algebra.Polynomial.Decomposition.Basic

/-!
# Engstrom's theorem

Let `F` be a field and let `G`, `H` be polynomials over `F`. If the fields `F(G)` and `F(H)` have
in common a polynomial whose degree is nonzero in `F`, then `F(G) ∩ F(H) = F(A)` and
`F(G, H) = F(B)` for polynomials `A` and `B` of degrees `lcm(deg G, deg H)` and
`gcd(deg G, deg H)`. Polynomials are viewed in `F(X)` through `algebraMap F[X] (RatFunc F)`.

The hypothesis on the degree cannot be dropped. Over the field with two elements let `G = X ^ 2` and
`H = X ^ 2 + X`. Then `G ^ 2 + G = H ^ 2` has degree `4`, while `H - G = X`, so that
`F(G, H) = F(X)`, although `gcd(2, 2) = 2`.

## Main results

* `TauCeti.RatFunc.engstrom`: Engstrom's theorem.
* `TauCeti.RatFunc.relfinrank_inf_eq_relfinrank_adjoin_pair`: under the same hypothesis,
  `[F(G) : F(G) ∩ F(H)] = [F(G, H) : F(H)]`.
* `Polynomial.exists_eq_comp_of_comp_eq_comp_of_natDegree_dvd`: if `U ∘ G = V ∘ H` has degree
  nonzero in `F` and `deg G ∣ deg H`, then `H = W ∘ G`.

## Implementation notes

By Lüroth's theorem for polynomials the intersection is `F(Q)` for a polynomial `Q = U ∘ G = V ∘ H`,
whose degree is a multiple `L r` of `L = lcm(deg G, deg H)`, with `r ≠ 0` in `F`; one may take `Q`
monic. Among the monic polynomials `c = C ∘ G` and `d = D ∘ H` of degree `L` choose a pair for which
`c - d` has the least degree `e`, and suppose that `c ≠ d`. Neither `deg G` nor `deg H` divides `e`,
since otherwise a multiple of a power of `G` or of `H` could be used to lower the degree. Now
`(Q - d ^ r) - (Q - c ^ r) = c ^ r - d ^ r` has degree `(r - 1) L + e`, because `r ≠ 0` in `F`. The
degree of `Q - c ^ r` is a multiple of `deg G`, and that of `Q - d ^ r` is a multiple of `deg H`, so
neither of them is `(r - 1) L + e`. Hence they agree, and their common value is a multiple of `L`
strictly between `(r - 1) L` and `r L`, which is absurd. So `c = d` is an element of `F(Q)` of
degree `L`, and `r = 1`. This replaces the approximate `r`-th roots used by Schinzel. The degree of
the generator of `F(G, H)` then follows from the tower law, as in the source.

## References

* H. T. Engstrom, *Polynomial substitutions*, Amer. J. Math. 63 (1941), 249–255.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.3, Theorem 5, pp. 18–19, Examples 1
  and 2, p. 19, and Corollary 1, p. 20.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
  `POLY/Composition/Engstrom.lean`, is a prior formalization, by way of approximate roots.
-/

public section

open IntermediateField
open Polynomial hiding C X

namespace TauCeti.RatFunc

variable {F : Type*} [Field F]

/-! ### Two composites of least common degree -/

/-- Let `G` be nonconstant and let `d` be monic of degree `L ≠ 0`. If `C ∘ G` is monic of degree `L`
and different from `d`, and no monic composite `C' ∘ G` of degree `L` is closer to `d`, in the sense
that `C' ∘ G - d` has smaller degree than `C ∘ G - d`, then the degree of `C ∘ G - d` is not a
multiple of the degree of `G`. -/
private theorem not_natDegree_dvd_natDegree_comp_sub {G C d : F[X]} {L : ℕ} (hG : G.natDegree ≠ 0)
    (hL : L ≠ 0) (hC : (C.comp G).IsMonicOfDegree L) (hd : d.IsMonicOfDegree L) (hne : C.comp G ≠ d)
    (hmin : ∀ C' : F[X], (C'.comp G).IsMonicOfDegree L →
      (C.comp G - d).degree ≤ (C'.comp G - d).degree) :
    ¬G.natDegree ∣ (C.comp G - d).natDegree := by
  intro hdvd
  have hsub : C.comp G - d ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨W, hW, hWlc⟩ :=
    exists_natDegree_comp_eq_leadingCoeff_comp_eq hG hdvd (leadingCoeff_ne_zero.mpr hsub)
  refine (hmin (C - W) ?_).not_gt ?_
  · rw [sub_comp]
    exact hC.sub (hW ▸ hC.natDegree_sub_lt hL hd)
  · have hW0 : W.comp G ≠ 0 := fun h ↦ hsub (leadingCoeff_eq_zero.mp (by rw [← hWlc, h]; simp))
    rw [sub_comp, sub_right_comm]
    exact degree_sub_lt_left (by rw [degree_eq_natDegree hsub, degree_eq_natDegree hW0, hW]) hsub
      hWlc.symm

/-- For nonconstant `G` and `H` there are monic composites `C ∘ G` and `D ∘ H` of degree
`lcm(deg G, deg H)` whose difference has the least degree among all such pairs of composites. -/
private theorem exists_isMonicOfDegree_lcm_degree_sub_le {G H : F[X]} (hG : G.natDegree ≠ 0)
    (hH : H.natDegree ≠ 0) :
    ∃ C D : F[X], (C.comp G).IsMonicOfDegree (G.natDegree.lcm H.natDegree) ∧
      (D.comp H).IsMonicOfDegree (G.natDegree.lcm H.natDegree) ∧
      ∀ C' D' : F[X], (C'.comp G).IsMonicOfDegree (G.natDegree.lcm H.natDegree) →
        (D'.comp H).IsMonicOfDegree (G.natDegree.lcm H.natDegree) →
          (C.comp G - D.comp H).degree ≤ (C'.comp G - D'.comp H).degree := by
  obtain ⟨C₀, hC₀, hC₀m⟩ := exists_natDegree_comp_eq_leadingCoeff_comp_eq hG
    (Nat.dvd_lcm_left G.natDegree H.natDegree) one_ne_zero
  obtain ⟨D₀, hD₀, hD₀m⟩ := exists_natDegree_comp_eq_leadingCoeff_comp_eq hH
    (Nat.dvd_lcm_right G.natDegree H.natDegree) one_ne_zero
  obtain ⟨p, hp, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun p : F[X] × F[X] ↦ (p.1.comp G).IsMonicOfDegree (G.natDegree.lcm H.natDegree) ∧
      (p.2.comp H).IsMonicOfDegree (G.natDegree.lcm H.natDegree))
    (fun p ↦ (p.1.comp G - p.2.comp H).degree) ⟨(C₀, D₀), ⟨hC₀, hC₀m⟩, ⟨hD₀, hD₀m⟩⟩
  exact ⟨p.1, p.2, hp.1, hp.2, fun C' D' hC' hD' ↦
    (le_total _ _).elim id (hmin (j := (C', D')) ⟨hC', hD'⟩)⟩

/-- Let `Q = U ∘ G = V ∘ H` be monic of degree `L r`, where `L = lcm(deg G, deg H)` and `r ≠ 0` in
`F`. If `c = C ∘ G` and `d = D ∘ H` are monic of degree `L`, then `c = d`, or the degree of `c - d`
is a multiple of `deg G` or of `deg H`. -/
private theorem comp_eq_comp_of_not_dvd {G H U V C D : F[X]} {L r : ℕ}
    (hL : G.natDegree.lcm H.natDegree = L) (hr : (r : F) ≠ 0) (hUV : U.comp G = V.comp H)
    (hU : (U.comp G).IsMonicOfDegree (L * r)) (hC : (C.comp G).IsMonicOfDegree L)
    (hD : (D.comp H).IsMonicOfDegree L) (hGe : ¬G.natDegree ∣ (C.comp G - D.comp H).natDegree)
    (hHe : ¬H.natDegree ∣ (C.comp G - D.comp H).natDegree) : C.comp G = D.comp H := by
  by_contra hne
  have he : (C.comp G - D.comp H).natDegree ≠ 0 := fun h ↦ hGe (h ▸ dvd_zero _)
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact hne ((isMonicOfDegree_zero_iff.mp hC).trans (isMonicOfDegree_zero_iff.mp hD).symm)
  have hr0 : r ≠ 0 := fun h ↦ hr (by simp [h])
  -- `Q - c ^ r` and `Q - d ^ r` are composites whose difference has degree `(r - 1) * L + e`
  have hpow := natDegree_pow_sub_pow (hC.natDegree_eq.trans hD.natDegree_eq.symm)
    (hC.monic.leadingCoeff.trans hD.monic.leadingCoeff.symm) hne hr
  have hdiff : C.comp G ^ r - D.comp H ^ r = (V - D ^ r).comp H - (U - C ^ r).comp G := by
    rw [sub_comp, sub_comp, pow_comp, pow_comp, hUV]
    ring
  rw [hC.natDegree_eq, hdiff] at hpow
  have hdvdG : G.natDegree ∣ (r - 1) * L := (hL ▸ Nat.dvd_lcm_left _ _).mul_left _
  have hdvdH : H.natDegree ∣ (r - 1) * L := (hL ▸ Nat.dvd_lcm_right _ _).mul_left _
  have hG' := natDegree_dvd_natDegree_comp (U - C ^ r) G
  have hH' := natDegree_dvd_natDegree_comp (V - D ^ r) H
  rcases lt_trichotomy ((V - D ^ r).comp H).natDegree ((U - C ^ r).comp G).natDegree
    with hlt | heq | hgt
  · rw [natDegree_sub_eq_right_of_natDegree_lt hlt] at hpow
    exact hGe ((Nat.dvd_add_right hdvdG).mp (hpow ▸ hG'))
  · -- the common degree is a multiple of `L` strictly between `L * (r - 1)` and `L * r`
    obtain ⟨t, ht⟩ : L ∣ ((U - C ^ r).comp G).natDegree := hL ▸ Nat.lcm_dvd hG' (heq ▸ hH')
    have hle := natDegree_sub_le ((V - D ^ r).comp H) ((U - C ^ r).comp G)
    have hlt : ((U - C ^ r).comp G).natDegree < L * r := by
      rw [sub_comp, pow_comp]
      exact hU.natDegree_sub_lt (mul_ne_zero hL0 hr0) (hC.pow r)
    rw [hpow, heq, max_self, ht, mul_comm (r - 1)] at hle
    have h1 : r - 1 < t := Nat.lt_of_mul_lt_mul_left (a := L) (by omega)
    have h2 : t < r := Nat.lt_of_mul_lt_mul_left (a := L) (ht ▸ hlt)
    omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt hgt] at hpow
    exact hHe ((Nat.dvd_add_right hdvdH).mp (hpow ▸ hH'))

/-- If `U ∘ G = V ∘ H` and the degree of this polynomial is nonzero in `F`, then there are
polynomials `C` and `D` such that `C ∘ G = D ∘ H` has degree `lcm(deg G, deg H)`. -/
private theorem exists_comp_eq_comp_natDegree_eq_lcm {G H U V : F[X]} (hUV : U.comp G = V.comp H)
    (hdeg : ((U.comp G).natDegree : F) ≠ 0) :
    ∃ C D : F[X], C.comp G = D.comp H ∧ (C.comp G).natDegree = G.natDegree.lcm H.natDegree := by
  wlog hU : (U.comp G).Monic generalizing U V
  · obtain ⟨l, hl, hlm, -⟩ :=
      exists_natDegree_eq_one_monic_comp (h := U.comp G) fun h ↦ hdeg (by simp [h])
    exact this (U := l.comp U) (V := l.comp V) (by rw [comp_assoc, comp_assoc, hUV])
      (by rwa [comp_assoc, natDegree_comp, hl, one_mul]) (by rwa [comp_assoc])
  have hG : G.natDegree ≠ 0 := fun h ↦ hdeg (by simp [natDegree_comp, h])
  have hH : H.natDegree ≠ 0 := fun h ↦ hdeg (by simp [hUV, natDegree_comp, h])
  have hL : G.natDegree.lcm H.natDegree ≠ 0 := Nat.lcm_ne_zero hG hH
  obtain ⟨r, hr⟩ : G.natDegree.lcm H.natDegree ∣ (U.comp G).natDegree :=
    Nat.lcm_dvd (natDegree_dvd_natDegree_comp U G) (hUV ▸ natDegree_dvd_natDegree_comp V H)
  obtain ⟨C, D, hC, hD, hmin⟩ := exists_isMonicOfDegree_lcm_degree_sub_le hG hH
  refine ⟨C, D, ?_, hC.natDegree_eq⟩
  by_contra hne
  refine hne (comp_eq_comp_of_not_dvd rfl (fun h ↦ hdeg (by simp [hr, h])) hUV ⟨hr, hU⟩ hC hD ?_ ?_)
  · exact not_natDegree_dvd_natDegree_comp_sub hG hL hC hD hne fun C' hC' ↦ hmin C' D hC' hD
  · rw [natDegree_sub]
    refine not_natDegree_dvd_natDegree_comp_sub hH hL hD hC (Ne.symm hne) fun D' hD' ↦ ?_
    rw [← neg_sub, degree_neg, ← neg_sub (C.comp G), degree_neg]
    exact hmin C D' hC hD'

/-! ### Engstrom's theorem -/

/-- Let `G` and `H` be nonconstant. If `F(G) ∩ F(H)` is generated by a polynomial of degree
`lcm(deg G, deg H)`, then every polynomial generator of the compositum of `F(G)` and `F(H)` has
degree `gcd(deg G, deg H)`. -/
private theorem natDegree_eq_gcd_of_adjoin_sup_eq {G H A B : F[X]} (hG : 0 < G.natDegree)
    (hH : 0 < H.natDegree)
    (hA : F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯ =
      F⟮algebraMap F[X] (RatFunc F) A⟯)
    (hB : F⟮algebraMap F[X] (RatFunc F) G⟯ ⊔ F⟮algebraMap F[X] (RatFunc F) H⟯ =
      F⟮algebraMap F[X] (RatFunc F) B⟯)
    (hAdeg : A.natDegree = G.natDegree.lcm H.natDegree) :
    B.natDegree = G.natDegree.gcd H.natDegree := by
  have hGB : F⟮algebraMap F[X] (RatFunc F) G⟯ ≤ F⟮algebraMap F[X] (RatFunc F) B⟯ :=
    hB ▸ le_sup_left
  have hHB : F⟮algebraMap F[X] (RatFunc F) H⟯ ≤ F⟮algebraMap F[X] (RatFunc F) B⟯ :=
    hB ▸ le_sup_right
  have h₁ := relfinrank_mul_natDegree hGB
  have h₂ := relfinrank_mul_natDegree (hA ▸ inf_le_right :
    F⟮algebraMap F[X] (RatFunc F) A⟯ ≤ F⟮algebraMap F[X] (RatFunc F) H⟯)
  refine Nat.le_antisymm (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hG)
    (Nat.dvd_gcd (Dvd.intro_left _ h₁) (Dvd.intro_left _ (relfinrank_mul_natDegree hHB)))) ?_
  -- conversely `[F(G, H) : F(G)] ≤ [F(H) : F(G) ∩ F(H)]`, and the tower law gives the degrees
  rw [← hA, inf_relfinrank_right, hAdeg] at h₂
  have h₃ := relfinrank_sup_left_le (left_ne_zero_of_mul (h₂ ▸ (Nat.lcm_pos hG hH).ne'))
  rw [hB] at h₃
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.lcm_pos hG hH)
  calc G.natDegree.lcm H.natDegree * G.natDegree.gcd H.natDegree
      = G.natDegree * H.natDegree := by rw [mul_comm, Nat.gcd_mul_lcm]
    _ = relfinrank F⟮algebraMap F[X] (RatFunc F) G⟯ F⟮algebraMap F[X] (RatFunc F) B⟯ *
          (B.natDegree * H.natDegree) := by rw [← mul_assoc, h₁]
    _ ≤ relfinrank F⟮algebraMap F[X] (RatFunc F) G⟯ F⟮algebraMap F[X] (RatFunc F) H⟯ *
          (B.natDegree * H.natDegree) := Nat.mul_le_mul_right _ h₃
    _ = G.natDegree.lcm H.natDegree * B.natDegree := by rw [← h₂]; ring

/-- **Engstrom's theorem**: if `F(G) ∩ F(H)` contains a polynomial whose degree is nonzero in `F`,
then `F(G) ∩ F(H)` and `F(G, H)` are generated by polynomials of degrees `lcm(deg G, deg H)` and
`gcd(deg G, deg H)`. -/
theorem engstrom {G H : F[X]}
    (hP : ∃ P : F[X], (P.natDegree : F) ≠ 0 ∧ algebraMap F[X] (RatFunc F) P ∈
      F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯) :
    ∃ A B : F[X],
      F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯ =
        F⟮algebraMap F[X] (RatFunc F) A⟯ ∧
      F⟮algebraMap F[X] (RatFunc F) G, algebraMap F[X] (RatFunc F) H⟯ =
        F⟮algebraMap F[X] (RatFunc F) B⟯ ∧
      A.natDegree = Nat.lcm G.natDegree H.natDegree ∧
      B.natDegree = Nat.gcd G.natDegree H.natDegree := by
  obtain ⟨P, hP, hPmem⟩ := hP
  have hP0 : 0 < P.natDegree := Nat.pos_of_ne_zero fun h ↦ hP (by simp [h])
  -- the intersection is generated by a polynomial `A = U ∘ G = V ∘ H`
  obtain ⟨A, -, hA⟩ := exists_polynomial_eq_adjoin ⟨P, hP0, hPmem⟩
  obtain ⟨hAG, hAH⟩ := IntermediateField.mem_inf.mp (hA ▸ mem_adjoin_simple_self F _)
  obtain ⟨U, hU⟩ := (mem_adjoin_polynomial_iff G A).mp hAG
  obtain ⟨V, hV⟩ := (mem_adjoin_polynomial_iff H A).mp hAH
  obtain ⟨W, hW⟩ := (mem_adjoin_polynomial_iff A P).mp (hA ▸ hPmem)
  have hAdeg : (A.natDegree : F) ≠ 0 := fun h ↦ hP (by simp [hW, natDegree_comp, h])
  -- it contains a polynomial of degree `lcm(deg G, deg H)`, which is a multiple of `deg A`
  obtain ⟨C, D, hCD, hC⟩ := exists_comp_eq_comp_natDegree_eq_lcm (hU.symm.trans hV) (hU ▸ hAdeg)
  obtain ⟨T, hT⟩ := (mem_adjoin_polynomial_iff A (C.comp G)).mp <|
    hA ▸ IntermediateField.mem_inf.mpr
      ⟨algebraMap_comp_mem_adjoin C G, hCD ▸ algebraMap_comp_mem_adjoin D H⟩
  have hAlcm : A.natDegree = G.natDegree.lcm H.natDegree := by
    refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd ?_ ?_)
    · exact hC ▸ hT ▸ natDegree_dvd_natDegree_comp T A
    · exact hU ▸ natDegree_dvd_natDegree_comp U G
    · exact hV ▸ natDegree_dvd_natDegree_comp V H
  have hG : 0 < G.natDegree := Nat.pos_of_ne_zero fun h ↦ hAdeg (by simp [hU, natDegree_comp, h])
  have hH : 0 < H.natDegree := Nat.pos_of_ne_zero fun h ↦ hAdeg (by simp [hV, natDegree_comp, h])
  -- the compositum is generated by a polynomial `B`, whose degree follows from the tower law
  obtain ⟨B, -, hB⟩ := exists_polynomial_eq_adjoin ⟨G, hG, le_sup_left
    (b := F⟮algebraMap F[X] (RatFunc F) H⟯) (mem_adjoin_simple_self F _)⟩
  exact ⟨A, B, hA, by rw [Set.insert_eq, adjoin_union, hB], hAlcm,
    natDegree_eq_gcd_of_adjoin_sup_eq hG hH hA hB hAlcm⟩

/-- If `F(G) ∩ F(H)` contains a polynomial whose degree is nonzero in `F`, then
`[F(G) : F(G) ∩ F(H)] = [F(G, H) : F(H)]`. -/
theorem relfinrank_inf_eq_relfinrank_adjoin_pair {G H : F[X]}
    (hP : ∃ P : F[X], (P.natDegree : F) ≠ 0 ∧ algebraMap F[X] (RatFunc F) P ∈
      F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯) :
    relfinrank (F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯)
        F⟮algebraMap F[X] (RatFunc F) G⟯ =
      relfinrank F⟮algebraMap F[X] (RatFunc F) H⟯
        F⟮algebraMap F[X] (RatFunc F) G, algebraMap F[X] (RatFunc F) H⟯ := by
  obtain ⟨A, B, hA, hB, hAdeg, hBdeg⟩ := engstrom hP
  obtain ⟨P, hP, hPmem⟩ := hP
  obtain ⟨W, hW⟩ := (mem_adjoin_polynomial_iff A P).mp (hA ▸ hPmem)
  have hlcm : G.natDegree.lcm H.natDegree ≠ 0 := fun h ↦
    hP (by simp [hW, natDegree_comp, hAdeg, h])
  have hG : 0 < G.natDegree := Nat.pos_of_ne_zero fun h ↦ hlcm (by simp [h])
  have h₁ := relfinrank_mul_natDegree (hA ▸ inf_le_left :
    F⟮algebraMap F[X] (RatFunc F) A⟯ ≤ F⟮algebraMap F[X] (RatFunc F) G⟯)
  have h₂ := relfinrank_mul_natDegree (hB ▸ adjoin.mono F _ _ (by simp) :
    F⟮algebraMap F[X] (RatFunc F) H⟯ ≤ F⟮algebraMap F[X] (RatFunc F) B⟯)
  rw [← hA, hAdeg] at h₁
  rw [← hB, hBdeg] at h₂
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hG (Nat.gcd_pos_of_pos_left H.natDegree hG)) ?_
  calc _ = G.natDegree.gcd H.natDegree * G.natDegree.lcm H.natDegree := by rw [← h₁]; ring
    _ = G.natDegree * H.natDegree := Nat.gcd_mul_lcm _ _
    _ = _ := by conv_lhs => rw [← h₂]
                ring

/-- Let `U ∘ G = V ∘ H` have degree nonzero in `F`. If the degree of `G` divides that of `H`, then
`H` is a composite `W ∘ G`. -/
theorem _root_.Polynomial.exists_eq_comp_of_comp_eq_comp_of_natDegree_dvd {G H U V : F[X]}
    (hUV : U.comp G = V.comp H) (hdeg : ((U.comp G).natDegree : F) ≠ 0)
    (hdvd : G.natDegree ∣ H.natDegree) : ∃ W : F[X], H = W.comp G := by
  obtain ⟨A, -, hA, -, hAdeg, -⟩ := engstrom ⟨U.comp G, hdeg, IntermediateField.mem_inf.mpr
    ⟨algebraMap_comp_mem_adjoin U G, hUV ▸ algebraMap_comp_mem_adjoin V H⟩⟩
  obtain ⟨hAG, hAH⟩ := IntermediateField.mem_inf.mp (hA ▸ mem_adjoin_simple_self F _)
  obtain ⟨W, hW⟩ := (mem_adjoin_polynomial_iff G A).mp hAG
  obtain ⟨L, hL⟩ := (mem_adjoin_polynomial_iff H A).mp hAH
  have hH : H.natDegree ≠ 0 := fun h ↦
    hdeg (by rw [hUV, natDegree_comp, h, mul_zero, Nat.cast_zero])
  -- `A` has the degree of `H`, so `A = L ∘ H` with `L` of degree one.
  have hL1 : L.natDegree = 1 := by
    rw [Nat.lcm_eq_right hdvd, hL, natDegree_comp] at hAdeg
    exact (Nat.mul_eq_right hH).mp hAdeg
  obtain ⟨L', -, -, hL'⟩ := exists_comp_eq_X_of_natDegree_eq_one hL1
  exact ⟨L'.comp W, by rw [comp_assoc, ← hW, hL, ← comp_assoc, hL', X_comp]⟩

end TauCeti.RatFunc
