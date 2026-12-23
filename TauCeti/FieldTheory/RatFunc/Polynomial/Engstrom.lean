/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.Relrank
import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.FieldTheory.RatFunc.Polynomial.Luroth
import TauCeti.RingTheory.Polynomial.Monic.ApproximateRoot

/-!
# Engstrom's theorem

Let `F` be a field and let `G` and `H` be polynomials over `F`, viewed in the field `F(X)` of
rational functions. If `F(G) ∩ F(H)` contains a polynomial whose degree is not zero in `F`, then
`F(G) ∩ F(H) = F(A)` and `F(G, H) = F(B)` for polynomials `A` and `B` of degrees
`lcm(deg G, deg H)` and `gcd(deg G, deg H)`. In characteristic zero the hypothesis says that the
intersection contains a nonconstant polynomial. In characteristic `p` it cannot be weakened to
that: over `𝔽₂`, the field `F(X ^ 2) ∩ F(X ^ 2 + X)` contains `X ^ 4 + X ^ 2`, but
`F(X ^ 2, X ^ 2 + X) = F(X)`.

## Main results

* `TauCeti.RatFunc.engstrom`: Engstrom's theorem.
* `TauCeti.RatFunc.relfinrank_inf_eq_relfinrank_adjoin_pair`: under the same hypothesis,
  `[F(G) : F(G) ∩ F(H)] = [F(G, H) : F(H)]`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.3, Theorem 5 with its proof,
  pp. 18–19, and Corollary 1, p. 20.

The proof of Engstrom's theorem is adapted from B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), file `POLY/Composition/Engstrom.lean`.
-/

public section

open IntermediateField Polynomial

namespace TauCeti.RatFunc

variable {F : Type*} [Field F]

/-- One side of the construction: let `G'` be monic of degree `n ≠ 0` with `n ∣ L`, and let
`Q = U ∘ G'` be monic of degree `L * r` with `r` not zero in `F`. Then the approximate `r`-th root
of `Q` is `C ∘ G'` for a polynomial `C`, so it lies in `F(G')`. -/
private theorem exists_comp_isMonicOfDegree_degree_sub_pow_lt {G' U Q : F[X]} {n L r : ℕ}
    (hG : G'.IsMonicOfDegree n) (hn : n ≠ 0) (hnL : n ∣ L) (hU : Q = U.comp G')
    (hQ : Q.IsMonicOfDegree (L * r)) (hr : (r : F) ≠ 0) :
    ∃ C : F[X], (C.comp G').IsMonicOfDegree L ∧ (Q - C.comp G' ^ r).degree < ↑(L * (r - 1)) := by
  obtain ⟨μ, rfl⟩ := hnL
  have hUm : U.IsMonicOfDegree (r * μ) :=
    .of_comp hn (by rw [← hU, show r * μ * n = n * μ * r by ring]; exact hQ) hG
  obtain ⟨C, hC, hUC⟩ := hUm.exists_degree_sub_pow_lt hr.isUnit
  have hCG := degree_comp_sub_comp_pow_lt hUC (hG.natDegree_eq.trans_ne hn)
  rw [hG.natDegree_eq, ← hU, mul_comm μ n] at hCG
  exact ⟨C, mul_comm μ n ▸ hC.comp hn hG, hCG⟩

/-- If `F(G) ∩ F(H)` contains a polynomial `A` whose degree is not zero in `F`, then it contains a
polynomial of degree `lcm(deg G, deg H)`. -/
private theorem exists_mem_inf_natDegree_eq_lcm {G H A : F[X]}
    (hmem : algebraMap F[X] (RatFunc F) A ∈
      F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯)
    (hA : (A.natDegree : F) ≠ 0) :
    ∃ P : F[X], algebraMap F[X] (RatFunc F) P ∈
        F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯ ∧
      P.natDegree = G.natDegree.lcm H.natDegree := by
  have hGA := natDegree_dvd_of_mem_adjoin hmem.1
  have hHA := natDegree_dvd_of_mem_adjoin hmem.2
  have hA0 : A.natDegree ≠ 0 := fun h ↦ hA (by rw [h, Nat.cast_zero])
  have hn := ne_zero_of_dvd_ne_zero hA0 hGA
  have hm := ne_zero_of_dvd_ne_zero hA0 hHA
  -- All three polynomials may be assumed monic.
  obtain ⟨G', hG, hGG'⟩ := exists_isMonicOfDegree_adjoin_eq G
  obtain ⟨H', hH, hHH'⟩ := exists_isMonicOfDegree_adjoin_eq H
  obtain ⟨Q, hQ, hQA⟩ := exists_isMonicOfDegree_adjoin_eq A
  rw [← adjoin_simple_le_iff, ← hQA, ← hGG', ← hHH', adjoin_simple_le_iff] at hmem
  rw [← hGG', ← hHH']
  obtain ⟨U, hU⟩ := (mem_adjoin_polynomial_iff G' Q).1 hmem.1
  obtain ⟨V, hV⟩ := (mem_adjoin_polynomial_iff H' Q).1 hmem.2
  -- `deg A` is a multiple `lcm(deg G, deg H) * r`, where `r` is not zero in `F`.
  obtain ⟨r, hr⟩ := Nat.lcm_dvd hGA hHA
  rw [hr] at hQ
  have hrF : (r : F) ≠ 0 := fun h ↦ hA (by rw [hr, Nat.cast_mul, h, mul_zero])
  -- Both `C ∘ G'` and `D ∘ H'` are the approximate `r`-th root of `Q = U ∘ G' = V ∘ H'`.
  obtain ⟨C, hCGm, hCG⟩ :=
    exists_comp_isMonicOfDegree_degree_sub_pow_lt hG hn (Nat.dvd_lcm_left _ _) hU hQ hrF
  obtain ⟨D, hDHm, hDH⟩ :=
    exists_comp_isMonicOfDegree_degree_sub_pow_lt hH hm (Nat.dvd_lcm_right _ _) hV hQ hrF
  have hCD := hCGm.eq_of_degree_sub_pow_lt hDHm (mem_nonZeroDivisors_of_ne_zero hrF) hCG hDH
  exact ⟨C.comp G', ⟨algebraMap_comp_mem_adjoin C G', hCD ▸ algebraMap_comp_mem_adjoin D H'⟩,
    hCGm.natDegree_eq⟩

/-- If `F(G) ∩ F(H) = F(A)` and the degree of `A` is not zero in `F`, then
`deg A = lcm(deg G, deg H)`. -/
private theorem natDegree_eq_lcm {G H A : F[X]}
    (hK : F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯ =
      F⟮algebraMap F[X] (RatFunc F) A⟯) (hA : (A.natDegree : F) ≠ 0) :
    A.natDegree = G.natDegree.lcm H.natDegree := by
  have hmem := hK.ge (mem_adjoin_simple_self F _)
  obtain ⟨P, hP, hPdeg⟩ := exists_mem_inf_natDegree_eq_lcm hmem hA
  exact Nat.dvd_antisymm (hPdeg ▸ natDegree_dvd_of_mem_adjoin (hK.le hP))
    (Nat.lcm_dvd (natDegree_dvd_of_mem_adjoin hmem.1) (natDegree_dvd_of_mem_adjoin hmem.2))

/-- The tower law for fields generated by polynomials: if `F(f) ≤ F(g)`, then
`[F(g) : F(f)] * deg g = deg f`. -/
private theorem relfinrank_mul_natDegree {f g : F[X]}
    (h : F⟮algebraMap F[X] (RatFunc F) f⟯ ≤ F⟮algebraMap F[X] (RatFunc F) g⟯) :
    relfinrank F⟮algebraMap F[X] (RatFunc F) f⟯ F⟮algebraMap F[X] (RatFunc F) g⟯ * g.natDegree =
      f.natDegree := by
  simpa only [finrank_adjoin_algebraMap] using relfinrank_mul_finrank_top h

/-- **Engstrom's theorem**: if `F(G) ∩ F(H)` contains a polynomial whose degree is not zero in the
field `F`, then `F(G) ∩ F(H)` and `F(G, H)` are generated by polynomials of degrees
`lcm(deg G, deg H)` and `gcd(deg G, deg H)`. The hypothesis implies that `G` and `H` are not
constant. -/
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
  obtain ⟨P, hPF, hPmem⟩ := hP
  have hP0 : 0 < P.natDegree := Nat.pos_of_ne_zero fun h ↦ hPF (by rw [h, Nat.cast_zero])
  have hG := Nat.pos_of_dvd_of_pos (natDegree_dvd_of_mem_adjoin hPmem.1) hP0
  have hH := Nat.pos_of_dvd_of_pos (natDegree_dvd_of_mem_adjoin hPmem.2) hP0
  -- By Lüroth's theorem both fields are generated by polynomials.
  obtain ⟨A, -, hA⟩ := exists_polynomial_eq_adjoin ⟨P, hP0, hPmem⟩
  obtain ⟨B, -, hB⟩ := exists_polynomial_eq_adjoin
    ⟨G, hG, mem_adjoin_pair_left F _ (algebraMap F[X] (RatFunc F) H)⟩
  have hAdeg : A.natDegree = G.natDegree.lcm H.natDegree := by
    refine natDegree_eq_lcm hA ?_
    obtain ⟨W, rfl⟩ := (mem_adjoin_polynomial_iff A P).1 (hA ▸ hPmem)
    rw [natDegree_comp, Nat.cast_mul] at hPF
    exact right_ne_zero_of_mul hPF
  refine ⟨A, B, hA, hB, hAdeg, ?_⟩
  have hsup : F⟮algebraMap F[X] (RatFunc F) G⟯ ⊔ F⟮algebraMap F[X] (RatFunc F) H⟯ =
      F⟮algebraMap F[X] (RatFunc F) B⟯ := by rw [← hB, Set.insert_eq, adjoin_union]
  -- The degrees over the three fields, by the tower law.
  have hleft := relfinrank_mul_natDegree (le_sup_left.trans_eq hsup)
  have hright := relfinrank_mul_natDegree (le_sup_right.trans_eq hsup)
  have hinf := relfinrank_mul_natDegree (hA.symm.trans_le inf_le_right)
  rw [← hA, inf_relfinrank_right, hAdeg] at hinf
  have hlcm := Nat.lcm_pos hG hH
  have hle := relfinrank_sup_left_le (left_ne_zero_of_mul (hinf.trans_ne hlcm.ne'))
  rw [hsup] at hle
  refine le_antisymm (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hG)
    (Nat.dvd_gcd (Dvd.intro_left _ hleft) (Dvd.intro_left _ hright)))
    (Nat.le_of_mul_le_mul_right ?_ hlcm)
  -- `[F(G, H) : F(G)] ≤ [F(H) : F(G) ∩ F(H)] = lcm(deg G, deg H) / deg H`
  grw [Nat.gcd_mul_lcm, ← hinf, ← hleft, hle]
  exact (mul_right_comm _ _ _).trans_le (mul_comm _ _).le

/-- Under the hypothesis of Engstrom's theorem, the degree of `F(G)` over `F(G) ∩ F(H)` is the
degree of `F(G, H)` over `F(H)`. -/
theorem relfinrank_inf_eq_relfinrank_adjoin_pair {G H : F[X]}
    (hP : ∃ P : F[X], (P.natDegree : F) ≠ 0 ∧ algebraMap F[X] (RatFunc F) P ∈
      F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯) :
    relfinrank (F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯)
        F⟮algebraMap F[X] (RatFunc F) G⟯ =
      relfinrank F⟮algebraMap F[X] (RatFunc F) H⟯
        F⟮algebraMap F[X] (RatFunc F) G, algebraMap F[X] (RatFunc F) H⟯ := by
  obtain ⟨A, B, hA, hB, hAdeg, hBdeg⟩ := engstrom hP
  obtain ⟨P, hPF, hPmem⟩ := hP
  have hG := Nat.pos_of_dvd_of_pos (natDegree_dvd_of_mem_adjoin hPmem.1)
    (Nat.pos_of_ne_zero fun h ↦ hPF (by rw [h, Nat.cast_zero]))
  have hinf := relfinrank_mul_natDegree (hA.symm.trans_le inf_le_left)
  have hsup := relfinrank_mul_natDegree ((adjoin_simple_le_iff.2 (mem_adjoin_pair_right F
    (algebraMap F[X] (RatFunc F) G) (algebraMap F[X] (RatFunc F) H))).trans_eq hB)
  rw [hAdeg] at hinf
  rw [hBdeg] at hsup
  rw [hA, hB]
  -- Both sides are `lcm(deg G, deg H) / deg G = deg H / gcd(deg G, deg H)`.
  have hgcd := Nat.gcd_pos_of_pos_left H.natDegree hG
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hG hgcd) ?_
  rw [← mul_assoc, hinf, mul_comm, Nat.gcd_mul_lcm, mul_comm G.natDegree (Nat.gcd _ _),
    ← mul_assoc, hsup, mul_comm]

end TauCeti.RatFunc
