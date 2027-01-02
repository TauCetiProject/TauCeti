/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Hom
public import TauCeti.Combinatorics.PlanarMatching.InsertArc
import TauCeti.Algebra.TemperleyLieb.Category.Augmentation
import TauCeti.Algebra.TemperleyLieb.SingleClasp

/-!
# The recursion for the coefficients of the Jones–Wenzl projections

The Jones–Wenzl projection `f_n` is a linear combination of the planar matchings of `n + n` points,
the diagrams on `n` strands. Its coefficients satisfy a linear recursion, Proposition 4.1 of
Morrison: the coefficient of a diagram `y` in `f_(n+1)` is the sum, over the positions `i ≤ n` at
which `y` joins the points `i` and `i + 1`, of `(-1)^(n-i) [i+1] / [n+1]` times the coefficient in
`f_n` of `y` with that arc removed (`TauCeti.TLCat.coeff_jonesWenzlHom_succ`).

The points are numbered from `0`, first the bottom points from left to right, then the top points
from right to left, as everywhere for planar matchings. So the arcs that count are the caps joining
adjacent bottom points, for `i < n`, and a straight last strand, for `i = n`; the cups do not count.

The recursion is the single-clasp recursion
`TauCeti.TemperleyLieb.jonesWenzl_add_two_eq_strandIncl_mul` read on diagrams: a diagram `x` on `n`
strands next to a straight strand, multiplied by the descending word `e_(n-1) … e_i`, is `x` with an
arc inserted at `i` (`TauCeti.TLAlg.incl_diagBasis_mul_descBlock`).

## Main results

* `TauCeti.TLAlg.incl_diagBasis_mul_descBlock`: a descending word inserts an arc.
* `TauCeti.TLCat.coeff_jonesWenzlHom_nested`: the coefficient of the identity diagram is `1`.
* `TauCeti.TLCat.jonesWenzlHom_comp_eq_coeff_smul`,
  `TauCeti.TLCat.comp_jonesWenzlHom_eq_coeff_smul`: `f_n` absorbs an endomorphism up to its
  coefficient at the identity diagram, when `[1], …, [n]` are units.
* `TauCeti.TLCat.coeff_jonesWenzlHom_succ`: the recursion for the coefficients.

## References

* S. Morrison, *A formula for the Jones–Wenzl projections*, arXiv:1503.00384, Proposition 4.1.
  Morrison uses the loop value `-[2]`, where the loop value here is `δ = [2]`. Replacing his quantum
  integer `[k]` by `(-1)^(k+1) [k]` gives the signs in the formula here.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

namespace TLAlg

open TemperleyLieb

/-- A generator moves an inserted arc by one position, in the diagram algebra. -/
private theorem diagBasis_insertArc_mul_e (x : PlanarMatching (n + 1 + (n + 1)))
    (i : Fin (n + 1)) :
    End.of (TLCat.diagBasis (R := R) (δ := δ) (.of (n + 2)) (.of (n + 2))
        ((x.insertArc ⟨i + 1, by omega⟩).cast (Nat.add_add_add_comm (n + 1) (n + 1) 1 1))) *
        e R δ (n := n + 2) i =
      End.of (TLCat.diagBasis (.of (n + 2)) (.of (n + 2))
        ((x.insertArc ⟨i, by omega⟩).cast (Nat.add_add_add_comm (n + 1) (n + 1) 1 1))) := by
  have key := congrArg
    (fun D => (TLCat.linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of (n + 2) ⟶ .of (n + 2)))
    (TLDiagram.e_comp_insertArc (n := n + 2) (m := n + 2) (by omega) i (by omega) x)
  have hcomp (D : TLDiagram (n + 2) (n + 2)) :
      (TLDiagCat.Hom.mk ((TLDiagCat.e (n + 2) i).diagram.comp D) :
        TLDiagCat.of (n + 2) ⟶ .of (n + 2)) =
        TLDiagCat.e (n + 2) i ≫ TLDiagCat.Hom.mk D :=
    TLDiagCat.hom_ext (TLDiagCat.diagram_comp _ _).symm
  simp only [hcomp, Functor.map_comp, TLCat.linearize_map_mk, pow_zero, one_smul] at key
  refine End.ext ?_
  rw [End.mul_asHom, asHom_e]
  exact key

/-- **A descending word inserts an arc**: a diagram `x` on `n + 1` strands next to a straight
strand, multiplied by the descending word `e_n … e_i`, is the diagram `x` with an arc inserted at
the bottom points `i` and `i + 1`. -/
theorem incl_diagBasis_mul_descBlock (x : PlanarMatching (n + 1 + (n + 1))) (i : Fin (n + 1)) :
    incl R δ (n + 1) (End.of (TLCat.diagBasis (.of (n + 1)) (.of (n + 1)) x)) *
        toTLAlg R δ (n + 2) (descBlock δ (Fin.last n) i) =
      End.of (TLCat.diagBasis (.of (n + 2)) (.of (n + 2)) ((PlanarMatching.insertArc x
        ⟨i, by omega⟩).cast (Nat.add_add_add_comm (n + 1) (n + 1) 1 1))) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [descBlock_self, toTLAlg_e, incl_diagBasis, TLDiagram.matching_tensor_id_one]
    simpa only [Fin.val_last] using diagBasis_insertArc_mul_e x (Fin.last n)
  | cast i ih =>
    have h := descBlock_mul_e_of_succ_eq (n := n + 2) δ (i := Fin.last n) (j := i.succ)
      (k := i.castSucc) (Fin.le_last i.succ) (by simp)
    rw [← h, map_mul, ← mul_assoc, ih, toTLAlg_e]
    simpa only [Fin.val_castSucc, Fin.val_succ] using diagBasis_insertArc_mul_e x i.castSucc

end TLAlg

namespace TLCat

open TemperleyLieb

/-- The coefficients of the image of `D` under a linear map that inserts an arc at `i` into every
diagram. -/
private theorem coeff_apply_of_insertArc (i : Fin (n + 1))
    (L : TLAlg R δ n →ₗ[R] TLAlg R δ (n + 1))
    (hL : ∀ x : PlanarMatching (n + n), L (End.of (diagBasis (.of n) (.of n) x)) =
      End.of (diagBasis (.of (n + 1)) (.of (n + 1))
        ((x.insertArc ⟨i, by omega⟩).cast (Nat.add_add_add_comm n n 1 1))))
    (D : TLAlg R δ n) (y : PlanarMatching (n + 1 + (n + 1))) :
    (L D).asHom.coeff y =
      if (y.val.val ⟨i, by omega⟩ : ℕ) = i + 1 then
        D.asHom.coeff ((y.cast (Nat.add_add_add_comm n 1 n 1)).contract ⟨i, by omega⟩)
      else 0 := by
  classical
  obtain ⟨D⟩ := D
  induction D using hom_induction with
  | zero => simp
  | add f g hf hg =>
    rw [End.of_add, map_add, End.add_asHom, coeff_add,
      add_apply, hf, hg]
    split_ifs <;> simp
  | smul r f hf =>
    rw [End.of_smul, map_smul, End.smul_asHom, coeff_smul,
      smul_apply, hf]
    split_ifs <;> simp
  | basis x =>
    -- `hom_induction` gives `x` over `(of n).as + (of n).as` points, which is `n + n` only by
    -- definition. The operations on matchings below are stated for `n + n` points.
    change PlanarMatching (n + n) at x
    have hy : y = (x.insertArc ⟨i, by omega⟩).cast (Nat.add_add_add_comm n n 1 1) ↔
        (y.val.val ⟨i, by omega⟩ : ℕ) = i + 1 ∧
          (y.cast (Nat.add_add_add_comm n 1 n 1)).contract ⟨i, by omega⟩ = x := by
      rw [eq_comm, ← Equiv.eq_symm_apply, PlanarMatching.cast_symm,
        PlanarMatching.insertArc_eq_iff, Fin.ext_iff, Fin.castSucc_mk,
        PlanarMatching.coe_cast_val_apply_mk, Fin.val_succ]
    rw [hL, coeff_diagBasis, coeff_diagBasis, Finsupp.single_apply, Finsupp.single_apply,
      if_congr hy rfl rfl, ite_and]

/-- The coefficient of the identity diagram in `f_n` is `1`. -/
@[simp]
theorem coeff_jonesWenzlHom_nested (n : ℕ) :
    (jonesWenzlHom δ n).coeff (PlanarMatching.nested n) = 1 := by
  rw [← asHom_toTLAlg_jonesWenzl, ← TLAlg.aug_apply, TLAlg.aug_toTLAlg, aug_jonesWenzl]

/-! ### Absorption of endomorphisms -/

/-- `f_n` followed by an endomorphism `g` is `f_n` multiplied by the coefficient of the identity
diagram in `g`, when `[1], …, [n]` are units. -/
theorem jonesWenzlHom_comp_eq_coeff_smul (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (g : (of n : TLCat R δ) ⟶ of n) :
    jonesWenzlHom δ n ≫ g = g.coeff (PlanarMatching.nested n) • jonesWenzlHom δ n := by
  rw [jonesWenzlHom_comp h, aug_presentedTLEquiv_symm]

/-- An endomorphism `g` followed by `f_n` is `f_n` multiplied by the coefficient of the identity
diagram in `g`, when `[1], …, [n]` are units. -/
theorem comp_jonesWenzlHom_eq_coeff_smul (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (g : (of n : TLCat R δ) ⟶ of n) :
    g ≫ jonesWenzlHom δ n = g.coeff (PlanarMatching.nested n) • jonesWenzlHom δ n := by
  rw [comp_jonesWenzlHom h, aug_presentedTLEquiv_symm]

/-! ### The recursion -/

/-- **The recursion for the coefficients of the Jones–Wenzl projections** (Morrison,
Proposition 4.1). When `[1], …, [n+1]` are units, the coefficient of a diagram `y` in `f_(n+1)` is
the sum, over the positions `i ≤ n` at which `y` joins the points `i` and `i + 1`, of
`(-1)^(n-i) [i+1] / [n+1]` times the coefficient in `f_n` of `y` with that arc removed. -/
theorem coeff_jonesWenzlHom_succ (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k))
    (y : PlanarMatching (n + 1 + (n + 1))) :
    (jonesWenzlHom δ (n + 1)).coeff y =
      ∑ i : Fin (n + 1), if (y.val.val ⟨i, by omega⟩ : ℕ) = i + 1 then
        (-1) ^ (n - i : ℕ) * qInt R δ (i + 1) * Ring.inverse (qInt R δ (n + 1)) *
          (jonesWenzlHom δ n).coeff
            ((y.cast (Nat.add_add_add_comm n 1 n 1)).contract ⟨i, by omega⟩)
      else 0 := by
  have hlast := coeff_apply_of_insertArc (Fin.last n) (TLAlg.incl R δ n).toLinearMap
    (fun x => by
      rw [AlgHom.toLinearMap_apply, TLAlg.incl_diagBasis, TLDiagram.matching_tensor_id_one]
      simp only [Fin.val_last]) (toTLAlg R δ n (jonesWenzl δ n)) y
  rw [AlgHom.toLinearMap_apply, asHom_toTLAlg_jonesWenzl] at hlast
  have hn : qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 1)) = 1 :=
    Ring.mul_inverse_cancel _ (h _ (by simp))
  have hc : (-1 : R) ^ (n - (Fin.last n : ℕ)) * qInt R δ ((Fin.last n : ℕ) + 1) *
      Ring.inverse (qInt R δ (n + 1)) = 1 := by simpa using hn
  rw [Fin.sum_univ_castSucc, hc, one_mul]
  refine Eq.trans ?_ (congrArg (_ + ·) hlast)
  cases n with
  | zero => simp [← asHom_toTLAlg_jonesWenzl]
  | succ n =>
    have hterm (i : Fin (n + 1)) := coeff_apply_of_insertArc i.castSucc
      ((LinearMap.mulRight R (toTLAlg R δ (n + 2) (descBlock δ (Fin.last n) i))).comp
        (TLAlg.incl R δ (n + 1)).toLinearMap)
      (fun x => TLAlg.incl_diagBasis_mul_descBlock x i)
      (toTLAlg R δ (n + 1) (jonesWenzl δ (n + 1))) y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
      asHom_toTLAlg_jonesWenzl] at hterm
    rw [← asHom_toTLAlg_jonesWenzl, jonesWenzl_add_two_eq_strandIncl_mul n
      fun k hk => h k (Finset.Icc_subset_Icc_right (by omega) hk)]
    simp only [mul_add, mul_one, map_add, Finset.mul_sum, map_sum, mul_smul_comm, map_smul,
      map_mul, toTLAlg_strandIncl]
    rw [End.add_asHom, End.sum_asHom, coeff_add, coeff_sum, add_apply, sum_apply, add_comm]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [End.smul_asHom, coeff_smul, smul_apply, hterm, smul_ite, smul_zero, smul_eq_mul]
    simp only [Fin.val_castSucc]

end TLCat

end TauCeti
