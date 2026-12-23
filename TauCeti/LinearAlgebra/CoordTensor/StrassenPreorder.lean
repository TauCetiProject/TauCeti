/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.StrassenPreorder
public import TauCeti.LinearAlgebra.CoordTensor.BorderRank
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Restriction of tensors is a Strassen preorder

Coordinate tensors with the direct sum `+`, the Kronecker product `*`, the zero tensor and the
unit tensor form a commutative semiring only up to relabelling the indices. This file proves the
semiring identities up to the equivalence `AntisymmRel restrictLE`: each identity is a relabelling
of the indices of each party by a bijection (`finAddFlip`, `finCongr`, or the swap of the two
factors of `finProdFinEquiv`), which `TauCeti.CoordTensor.antisymmRel_restrictLE_of_coeff_eq`
turns into restrictions both ways. These hold over every commutative semiring and for every
finite set of parties, even with no party, where a tensor is a scalar.

With at least two parties over a nontrivial commutative semiring, the unit tensor
`Nat.unaryCast n` has tensor rank exactly `n`: the flattening at one party has the identity
matrix of size `n` as a submatrix, which bounds the border rank, hence the tensor rank, from below.
So `Nat.unaryCast m` is a restriction of `Nat.unaryCast n` exactly when `m ≤ n`. With one party
this fails: the vector `(1, 1)` is the image of `(1)` under a `2 × 1` matrix.

A tensor is a restriction of the zero tensor exactly when its coordinates vanish. Over a
semifield, a tensor `t` with a nonzero coordinate contains the unit tensor `1`; as every tensor
`s` is a restriction of `Nat.unaryCast (tensorRank s)`, `s` is a restriction of
`Nat.unaryCast (tensorRank s) * t`. Hence, over a semifield and with at least two parties,
restriction is a Strassen preorder (`TauCeti.IsStrassenPreorder`); the rank of `t` for this
preorder, the least `r` with `t` a restriction of `Nat.unaryCast r`, is the tensor rank
(`TauCeti.CoordTensor.tensorRank_eq_sInf_restrictLE_unaryCast`).

## Main results

* `TauCeti.CoordTensor.antisymmRel_restrictLE_add_comm`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_add_assoc`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_zero_add`: the direct sum is commutative and
  associative with unit `0`, up to equivalence.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_mul_comm`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_mul_assoc`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_one_mul`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_zero_mul`: the Kronecker product is commutative and
  associative with unit `1` and absorbing `0`, up to equivalence.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_add_mul`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_mul_add`: the Kronecker product distributes over the
  direct sum, up to equivalence.
* `TauCeti.CoordTensor.restrictLE_zero_iff`: `t` is a restriction of `0` exactly when its
  coordinates vanish.
* `TauCeti.CoordTensor.one_restrictLE_of_isUnit_coeff`: with a party, a tensor with a unit
  coordinate contains the unit tensor `1`.
* `TauCeti.CoordTensor.tensorRank_unaryCast`,
  `TauCeti.CoordTensor.unaryCast_restrictLE_unaryCast_iff`: with two parties, `Nat.unaryCast n`
  has tensor rank `n`, and restriction orders the unit tensors as `ℕ`.
* `TauCeti.CoordTensor.exists_restrictLE_unaryCast_mul`: over a semifield, restriction is
  Archimedean.
* `TauCeti.CoordTensor.isStrassenPreorder_restrictLE`: over a semifield and with at least two
  parties, restriction is a Strassen preorder.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Example 2.20.
* J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*, PhD thesis,
  University of Amsterdam, 2018, §2.3.
-/

public section

open Matrix

namespace TauCeti

namespace CoordTensor

variable {F ι : Type*}

/-- Coordinates of a tensor at two index tuples with the same values agree. -/
private theorem coeff_congr (t : CoordTensor F ι) {x y : ∀ p, Fin (t.dim p)}
    (h : ∀ p, (x p : ℕ) = y p) : t.coeff x = t.coeff y :=
  congrArg t.coeff (funext fun p => Fin.ext (h p))

section CommSemiring

variable [CommSemiring F] [Fintype ι] [DecidableEq ι]

/-! ### The semiring identities up to equivalence -/

/-- The direct sum is commutative up to equivalence: `s + t` and `t + s` are restrictions of each
other, by exchanging the two blocks of indices at every party. -/
theorem antisymmRel_restrictLE_add_comm (s t : CoordTensor F ι) :
    AntisymmRel restrictLE (s + t) (t + s) := by
  refine antisymmRel_restrictLE_of_coeff_eq (fun _ => finAddFlip) fun x => ?_
  have hv (p : ι) : ((finAddFlip (x p) : Fin (t.dim p + s.dim p)) : ℕ) =
      if (x p : ℕ) < s.dim p then t.dim p + x p else x p - s.dim p := by
    induction x p using Fin.addCases <;> simp [finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]
  have hx (p : ι) : (x p : ℕ) < s.dim p + t.dim p := (x p).isLt
  have h₁ : (∀ p, ((finAddFlip (x p) : Fin (t.dim p + s.dim p)) : ℕ) < t.dim p) ↔
      ∀ p, s.dim p ≤ x p :=
    forall_congr' fun p => by have := hx p; rw [hv]; split <;> omega
  have h₂ : (∀ p, t.dim p ≤ ((finAddFlip (x p) : Fin (t.dim p + s.dim p)) : ℕ)) ↔
      ∀ p, (x p : ℕ) < s.dim p :=
    forall_congr' fun p => by have := hx p; rw [hv]; split <;> omega
  rw [coeff_add, coeff_add, add_comm]
  simp only [h₁, h₂]
  congr 1 <;> split_ifs with h <;> first
    | rfl
    | exact coeff_congr _ fun p => by
        have := h p
        simp only [hv]
        split <;> omega

/-- `0` is a left unit for the direct sum up to equivalence. -/
theorem antisymmRel_restrictLE_zero_add (t : CoordTensor F ι) :
    AntisymmRel restrictLE (0 + t) t := by
  refine antisymmRel_restrictLE_of_coeff_eq (fun p => finCongr (Nat.zero_add (t.dim p)))
    fun x => ?_
  rw [coeff_add]
  simp only [coeff_zero, dite_eq_ite, ite_self, zero_add, dim_zero, Nat.zero_le, implies_true,
    dite_true, Nat.sub_zero]
  exact coeff_congr _ fun p => by simp

/-- The direct sum is associative up to equivalence. -/
theorem antisymmRel_restrictLE_add_assoc (s t u : CoordTensor F ι) :
    AntisymmRel restrictLE (s + t + u) (s + (t + u)) := by
  refine antisymmRel_restrictLE_of_coeff_eq
    (fun p => finCongr (Nat.add_assoc (s.dim p) (t.dim p) (u.dim p))) fun x => ?_
  simp only [coeff_add, dim_add, finCongr_apply, Fin.val_cast]
  split_ifs <;> simp only [add_zero, zero_add, add_assoc]
  all_goals first
    | (exfalso; grind)
    | exact coeff_congr _ fun p => by dsimp only; omega
    | (congr 2; exact coeff_congr _ fun p => by dsimp only; omega)

/-- The Kronecker product is commutative up to equivalence: `s * t` and `t * s` are restrictions
of each other, by exchanging the two factors of the index pair at every party. -/
theorem antisymmRel_restrictLE_mul_comm (s t : CoordTensor F ι) :
    AntisymmRel restrictLE (s * t) (t * s) := by
  refine antisymmRel_restrictLE_of_coeff_eq
    (fun _ => finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv))
    fun x => ?_
  have he (p : ι) : (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv))
      (x p) = finProdFinEquiv ((x p).modNat, (x p).divNat) := rfl
  simp only [coeff_mul, he, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv]
  exact mul_comm _ _

/-- The Kronecker product is associative up to equivalence. -/
theorem antisymmRel_restrictLE_mul_assoc (s t u : CoordTensor F ι) :
    AntisymmRel restrictLE (s * t * u) (s * (t * u)) := by
  refine antisymmRel_restrictLE_of_coeff_eq
    (fun p => finCongr (Nat.mul_assoc (s.dim p) (t.dim p) (u.dim p))) fun x => ?_
  simp only [coeff_mul, mul_assoc]
  congr 1
  · exact coeff_congr _ fun p => by simp [Nat.div_div_eq_div_mul, mul_comm]
  congr 1
  · exact coeff_congr _ fun p => by simp [Nat.mod_mul_left_div_self]
  · exact coeff_congr _ fun p => by simp

/-- The unit tensor `1` is a left unit for the Kronecker product up to equivalence. -/
theorem antisymmRel_restrictLE_one_mul (t : CoordTensor F ι) :
    AntisymmRel restrictLE (1 * t) t := by
  refine antisymmRel_restrictLE_of_coeff_eq (fun p => finCongr (Nat.one_mul (t.dim p)))
    fun x => ?_
  simp only [coeff_mul, coeff_one, one_mul]
  exact coeff_congr _ fun p => by simpa using Nat.mod_eq_of_lt (by simpa using (x p).isLt)

/-- The zero tensor is absorbing for the Kronecker product up to equivalence. -/
theorem antisymmRel_restrictLE_zero_mul (t : CoordTensor F ι) :
    AntisymmRel restrictLE (0 * t) 0 :=
  antisymmRel_restrictLE_of_coeff_eq (fun p => finCongr (Nat.zero_mul (t.dim p))) fun x => by
    simp

/-- The Kronecker product distributes over the direct sum on the right, up to equivalence: an index
of `(s + t) * u` lies in the block of `s * u` or of `t * u` according to its first factor. -/
theorem antisymmRel_restrictLE_add_mul (s t u : CoordTensor F ι) :
    AntisymmRel restrictLE ((s + t) * u) (s * u + t * u) := by
  refine antisymmRel_restrictLE_of_coeff_eq
    (fun p => finCongr (Nat.add_mul (s.dim p) (t.dim p) (u.dim p))) fun x => ?_
  have hu (p : ι) : 0 < u.dim p := Nat.pos_of_mul_pos_left (Fin.pos (x p))
  have c₁ (p : ι) : (x p : ℕ) / u.dim p < s.dim p ↔ (x p : ℕ) < s.dim p * u.dim p :=
    Nat.div_lt_iff_lt_mul (hu p)
  have c₂ (p : ι) : s.dim p ≤ (x p : ℕ) / u.dim p ↔ s.dim p * u.dim p ≤ (x p : ℕ) :=
    Nat.le_div_iff_mul_le (hu p)
  have m₁ (p : ι) (h : s.dim p * u.dim p ≤ x p) :
      ((x p : ℕ) - s.dim p * u.dim p) % u.dim p = (x p : ℕ) % u.dim p := by
    rw [Nat.mul_comm] at h ⊢
    exact Nat.sub_mul_mod h
  rw [coeff_mul, coeff_add, coeff_add]
  by_cases hB : ∀ p, s.dim p * u.dim p ≤ (x p : ℕ) <;>
  split_ifs
  all_goals first
    | (exfalso
       simp only [finCongr_apply, Fin.val_cast, dim_mul, Fin.coe_divNat, c₁, c₂] at *
       grind)
    | (simp only [coeff_mul, add_mul, zero_mul, add_zero, zero_add]; done)
    | (simp only [coeff_mul, add_mul, add_zero, zero_add]
       first
         | refine congrArg₂ (· + ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
         | refine congrArg₂ (· * ·) ?_ ?_
       all_goals refine coeff_congr _ fun p => ?_
       all_goals simp only [Fin.coe_divNat, Fin.coe_modNat, finCongr_apply, Fin.val_cast, dim_mul]
       all_goals first
         | (rw [Nat.mul_comm (s.dim p)]; exact (Nat.sub_mul_div _ _ _).symm)
         | exact (m₁ p (hB p)).symm)

/-- The Kronecker product distributes over the direct sum on the left, up to equivalence. -/
theorem antisymmRel_restrictLE_mul_add (s t u : CoordTensor F ι) :
    AntisymmRel restrictLE (s * (t + u)) (s * t + s * u) := by
  have hc := antisymmRel_restrictLE_mul_comm (F := F) (ι := ι)
  refine ((hc s (t + u)).trans (antisymmRel_restrictLE_add_mul t u s)).trans
    ⟨(hc t s).1.add (hc u s).1, (hc t s).2.add (hc u s).2⟩

/-! ### Zero, the unit tensors and their ranks -/

/-- A tensor is a restriction of the zero tensor exactly when all its coordinates vanish. -/
theorem restrictLE_zero_iff {t : CoordTensor F ι} : t.restrictLE 0 ↔ t.coeff = 0 := by
  refine ⟨fun h => ?_, fun h => restrictLE_iff.2 ⟨fun _ => 0, ?_⟩⟩
  · obtain ⟨A, hA⟩ := restrictLE_iff.1 h
    rw [hA]
    exact mulVec_zero _
  · rw [h]
    exact (mulVec_zero _).symm

/-- With at least one party, a tensor with a unit coordinate contains the unit tensor `1`: the
matrices selecting that coordinate at every party, one of them scaled by its inverse, restrict
`t` to `1`. -/
theorem one_restrictLE_of_isUnit_coeff [Nonempty ι] {t : CoordTensor F ι}
    {x : ∀ p, Fin (t.dim p)} (hx : IsUnit (t.coeff x)) :
    (1 : CoordTensor F ι).restrictLE t := by
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  refine restrictLE_iff.2
    ⟨fun p => Matrix.of fun _ y =>
      if y = x p then (Pi.mulSingle p₀ (↑hx.unit⁻¹ : F) : ι → F) p else 0, funext fun z => ?_⟩
  rw [coeff_one, mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [kroneckerPi_apply]
  · intro y _ hy
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hy
    rw [kroneckerPi_apply, Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp]), zero_mul]
  · simp

omit [DecidableEq ι] in
/-- With at least two parties over a nontrivial commutative semiring, the unit tensor
`Nat.unaryCast n` has tensor rank `n`. The lower bound comes from the identity matrix of size `n`
in its flattening at one party. -/
@[simp]
theorem tensorRank_unaryCast [Nontrivial F] [Nontrivial ι] (n : ℕ) :
    (Nat.unaryCast n : CoordTensor F ι).tensorRank = n := by
  classical
  refine le_antisymm ?_ ?_
  · rw [tensorRank_def]
    exact Nat.sInf_le (restrictLE_unaryCast_iff.1 (restrictLE_refl _))
  obtain ⟨p₀, p₁, hp⟩ := exists_pair_ne ι
  let x (i : Fin n) (p : ι) : Fin ((Nat.unaryCast n : CoordTensor F ι).dim p) :=
    Fin.cast (dim_unaryCast n p).symm i
  have hM : (Matrix.of fun i j => (Nat.unaryCast n : CoordTensor F ι).coeff
      fun p => if p = p₀ then x i p else x j p) = 1 := by
    ext i j
    have key (k : Fin n) :
        (∀ p, (((if p = p₀ then x i p else x j p) : Fin _) : ℕ) = k) ↔ i = j ∧ k = i := by
      refine ⟨fun h => ?_, fun ⟨hij, hki⟩ p => by split_ifs <;> simp [x, hij, hki]⟩
      have h₀ := h p₀
      have h₁ := h p₁
      simp only [↓reduceIte, hp.symm, x, Fin.val_cast] at h₀ h₁
      exact ⟨Fin.ext (h₀.trans h₁.symm), Fin.ext h₀.symm⟩
    rw [Matrix.of_apply, coeff_unaryCast, Matrix.one_apply]
    simp only [Fintype.prod_boole, key, ite_and]
    split_ifs <;> simp
  have := card_le_borderRank_of_detp_ne (Nat.unaryCast n : CoordTensor F ι) (· = p₀) x
    (a := 1) (b := -1) (by rw [hM, detp_one_one, detp_neg_one_one]; exact one_ne_zero)
  simpa using this.trans (borderRank_le_tensorRank _)

/-- With at least two parties over a nontrivial commutative semiring, restriction orders the unit
tensors as `ℕ`: `Nat.unaryCast m` is a restriction of `Nat.unaryCast n` exactly when `m ≤ n`. -/
@[simp]
theorem unaryCast_restrictLE_unaryCast_iff [Nontrivial F] [Nontrivial ι] {m n : ℕ} :
    (Nat.unaryCast m : CoordTensor F ι).restrictLE (Nat.unaryCast n) ↔ m ≤ n := by
  refine ⟨fun h => ?_, fun h => restrictLE_unaryCast_iff.2 (tensorRank_le_iff.1 ?_)⟩
  · simpa only [tensorRank_unaryCast] using tensorRank_le_of_restrictLE h
  · rwa [tensorRank_unaryCast]

end CommSemiring

section Semifield

variable [Semifield F] [Fintype ι] [DecidableEq ι]

/-- Over a semifield and with at least one party, restriction is Archimedean: if `t` is not a
restriction of `0`, every tensor `s` is a restriction of `Nat.unaryCast r * t` for some `r`, for
instance `r = tensorRank s`. -/
theorem exists_restrictLE_unaryCast_mul [Nonempty ι] (s : CoordTensor F ι) {t : CoordTensor F ι}
    (ht : ¬t.restrictLE 0) : ∃ r : ℕ, s.restrictLE (Nat.unaryCast r * t) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (mt restrictLE_zero_iff.2 ht)
  refine ⟨s.tensorRank, ?_⟩
  refine (restrictLE_unaryCast_iff.2 (tensorRank_le_iff.1 le_rfl)).trans <|
    (antisymmRel_restrictLE_one_mul _).2.trans <| (antisymmRel_restrictLE_mul_comm _ _).1.trans ?_
  exact (restrictLE_refl _).mul (one_restrictLE_of_isUnit_coeff hx.isUnit)

/-- **Strassen.** Over a semifield and with at least two parties, restriction of coordinate tensors,
with the direct sum, the Kronecker product and the unit tensors, is a Strassen preorder. -/
theorem isStrassenPreorder_restrictLE [Nontrivial ι] :
    IsStrassenPreorder (restrictLE : CoordTensor F ι → CoordTensor F ι → Prop) where
  refl_le := restrictLE_refl
  trans_le _ _ _ := restrictLE.trans
  add_comm_le s t := (antisymmRel_restrictLE_add_comm s t).1
  add_assoc_equiv := antisymmRel_restrictLE_add_assoc
  zero_add_equiv := antisymmRel_restrictLE_zero_add
  mul_comm_le s t := (antisymmRel_restrictLE_mul_comm s t).1
  mul_assoc_equiv := antisymmRel_restrictLE_mul_assoc
  one_mul_equiv := antisymmRel_restrictLE_one_mul
  zero_mul_equiv := antisymmRel_restrictLE_zero_mul
  mul_add_equiv := antisymmRel_restrictLE_mul_add
  add_right_mono _ _ u h := h.add (restrictLE_refl u)
  mul_right_mono _ _ u h := h.mul (restrictLE_refl u)
  unaryCast_le_iff _ _ := unaryCast_restrictLE_unaryCast_iff
  exists_le_unaryCast_mul s _ ht := exists_restrictLE_unaryCast_mul s ht

end Semifield

end CoordTensor

end TauCeti
