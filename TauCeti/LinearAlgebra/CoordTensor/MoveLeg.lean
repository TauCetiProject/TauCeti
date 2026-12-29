/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.OfMatrix
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Moving a leg along a wire

A tensor on a finite set of sites is a placed tensor with its legs grouped at their sites. Take an
array `f` whose legs are grouped at the parties `s` with dimensions `d s`, together with one more
leg of dimension `q`, and place that leg at the party `p`. Grouping gives the coordinate tensor
`TauCeti.CoordTensor.placeLeg p d q f`: its dimension at `s` is `d s * q` at `p` and `d s * 1`
elsewhere, and an index at `p` is read as a pair of an index of `f` and an index of the leg, in the
order of `Fin.divNat` and `Fin.modNat`.

Moving the leg from a site `a` to a site `b ≠ a` costs at most a wire. The tensor with the leg at
`b` is an integral restriction, for every absolute value, of the tensor with the leg at `a` times
the wire `E_ab(q)`, the `q × q` identity matrix at `a` and `b` padded to the other sites
(`TauCeti.CoordTensor.isIntegralRestriction_placeLeg`). The proof uses a matrix with entries `0` and
`1` at each site: at `a` it equates the leg with the end of the wire, and at `b` it reads the other
end of the wire as the index of the leg. Exchanging `a` and `b` gives the converse.

For a local price and `q ≠ 0` this bounds the cost of moving a leg by the value of the wire; see
`TauCeti.IsLocalPrice.apply_placeLeg_le` in `TauCeti.LinearAlgebra.CoordTensor.WidthFunction`, which
also covers `q = 0` and `a = b`.

## Main definitions

* `TauCeti.CoordTensor.placeLeg`: an array with one extra leg, grouped with that leg at a party.

## Main results

* `TauCeti.CoordTensor.map_placeLeg`: a map applied to the coordinates is applied to the array.
* `TauCeti.CoordTensor.isIntegralRestriction_placeLeg`: moving a leg from `a` to `b` is an integral
  restriction of the product with the wire `E_ab(q)`.

## References

* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint dated November 24,
  2026, in the repository [openai/math](https://github.com/openai/math); not peer reviewed.
  Sections 2.1–2.2, pp. 7–9: moving an index by a wire, before display (2.2), without a numbered
  statement.
-/

public section

open Matrix

namespace TauCeti.CoordTensor

section PlaceLeg

variable {K ι : Type*} [DecidableEq ι]

/-- The tensor with one extra leg of dimension `q` placed at the party `p`. The array `f` has the
legs grouped at the parties `s`, of dimensions `d s`, and the extra leg. Grouping it with the extra
leg at `p` gives the dimension `d s * q` at `p` and `d s * 1` at the other parties; an index at `p`
is read as a pair of an index of `f` and an index of the leg by `Fin.divNat` and `Fin.modNat`. -/
def placeLeg (p : ι) (d : ι → ℕ) (q : ℕ) (f : (∀ s, Fin (d s)) → Fin q → K) :
    CoordTensor K ι where
  dim s := d s * if s = p then q else 1
  coeff x := f (fun s => (x s).divNat) (Fin.cast (by simp) (x p).modNat)

variable (p : ι) (d : ι → ℕ) (q : ℕ) (f : (∀ s, Fin (d s)) → Fin q → K)

/-- The dimensions of `placeLeg p d q f`: `d s * q` at `p` and `d s * 1` elsewhere. -/
theorem dim_placeLeg (s : ι) : (placeLeg p d q f).dim s = d s * if s = p then q else 1 :=
  (rfl)

/-- At the party carrying the extra leg, the dimension is `d p * q`. -/
@[simp]
theorem dim_placeLeg_self : (placeLeg p d q f).dim p = d p * q := by
  simp [dim_placeLeg]

/-- At a party without the extra leg, the dimension is `d s`. -/
@[simp]
theorem dim_placeLeg_of_ne {s : ι} (hs : s ≠ p) : (placeLeg p d q f).dim s = d s := by
  simp [dim_placeLeg, hs]

/-- The coordinates of `placeLeg p d q f`: the entry of `f` at the first components of the indices,
and at the second component of the index at `p`, read as an index of the extra leg. -/
@[simp]
theorem coeff_placeLeg (x : ∀ s, Fin ((placeLeg p d q f).dim s)) :
    (placeLeg p d q f).coeff x =
      f (fun s => (Fin.cast (dim_placeLeg p d q f s) (x s)).divNat)
        (Fin.cast (by simp) (Fin.cast (dim_placeLeg p d q f p) (x p)).modNat) :=
  (rfl)

/-- Applying `g` to the coordinates of `placeLeg p d q f` applies it to the array `f`. -/
@[simp]
theorem map_placeLeg {L : Type*} (g : K → L) :
    (placeLeg p d q f).map g = placeLeg p d q fun x i => g (f x i) :=
  -- by definition, both sides have the format of `placeLeg p d q f`, and the entries `g (f x i)`
  (rfl)

end PlaceLeg

section MoveLeg

variable {K X : Type*} [CommSemiring K] [DecidableEq X] {S : Finset X} {a b : X}

/-- The wire `E_ab(q)` padded to `S`. -/
private abbrev padWire (K : Type*) [CommSemiring K] (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (q : ℕ) : CoordTensor K S :=
  pad (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
    (ofMatrix hab (1 : Matrix (Fin q) (Fin q) K))

variable (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) (d : S → ℕ) (q : ℕ)
  (f : (∀ s, Fin (d s)) → Fin q → K)

/-- The padded wire has dimension `q` at `a` and `b` and `1` elsewhere. -/
private theorem dim_padWire (s : S) :
    (padWire K hab ha hb q).dim s = if s = ⟨a, ha⟩ ∨ s = ⟨b, hb⟩ then q else 1 := by
  by_cases hs : s = ⟨a, ha⟩ ∨ s = ⟨b, hb⟩
  · rw [dim_pad_of_mem _ _ (by simpa [Subtype.ext_iff] using hs), dim_ofMatrix, ite_eq_left hs]
    split_ifs <;> rfl
  · rw [dim_pad_of_notMem _ _ (by simpa [Subtype.ext_iff] using hs), ite_eq_right hs]

omit [CommSemiring K] in
variable {hab ha hb d q f} in
/-- An index tuple of the tensor with the leg at `b` has a leg index `< q` at `b`. -/
private theorem val_mod_lt (x : ∀ s, Fin ((placeLeg ⟨b, hb⟩ d q f).dim s)) :
    (x ⟨b, hb⟩ : ℕ) % q < q :=
  Nat.mod_lt _ <| Nat.pos_of_ne_zero <| by
    rintro rfl
    simpa [dim_placeLeg] using (x ⟨b, hb⟩).isLt

/-- The index tuple of the product with the wire that the restriction reads at the index tuple
`x` of the tensor with the leg at `b`: the index of `f` at every site, the leg index of `x` at `b`
as the leg index at `a`, and as the index of the wire at `a` and at `b`. -/
private def moveLegIndex (x : ∀ s, Fin ((placeLeg ⟨b, hb⟩ d q f).dim s)) (s : S) :
    Fin ((placeLeg ⟨a, ha⟩ d q f * padWire K hab ha hb q).dim s) :=
  Fin.cast (by simp [dim_placeLeg]) (finProdFinEquiv (finProdFinEquiv
    ((Fin.cast (dim_placeLeg _ d q f s) (x s)).divNat,
      (⟨if s = ⟨a, ha⟩ then (x ⟨b, hb⟩ : ℕ) % q else 0, by
        split_ifs <;> simp [val_mod_lt x]⟩ : Fin (if s = ⟨a, ha⟩ then q else 1))),
    (⟨if s = ⟨a, ha⟩ ∨ s = ⟨b, hb⟩ then (x ⟨b, hb⟩ : ℕ) % q else 0, by
      rw [dim_padWire]
      split_ifs <;> simp [val_mod_lt x]⟩ : Fin ((padWire K hab ha hb q).dim s))))

/-- The three components of `moveLegIndex`: the index of `f`, the leg index and the index of the
wire. -/
private theorem val_moveLegIndex (x : ∀ s, Fin ((placeLeg ⟨b, hb⟩ d q f).dim s)) (s : S) :
    (moveLegIndex hab ha hb d q f x s : ℕ) / (padWire K hab ha hb q).dim s /
        (if s = ⟨a, ha⟩ then q else 1) = (x s : ℕ) / (if s = ⟨b, hb⟩ then q else 1) ∧
      (moveLegIndex hab ha hb d q f x s : ℕ) / (padWire K hab ha hb q).dim s %
        (if s = ⟨a, ha⟩ then q else 1) = (if s = ⟨a, ha⟩ then (x ⟨b, hb⟩ : ℕ) % q else 0) ∧
      (moveLegIndex hab ha hb d q f x s : ℕ) % (padWire K hab ha hb q).dim s =
        (if s = ⟨a, ha⟩ ∨ s = ⟨b, hb⟩ then (x ⟨b, hb⟩ : ℕ) % q else 0) := by
  have hdiv {m n : ℕ} (P : Fin m) (W : Fin n) :
      ((finProdFinEquiv (P, W) : Fin (m * n)) : ℕ) / n = P := by
    rw [← Fin.coe_divNat, Fin.divNat_finProdFinEquiv]
  have hmod {m n : ℕ} (P : Fin m) (W : Fin n) :
      ((finProdFinEquiv (P, W) : Fin (m * n)) : ℕ) % n = W := by
    rw [← Fin.coe_modNat, Fin.modNat_finProdFinEquiv]
  simp only [moveLegIndex, Fin.val_cast, hdiv, hmod, Fin.coe_divNat, and_self]

/-- The condition on a pair of indices at `s` under which the matrix of the restriction at `s` has
the entry `1`: the index of `f` is kept, at `a` the leg index equals the index of the wire, and
elsewhere the index of the wire is the leg index of the row (only at `b` is it not `0`). -/
private def MoveLegRel (s : S) (i : ℕ) (k : ℕ) : Prop :=
  k / (padWire K hab ha hb q).dim s / (if s = ⟨a, ha⟩ then q else 1) =
      i / (if s = ⟨b, hb⟩ then q else 1) ∧
    (s = ⟨a, ha⟩ → k / (padWire K hab ha hb q).dim s % (if s = ⟨a, ha⟩ then q else 1) =
      k % (padWire K hab ha hb q).dim s) ∧
    (s ≠ ⟨a, ha⟩ → k % (padWire K hab ha hb q).dim s = i % (if s = ⟨b, hb⟩ then q else 1))

/-- `moveLegIndex` satisfies the condition of the restriction at every site. -/
private theorem moveLegRel_moveLegIndex (x : ∀ s, Fin ((placeLeg ⟨b, hb⟩ d q f).dim s)) (s : S) :
    MoveLegRel (K := K) hab ha hb q s (x s) (moveLegIndex hab ha hb d q f x s) := by
  obtain ⟨g₁, g₂, g₃⟩ := val_moveLegIndex hab ha hb d q f x s
  refine ⟨g₁, fun h => ?_, fun h => ?_⟩
  · subst h
    rw [g₂, g₃]
    simp
  rw [g₃]
  by_cases hsb : s = ⟨b, hb⟩
  · subst hsb
    simp
  · simp [h, hsb, Nat.mod_one]

/-- An index tuple `y` of the product with the wire that satisfies the condition of the restriction
at every site, and has equal indices at the two ends of the wire, is `moveLegIndex`. -/
private theorem eq_moveLegIndex (x : ∀ s, Fin ((placeLeg ⟨b, hb⟩ d q f).dim s))
    (y : ∀ s, Fin ((placeLeg ⟨a, ha⟩ d q f * padWire K hab ha hb q).dim s))
    (hy : ∀ s, MoveLegRel (K := K) hab ha hb q s (x s) (y s))
    (hw : (y ⟨a, ha⟩ : ℕ) % (padWire K hab ha hb q).dim ⟨a, ha⟩ =
      (y ⟨b, hb⟩ : ℕ) % (padWire K hab ha hb q).dim ⟨b, hb⟩) :
    y = moveLegIndex hab ha hb d q f x := by
  have hba : (⟨b, hb⟩ : S) ≠ ⟨a, ha⟩ := by simpa [Subtype.ext_iff] using hab.symm
  funext s
  obtain ⟨h₁, h₂, h₃⟩ := hy s
  obtain ⟨g₁, g₂, g₃⟩ := val_moveLegIndex hab ha hb d q f x s
  refine Fin.ext (Nat.ext_div_mod (Nat.ext_div_mod (h₁.trans g₁.symm) ?_) ?_)
  · rw [g₂]
    by_cases hsa : s = ⟨a, ha⟩
    · subst hsa
      rw [h₂ rfl, hw, (hy ⟨b, hb⟩).2.2 hba]
      simp
    · simp [hsa, Nat.mod_one]
  · rw [g₃]
    by_cases hsa : s = ⟨a, ha⟩
    · subst hsa
      rw [hw, (hy ⟨b, hb⟩).2.2 hba]
      simp
    by_cases hsb : s = ⟨b, hb⟩
    · subst hsb
      rw [h₃ hsa]
      simp
    · simp [hsa, hsb, dim_padWire, Nat.mod_one]

/-- The product with the wire has, at `moveLegIndex`, the coordinate of the tensor with the leg at
`b`. -/
private theorem coeff_moveLegIndex (x : ∀ s, Fin ((placeLeg ⟨b, hb⟩ d q f).dim s)) :
    (placeLeg ⟨a, ha⟩ d q f * padWire K hab ha hb q).coeff (moveLegIndex hab ha hb d q f x) =
      (placeLeg ⟨b, hb⟩ d q f).coeff x := by
  have g := val_moveLegIndex hab ha hb d q f x
  have h₁ (i j : Fin q) (h : i = j) : (1 : Matrix (Fin q) (Fin q) K) i j = 1 := by
    rw [h, Matrix.one_apply_eq]
  rw [coeff_mul, coeff_placeLeg, coeff_placeLeg, coeff_pad, coeff_ofMatrix, h₁, mul_one]
  · congr 1
    · funext s
      ext
      simpa using (g s).1
    · ext
      simpa using (g ⟨a, ha⟩).2.1
  · ext
    have hba : (⟨b, hb⟩ : S) ≠ ⟨a, ha⟩ := by simpa [Subtype.ext_iff] using hab.symm
    have h₃ := (g ⟨a, ha⟩).2.2
    have h₄ := (g ⟨b, hb⟩).2.2
    simp only [dim_padWire, hba, true_or, or_true, ↓reduceIte] at h₃ h₄
    simpa [dim_padWire, hba] using h₃.trans h₄.symm

/-- **Moving a leg along a wire.** Let `a ≠ b` be sites of `S`. The tensor with an extra leg of
dimension `q` placed at `b` is an integral restriction, for every absolute value, of the tensor
with that leg placed at `a` times the wire `E_ab(q)`, the `q × q` identity matrix at `a` and `b`
padded to `S`. -/
theorem isIntegralRestriction_placeLeg (v : AbsoluteValue K ℝ) :
    IsIntegralRestriction v (placeLeg ⟨b, hb⟩ d q f)
      (placeLeg ⟨a, ha⟩ d q f *
        pad (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
          (ofMatrix hab (1 : Matrix (Fin q) (Fin q) K))) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact isIntegralRestriction_iff.2 ⟨fun _ _ _ => 0, fun _ _ _ => by simp, Subsingleton.elim _ _⟩
  classical
  refine isIntegralRestriction_iff.2 ⟨fun s => Matrix.of fun i k =>
    if MoveLegRel (K := K) hab ha hb q s i k then 1 else 0, fun s i k => ?_, ?_⟩
  · beta_reduce
    rw [Matrix.of_apply, apply_ite v, map_one, map_zero]
    exact ite_le_one le_rfl zero_le_one
  -- Only the index tuple `moveLegIndex x` contributes to the coordinate at `x`.
  funext x
  rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_eq_single (moveLegIndex hab ha hb d q f x)]
  · rw [Matrix.kroneckerPi_apply, Finset.prod_eq_one fun s _ => ?_, one_mul,
      coeff_moveLegIndex]
    rw [Matrix.of_apply, ite_eq_left (moveLegRel_moveLegIndex hab ha hb d q f x s)]
  · intro y hy
    rw [Matrix.kroneckerPi_apply, coeff_mul]
    by_contra hne
    have hA : ∀ s, _ ≠ (0 : K) := fun s h =>
      left_ne_zero_of_mul hne (Finset.prod_eq_zero (Finset.mem_univ s) h)
    simp only [Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hA
    have hw := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
    rw [coeff_pad, coeff_ofMatrix, Matrix.one_apply] at hw
    refine hy (eq_moveLegIndex hab ha hb d q f x y hA ?_)
    simpa [Fin.ext_iff, dim_padWire] using (ite_ne_right_iff.1 hw).1

end MoveLeg

end TauCeti.CoordTensor
