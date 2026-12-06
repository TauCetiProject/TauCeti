/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.Pi

/-!
# Bounded coordinates for successor-weight exponents

The weight-n fibre for creation weights i + 1 is equivalent to bounded vectors
with the same weighted sum. The maps are noncomputable; the finite coordinate type supplies
finite-rank calculations.

These proofs adapt Fedor K. Popov's HeisenbergGrading and HeisenbergStructure
formalization at faedf8eb9e3fe275d3ac09e645aac694e496e965. The source VOA project
credits Fedor K. Popov and Leonardo Rastelli. No Fock carrier is used here.
-/

public section

namespace TauCeti

/-- Bounded exponent vectors whose successor-weighted sum is w. -/
abbrev NatSuccWeightVector (w : ℕ) :=
  {v : Fin w → Fin (w + 1) // ∑ i : Fin w, (i.val + 1) * (v i).val = w}

/-- Encode bounded coordinates as a finitely supported natural exponent vector. -/
noncomputable def encodeNatSuccExponents (w : ℕ) (v : Fin w → Fin (w + 1)) : ℕ →₀ ℕ :=
  Finsupp.embDomain Fin.valEmbedding (Finsupp.equivFunOnFinite.symm (fun i ↦ (v i).val))

/-- Encoding reads the given coordinate at every index below the weight bound. -/
@[simp] theorem encodeNatSuccExponents_apply (w : ℕ) (v : Fin w → Fin (w + 1))
    (i : Fin w) : encodeNatSuccExponents w v i.val = (v i).val := by
  classical
  simpa [encodeNatSuccExponents] using
    Finsupp.embDomain_apply_self Fin.valEmbedding
      (Finsupp.equivFunOnFinite.symm (fun j ↦ (v j).val)) i

/-- Encoding vanishes at every index at or above the weight bound. -/
@[simp] theorem encodeNatSuccExponents_apply_of_le (w : ℕ) (v : Fin w → Fin (w + 1))
    {j : ℕ} (hj : w ≤ j) : encodeNatSuccExponents w v j = 0 := by
  classical
  have hnot : j ∉ Set.range (Fin.valEmbedding (n := w)) := by
    rintro ⟨i, hi⟩
    have : j < w := hi ▸ i.isLt
    omega
  rw [encodeNatSuccExponents, Finsupp.embDomain_of_notMem_range _ _ _ hnot]

/-- Encoding bounded coordinates preserves their successor-weighted sum. -/
theorem weight_encodeNatSuccExponents (w : ℕ) (v : Fin w → Fin (w + 1)) :
    Finsupp.weight Nat.succ (encodeNatSuccExponents w v) =
      ∑ i : Fin w, (i.val + 1) * (v i).val := by
  classical
  rw [encodeNatSuccExponents, Finsupp.weight_apply, Finsupp.sum_embDomain]
  rw [Finsupp.sum_fintype _ (fun a b ↦ b • (Fin.valEmbedding a).succ)
    (fun _ ↦ zero_smul _ _)]
  simp [mul_comm]

/-- A successor-weight-w exponent vector has bounded coordinates below w. -/
noncomputable def captureNatSuccExponents (w : ℕ)
    (d : {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w}) : Fin w → Fin (w + 1) :=
  fun i ↦ ⟨d.val i.val, by
    have := Finsupp.le_weight Nat.succ (by simp) d.val (s := i.val)
    rw [d.property] at this
    omega⟩

/-- Capturing reads the original exponent at each bounded coordinate. -/
@[simp] theorem captureNatSuccExponents_apply (w : ℕ)
    (d : {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w}) (i : Fin w) :
    (captureNatSuccExponents w d i).val = d.val i.val := (rfl)

/-- Encoding the bounded coordinates recovers the original exponent vector. -/
@[simp] theorem encodeNatSuccExponents_captureNatSuccExponents (w : ℕ)
    (d : {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w}) :
    encodeNatSuccExponents w (captureNatSuccExponents w d) = d.val := by
  ext i
  by_cases hi : i < w
  · simpa only [captureNatSuccExponents_apply] using
      encodeNatSuccExponents_apply w (captureNatSuccExponents w d) ⟨i, hi⟩
  · rw [encodeNatSuccExponents_apply_of_le w _ (by omega)]
    symm
    by_contra hne
    have := Finsupp.le_weight_of_ne_zero' Nat.succ hne
    rw [d.property] at this
    omega

/-- Successor-weight-w exponent vectors correspond to bounded vectors of the same weight. -/
noncomputable def natSuccWeightEquiv (w : ℕ) :
    {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w} ≃ NatSuccWeightVector w where
  toFun d := ⟨captureNatSuccExponents w d, by
    rw [← weight_encodeNatSuccExponents, encodeNatSuccExponents_captureNatSuccExponents]
    exact d.property⟩
  invFun v := ⟨encodeNatSuccExponents w v.val,
    (weight_encodeNatSuccExponents w v.val).trans v.property⟩
  left_inv d := Subtype.ext (encodeNatSuccExponents_captureNatSuccExponents w d)
  right_inv v := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp only [captureNatSuccExponents_apply, encodeNatSuccExponents_apply]

/-- The bounded-coordinate projection of the weight equivalence is capture. -/
@[simp] theorem natSuccWeightEquiv_apply (w : ℕ)
    (d : {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w}) :
    (natSuccWeightEquiv w d).val = captureNatSuccExponents w d := (rfl)

/-- The exponent-vector projection of the inverse weight equivalence is encoding. -/
@[simp] theorem natSuccWeightEquiv_symm_apply (w : ℕ) (v : NatSuccWeightVector w) :
    ((natSuccWeightEquiv w).symm v).val = encodeNatSuccExponents w v.val := (rfl)


end TauCeti

/-- A finitely supported function of successor-weight one equals `Finsupp.single 0 1`. -/
theorem Finsupp.eq_single_zero_of_weight_succ_eq_one {d : ℕ →₀ ℕ}
    (hd : Finsupp.weight Nat.succ d = 1) : d = Finsupp.single 0 1 := by
  classical
  have hz (i : ℕ) (hi : i ≠ 0) : d i = 0 := by
    by_contra hn
    have bound := Finsupp.le_weight_of_ne_zero' Nat.succ hn
    rw [hd] at bound
    omega
  have he : d = Finsupp.single 0 (d 0) := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [hi, hz i hi]
  rw [he, Finsupp.weight_single] at hd
  have h0 : d 0 = 1 := by simpa using hd
  simpa only [h0] using he
