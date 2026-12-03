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
with the same weighted sum. This supplies computable finite-rank consumers.

These proofs adapt Fedor K. Popov's HeisenbergGrading and HeisenbergStructure
formalization at faedf8eb9e3fe275d3ac09e645aac694e496e965. The source VOA project
credits Fedor K. Popov and Leonardo Rastelli. No Fock carrier is used here.
-/

public section

namespace Finsupp

/-- Bounded exponent vectors whose successor-weighted sum is w. -/
abbrev NatSuccWeightVector (w : ℕ) :=
  {v : Fin w → Fin (w + 1) // ∑ i : Fin w, (i.val + 1) * (v i).val = w}

/-- Encode bounded coordinates as a finitely supported natural exponent vector. -/
noncomputable def encodeNatSuccExponents (w : ℕ) (v : Fin w → Fin (w + 1)) : ℕ →₀ ℕ :=
  Finsupp.embDomain Fin.valEmbedding (Finsupp.equivFunOnFinite.symm (fun i ↦ (v i).val))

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

/-- Encoding the bounded coordinates recovers the original exponent vector. -/
theorem encode_captureNatSuccExponents (w : ℕ) (d : {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w}) :
    encodeNatSuccExponents w (captureNatSuccExponents w d) = d.val := by
  ext i
  by_cases hi : i < w
  · simpa [encodeNatSuccExponents, captureNatSuccExponents] using
      Finsupp.embDomain_apply_self Fin.valEmbedding
        (Finsupp.equivFunOnFinite.symm (fun j ↦ (captureNatSuccExponents w d j).val)) ⟨i, hi⟩
  · have hn : i ∉ Set.range (Fin.valEmbedding (n := w)) := by
      rintro ⟨j, hj⟩
      exact hi (hj ▸ j.isLt)
    rw [encodeNatSuccExponents, Finsupp.embDomain_of_notMem_range _ _ _ hn]
    symm
    by_contra hne
    have := Finsupp.le_weight_of_ne_zero' Nat.succ hne
    rw [d.property] at this
    omega

/-- Successor-weight-w exponent vectors correspond to bounded vectors of the same weight. -/
noncomputable def natSuccWeightEquiv (w : ℕ) :
    {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w} ≃ NatSuccWeightVector w where
  toFun d := ⟨captureNatSuccExponents w d, by
    rw [← weight_encodeNatSuccExponents, encode_captureNatSuccExponents]
    exact d.property⟩
  invFun v := ⟨encodeNatSuccExponents w v.val,
    (weight_encodeNatSuccExponents w v.val).trans v.property⟩
  left_inv d := Subtype.ext (encode_captureNatSuccExponents w d)
  right_inv v := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simpa [captureNatSuccExponents, encodeNatSuccExponents] using
      Finsupp.embDomain_apply_self Fin.valEmbedding
        (Finsupp.equivFunOnFinite.symm (fun j ↦ (v.val j).val)) i


end Finsupp
