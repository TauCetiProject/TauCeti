/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Integral column translates modulo a principal ideal

Scaling a column tests whether a translate can make the matrix integral over a subring; the
residue of the scaled column then determines the unique translating residue.
-/

public section

namespace Matrix

open scoped Classical in
/-- If scaling column `j` by `π` makes `T` integral over `O`, then exactly the residue of that
scaled column modulo `(π)` makes the translated matrix integral after subtracting its lift
divided by `π`. If the scaled matrix is not integral, no residue works. -/
theorem exists_column_translate_residue_spec {K b n : Type*} [Field K]
    (T : Matrix n b K) (j : b) (O : Subring K) (π : O) (hπ : (π : K) ≠ 0)
    (lift : (O ⧸ Ideal.span {π}) → O) (hlift : ∀ z, Ideal.Quotient.mk _ (lift z) = z) :
    ∃ z₀ : n → O ⧸ Ideal.span {π}, ∀ z : n → O ⧸ Ideal.span {π},
      (∀ r c, T.updateCol j (fun k ↦ T k j - (lift (z k) : K) / (π : K)) r c ∈ O) ↔
        (∀ r c, T.updateCol j (fun k ↦ (π : K) * T k j) r c ∈ O) ∧ z = z₀ := by
  classical
  have hupdate (v : n → K) : (∀ r c, T.updateCol j v r c ∈ O) ↔
      ∀ r, v r ∈ O ∧ ∀ c ≠ j, T r c ∈ O := by
    simp only [updateCol, of_apply, Function.forall_update_iff _ (fun _ x ↦ x ∈ O)]
  simp only [hupdate]
  by_cases h : ∀ r, (π : K) * T r j ∈ O ∧ ∀ c ≠ j, T r c ∈ O
  · let t (k : n) : O := ⟨(π : K) * T k j, (h k).1⟩
    let z₀ (k : n) := Ideal.Quotient.mk (Ideal.span {π}) (t k)
    have hmatch (z : n → O ⧸ Ideal.span {π}) (k : n) :
        T k j - (lift (z k) : K) / (π : K) ∈ O ↔ z₀ k = z k := by
      have hred : z₀ k = z k ↔ π ∣ t k - lift (z k) := by
        simpa only [hlift, Ideal.mem_span_singleton] using
          (Ideal.Quotient.eq (I := Ideal.span {π}) (x := t k) (y := lift (z k)))
      rw [hred]
      constructor
      · intro hk
        refine ⟨⟨_, hk⟩, Subtype.ext ?_⟩
        calc
          ↑(t k - lift (z k)) = (π : K) * T k j - (lift (z k) : K) := rfl
          _ = (π : K) * (T k j - (lift (z k) : K) / (π : K)) := by
            rw [mul_sub, mul_div_cancel₀ _ hπ]
      · rintro ⟨v, hv⟩
        have hv' : (π : K) * T k j - (lift (z k) : K) = (π : K) * (v : K) :=
          congrArg Subtype.val hv
        have he : T k j - (lift (z k) : K) / (π : K) = (v : K) :=
          mul_left_cancel₀ hπ (by rwa [mul_sub, mul_div_cancel₀ _ hπ])
        exact he ▸ v.property
    refine ⟨z₀, fun z ↦ ⟨fun hz ↦ ⟨h, funext fun k ↦
      ((hmatch z k).1 (hz k).1).symm⟩, ?_⟩⟩
    rintro ⟨_, rfl⟩ r
    exact ⟨(hmatch z₀ r).2 rfl, (h r).2⟩
  · refine ⟨0, fun z ↦ ⟨?_, fun hz ↦ (h hz.1).elim⟩⟩
    intro hz
    refine (h fun r ↦ ⟨?_, (hz r).2⟩).elim
    simpa [mul_sub, mul_div_cancel₀ _ hπ] using
      O.add_mem (O.mul_mem π.property (hz r).1) (lift (z r)).property

end Matrix
