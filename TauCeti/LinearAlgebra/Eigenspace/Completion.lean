/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Coefficients
public import TauCeti.LinearAlgebra.Eigenspace.FilteredLift

/-!
# Completion of a filtration with separated scalar actions

For a fixed lower bound, take the limit of all finite intervals of a decreasing filtration.
When an endomorphism acts by scalars with pairwise unit differences on the graded pieces,
the limit is naturally the product of those pieces. The expansion recovers each coefficient
by subtraction of an image of the corresponding shifted endomorphism.
-/

public section

namespace Module.End

open TauCeti.ModuleTower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {F : ℤ → Submodule R M} {T : Module.End R M} {μ : ℤ → R} {a : ℤ}

/-- Starting at a fixed lower bound, the completion admits an expansion in graded pieces.
Its value on an element of the original module is characterized by finite reductions. -/
theorem exists_equiv_gradedCompletion (hF : Antitone F)
    (hT : ∀ i ≥ a, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ≥ a, ∀ j ∈ Set.Ico a i, IsUnit (μ j - μ i)) :
    let G := fun n : ℕ ↦ (F (a + n)).comap (F a).subtype
    let hG : Antitone G := fun _ _ h ↦ Submodule.comap_mono (hF (by omega))
    ∃ E : (quotients G hG).lim ≃ₗ[R] ∀ n : ℕ, (F (a + n)).map (F (a + n + 1)).mkQ,
      ∀ (n : ℕ) (x y : F a), x.val - (T - μ (a + n) • 1) y.val ∈ F (a + n) →
        (E (toLimQuotients G hG x) n).val =
          (F (a + n + 1)).mkQ (x.val - (T - μ (a + n) • 1) y.val) := by
  intro G hG
  choose C hC using fun n : ℕ ↦ exists_gradedCoefficient_map (T := T) (μ := μ)
    (b := a + n) hF (by omega) (fun i hi ↦ hT i hi.1) (hu _ (by omega))
  have he (n : ℕ) (x : F a) (hx : x ∈ G n) :
      (C n x).val = (F (a + n + 1)).mkQ x.val := by
    simpa using hC n x 0 (by simpa using (show x.val ∈ F (a + n) from hx))
  have hk (n : ℕ) (x : F a) (hx : x ∈ G n) : C n x = 0 ↔ x ∈ G (n + 1) := by
    rw [← Subtype.val_inj, he n x hx, Submodule.coe_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    simp [G, ← add_assoc]
  have hs (n : ℕ) (z : (F (a + n)).map (F (a + n + 1)).mkQ) :
      ∃ x ∈ G n, C n x = z := by
    obtain ⟨y, hy, hz⟩ := z.property
    let x : F a := ⟨y, hF (by omega) hy⟩
    exact ⟨x, hy, Subtype.ext ((he n x hy).trans hz)⟩
  have h0 : G 0 = ⊤ := by simp [G]
  refine ⟨limQuotientsCoefficientsEquiv hG C h0 hs hk, ?_⟩
  intro n x y hy
  rw [limQuotientsCoefficientsEquiv_apply, limQuotientsCoefficients_toLimQuotients]
  exact hC n x y hy

end Module.End
