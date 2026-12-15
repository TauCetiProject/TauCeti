/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Resolution.Basic

/-!
# Approximation sequences from finite resolutions

Let `P` be an extension-closed class in an exact category. Suppose each object of `P`
embeds by an inflation into an object of `W` with cokernel in `P`. Given a `P`-resolution
of `M` of length `n`, the Auslander–Buchweitz construction yields a conflation
`M ↪ X ↠ Y` with `Y` in `P` and a `W`-resolution of `X` of length `n`. For positive `n`
it also gives a conflation `X' ↪ Y' ↠ M` with `Y'` in `P` and a `W`-resolution of `X'`
of length `n - 1`.

The construction uses only pushouts of inflations. Whether the maps are left or right
approximations depends on additional orthogonality hypotheses.

## References

* M. Auslander and R.-O. Buchweitz, *The homological theory of maximal Cohen-Macaulay
  approximations*, Mémoires de la Société Mathématique de France 38 (1989), 5–37,
  Theorem 1.1 and Lemmas 1.2–1.3, pp. 10–11.
-/

public section

namespace TauCeti.ExactStructure.FiniteResolution

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E : ExactStructure C} {P W : ObjectProperty C} {M : C}

-- Push out the first inflation of a resolution along an inflation of its kernel.
-- The other conflation through the pushout places the new middle term in P.
private theorem exists_conflation_of_common_source (hP : E.IsExtensionClosed P)
    {K A X Z : C} {i : K ⟶ A} {p : A ⟶ M} {w : i ≫ p = 0}
    {j : K ⟶ X} {q : X ⟶ Z} {v : j ≫ q = 0}
    (hS : E.Conflation (ShortComplex.mk i p w)) (hT : E.Conflation (ShortComplex.mk j q v))
    (hA : P A) (hZ : P Z) :
    ∃ (Y : C) (a : X ⟶ Y) (b : Y ⟶ M) (hab : a ≫ b = 0),
      E.Conflation (ShortComplex.mk a b hab) ∧ P Y := by
  have : HasPushout i j := E.hasPushouts_inflations.hasPushout j (E.isInflation_f hS)
  have sq := IsPushout.of_hasPushout i j
  have h := E.conflation_cobaseChange hS sq
  have h' := E.conflation_cobaseChange hT sq.flip
  rw [cobaseChange_def] at h h'
  exact ⟨pushout i j, _, _, _, h, hP.prop_X₂ h' hA hZ⟩

/-- From a finite `P`-resolution of `M`, construct an inflation of `M` whose target has a
`W`-resolution of the same length and whose cokernel belongs to `P`. -/
theorem exists_conflation_inflation (r : E.FiniteResolution P M) (hP : E.IsExtensionClosed P)
    (hstep : ∀ M, P M → ∃ (B Y : C) (i : M ⟶ B) (p : B ⟶ Y) (w : i ≫ p = 0),
      E.Conflation (ShortComplex.mk i p w) ∧ W B ∧ P Y) :
    ∃ (X Y : C) (i : M ⟶ X) (p : X ⟶ Y) (w : i ≫ p = 0),
      E.Conflation (ShortComplex.mk i p w) ∧ (∃ s : E.FiniteResolution W X,
        s.length = r.length) ∧ P Y := by
  induction r with
  | base hM =>
    obtain ⟨B, Y, i, p, w, h, hB, hY⟩ := hstep _ hM
    exact ⟨B, Y, i, p, w, h, ⟨.base hB, by simp⟩, hY⟩
  | step hA i p w hS r ih =>
    obtain ⟨X, Z, j, q, v, hT, ⟨s, hs⟩, hZ⟩ := ih
    obtain ⟨Y, a, b, hab, hU, hY⟩ := exists_conflation_of_common_source hP hS hT hA hZ
    obtain ⟨B, Y', k, t, hkt, hV, hB, hY'⟩ := hstep Y hY
    obtain ⟨X', c, f, g, hc, hfg, h₁, h₂, -⟩ := E.exists_conflation_comp hU hV
    exact ⟨X', Y', f, g, hfg, h₂, ⟨.step hB (a ≫ k) c hc h₁ s, by simp [hs]⟩, hY'⟩

/-- From a `P`-resolution of `M` of length `n + 1`, construct a deflation from
an object of `P` onto `M`. Its kernel has a `W`-resolution of length `n`. -/
theorem exists_conflation_deflation (r : E.FiniteResolution P M) (hP : E.IsExtensionClosed P)
    (hstep : ∀ M, P M → ∃ (B Y : C) (i : M ⟶ B) (p : B ⟶ Y) (w : i ≫ p = 0),
      E.Conflation (ShortComplex.mk i p w) ∧ W B ∧ P Y)
    {n : ℕ} (hr : r.length = n + 1) :
    ∃ (X Y : C) (i : X ⟶ Y) (p : Y ⟶ M) (w : i ≫ p = 0),
      E.Conflation (ShortComplex.mk i p w) ∧ (∃ s : E.FiniteResolution W X,
        s.length = n) ∧ P Y := by
  cases r with
  | base hM => simp at hr
  | step hA i p w hS r =>
    obtain ⟨X, Z, j, q, v, hT, ⟨s, hs⟩, hZ⟩ := r.exists_conflation_inflation hP hstep
    obtain ⟨Y, a, b, hab, hU, hY⟩ := exists_conflation_of_common_source hP hS hT hA hZ
    simp only [length_step, Nat.succ.injEq] at hr
    exact ⟨X, Y, a, b, hab, hU, ⟨s, hs.trans hr⟩, hY⟩

end TauCeti.ExactStructure.FiniteResolution
