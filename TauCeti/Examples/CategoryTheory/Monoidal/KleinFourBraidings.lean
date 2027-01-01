/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reach
import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extensionality

/-!
# R-symbols on pairs of generators: the group `ℤ/2 × ℤ/2`

R-symbols which agree at all pairs of generators are equal (`TauCeti.RSymbols.ext_of_generators`).
The pairs `(v, v)` do not suffice. For the group `ℤ/2 × ℤ/2`, written multiplicatively in Lean, with
trivial F-symbols over `ℤ` and the generators `v₁ = (1, 0)` and `v₂ = (0, 1)`, the R-symbols `1`
(`TauCeti.RSymbols.ofMul`) and `(-1) ^ (a₁ * b₂)` agree at `(v₁, v₁)` and `(v₂, v₂)`, and differ at
`(v₁, v₂)`.
-/

public section

namespace TauCeti.Examples.KleinFourBraidings

/-- The group `ℤ/2 × ℤ/2`, written multiplicatively. -/
abbrev V₄ : Type := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

/-- The generator `(1, 0)`. -/
abbrev v₁ : V₄ := (.ofAdd 1, 1)

/-- The generator `(0, 1)`. -/
abbrev v₂ : V₄ := (1, .ofAdd 1)

/-- The R-symbols with entries `(-1) ^ (a₁ * b₂)` for the trivial F-symbols over `ℤ`. -/
def signRSymbols : RSymbols (FSymbols.ofMul ℤ V₄) :=
  .ofMulOfCocycle mul_comm (fun _ _ _ ↦ 1) (fun a b ↦ if a.1 ≠ 1 ∧ b.2 ≠ 1 then -1 else 1)
    (by simp) (by decide) (by decide)

/-- The entry of `R^{ab}_c` of `signRSymbols` is `(-1) ^ (a₁ * b₂)`. -/
@[simp]
theorem signRSymbols_R {a b c : V₄} (i : Fin ((FusionRules.ofMul V₄).N a b c))
    (j : Fin ((FusionRules.ofMul V₄).N b a c)) :
    signRSymbols.R a b c i j = if a.1 ≠ 1 ∧ b.2 ≠ 1 then -1 else 1 :=
  (RSymbols.ofMulOfCocycle_R _ _ _ _ _ _ i j).trans <| by
    simp only [apply_ite Units.val, Units.val_neg, Units.val_one]

/-- Every label is reachable from `v₁` and `v₂`. -/
theorem mem_reach (a : V₄) : a ∈ (FusionRules.ofMul V₄).reach {v₁, v₂} := by
  rw [FusionRules.mem_ofMul_reach_iff]
  have h : ∀ a : V₄, a = v₁ * v₁ ∨ a = v₁ ∨ a = v₂ ∨ a = v₁ * v₂ := by decide
  obtain rfl | rfl | rfl | rfl := h a
  · exact ⟨v₁, by simp, [v₁], by simp, rfl⟩
  · exact ⟨v₁, by simp, [], by simp, rfl⟩
  · exact ⟨v₂, by simp, [], by simp, rfl⟩
  · exact ⟨v₁, by simp, [v₂], by simp, rfl⟩

/-- The two R-symbols agree at `(v, v)` for both generators `v`. -/
theorem R_self_eq {v : V₄} (hv : v ∈ ({v₁, v₂} : Set V₄)) :
    (RSymbols.ofMul ℤ V₄).R v v = signRSymbols.R v v := by
  ext c i j
  obtain rfl | rfl := hv <;> simp

/-- The two R-symbols are different. -/
theorem ofMul_ne_signRSymbols : RSymbols.ofMul ℤ V₄ ≠ signRSymbols := by
  intro h
  have := congr($(h).R v₁ v₂ (v₁ * v₂) ⟨0, by simp⟩ ⟨0, by simp⟩)
  have h₁ : (1 : ZMod 2) ≠ 0 := by decide
  simp [h₁] at this

/-- Agreement at all pairs of generators suffices. -/
example (X Y : RSymbols (FSymbols.ofMul ℤ V₄))
    (h : ∀ v ∈ ({v₁, v₂} : Set V₄), ∀ w ∈ ({v₁, v₂} : Set V₄), X.R v w = Y.R v w) : X = Y :=
  RSymbols.ext_of_generators (fun a _ ↦ mem_reach a) (fun a _ ↦ mem_reach a) h

end TauCeti.Examples.KleinFourBraidings
