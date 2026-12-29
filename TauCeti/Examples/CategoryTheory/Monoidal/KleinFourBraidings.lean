/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Cocycle
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reach
import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extensionality

/-!
# R-symbols on pairs of generators: the group `ℤ/2 × ℤ/2`

R-symbols which agree at all pairs of generators are equal
(`TauCeti.RSymbols.ext_of_generators`). The pairs `(v, v)` do not suffice. For the group
`ℤ/2 × ℤ/2`, written multiplicatively in Lean, with trivial F-symbols over `ℤ` and the generators
`v₁ = (1, 0)` and `v₂ = (0, 1)`, the R-symbols `1` and `(-1) ^ (a₁ * b₂)` agree at `(v₁, v₁)` and
`(v₂, v₂)`, and differ at `(v₁, v₂)`.
-/

public section

namespace TauCeti.Examples.KleinFourBraidings

/-- The group `ℤ/2 × ℤ/2`, written multiplicatively. -/
abbrev V₄ : Type := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

/-- The generator `(1, 0)`. -/
abbrev v₁ : V₄ := (.ofAdd 1, 1)

/-- The generator `(0, 1)`. -/
abbrev v₂ : V₄ := (1, .ofAdd 1)

/-- The trivial F-symbols over `ℤ` for the group `ℤ/2 × ℤ/2`. -/
abbrev P : FSymbols ℤ (FusionRules.ofMul V₄) :=
  .ofMulOfCocycle (fun _ _ _ ↦ 1) (by simp) (by simp)

/-- The R-symbols with all entries `1`. -/
def trivialRSymbols : RSymbols P :=
  .ofMulOfCocycle mul_comm (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ _ _ ↦ by simp) (by simp) (by simp)

/-- The R-symbols with entries `(-1) ^ (a₁ * b₂)`. -/
def signRSymbols : RSymbols P :=
  .ofMulOfCocycle mul_comm (fun _ _ _ ↦ 1) (fun a b ↦ if a.1 ≠ 1 ∧ b.2 ≠ 1 then -1 else 1)
    (fun _ _ _ _ ↦ by simp) (by decide) (by decide)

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
    trivialRSymbols.R v v = signRSymbols.R v v := by
  ext c i j
  obtain rfl | rfl := hv <;> simp [trivialRSymbols, signRSymbols]

/-- The two R-symbols are different. -/
theorem trivialRSymbols_ne_signRSymbols : trivialRSymbols ≠ signRSymbols := by
  intro h
  have := congr($(h).R v₁ v₂ (v₁ * v₂) ⟨0, by simp⟩ ⟨0, by simp⟩)
  simp [trivialRSymbols, signRSymbols] at this

/-- Agreement at all pairs of generators suffices. -/
example (X Y : RSymbols P) (h : ∀ v ∈ ({v₁, v₂} : Set V₄), ∀ w ∈ ({v₁, v₂} : Set V₄),
    X.R v w = Y.R v w) : X = Y :=
  RSymbols.ext_of_generators (fun a _ ↦ mem_reach a) (fun a _ ↦ mem_reach a) h

end TauCeti.Examples.KleinFourBraidings
