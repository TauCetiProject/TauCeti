/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic

/-!
# Values of split-torus characters in a subgroup of units

For a point `s : κ → Rˣ` of the split torus `𝔾ₘ^κ` and a subgroup `H` of `Rˣ`, the characters `μ`
with `μ(s) ∈ H` form a subgroup of the character lattice `κ → ℤ`. So if the characters in a set
`X` take values in `H` at `s`, every character in the `ℤ`-span of `X` does
(`TauCeti.torusCharacter_mem_of_mem_span`); and if `X` spans the character lattice, every
coordinate of `s` lies in `H` (`TauCeti.apply_mem_of_span_eq_top_of_torusCharacter_mem`).

With `H` the units coming from a subring, this says that a diagonal matrix
`diag(μ₁(s), …, μₙ(s))` with entries, and inverse entries, in the subring is the value of the torus
at a point with coordinates in the subring, as soon as the weights `μᵢ` span the character
lattice. It complements `TauCeti.eq_of_span_eq_top_of_torusCharacter_eq`, which is the uniqueness
of that point.
-/

public section

namespace TauCeti

variable {ι κ R : Type*} [CommRing R] [Fintype κ]

/-- **Characters in the span of characters with values in a subgroup.** If every character in a
set `X` takes a value in the subgroup `H` of units at the torus point `s`, so does every character
in the `ℤ`-span of `X`. -/
theorem torusCharacter_mem_of_mem_span {H : Subgroup Rˣ} {s : κ → Rˣ} {X : Set (κ → ℤ)}
    (hX : ∀ μ ∈ X, torusCharacter s μ ∈ H) {μ : κ → ℤ} (hμ : μ ∈ Submodule.span ℤ X) :
    torusCharacter s μ ∈ H := by
  induction hμ using Submodule.span_induction with
  | mem μ hμ => exact hX μ hμ
  | zero => exact torusCharacter_zero s ▸ one_mem H
  | add μ ν _ _ hμ hν => exact torusCharacter_add s μ ν ▸ mul_mem hμ hν
  | smul a μ _ hμ => exact torusCharacter_zsmul s μ a ▸ zpow_mem hμ a

/-- **Spanning weights with values in a subgroup force the coordinates into it.** If a family of
characters generates the whole character lattice `κ → ℤ` and each of them takes a value in the
subgroup `H` of units at the torus point `s`, then every coordinate of `s` lies in `H`. -/
theorem apply_mem_of_span_eq_top_of_torusCharacter_mem {wt : ι → κ → ℤ}
    (hwt : Submodule.span ℤ (Set.range wt) = ⊤) {H : Subgroup Rˣ} {s : κ → Rˣ}
    (h : ∀ i, torusCharacter s (wt i) ∈ H) (c : κ) : s c ∈ H := by
  classical
  have hc := torusCharacter_mem_of_mem_span (H := H) (s := s) (X := Set.range wt)
    (by rintro _ ⟨i, rfl⟩; exact h i) (μ := Pi.single c 1) (hwt ▸ Submodule.mem_top)
  rwa [← weightChar_apply R, weightChar_single] at hc

end TauCeti
