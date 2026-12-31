/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic

/-!
# Derivations and the PBW filtration

A derivation `D` of a Lie algebra `L` extends to a derivation `Dᵁ` of `U(L)`
(`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation`). Since `Dᵁ` replaces one letter of a
word in `L` at a time, it does not raise the degree in the Poincaré--Birkhoff--Witt filtration.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_mem_pbwFiltration`: `Dᵁ` preserves each
  step of the PBW filtration.

## References

* J. Dixmier, *Enveloping Algebras*, North-Holland (1977), §2.3 and §2.4.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-- **The extension of a Lie derivation to `U(L)` preserves the PBW filtration.** -/
theorem envelopingDerivation_mem_pbwFiltration (D : LieDerivation R L L) {n : ℕ} {u : U}
    (hu : u ∈ pbwFiltration R L n) :
    (envelopingDerivation R L D : Module.End R U) u ∈ pbwFiltration R L n := by
  suffices h : ∀ (l : List L) (n : ℕ), l.length ≤ n → (envelopingDerivation R L D : Module.End R U)
      (l.map (_root_.UniversalEnvelopingAlgebra.ι R)).prod ∈ pbwFiltration R L n from
    (pbwFiltration_le_iff R L (p := (pbwFiltration R L n).comap (envelopingDerivation R L D).val)).2
      (fun l hl ↦ h l n hl) hu
  intro l
  induction l with
  | nil => simp [derivationLieAlgebra.apply_one_eq_zero]
  | cons x l ih =>
    intro n hl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by simp at hl; omega)
    replace hl : l.length ≤ n := by simpa using hl
    rw [List.map_cons, List.prod_cons, envelopingDerivation_mul, envelopingDerivation_ι, add_comm n]
    exact add_mem
      (mul_mem_pbwFiltration R L (ι_mem_pbwFiltration_one R L _)
        (prod_map_ι_mem_pbwFiltration R L hl))
      (mul_mem_pbwFiltration R L (ι_mem_pbwFiltration_one R L _) (ih n hl))

end TauCeti.UniversalEnvelopingAlgebra
