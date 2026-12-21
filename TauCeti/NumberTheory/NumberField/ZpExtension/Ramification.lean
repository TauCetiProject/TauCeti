/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.ZpExtension
public import Mathlib.NumberTheory.NumberField.Completion.Ramification
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic

/-!
# Infinite places in a ℤₚ-extension

All real places stay real in a `ℤ_p`-extension, even for `p = 2`.
Indeed, a ramified real place would give a nonidentity involution in the Galois
group of the full tower, which is torsion-free. Consequently every infinite place
splits completely in each finite layer. In particular, the archimedean unramifiedness
condition for the ordinary Hilbert class field is automatic in these towers.

## References

* R. Sharifi, *Iwasawa theory*, Proposition 3.1.9.
-/

public section

open NumberField NumberField.InfinitePlace

namespace TauCeti.ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
  (E : ZpExtension p K L)

include E in
/-- A `ℤ_p`-extension is unramified at every infinite place of its base. -/
theorem isUnramifiedAtInfinitePlaces : IsUnramifiedAtInfinitePlaces K L := by
  have := E.isGalois
  have : IsMulTorsionFree Gal(L/K) :=
    E.galEquiv.injective.isMulTorsionFree E.galEquiv.toMulEquiv.toMonoidHom
  exact TauCeti.NumberField.isUnramifiedAtInfinitePlaces_of_isMulTorsionFree K

/-- Every finite layer of a `ℤ_p`-extension is unramified at infinite places over the base. -/
instance isUnramifiedAtInfinitePlaces_layer (n : ℕ) :
    IsUnramifiedAtInfinitePlaces K (E.layer n) := by
  have := E.isGalois
  have := E.isUnramifiedAtInfinitePlaces
  exact IsUnramifiedAtInfinitePlaces.bot K (E.layer n) L

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- Every infinite place splits completely in each finite layer of a `ℤ_p`-extension:
for a place `w` above `v`, the corresponding extension of completions has degree one. -/
@[simp]
theorem finrank_completion_layer_eq_one (n : ℕ) (v : InfinitePlace K)
    (w : InfinitePlace (E.layer n)) [w.LiesOver v] :
    Module.finrank v.Completion w.Completion = 1 :=
  (w.isUnramified K).finrank_eq_one v

end TauCeti.ZpExtension
