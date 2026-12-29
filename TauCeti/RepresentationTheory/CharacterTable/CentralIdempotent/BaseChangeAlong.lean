/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Along
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent.Split
import TauCeti.RepresentationTheory.Intertwining.Semilinear

/-!
# Normalized character sums under extension of scalars along a ring homomorphism

For a field homomorphism `φ : k →+* K` and a representation `ρ` of a finite group `G` over `k`,
`Representation.primitiveCentralIdempotent ρ` denotes the normalized character sum
`e_ρ = (dim ρ / |G|) ∑_{g ∈ G} χ_ρ(g⁻¹) g` in `MonoidAlgebra k G`. Without irreducibility or
coprimality hypotheses `e_ρ` need not be a primitive central idempotent, yet `φ` still maps `e_ρ`
to the corresponding normalized character sum for `ρ.baseChangeAlong φ`, and any `G`-equivariant
`φ`-semilinear map `f` satisfies `f ∘ e_ρ = e_ρ' ∘ f`, where `ρ' = ρ.baseChangeAlong φ`.

## Main results

* `Representation.mapRingHom_primitiveCentralIdempotent_eq_baseChangeAlong`: `φ` maps the
  normalized character sum `e_ρ` of `ρ` to that of `ρ.baseChangeAlong φ`.
* `Representation.map_asAlgebraHom_primitiveCentralIdempotent`: `f ∘ e_ρ = e_ρ' ∘ f`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (3.3.1).
-/

public section

open TauCeti TauCeti.Representation

namespace Representation

section Field

variable {k K G V : Type*} [Field k] [Field K] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  (φ : k →+* K) (ρ : Representation k G V)

/-- A homomorphism of fields `φ` maps the normalized character sum `primitiveCentralIdempotent ρ`
to that of the extension of scalars `ρ.baseChangeAlong φ` (even when it is not a primitive central
idempotent). -/
theorem mapRingHom_primitiveCentralIdempotent_eq_baseChangeAlong :
    MonoidAlgebra.mapRingHom G φ (primitiveCentralIdempotent ρ) =
      primitiveCentralIdempotent (ρ.baseChangeAlong φ) := by
  let := φ.toAlgebra
  rw [baseChangeAlong_def]
  exact mapRingHom_primitiveCentralIdempotent ρ K

variable {φ}

/-- **Semilinear maps and normalized character sums.** If `f` is semilinear along `φ` and commutes
with `G`, then `f ∘ e_ρ = e_ρ' ∘ f`, where `e_ρ = primitiveCentralIdempotent ρ` is the normalized
character sum (without requiring it to be a primitive central idempotent) and
`ρ' = ρ.baseChangeAlong φ`. For the Frobenius of `k` this is Katz's formula (3.3.1). -/
theorem map_asAlgebraHom_primitiveCentralIdempotent {M N : Type*} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module K N] {σ : Representation k G M} {τ : Representation K G N}
    (f : M →ₛₗ[φ] N) (hf : ∀ g m, f (σ g m) = τ g (f m)) (m : M) :
    f (σ.asAlgebraHom (primitiveCentralIdempotent ρ) m) =
      τ.asAlgebraHom (primitiveCentralIdempotent (ρ.baseChangeAlong φ)) (f m) := by
  rw [f.map_asAlgebraHom_apply_of_intertwines hf,
    mapRingHom_primitiveCentralIdempotent_eq_baseChangeAlong]

end Field

end Representation
