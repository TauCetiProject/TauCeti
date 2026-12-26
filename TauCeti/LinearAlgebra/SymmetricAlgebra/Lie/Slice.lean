/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Transversal slices for a Lie algebra action on a symmetric algebra

Let a Lie algebra `L` act by derivations on the symmetric algebra `S(M)`, the algebra of functions
on the affine space `V = Spec S(M)`, and let `s : S(M) → B` be an algebra map, which we think of as
a slice `Spec B → V`. This file defines the span of the tangent directions of the slice and of the
`L`-orbits, in the module of tangent vector fields of `V` along the slice. The slice is transversal
to the orbits when this span contains the constant vector fields.

The action is an arbitrary Lie algebra homomorphism `ρ` from `L` to the derivations of `S(M)`. For a
Lie module `M` one takes `TauCeti.SymmetricAlgebra.lieModuleDerivation`.

## Main definitions

* `TauCeti.SymmetricAlgebra.sliceTangentSpan`: the span of the tangent directions of a slice and of
  the orbits along it.

## Main results

* `TauCeti.SymmetricAlgebra.sliceTangentSpan_le_iff`: a submodule contains the span when it contains
  the tangent directions of the slice and of the orbits.
-/

public section

noncomputable section

namespace TauCeti

namespace SymmetricAlgebra

variable {R M B L : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommRing B] [Algebra R B]
  [LieRing L] [LieAlgebra R L]
  (ρ : L →ₗ⁅R⁆ Derivation R (SymmetricAlgebra R M) (SymmetricAlgebra R M))
  (s : SymmetricAlgebra R M →ₐ[R] B)

/-- Let `s : S(M) → B` be an algebra map, viewed as a slice `Spec B → V` in the affine space `V =
Spec S(M)`, and let `L` act on `V` through `ρ`. A linear map `M → B` is a tangent vector field of
`V` along the slice. This is the `B`-submodule spanned by the vector fields `δ ∘ s` tangent to the
slice, for `δ` a derivation of `B`, and by the vector fields `s ∘ ρ x` tangent to the orbits, for
`x` in `L`. -/
def sliceTangentSpan : Submodule B (M →ₗ[R] B) :=
  Submodule.span B
    (Set.range (fun δ : Derivation R B B ↦
        δ.toLinearMap ∘ₗ s.toLinearMap ∘ₗ SymmetricAlgebra.ι R M) ∪
      Set.range fun x : L ↦ s.toLinearMap ∘ₗ (ρ x).toLinearMap ∘ₗ SymmetricAlgebra.ι R M)

/-- The derivative of the slice `s` along a derivation of `B` is one of its tangent directions. -/
theorem derivation_comp_mem_sliceTangentSpan (δ : Derivation R B B) :
    δ.toLinearMap ∘ₗ s.toLinearMap ∘ₗ SymmetricAlgebra.ι R M ∈ sliceTangentSpan ρ s :=
  Submodule.subset_span (Or.inl ⟨δ, rfl⟩)

/-- The infinitesimal action of `x : L` along the slice `s` is a direction tangent to the orbits. -/
theorem comp_action_mem_sliceTangentSpan (x : L) :
    s.toLinearMap ∘ₗ (ρ x).toLinearMap ∘ₗ SymmetricAlgebra.ι R M ∈ sliceTangentSpan ρ s :=
  Submodule.subset_span (Or.inr ⟨x, rfl⟩)

variable {ρ s}

/-- The span of the tangent directions of the slice and of the orbits is the smallest submodule
containing them. -/
theorem sliceTangentSpan_le_iff {N : Submodule B (M →ₗ[R] B)} : sliceTangentSpan ρ s ≤ N ↔
    (∀ δ : Derivation R B B, δ.toLinearMap ∘ₗ s.toLinearMap ∘ₗ SymmetricAlgebra.ι R M ∈ N) ∧
      ∀ x : L, s.toLinearMap ∘ₗ (ρ x).toLinearMap ∘ₗ SymmetricAlgebra.ι R M ∈ N := by
  simp [sliceTangentSpan, Submodule.span_le, Set.range_subset_iff]

end SymmetricAlgebra

end TauCeti
