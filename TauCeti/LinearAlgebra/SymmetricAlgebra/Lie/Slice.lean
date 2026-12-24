/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Transversal slices for a Lie algebra action on a symmetric algebra

Let a Lie algebra `L` act by derivations on the symmetric algebra `S(M)`, the algebra of functions
on the affine space `V = Spec S(M)`, and let `s : S(M) → B` be an algebra map, which we think of as
a slice `Spec B → V`. This file defines what it means that the slice is transversal to the
`L`-orbits at its generic point: the tangent directions of the slice and of the orbits span the
tangent space of `V` there.

The action is an arbitrary Lie algebra homomorphism `ρ` from `L` to the derivations of `S(M)`. For a
Lie module `M` one takes `TauCeti.SymmetricAlgebra.lieModuleDerivation`.

## Main definitions

* `TauCeti.SymmetricAlgebra.sliceTangentSpan`: the span of the tangent directions of a slice and of
  the orbits along it.
* `TauCeti.SymmetricAlgebra.IsGenericallyTransversal`: these directions span generically.

## Main results

* `TauCeti.SymmetricAlgebra.sliceTangentSpan_le_iff`: a submodule contains the span when it contains
  the tangent directions of the slice and of the orbits.
* `TauCeti.SymmetricAlgebra.IsGenericallyTransversal.of_forall_mem`: a slice is generically
  transversal if the span contains every constant vector field.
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
theorem comp_derivation_mem_sliceTangentSpan (δ : Derivation R B B) :
    δ.toLinearMap ∘ₗ s.toLinearMap ∘ₗ SymmetricAlgebra.ι R M ∈ sliceTangentSpan ρ s :=
  Submodule.subset_span (Or.inl ⟨δ, rfl⟩)

/-- The infinitesimal action of `x : L` along the slice `s` is a direction tangent to the orbits. -/
theorem comp_action_mem_sliceTangentSpan (x : L) :
    s.toLinearMap ∘ₗ (ρ x).toLinearMap ∘ₗ SymmetricAlgebra.ι R M ∈ sliceTangentSpan ρ s :=
  Submodule.subset_span (Or.inr ⟨x, rfl⟩)

/-- The slice `s : S(M) → B` is **generically transversal** to the orbits of `L`: every constant
vector field, given by a linear function `φ` on `M`, has a nonzero multiple in the span
`TauCeti.SymmetricAlgebra.sliceTangentSpan` of the directions tangent to the slice and to the
orbits. When `B` is a domain and `M` is free of finite rank, this says that these directions span
the tangent space of `V` at the generic point of the slice. -/
def IsGenericallyTransversal : Prop :=
  ∀ φ : Module.Dual R M, ∃ g : B, g ≠ 0 ∧ g • (Algebra.linearMap R B ∘ₗ φ) ∈ sliceTangentSpan ρ s

variable {ρ s}

/-- The span of the tangent directions of the slice and of the orbits is the smallest submodule
containing them. -/
theorem sliceTangentSpan_le_iff {N : Submodule B (M →ₗ[R] B)} : sliceTangentSpan ρ s ≤ N ↔
    (∀ δ : Derivation R B B, δ.toLinearMap ∘ₗ s.toLinearMap ∘ₗ SymmetricAlgebra.ι R M ∈ N) ∧
      ∀ x : L, s.toLinearMap ∘ₗ (ρ x).toLinearMap ∘ₗ SymmetricAlgebra.ι R M ∈ N := by
  simp [sliceTangentSpan, Submodule.span_le, Set.range_subset_iff]

theorem isGenericallyTransversal_iff : IsGenericallyTransversal ρ s ↔ ∀ φ : Module.Dual R M,
    ∃ g : B, g ≠ 0 ∧ g • (Algebra.linearMap R B ∘ₗ φ) ∈ sliceTangentSpan ρ s :=
  Iff.rfl

/-- If the directions tangent to the slice and to the orbits contain every constant vector field,
then the slice is generically transversal. -/
theorem IsGenericallyTransversal.of_forall_mem [Nontrivial B]
    (h : ∀ φ : Module.Dual R M, Algebra.linearMap R B ∘ₗ φ ∈ sliceTangentSpan ρ s) :
    IsGenericallyTransversal ρ s :=
  fun φ ↦ ⟨1, one_ne_zero, by simpa using h φ⟩

end SymmetricAlgebra

end TauCeti
