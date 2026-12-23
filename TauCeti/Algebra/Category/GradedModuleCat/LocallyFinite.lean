/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Free
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators

/-!
# Finitely generated graded modules over locally finite graded algebras

Let `A` be a `ℤ`-graded algebra over a commutative ring `k` whose homogeneous pieces
`𝒜 p` are finitely generated `k`-modules, for instance a quiver Hecke algebra over a field,
which can be infinite-dimensional while having finite-dimensional graded pieces. A finitely
generated graded `A`-module `M` is a graded quotient of a finite graded free module `⨁ᵢ A{dᵢ}`, so
each of its
pieces `M_p` is a quotient of the finitely generated `k`-module `⨁ᵢ 𝒜 (p - dᵢ)`. Graded maps
`M ⟶ N` between two such modules are determined by the images of finitely many homogeneous
generators, so over a Noetherian coefficient ring they form a finitely generated `k`-module.
Over an Artinian coefficient ring, in particular a field, this Hom-finiteness gives the setting
of the graded Krull–Schmidt theorem.

If moreover `A` vanishes in sufficiently negative degrees, so does every finitely generated
graded `A`-module, and a nonzero such module is not isomorphic to any nontrivial shift of itself.
Without the lower bound this fails: the Laurent polynomial ring `k[t, t⁻¹]` with `t` in degree
`1` has one-dimensional pieces, and multiplication by `t⁻¹` is a graded isomorphism `A ≅ A{1}`.

## Main results

* `TauCeti.GradedModuleCat.instFinitePiece`: the pieces of a finitely generated graded module
  over a locally finite graded algebra are finitely generated over `k`.
* `TauCeti.GradedModuleCat.instFiniteHom`: graded maps between finitely generated graded modules
  over a locally finite graded algebra form a finitely generated `k`-module.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer (2004), Section 2.3.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.GradedModuleCat

universe uk uA v

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

section Finite

variable [GradedAlgebra 𝒜]

variable [∀ p, Module.Finite k (𝒜 p)]

/-- The pieces of a finite graded free module over a locally finite graded algebra are finitely
generated: the degree-`p` piece of `⨁ᵢ A{dᵢ}` is the direct sum of the pieces `𝒜 (p - dᵢ)`. -/
private theorem finite_free_piece {I : Type*} [Finite I] (d : I → ℤ) (p : ℤ) :
    Module.Finite k ((free 𝒜 d).grading.piece p) := by
  classical
  change Module.Finite k ((InternalGrading.directSum
    (fun i ↦ ((regular (𝒜 := 𝒜)).shiftObj (d i)).grading)).piece p)
  rw [InternalGrading.directSum_piece]
  have (i : I) : Module.Finite k (((regular (𝒜 := 𝒜)).shiftObj (d i)).grading.piece p) :=
    by
      dsimp only [shiftObj, regular]
      rw [InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece]
      infer_instance
  exact Module.Finite.equiv (InternalGrading.directSumPieceEquiv _ p)

/-- **The pieces of a finitely generated graded module over a locally finite graded algebra are
finitely generated** over the coefficient ring. -/
instance instFinitePiece (M : GradedModuleCat.{max uA v} 𝒜) [Module.Finite A M] (p : ℤ) :
    Module.Finite k (M.grading.piece p) := by
  obtain ⟨I, hI, d, π, hπ⟩ := exists_finite_free_surjection M
  have := finite_free_piece (𝒜 := 𝒜) d p
  refine Module.Finite.of_surjective
    ((π.hom.restrictScalars k).restrict fun x hx ↦ map_mem π hx) fun y ↦ ?_
  obtain ⟨x, hx, hxy⟩ := exists_mem_piece_of_surjective π hπ p y.property
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

end Finite

/-- Graded maps from a finitely generated module to a module with finitely generated homogeneous
pieces form a finitely generated module over the Noetherian coefficient ring. -/
instance instFiniteHom [IsNoetherianRing k] (M N : GradedModuleCat.{v} 𝒜) [Module.Finite A M]
    [∀ p, Module.Finite k (N.grading.piece p)] : Module.Finite k (M ⟶ N) := by
  classical
  obtain ⟨G, hG, hspan⟩ := GradedModule.exists_finset_homogeneous_span (B := A) M.grading.piece
  let f : (M ⟶ N) →ₗ[k] ∀ i : G, N.grading.piece i.val.1 :=
    { toFun φ i := ⟨φ.hom i.val.2, map_mem φ (hG _ i.property)⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  refine Module.Finite.of_injective f fun φ ψ h ↦ hom_ext ?_
  apply LinearMap.ext_on (s := Set.range fun i : G ↦ i.val.2) hspan
  rintro _ ⟨i, rfl⟩
  exact congrArg Subtype.val (congrFun h i)

end TauCeti.GradedModuleCat
