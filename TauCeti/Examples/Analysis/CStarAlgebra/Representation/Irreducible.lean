/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Basic

/-!
# Irreducible representations: matrix algebras, commutative algebras and the zero space

Checks of `NonUnitalStarAlgHom.IsIrreducible` in three situations:

* The defining representation of `M_n(ℂ)` on `ℂⁿ` is irreducible for nonempty `n`, for instance
  `M₂(ℂ)` on `ℂ²`. Hence every matrix commuting with all of `M_n(ℂ)` is a scalar.
* No representation of a commutative star algebra on `ℂ²` is irreducible, because an irreducible
  representation with commuting operators is one-dimensional. This applies to `ℂ ⊕ ℂ` acting on
  `ℂ²` by diagonal matrices.
* On the zero Hilbert space every representation of a C⋆-algebra is nondegenerate and has scalar
  commutant, but none is irreducible: the definition requires a nonzero operator.
-/

public section

open NonUnitalStarAlgHom

/-! ### The defining representation of `M_n(ℂ)` -/

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The defining representation of `M_n(ℂ)` on `ℂⁿ` is irreducible. -/
example : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toNonUnitalStarAlgHom.IsIrreducible :=
  isIrreducible_of_surjective (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).surjective

/-- The defining representation of `M₂(ℂ)` on `ℂ²` is irreducible. -/
example : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toNonUnitalStarAlgHom.IsIrreducible :=
  isIrreducible_of_surjective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).surjective

/-- An operator on `ℂⁿ` commuting with every matrix is a scalar. -/
example (T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    (hT : ∀ a : Matrix n n ℂ, Commute (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) a) T) :
    ∃ c : ℂ, T = c • (1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  (isIrreducible_of_surjective
    (π := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toNonUnitalStarAlgHom)
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).surjective).exists_eq_smul_one hT

end Matrix

/-! ### Commutative algebras on `ℂ²` -/

/-- No representation of a commutative star algebra on `ℂ²` is irreducible. -/
example {D : Type*} [NonUnitalCommSemiring D] [Module ℂ D] [Star D]
    (π : D →⋆ₙₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    ¬ π.IsIrreducible := fun hπ => by
  have h := hπ.finrank_eq_one_of_forall_commute fun a b => (Commute.all a b).map π
  simp at h

/-! ### The zero Hilbert space -/

section Zero

variable {A H : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Subsingleton H]
  (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))

/-- Every representation on the zero Hilbert space is nondegenerate. -/
example : π.IsNondegenerate :=
  isNondegenerate_of_subsingleton_space π

/-- Every representation on the zero Hilbert space has scalar commutant. -/
example : Set.centralizer (Set.range π) = Set.range (algebraMap ℂ (H →L[ℂ] H)) :=
  Set.ext fun _ => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ _ _ => Subsingleton.elim _ _⟩

/-- No representation on the zero Hilbert space is irreducible. -/
example : ¬ π.IsIrreducible :=
  not_isIrreducible_of_subsingleton_space π

end Zero
