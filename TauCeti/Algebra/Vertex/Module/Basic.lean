/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Vertex.Borcherds.Basic
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Weak modules of formal vertex algebras

A weak module has a linear state–field map on its underlying module, the vacuum identity,
and the full module Jacobi identity. Its fields use Mathlib's native `VertexOperator` carrier,
so lower truncation is automatic. No translation operator on the module, conformal vector,
or grading is required.

The definition follows `VOA.WeakModule` in Fedor K. Popov and Leonardo Rastelli's
`Lean_VOA` project,
`VOA/Modules/WeakModule.lean`, revision faedf8eb9e3fe275d3ac09e645aac694e496e965.
The coefficient convention is unchanged: the mode indexed by `n` is the coefficient of
`z^(-n-1)`. We use the destination's integer binomial coefficients and sums over natural
indices. Crucially, the axiom is the full Jacobi identity, rather than merely locality.

The adjoint weak module is the vertex algebra acting on itself; its Jacobi identity is the
already proved vertex-algebra Borcherds identity. This construction requires injectivity of
multiplication by each nonzero natural number on the additive group (`HasUniqueDiv V`)
for the destination's locality-based formal vertex axioms; over arbitrary
characteristic those axioms alone need not imply the full state Jacobi identity.

## References

* H. Li, *Local systems of vertex operators, vertex superalgebras and modules*.
* I. Frenkel, Y.-Z. Huang, J. Lepowsky, *On axiomatic approaches to vertex operator algebras
  and modules*.
* J. Lepowsky, H. Li, *Introduction to Vertex Operator Algebras and Their Representations*.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M]

/-- A weak module of a formal vertex algebra: a linear state–field correspondence on `M`
satisfying the vacuum identity and the full module Jacobi identity. Lower truncation is
encoded by the native field carrier. -/
structure WeakModule (A : FormalVertexAxioms R V) (M : Type*)
    [AddCommGroup M] [Module R M] where
  /-- The module state–field correspondence. -/
  field : V →ₗ[R] VertexOperator R M
  /-- The vacuum acts by the identity field. -/
  field_vacuum : field A.vacuum = VertexOperator.idField
  /-- The full module Jacobi identity in the destination's Borcherds normalization. -/
  jacobi : ∀ (a b : V) (x : M) (m n r : ℤ),
    (∑ᶠ i : ℕ, Ring.choose m i • ((field (((A.field a)[[n + i]]) b))[[m + r - i]]) x) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((field a)[[m + n - i]]) (((field b)[[r + i]]) x) -
          (n.negOnePow : ℤ) • ((field b)[[n + r - i]]) (((field a)[[m + i]]) x))

namespace WeakModule

variable {A : FormalVertexAxioms R V} (B : A.WeakModule M)

/-- Weak-module structures are determined by their state–field correspondences. -/
@[ext]
theorem ext {B C : A.WeakModule M} (h : B.field = C.field) : B = C := by
  cases B
  cases C
  cases h
  rfl

/-- Weak-module structures agree when every state mode acts identically on every vector. -/
theorem ext_ncoeff {B C : A.WeakModule M}
    (h : ∀ a n x, ((B.field a)[[n]]) x = ((C.field a)[[n]]) x) : B = C := by
  apply WeakModule.ext
  apply LinearMap.ext
  intro a
  exact VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext (h a n)

/-- The vacuum modes act by the identity at index `-1` and by zero at every other index. -/
@[simp]
theorem ncoeff_field_vacuum (n : ℤ) :
    (B.field A.vacuum)[[n]] = if n = -1 then 1 else 0 := by
  rw [B.field_vacuum, VertexOperator.ncoeff_idField]

end WeakModule

/-- The adjoint weak module: the formal vertex algebra acts on itself through its fields.
The module Jacobi identity is the proved Borcherds identity of the vertex algebra. -/
def adjointWeakModule (A : FormalVertexAxioms R V) [HasUniqueDiv V] : A.WeakModule V where
  field := A.field
  field_vacuum := A.field_vacuum
  jacobi := A.borcherds_finsum

/-- The adjoint module uses the original vertex-algebra fields. -/
@[simp]
theorem adjointWeakModule_field (A : FormalVertexAxioms R V) [HasUniqueDiv V] :
    A.adjointWeakModule.field = A.field := (rfl)

end TauCeti.FormalVertexAxioms

namespace VertexOperator

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M]

/-- The state-product side of the Jacobi sum is finitely supported by lower truncation
of a single native field and linearity of the state–field map. -/
theorem hasFiniteSupport_jacobi_lhs (Y : VertexOperator R V) (F : V →ₗ[R] VertexOperator R M)
    (b : V) (x : M) (m n r : ℤ) : Function.HasFiniteSupport (fun i : ℕ ↦
      Ring.choose m i • ((F ((Y[[n + i]]) b))[[m + r - i]]) x) := by
  obtain ⟨K, hK⟩ := Y.exists_forall_ncoeff_add_apply_eq_zero b n
  exact TauCeti.hasFiniteSupport_of_forall_eq_zero K fun i hi ↦ by simp [hK i hi]

omit [AddCommGroup V] [Module R V] in
/-- The composition side of the Jacobi sum is finitely supported by lower truncation alone. -/
theorem hasFiniteSupport_jacobi_rhs (F : V → VertexOperator R M)
    (a b : V) (x : M) (m n r : ℤ) : Function.HasFiniteSupport (fun i : ℕ ↦
      ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((F a)[[m + n - i]]) (((F b)[[r + i]]) x) -
          (n.negOnePow : ℤ) • ((F b)[[n + r - i]]) (((F a)[[m + i]]) x))) := by
  obtain ⟨K, hK⟩ := (F b).exists_forall_ncoeff_add_apply_eq_zero x r
  obtain ⟨L, hL⟩ := (F a).exists_forall_ncoeff_add_apply_eq_zero x m
  apply TauCeti.hasFiniteSupport_of_forall_eq_zero (max K L)
  intro i hi
  simp [hK i (le_trans (le_max_left _ _) hi), hL i (le_trans (le_max_right _ _) hi)]

end VertexOperator
