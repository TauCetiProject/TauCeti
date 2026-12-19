/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Basic
public import TauCeti.Algebra.Vertex.Restrict

/-!
# Restricting weak modules to stable subspaces

A subspace stable under every state mode carries restricted fields satisfying the full
module Jacobi identity. The source is the weak-submodule notion in Popov and Rastelli's
Lean_VOA project, `VOA/Modules/WeakModule.lean` at revision
faedf8eb9e3fe275d3ac09e645aac694e496e965. We reuse the native `Submodule` and
`VertexOperator.restrict` carriers.

-/

public section

noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] {A : FormalVertexAxioms R V}

open scoped VertexOperator

/-- A subspace is stable if every mode of every state preserves it. -/
def IsStable (B : A.WeakModule M) (p : Submodule R M) : Prop :=
  ∀ (a : V) (n : ℤ) (x : M), x ∈ p → ((B.field a)[[n]]) x ∈ p

/-- Stability is exactly closure under every state mode. -/
theorem isStable_iff (B : A.WeakModule M) (p : Submodule R M) :
    B.IsStable p ↔ ∀ (a : V) (n : ℤ) (x : M), x ∈ p → ((B.field a)[[n]]) x ∈ p :=
  Iff.rfl

/-- The zero subspace is stable under every state mode. -/
theorem isStable_bot (B : A.WeakModule M) : B.IsStable ⊥ := by
  intro a n x hx
  rw [Submodule.mem_bot] at hx ⊢
  simp [hx]

/-- The full underlying module is stable under every state mode. -/
theorem isStable_top (B : A.WeakModule M) : B.IsStable ⊤ := by
  intro a n x _
  exact Submodule.mem_top

/-- A stable subspace carries a weak-module structure through the restricted fields.
Each field is the restriction of the ambient field, and its modes agree after inclusion
(see `restrict_field_apply` and `coe_ncoeff_restrict_apply`). -/
def restrict (B : A.WeakModule M) (p : Submodule R M) (hB : B.IsStable p) :
    A.WeakModule p where
  field :=
    { toFun a := (B.field a).restrict (p := p) (hB a)
      map_add' a b := VertexOperator.ext_ncoeff fun n ↦
        LinearMap.ext fun x ↦ Subtype.ext <| by simp
      map_smul' r a := VertexOperator.ext_ncoeff fun n ↦
        LinearMap.ext fun x ↦ Subtype.ext <| by simp }
  field_vacuum := by
    refine VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun x ↦ Subtype.ext ?_
    by_cases hn : n = -1 <;> simp [B.field_vacuum, hn]
  jacobi a b x m n r := by
    have map_sum (f : ℕ → p) :
        p.subtype (∑ᶠ i : ℕ, f i) = ∑ᶠ i : ℕ, p.subtype (f i) :=
      p.subtype.toAddMonoidHom.map_finsum_of_injective Subtype.val_injective f
    apply Subtype.val_injective
    -- Express the subtype inclusion as the submodule linear map so `map_sum` applies.
    -- Their underlying functions are definitionally equal.
    change p.subtype _ = p.subtype _
    rw [map_sum, map_sum]
    simpa using B.jacobi a b (x : M) m n r

/-- Each field of the restricted weak module is the restriction of its ambient field. -/
@[simp]
theorem restrict_field_apply (B : A.WeakModule M) (p : Submodule R M)
    (hB : B.IsStable p) (a : V) :
    (B.restrict p hB).field a =
      (B.field a).restrict (p := p) ((B.isStable_iff p).1 hB a) :=
  (rfl)

/-- The restricted mode acts as the original mode after inclusion into the ambient module. -/
theorem coe_ncoeff_restrict_apply (B : A.WeakModule M) (p : Submodule R M)
    (hB : B.IsStable p) (a : V) (n : ℤ) (x : p) :
    ((((B.restrict p hB).field a)[[n]]) x : M) = ((B.field a)[[n]]) x := by
  simp only [restrict_field_apply, VertexOperator.coe_ncoeff_restrict_apply]

end TauCeti.FormalVertexAxioms.WeakModule
