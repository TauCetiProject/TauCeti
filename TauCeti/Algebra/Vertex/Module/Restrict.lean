/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Basic
public import TauCeti.Algebra.Vertex.Module.Pullback
public import TauCeti.Algebra.Vertex.Restrict

/-!
# Restricting weak modules to stable subspaces

A subspace stable under every state mode carries restricted fields satisfying the full
module Jacobi identity. The source is the weak-submodule notion in Popov and Rastelli's
Lean_VOA project, `VOA/Modules/WeakModule.lean` at revision
faedf8eb9e3fe275d3ac09e645aac694e496e965. We reuse the native `Submodule` and
`VertexOperator.restrict` carriers.

The generated all-mode stable subspace is the smallest stable subspace containing a
given linear subspace. Its membership characterization, monotonicity and minimality
support reasoning about generated relations. Stability, restriction and stable closure
are compatible with pullback along a vertex-algebra morphism; a surjective state map
reflects stability and preserves the generated stable subspace.

Stable subspaces of a restricted weak module correspond to stable subspaces of the ambient
module, and generated stable subspaces may be computed in either.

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

/-- The intersection of two stable subspaces is stable. -/
theorem IsStable.inf {B : A.WeakModule M} {p q : Submodule R M} (hp : B.IsStable p)
    (hq : B.IsStable q) : B.IsStable (p ⊓ q) :=
  fun a n x hx ↦ ⟨hp a n x hx.1, hq a n x hx.2⟩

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

/-- A subspace of a restricted weak module is stable exactly when its image in the ambient
module is stable. -/
theorem isStable_restrict_iff (B : A.WeakModule M) (p : Submodule R M) (hp : B.IsStable p)
    (q : Submodule R p) : (B.restrict p hp).IsStable q ↔ B.IsStable (q.map p.subtype) := by
  simp only [isStable_iff]
  constructor
  · rintro h a n _ ⟨x, hx, rfl⟩
    exact ⟨_, h a n x hx, B.coe_ncoeff_restrict_apply p hp a n x⟩
  · intro h a n x hx
    obtain ⟨y, hy, hxy⟩ := h a n x ⟨x, hx, rfl⟩
    rwa [← Subtype.ext (hxy.trans (B.coe_ncoeff_restrict_apply p hp a n x).symm)]

/-- The part of a stable subspace lying in a stable subspace `p` is stable in the restricted
weak module on `p`. -/
theorem IsStable.comap_subtype {B : A.WeakModule M} {p q : Submodule R M} (hq : B.IsStable q)
    (hp : B.IsStable p) : (B.restrict p hp).IsStable (q.comap p.subtype) := by
  rw [isStable_iff]
  intro a n x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply, coe_ncoeff_restrict_apply]
  exact (B.isStable_iff q).1 hq a n x hx

/-- The smallest all-mode stable subspace containing a given linear subspace. -/
def stableClosure (B : A.WeakModule M) (p : Submodule R M) : Submodule R M :=
  sInf {q | p ≤ q ∧ B.IsStable q}

/-- The generated stable subspace contains its initial linear subspace. -/
theorem le_stableClosure (B : A.WeakModule M) (p : Submodule R M) :
    p ≤ B.stableClosure p :=
  le_sInf fun _ hq ↦ hq.1

/-- A vector belongs to the generated stable subspace exactly when it belongs to every
stable subspace containing the initial subspace. -/
theorem mem_stableClosure_iff (B : A.WeakModule M) (p : Submodule R M) (x : M) :
    x ∈ B.stableClosure p ↔
      ∀ q : Submodule R M, p ≤ q → B.IsStable q → x ∈ q := by
  rw [stableClosure, Submodule.mem_sInf]
  constructor
  · intro hx q hp hq
    exact hx q ⟨hp, hq⟩
  · intro hx q hq
    exact hx q hq.1 hq.2

/-- Every state mode preserves the generated stable subspace. -/
theorem isStable_stableClosure (B : A.WeakModule M) (p : Submodule R M) :
    B.IsStable (B.stableClosure p) := by
  rw [B.isStable_iff]
  intro a n x hx
  rw [mem_stableClosure_iff] at hx ⊢
  intro q hp hq
  exact (B.isStable_iff q).1 hq a n x (hx q hp hq)

/-- Minimality of the generated all-mode stable subspace. -/
theorem stableClosure_le (B : A.WeakModule M) (p q : Submodule R M)
    (hq : B.IsStable q) : B.stableClosure p ≤ q ↔ p ≤ q := by
  constructor
  · exact (B.le_stableClosure p).trans
  · intro hp
    exact sInf_le ⟨hp, hq⟩

/-- Enlarging the initial subspace enlarges its generated stable subspace. -/
theorem stableClosure_mono (B : A.WeakModule M) {p p' : Submodule R M} (h : p ≤ p') :
    B.stableClosure p ≤ B.stableClosure p' :=
  (B.stableClosure_le p _ (B.isStable_stableClosure p')).2
    (h.trans (B.le_stableClosure p'))

/-- Generating from an already stable subspace leaves it unchanged. -/
theorem stableClosure_eq (B : A.WeakModule M) (p : Submodule R M)
    (hp : B.IsStable p) : B.stableClosure p = p :=
  le_antisymm ((B.stableClosure_le p p hp).2 le_rfl) (B.le_stableClosure p)

/-- Generating a stable subspace inside a restricted weak module gives the same subspace as
generating it in the ambient module. -/
theorem map_subtype_stableClosure_restrict (B : A.WeakModule M) (p : Submodule R M)
    (hp : B.IsStable p) (q : Submodule R p) :
    ((B.restrict p hp).stableClosure q).map p.subtype = B.stableClosure (q.map p.subtype) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,
      stableClosure_le _ _ _ ((B.isStable_stableClosure _).comap_subtype hp),
      ← Submodule.map_le_iff_le_comap]
    exact B.le_stableClosure _
  · rw [stableClosure_le _ _ _
      ((B.isStable_restrict_iff p hp _).1 ((B.restrict p hp).isStable_stableClosure q))]
    exact Submodule.map_mono ((B.restrict p hp).le_stableClosure q)

section Pullback

variable {W : Type*} [AddCommGroup W] [Module R W] {C : FormalVertexAxioms R W}

/-- Stable subspaces remain stable when the state fields are pulled back. -/
theorem isStable_pullback (B : C.WeakModule M) (f : A.Hom C)
    (p : Submodule R M) (hB : B.IsStable p) : (B.pullback f).IsStable p := by
  rw [(B.pullback f).isStable_iff]
  intro a n x hx
  simpa only [pullback_field, LinearMap.comp_apply, FormalVertexAxioms.Hom.coe_toLinearMap]
    using (B.isStable_iff p).1 hB (f a) n x hx

/-- A surjective state map reflects stability under every state mode. -/
theorem isStable_pullback_iff (B : C.WeakModule M) (f : A.Hom C)
    (hf : Function.Surjective f) (p : Submodule R M) :
    (B.pullback f).IsStable p ↔ B.IsStable p := by
  rw [(B.pullback f).isStable_iff p, B.isStable_iff p]
  constructor
  · intro h a n x hx
    obtain ⟨b, rfl⟩ := hf a
    simpa only [pullback_field, LinearMap.comp_apply, FormalVertexAxioms.Hom.coe_toLinearMap]
      using h b n x hx
  · intro h a n x hx
    simpa only [pullback_field, LinearMap.comp_apply, FormalVertexAxioms.Hom.coe_toLinearMap]
      using h (f a) n x hx

/-- Stable-subspace restriction commutes with change of vertex algebra. -/
theorem pullback_restrict (B : C.WeakModule M) (f : A.Hom C)
    (p : Submodule R M) (hB : B.IsStable p) :
    (B.restrict p hB).pullback f = (B.pullback f).restrict p (B.isStable_pullback f p hB) := by
  refine WeakModule.ext_ncoeff fun a n x ↦ ?_
  apply Subtype.val_injective
  simp only [pullback_field, LinearMap.comp_apply, FormalVertexAxioms.Hom.coe_toLinearMap,
    coe_ncoeff_restrict_apply]

/-- Pullback can only decrease the stable subspace generated by the same initial vectors. -/
theorem stableClosure_pullback_le (B : C.WeakModule M) (f : A.Hom C)
    (p : Submodule R M) : (B.pullback f).stableClosure p ≤ B.stableClosure p :=
  ((B.pullback f).stableClosure_le p (B.stableClosure p)
    (B.isStable_pullback f _ (B.isStable_stableClosure p))).2 (B.le_stableClosure p)

/-- Surjective change of state algebra preserves the generated all-mode stable subspace. -/
theorem stableClosure_pullback (B : C.WeakModule M) (f : A.Hom C)
    (hf : Function.Surjective f) (p : Submodule R M) :
    (B.pullback f).stableClosure p = B.stableClosure p := by
  apply le_antisymm (B.stableClosure_pullback_le f p)
  exact (B.stableClosure_le p _
    ((B.isStable_pullback_iff f hf _).1 ((B.pullback f).isStable_stableClosure p))).2
    ((B.pullback f).le_stableClosure p)

end Pullback

end TauCeti.FormalVertexAxioms.WeakModule
