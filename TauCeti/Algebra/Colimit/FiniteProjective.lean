/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Directed
public import Mathlib.RingTheory.Finiteness.Cardinality
public import TauCeti.RingTheory.Subring.Basic

/-!
# Finite projective modules over directed unions of subrings

Let a commutative ring `R` be the union of a monotone family of subrings `S i`. A finite projective
`R`-module is the image of an idempotent matrix whose entries lie in one member `S j`.
The proof lifts the entries of an idempotent matrix of a split finite free presentation.
The inclusions into `R` are injective, so the idempotent equation also holds over `S j`.

## Main results

* `TauCeti.DirectLimit.exists_isIdempotentElem_range_of_finite_projective`: a finite projective
  module over the union of a monotone family of subrings is isomorphic to the range of an
  idempotent matrix over one member of the family.

## References

* B. Poonen, *Rational Points on Varieties* (2017), Corollary 6.6.11.
-/

public section

namespace TauCeti.DirectLimit

/-- A finite projective module over a ring that is the union of a monotone family of subrings
is isomorphic to the range of an idempotent matrix whose entries lie in one member of the family. -/
theorem exists_isIdempotentElem_range_of_finite_projective {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {R : Type*} [CommRing R] (S : ι → Subring R)
    (hS : Monotone S) (hcover : ⨆ i, S i = ⊤) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (i : ι) (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e : Matrix κ κ (S i)),
      IsIdempotentElem e ∧
      Nonempty (M ≃ₗ[R] LinearMap.range (Matrix.toLin' (e.map (S i).subtype))) := by
  -- The matrix functions need commutativity, which holds for `R` here.
  -- A finite free presentation `f` of `M` with a section `s`, so that `f ∘ s = id`.
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hfs : ∀ a, f (s a) = a := fun a => LinearMap.congr_fun hs a
  set E : Matrix (Fin n) (Fin n) R := LinearMap.toMatrix' (s ∘ₗ f) with hEdef
  have hEE : E * E = E := by
    rw [hEdef, ← LinearMap.toMatrix'_comp]
    congr 1
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, hfs]
  -- Every entry lies in the union `⨆ i, S i = ⊤`. The finitely many entries lie in one `S j`.
  obtain ⟨j, hj⟩ := Subring.exists_forall_mem_of_directed hS.directed_le
    (fun p : Fin n × Fin n =>
      (⟨E p.1 p.2, (by rw [hcover]; exact Subring.mem_top _)⟩ : ↥(⨆ i, S i)))
  have hEmem : ∀ a b, E a b ∈ S j := fun a b => hj (a, b)
  let e : Matrix (Fin n) (Fin n) (S j) := fun a b => ⟨E a b, hEmem a b⟩
  have he : e.map (S j).subtype = E := rfl
  -- The inclusion `S j → R` is injective, so the idempotent equation holds over `S j`.
  have hidem : IsIdempotentElem e := by
    change e * e = e
    have key : (e * e).map (S j).subtype = e.map (S j).subtype := by
      rw [Matrix.map_mul, he, hEE]
    ext a b
    -- The goal is already `↑((e * e) a b) = ↑(e a b)`. It agrees with `key` by unfolding
    -- `Matrix.map`, so no injectivity step is needed.
    exact congrFun (congrFun key a) b
  -- `Matrix.toLin'` is the inverse of `LinearMap.toMatrix'`, so this holds by unfolding.
  have hlin : Matrix.toLin' (LinearMap.toMatrix' (s ∘ₗ f)) = s ∘ₗ f :=
    LinearEquiv.symm_apply_apply LinearMap.toMatrix' _
  have hrange : LinearMap.range (Matrix.toLin' (e.map (S j).subtype)) = LinearMap.range s := by
    rw [he, hEdef, hlin, LinearMap.range_comp, LinearMap.range_eq_top.2 hf,
      LinearMap.range_eq_map]
  have hsinj : Function.Injective s := Function.LeftInverse.injective hfs
  exact ⟨j, Fin n, inferInstance, inferInstance, e, hidem,
    ⟨(LinearEquiv.ofInjective s hsinj).trans (LinearEquiv.ofEq _ _ hrange.symm)⟩⟩

end TauCeti.DirectLimit
