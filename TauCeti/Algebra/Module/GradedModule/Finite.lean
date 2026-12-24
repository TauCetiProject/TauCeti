/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Length
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.GradedAlgebra.FiniteType

/-!
# Finiteness of graded pieces of finitely generated graded modules

Let `A` be a semiring, `B = ⨁_{i : ℕ} ℬ i` a nonnegatively graded semiring whose pieces `ℬ i` are
`A`-submodules, and `M = ⨁_{d : ℤ} ℳ d` a finitely generated `ℤ`-graded `B`-module (allowing
generators of negative degree) whose pieces `ℳ d` are `A`-submodules, where a scalar of degree `i`
sends `ℳ j` into `ℳ (j + i)`. This file studies the pieces `ℳ d` as `A`-modules. The underlying
results that need no base semiring, namely finite homogeneous generation and vanishing of `ℳ d`
for all sufficiently negative `d`, are in
`TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators`.

If every `ℬ i` is a finite `A`-module, then every `ℳ d` is a finite `A`-module
(`TauCeti.GradedModule.moduleFinite_piece`), without any Noetherian hypothesis on `A`: each `ℳ d`
is the finite sum of images of scalar pieces under their action on homogeneous generators `g`.
For each `g`, only the pieces mapped to degree `d - deg g` contribute. The theorem applies to any
scalar grading indexed by a degree map to `ℤ` with finite fibers. Combining this with finite piece
size of finite-type `ℕ`-graded algebras yields `TauCeti.GradedModule.gradedPiecesFinite`. Over an
Artinian ring `A`, every piece `ℳ d` therefore has finite `A`-length
(`TauCeti.GradedModule.length_piece_ne_top`).

## Main results

* `TauCeti.GradedModule.moduleFinite_piece`: every graded piece of a finitely generated `ℤ`-graded
  module over a graded semiring with finite pieces is finite over the base.
* `TauCeti.GradedModule.gradedPiecesFinite`: every graded piece of a finitely generated `ℤ`-graded
  module over a finite-type `ℕ`-graded algebra with finite degree-zero part is finite over the
  base, and the pieces vanish below some degree.
* `TauCeti.GradedModule.length_piece_ne_top`: over an Artinian ring, every graded piece has finite
  length.
-/

public section

open DirectSum

namespace TauCeti.GradedModule

/-- **Finiteness of graded pieces.** Every graded piece of a finitely generated `ℤ`-graded module
over a graded semiring whose graded pieces are finite `A`-modules is itself a finite `A`-module.
The grading of the semiring is indexed through a degree map `e` to `ℤ` with finite fibers, which
covers `ℕ`-gradings (`e` the cast) and `ℤ`-gradings (`e` the identity). No Noetherian hypothesis
on `A` is needed. -/
theorem moduleFinite_piece {ιB A B M : Type*} [DecidableEq ιB] [Semiring A] [Semiring B]
    [Module A B] (ℬ : ιB → Submodule A B) [DirectSum.Decomposition ℬ]
    (hℬ : ∀ i, Module.Finite A (ℬ i))
    [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M]
    (ℳ : ℤ → Submodule A M) [DirectSum.Decomposition ℳ]
    (e : ιB → ℤ) (he : ∀ d, (e ⁻¹' {d}).Finite)
    (hgraded : ∀ (i : ιB) (j : ℤ) (b : B), b ∈ ℬ i → ∀ m ∈ ℳ j, b • m ∈ ℳ (j + e i)) (d : ℤ) :
    Module.Finite A (ℳ d) := by
  classical
  obtain ⟨G, hGmem, hGspan⟩ := exists_finset_homogeneous_span (B := B) ℳ
  -- For each generator `p ∈ G` and each degree `i` with `p.1 + e i = d`, map `ℬ i` into `M` by
  -- `b ↦ b • p.2`. There are finitely many such indices `i`.
  let φ (p : G) (i : ιB) : ℬ i →ₗ[A] M :=
    { toFun := fun b ↦ (b : B) • p.val.2
      map_add' := fun b₁ b₂ ↦ add_smul _ _ _
      map_smul' := fun a b ↦ by simp [smul_assoc] }
  let U : Submodule A M := ⨆ p : G, ⨆ i : e ⁻¹' {d - p.val.1}, LinearMap.range (φ p i)
  have hU_fg : U.FG := Submodule.fg_iSup _ fun p ↦ by
    have := (he (d - p.val.1)).to_subtype
    refine Submodule.fg_iSup _ fun i ↦ ?_
    have := hℬ i
    exact Submodule.fg_range (φ p i)
  have hU_eq : U = ℳ d := by
    refine le_antisymm (iSup_le fun p ↦ iSup_le fun ⟨i, hi⟩ ↦ ?_) fun m hm ↦ ?_
    · rintro _ ⟨b, rfl⟩
      have h := hgraded i p.val.1 b b.property p.val.2 (hGmem p.val p.property)
      rwa [Set.mem_singleton_iff.1 hi, add_sub_cancel] at h
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp
        (hGspan ▸ Submodule.mem_top : m ∈ Submodule.span B (Set.range fun p : G ↦ p.val.2))
      rw [← decompose_of_mem_same ℳ hm, coe_decompose_sum]
      refine Submodule.sum_mem U fun p _ ↦ ?_
      rw [← smulAddHom_apply, ← AddMonoidHom.flip_apply,
        decompose_map_eq_sum ℬ ℳ _ (fun i ↦ p.val.1 + e i)
          (fun i b hb ↦ hgraded i _ b hb _ (hGmem p.val p.property))]
      refine Submodule.sum_mem U fun i hi ↦ ?_
      have hi' : e i = d - p.val.1 := eq_sub_of_add_eq' (Finset.mem_filter.1 hi).2
      exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem ⟨i, hi'⟩
        ⟨decompose ℬ (c p) i, rfl⟩)
  exact Module.Finite.of_fg (hU_eq ▸ hU_fg)

/-- **Graded piece finiteness.** Every graded piece of a finitely generated `ℤ`-graded module over
a finite-type `ℕ`-graded algebra with finite degree-zero part is a finite `A`-module, and the
pieces vanish below some degree `d₀`. -/
theorem gradedPiecesFinite {A B M : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) [GradedAlgebra ℬ] [Algebra.FiniteType (ℬ 0) B]
    [Module.Finite A (ℬ 0)] [AddCommMonoid M] [Module A M] [Module B M]
    [IsScalarTower A B M] [Module.Finite B M] (ℳ : ℤ → Submodule A M)
    [DirectSum.Decomposition ℳ]
    (hgraded : ∀ (i : ℕ) (j : ℤ) (b : B), b ∈ ℬ i → ∀ m ∈ ℳ j, b • m ∈ ℳ (j + i)) :
    (∀ d, Module.Finite A (ℳ d)) ∧ ∃ d₀ : ℤ, ∀ d < d₀, ℳ d = ⊥ :=
  ⟨moduleFinite_piece ℬ (TauCeti.GradedAlgebra.moduleFinite_gradedPiece_of_finiteType ℬ) ℳ
      (↑) (fun d ↦ (Set.finite_singleton d).preimage Nat.cast_injective.injOn) hgraded,
    (exists_forall_lt_forall_mem_piece_eq_zero (b := 0) ℬ ℳ (↑) (fun i hi ↦ absurd hi (by omega))
      hgraded).imp fun _ h d hd ↦ (Submodule.eq_bot_iff _).mpr (h d hd)⟩

/-- Over an Artinian ring `A`, every graded piece of a finitely generated `ℤ`-graded module over an
`ℕ`-graded semiring with finite pieces has finite `A`-length. -/
theorem length_piece_ne_top {A B M : Type*} [Ring A] [IsArtinianRing A] [Semiring B]
    [Module A B] (ℬ : ℕ → Submodule A B) [DirectSum.Decomposition ℬ]
    (hℬ : ∀ i, Module.Finite A (ℬ i)) [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [Module.Finite B M] (ℳ : ℤ → Submodule A M)
    [DirectSum.Decomposition ℳ]
    (hgraded : ∀ (i : ℕ) (j : ℤ) (b : B), b ∈ ℬ i → ∀ m ∈ ℳ j, b • m ∈ ℳ (j + i)) (d : ℤ) :
    Module.length A (ℳ d) ≠ ⊤ := by
  have : Module.Finite A (ℳ d) := moduleFinite_piece ℬ hℬ ℳ (↑)
    (fun d ↦ (Set.finite_singleton d).preimage Nat.cast_injective.injOn) hgraded d
  exact Module.length_ne_top_iff.mpr (TauCeti.isFiniteLength_of_finite A (ℳ d))

end TauCeti.GradedModule
