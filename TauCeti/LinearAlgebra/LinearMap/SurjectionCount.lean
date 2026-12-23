/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.LittleWedderburn
import TauCeti.LinearAlgebra.LinearIndependent.Card
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Counting surjective linear maps

Over any ring, a surjection `M → N` is a submodule of `M` with an isomorphism from the quotient
to `N`, so `TauCeti.natCard_linearMap_surjective_eq_mul` expresses the number of surjections
through the number of submodules of `M` with quotient isomorphic to `N` and the order of the
automorphism group of `N`.

Over a finite field, `TauCeti.natCard_linearMap_surjective` counts surjective `LinearMap`s between
finite-dimensional vector spaces. Taking the target to be a prescribed column space gives the
number of matrices with that image. Mathlib's `littleWedderburn` supplies commutativity,
`Matrix.toLin_surjective_iff_linearIndependent_row` identifies the surjectivity condition in
coordinates, and `TauCeti.natCard_linearIndependent` gives the independent-row count.
-/

public section

namespace TauCeti

open Module Submodule

section Ring

variable {R : Type*} [Ring R]

/-- **Surjections, quotients and automorphisms.** A surjection `M → N` is a submodule `L` of `M`,
its kernel, with an isomorphism `M ⧸ L ≃ N`, and these isomorphisms are a torsor under the
automorphisms of `N`. So the number of surjections `M → N` is the number of submodules with
quotient isomorphic to `N` times the number of automorphisms of `N`. -/
theorem natCard_linearMap_surjective_eq_mul (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    Nat.card {f : M →ₗ[R] N // Function.Surjective f} =
      Nat.card {L : Submodule R M // Nonempty ((M ⧸ L) ≃ₗ[R] N)} * Nat.card (N ≃ₗ[R] N) := by
  rw [← Nat.card_prod]
  refine (Nat.card_eq_of_bijective (fun p : {L : Submodule R M // Nonempty ((M ⧸ L) ≃ₗ[R] N)} ×
    (N ≃ₗ[R] N) ↦ (⟨(p.fst.property.some.trans p.snd : (M ⧸ p.fst.val) →ₗ[R] N) ∘ₗ p.fst.val.mkQ,
      (p.fst.property.some.trans p.snd).surjective.comp p.fst.val.mkQ_surjective⟩ :
        {f : M →ₗ[R] N // Function.Surjective f})) ⟨?_, ?_⟩).symm
  · rintro ⟨L, e⟩ ⟨L', e'⟩ h
    have h' := congrArg Subtype.val h
    dsimp only at h'
    have hL : L = L' := Subtype.ext <| by
      have := congrArg LinearMap.ker h'
      rwa [LinearEquiv.ker_comp, LinearEquiv.ker_comp, ker_mkQ, ker_mkQ] at this
    subst hL
    refine Prod.ext rfl (LinearEquiv.ext fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := L.property.some.surjective x
    obtain ⟨m, rfl⟩ := L.val.mkQ_surjective y
    exact LinearMap.congr_fun h' m
  · rintro ⟨f, hf⟩
    let e : (M ⧸ LinearMap.ker f) ≃ₗ[R] N := f.quotKerEquivOfSurjective hf
    refine ⟨(⟨LinearMap.ker f, ⟨e⟩⟩, (Nonempty.some ⟨e⟩).symm.trans e), Subtype.ext ?_⟩
    ext m
    simp [e]

end Ring

/-- Over a finite division ring of order `q`, the number of surjections from dimension `n` to
dimension `r` is `∏_{i<r} (q^n - q^i)`, with subtraction in `ℕ`. -/
theorem natCard_linearMap_surjective (K V W : Type*) [DivisionRing K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card {f : V →ₗ[K] W // Function.Surjective f} =
      ∏ i : Fin (finrank K W), (Nat.card K ^ finrank K V - Nat.card K ^ i.val) := by
  classical
  let : Field K := littleWedderburn K
  let v := finBasis K V
  let w := finBasis K W
  let e := (Matrix.toLin v w).toEquiv.subtypeEquiv
    (p := fun A ↦ LinearIndependent K A.row) (q := fun f : V →ₗ[K] W ↦ Function.Surjective f)
    (fun A ↦ (A.toLin_surjective_iff_linearIndependent_row v w).symm)
  let rows := (Matrix.rowEquiv (Fin (finrank K W)) (Fin (finrank K V)) K).subtypeEquiv
    (q := fun s ↦ LinearIndependent K s) (fun A ↦ by rw [Matrix.coe_rowEquiv])
  rw [Nat.card_congr (e.symm.trans rows), natCard_linearIndependent, Nat.card_fin, finrank_fin_fun]

end TauCeti
