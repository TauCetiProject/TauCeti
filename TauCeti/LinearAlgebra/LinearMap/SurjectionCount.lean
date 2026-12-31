/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.LittleWedderburn
import TauCeti.LinearAlgebra.LinearIndependent.Card
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Counting surjective linear maps

Over any ring, a surjection `M → N` is a submodule of `M` with an isomorphism from the quotient
to `N`, so `TauCeti.natCard_linearMap_surjective_eq_mul` expresses the number of surjections
through the number of submodules of `M` with quotient isomorphic to `N` and the order of the
automorphism group of `N`. `TauCeti.natCard_linearMap_surjective_ker_eq_mul` does the same for the
surjections whose kernel lies in a prescribed family of submodules. A linear map `R ^ k → M` is a
`k`-tuple of elements of `M`, surjective when the tuple generates `M`, and for a finite module `M`
few tuples do not: `TauCeti.two_pow_mul_natCard_span_range_ne_top_le` bounds their proportion by a
multiple of `2⁻ᵏ`.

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
automorphisms of `N`. So the number of surjections `M → N` whose kernel satisfies `P` is the number
of submodules satisfying `P` with quotient isomorphic to `N` times the number of automorphisms of
`N`. -/
theorem natCard_linearMap_surjective_ker_eq_mul (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : Submodule R M → Prop) :
    Nat.card {f : M →ₗ[R] N // Function.Surjective f ∧ P (LinearMap.ker f)} =
      Nat.card {L : Submodule R M // P L ∧ Nonempty ((M ⧸ L) ≃ₗ[R] N)} *
        Nat.card (N ≃ₗ[R] N) := by
  rw [← Nat.card_prod]
  refine (Nat.card_eq_of_bijective (fun p : {L : Submodule R M // P L ∧
      Nonempty ((M ⧸ L) ≃ₗ[R] N)} × (N ≃ₗ[R] N) ↦
    (⟨(p.fst.property.2.some.trans p.snd : (M ⧸ p.fst.val) →ₗ[R] N) ∘ₗ p.fst.val.mkQ,
      (p.fst.property.2.some.trans p.snd).surjective.comp p.fst.val.mkQ_surjective, by
        rw [LinearEquiv.ker_comp, ker_mkQ]
        exact p.fst.property.1⟩ :
        {f : M →ₗ[R] N // Function.Surjective f ∧ P (LinearMap.ker f)})) ⟨?_, ?_⟩).symm
  · rintro ⟨L, e⟩ ⟨L', e'⟩ h
    have h' := congrArg Subtype.val h
    dsimp only at h'
    have hL : L = L' := Subtype.ext <| by
      have := congrArg LinearMap.ker h'
      rwa [LinearEquiv.ker_comp, LinearEquiv.ker_comp, ker_mkQ, ker_mkQ] at this
    subst hL
    refine Prod.ext rfl (LinearEquiv.ext fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := L.property.2.some.surjective x
    obtain ⟨m, rfl⟩ := L.val.mkQ_surjective y
    exact LinearMap.congr_fun h' m
  · rintro ⟨f, hf, hP⟩
    let e : (M ⧸ LinearMap.ker f) ≃ₗ[R] N := f.quotKerEquivOfSurjective hf
    refine ⟨(⟨LinearMap.ker f, hP, ⟨e⟩⟩, (Nonempty.some ⟨e⟩).symm.trans e), Subtype.ext ?_⟩
    ext m
    simp [e]

/-- **Surjections, quotients and automorphisms.** The number of surjections `M → N` is the number
of submodules of `M` with quotient isomorphic to `N` times the number of automorphisms of `N`. -/
theorem natCard_linearMap_surjective_eq_mul (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    Nat.card {f : M →ₗ[R] N // Function.Surjective f} =
      Nat.card {L : Submodule R M // Nonempty ((M ⧸ L) ≃ₗ[R] N)} * Nat.card (N ≃ₗ[R] N) := by
  simpa using natCard_linearMap_surjective_ker_eq_mul (R := R) M N fun _ ↦ True

/-- **Few tuples do not generate.** Among the `k`-tuples of elements of a finite module `M`, those
which do not generate `M` make up a proportion of at most `2⁻ᵏ` times the number of submodules of
`M`: each of them lies in a proper submodule, which contains at most half of the elements of
`M`. -/
theorem two_pow_mul_natCard_span_range_ne_top_le (M : Type*) [AddCommGroup M] [Module R M]
    [Finite M] (k : ℕ) :
    2 ^ k * Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤} ≤
      Nat.card (Submodule R M) * Nat.card M ^ k := by
  have : Finite (Submodule R M) := .of_injective _ SetLike.coe_injective
  have hhalf (L : Submodule R M) (hL : L ≠ ⊤) : 2 * Nat.card L ≤ Nat.card M := by
    have h := L.toAddSubgroup.one_lt_index_of_ne_top fun h ↦ hL (toAddSubgroup_injective h)
    rw [← L.toAddSubgroup.card_mul_index, mul_comm]
    exact Nat.mul_le_mul_left _ h
  let g : {v : Fin k → M // span R (Set.range v) ≠ ⊤} →
      Σ L : {L : Submodule R M // L ≠ ⊤}, Fin k → L.val :=
    fun v ↦ ⟨⟨_, v.property⟩, fun i ↦ ⟨v.val i, subset_span ⟨i, rfl⟩⟩⟩
  have hg : Function.Injective g := fun v w h ↦ Subtype.ext <| funext fun i ↦
    congrArg (fun p : Σ L : {L : Submodule R M // L ≠ ⊤}, Fin k → L.val ↦ (p.snd i : M)) h
  have := Fintype.ofFinite {L : Submodule R M // L ≠ ⊤}
  calc 2 ^ k * Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤}
      ≤ 2 ^ k * ∑ L : {L : Submodule R M // L ≠ ⊤}, Nat.card L.val ^ k := by
        gcongr
        exact (Nat.card_le_card_of_injective g hg).trans_eq (by simp [Nat.card_sigma, Nat.card_fun])
    _ ≤ ∑ _L : {L : Submodule R M // L ≠ ⊤}, Nat.card M ^ k := by
        simp_rw [Finset.mul_sum, ← mul_pow]
        gcongr with L
        exact hhalf L.val L.property
    _ ≤ Nat.card (Submodule R M) * Nat.card M ^ k := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
        gcongr
        exact Finite.card_subtype_le _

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
