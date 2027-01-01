/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SpecialLinear.BaseChange
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal.Basic

/-!
# Extension of scalars of the diagonal Cartan subalgebra of `sl (Fin (m + 1))`

Let `H` be the algebra of diagonal matrices in `sl (Fin (m + 1)) R`
(`TauCeti.specialLinearDiagonalCartan`), and let `B` be a commutative `R`-algebra. An element `u` of
`B ⊗ H` has diagonal entries `u₀, …, uₘ ∈ B`, and its matrix over `B` is the diagonal matrix with
these entries.

## Main definitions

* `TauCeti.slDiagonalEntries`: the diagonal entries of an element of `B ⊗ H`.

## Main results

* `TauCeti.coe_baseChangeEquiv_baseChange_incl`: the matrix of an element of `B ⊗ H`.
* `TauCeti.slDiagonalEntries_map`: the diagonal entries are natural in the coefficient algebra.
* `TauCeti.slDiagonalEntries_injective` and `TauCeti.exists_slDiagonalEntries_eq_iff`: an element of
  `B ⊗ H` is determined by its diagonal entries, which can be any tuple with sum zero.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Matrix
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {m : ℕ}

variable (R B m) in
/-- **The diagonal entries** `u₀, …, uₘ ∈ B` of an element `u` of `B ⊗ H`, where `H` is the algebra
of diagonal matrices in `sl (Fin (m + 1)) R`. -/
noncomputable def slDiagonalEntries :
    B ⊗[R] specialLinearDiagonalCartan m R →ₗ[B] Fin (m + 1) → B :=
  diagLinearMap (Fin (m + 1)) B B ∘ₗ (sl (Fin (m + 1)) B).incl.toLinearMap ∘ₗ
    (baseChangeEquiv R B (Fin (m + 1))).toLieHom.toLinearMap ∘ₗ
      (specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B

/-- The matrix of `u ∈ B ⊗ H` is the diagonal matrix of its diagonal entries. -/
@[simp]
theorem coe_baseChangeEquiv_baseChange_incl (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    (baseChangeEquiv R B (Fin (m + 1))
      ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u)).val =
      diagonal (slDiagonalEntries R B m u) := by
  have hu : (baseChangeEquiv R B (Fin (m + 1))
      ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u)).val.IsDiag := by
    induction u with
    | add u v hu hv =>
      rw [map_add, map_add, AddMemClass.coe_add]
      exact hu.add hv
    | tmul b x =>
      intro i j hij
      simp [(mem_specialLinearDiagonalCartan_iff m R _).1 x.property hij]
  exact hu.diagonal_diag.symm

/-- The diagonal entries of `b ⊗ x` are the products `b xᵢᵢ`. -/
@[simp]
theorem slDiagonalEntries_tmul (b : B) (x : specialLinearDiagonalCartan m R) (i : Fin (m + 1)) :
    slDiagonalEntries R B m (b ⊗ₜ x) i = b * algebraMap R B (x.val.val i i) := by
  simp [slDiagonalEntries]

/-- The diagonal entries are natural in the coefficient algebra. -/
@[simp]
theorem slDiagonalEntries_map {B' : Type*} [CommRing B'] [Algebra R B'] (g : B →ₐ[R] B')
    (u : B ⊗[R] specialLinearDiagonalCartan m R) (i : Fin (m + 1)) :
    slDiagonalEntries R B' m (ExtendScalars.map g LieHom.id u) i =
      g (slDiagonalEntries R B m u i) := by
  induction u with
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]
  | tmul b x => simp

/-- The diagonal entries of an element of `B ⊗ H` have sum zero. -/
@[simp]
theorem sum_slDiagonalEntries (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    ∑ i, slDiagonalEntries R B m u i = 0 := by
  rw [← trace_diagonal, ← coe_baseChangeEquiv_baseChange_incl, mem_sl_iff.1 (Subtype.property _)]

/-- The matrices of the elements of `B ⊗ H` are the trace-zero diagonal matrices over `B`, each of
them for exactly one element, because the simple coroots over `R` go to those over `B`. -/
private theorem exists_linearEquiv_coe_eq_baseChangeEquiv :
    ∃ φ : B ⊗[R] specialLinearDiagonalCartan m R ≃ₗ[B] specialLinearDiagonalCartan m B, ∀ u,
      (φ u : sl (Fin (m + 1)) B) = baseChangeEquiv R B (Fin (m + 1))
        ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u) := by
  let b := (specialLinearDiagonalCartanBasis m R).baseChange B
  refine ⟨b.equiv (specialLinearDiagonalCartanBasis m B) (.refl _), fun u ↦ ?_⟩
  refine LinearMap.congr_fun (f := (specialLinearDiagonalCartan m B).incl.toLinearMap ∘ₗ
    (b.equiv (specialLinearDiagonalCartanBasis m B) (.refl _)).toLinearMap)
    (g := (baseChangeEquiv R B (Fin (m + 1))).toLieHom.toLinearMap ∘ₗ
      (specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B) (b.ext fun i ↦ ?_) u
  refine Subtype.ext ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
  simp [b, val_singleSubSingle, Matrix.map_sub]

variable (R B m) in
/-- An element of `B ⊗ H` is determined by its diagonal entries. -/
theorem slDiagonalEntries_injective : Function.Injective (slDiagonalEntries R B m) := by
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_coe_eq_baseChangeEquiv (R := R) (B := B) (m := m)
  refine fun u v h ↦ φ.injective (Subtype.ext (Subtype.ext ?_))
  rw [hφ, hφ, coe_baseChangeEquiv_baseChange_incl, coe_baseChangeEquiv_baseChange_incl, h]

/-- The tuples of diagonal entries of elements of `B ⊗ H` are the tuples with sum zero. -/
@[simp]
theorem exists_slDiagonalEntries_eq_iff {d : Fin (m + 1) → B} :
    (∃ u, slDiagonalEntries R B m u = d) ↔ ∑ i, d i = 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ sum_slDiagonalEntries u, fun hd ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_coe_eq_baseChangeEquiv (R := R) (B := B) (m := m)
  let x : specialLinearDiagonalCartan m B :=
    ⟨⟨diagonal d, mem_sl_iff.2 (by rw [trace_diagonal, hd])⟩,
      (mem_specialLinearDiagonalCartan_iff m B _).2 (isDiag_diagonal d)⟩
  refine ⟨φ.symm x, diagonal_injective ?_⟩
  rw [← coe_baseChangeEquiv_baseChange_incl, ← hφ, LinearEquiv.apply_symm_apply]

end TauCeti
