/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SpecialLinear.BaseChange
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal
import TauCeti.Algebra.Lie.BaseChange.Basic

/-!
# Extension of scalars of the diagonal Cartan subalgebra of `sl (Fin (m + 1))`

Let `H` be the algebra of diagonal matrices in `sl (Fin (m + 1)) R`
(`TauCeti.specialLinearDiagonalCartan`), and let `B` be a commutative `R`-algebra. An element `u` of
`B ⊗ H` has diagonal entries `u₀, …, uₘ ∈ B`, and its matrix over `B` is the diagonal matrix with
these entries. This identifies `B ⊗ H` with the algebra of diagonal matrices in
`sl (Fin (m + 1)) B`.

## Main definitions

* `TauCeti.slDiagonalEntries`: the diagonal entries of an element of `B ⊗ H`.
* `TauCeti.specialLinearDiagonalCartanBaseChangeEquiv`: the isomorphism of Lie algebras from `B ⊗ H`
  onto the algebra of diagonal matrices in `sl (Fin (m + 1)) B`.

## Main results

* `TauCeti.coe_baseChangeEquiv_baseChange_incl`: the matrix of an element of `B ⊗ H`.
* `TauCeti.slDiagonalEntries_rTensor` and `TauCeti.slDiagonalEntries_map`: the diagonal entries are
  natural in the coefficient algebra, also for linear maps such as derivations.
* `TauCeti.isBaseChange_specialLinearDiagonalCartan`: the diagonal matrices over `B` are the base
  change of those over `R`.
* `TauCeti.slDiagonalEntries_injective` and `TauCeti.exists_slDiagonalEntries_eq_iff`: an element of
  `B ⊗ H` is determined by its diagonal entries, which can be any tuple with sum zero.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Matrix
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {m : ℕ}

/-- The entrywise map takes diagonal matrices to diagonal matrices. -/
theorem map_incl_mem_specialLinearDiagonalCartan (x : specialLinearDiagonalCartan m R) :
    (SpecialLinear.map (Algebra.ofId R B)).comp (specialLinearDiagonalCartan m R).incl x ∈
      specialLinearDiagonalCartan m B := by
  rw [mem_specialLinearDiagonalCartan_iff, LieHom.comp_apply, coe_map_ofId]
  exact ((mem_specialLinearDiagonalCartan_iff m R _).1 x.property).map (map_zero _)

variable (R B m) in
/-- The diagonal matrices over `B` are the base change of those over `R`: the entrywise map takes
the simple coroots to the simple coroots. -/
theorem isBaseChange_specialLinearDiagonalCartan :
    IsBaseChange B
      (((SpecialLinear.map (Algebra.ofId R B)).comp (specialLinearDiagonalCartan m R).incl :
        specialLinearDiagonalCartan m R →ₗ[R] sl (Fin (m + 1)) B).codRestrict
          ((specialLinearDiagonalCartan m B).toSubmodule.restrictScalars R)
          map_incl_mem_specialLinearDiagonalCartan) :=
  (specialLinearDiagonalCartanBasis m R).isBaseChange_of_map_basis
    ((specialLinearDiagonalCartanBasis m B).map
      (Submodule.restrictScalarsEquiv R B _ (specialLinearDiagonalCartan m B).toSubmodule).symm) _
    fun i ↦ Subtype.ext <| Subtype.ext <| by
      rw [Module.Basis.map_apply, Submodule.restrictScalarsEquiv_symm_apply]
      simp [-coe_map, coe_map_ofId, val_singleSubSingle, Matrix.map_sub]

variable (R B m) in
/-- **Extension of scalars of the diagonal Cartan subalgebra**: the isomorphism of Lie algebras over
`B` from `B ⊗ H` onto the algebra of diagonal matrices in `sl (Fin (m + 1)) B`. It is the
restriction of `LieAlgebra.SpecialLinear.baseChangeEquiv`
(`TauCeti.coe_specialLinearDiagonalCartanBaseChangeEquiv`). -/
noncomputable def specialLinearDiagonalCartanBaseChangeEquiv :
    B ⊗[R] specialLinearDiagonalCartan m R ≃ₗ⁅B⁆ specialLinearDiagonalCartan m B :=
  (isBaseChange_specialLinearDiagonalCartan R B m).lieEquivOfCodRestrict

/-- The extension of scalars of the diagonal Cartan subalgebra is compatible with that of
`sl (Fin (m + 1)) R`. -/
@[simp]
theorem coe_specialLinearDiagonalCartanBaseChangeEquiv
    (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    (specialLinearDiagonalCartanBaseChangeEquiv R B m u : sl (Fin (m + 1)) B) =
      baseChangeEquiv R B (Fin (m + 1))
        ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u) := by
  have h : (specialLinearDiagonalCartan m B).incl.comp
      (specialLinearDiagonalCartanBaseChangeEquiv R B m).toLieHom =
        (baseChangeEquiv R B (Fin (m + 1))).toLieHom.comp
          (LieHom.baseChange B (specialLinearDiagonalCartan m R).incl) :=
    LieHom.baseChange_ext fun x ↦ Subtype.ext <| by
      simp [specialLinearDiagonalCartanBaseChangeEquiv, -coe_map, coe_map_ofId]
  rw [← LieHom.coe_baseChange, LieHom.coe_toLinearMap]
  simpa using DFunLike.congr_fun h u

variable (R B m) in
/-- **The diagonal entries** `u₀, …, uₘ ∈ B` of an element `u` of `B ⊗ H`, where `H` is the algebra
of diagonal matrices in `sl (Fin (m + 1)) R`. -/
noncomputable def slDiagonalEntries :
    B ⊗[R] specialLinearDiagonalCartan m R →ₗ[B] Fin (m + 1) → B :=
  diagLinearMap (Fin (m + 1)) B B ∘ₗ (sl (Fin (m + 1)) B).incl.toLinearMap ∘ₗ
    (baseChangeEquiv R B (Fin (m + 1))).toLieHom.toLinearMap ∘ₗ
      (specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B

/-- The diagonal entries of `u ∈ B ⊗ H` are those of its matrix over `B`. -/
theorem slDiagonalEntries_eq_diag (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    slDiagonalEntries R B m u = (baseChangeEquiv R B (Fin (m + 1))
      ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u)).val.diag := by
  simp [slDiagonalEntries]

/-- The matrix of `u ∈ B ⊗ H` is the diagonal matrix of its diagonal entries. -/
@[simp]
theorem coe_baseChangeEquiv_baseChange_incl (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    (baseChangeEquiv R B (Fin (m + 1))
      ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u)).val =
      diagonal (slDiagonalEntries R B m u) := by
  have hu := (mem_specialLinearDiagonalCartan_iff m B _).1
    (specialLinearDiagonalCartanBaseChangeEquiv R B m u).property
  rw [coe_specialLinearDiagonalCartanBaseChangeEquiv] at hu
  rw [slDiagonalEntries_eq_diag, hu.diagonal_diag]

/-- The diagonal entries of `b ⊗ x` are the products `b xᵢᵢ`. -/
@[simp]
theorem slDiagonalEntries_tmul (b : B) (x : specialLinearDiagonalCartan m R) (i : Fin (m + 1)) :
    slDiagonalEntries R B m (b ⊗ₜ x) i = b * algebraMap R B (x.val.val i i) := by
  simp [slDiagonalEntries]

/-- Let `g : B → B'` be an `R`-linear map between commutative `R`-algebras, for instance a
derivation of `B`. The diagonal entries of the image of `u` under `B ⊗ H → B' ⊗ H` are obtained by
applying `g` to those of `u`. -/
@[simp]
theorem slDiagonalEntries_rTensor {B' : Type*} [CommRing B'] [Algebra R B'] (g : B →ₗ[R] B')
    (u : B ⊗[R] specialLinearDiagonalCartan m R) (i : Fin (m + 1)) :
    slDiagonalEntries R B' m (g.rTensor (specialLinearDiagonalCartan m R) u) i =
      g (slDiagonalEntries R B m u i) := by
  have h := LieHom.baseChange_rTensor (specialLinearDiagonalCartan m R).incl g u
  simp only [← LieHom.coe_toLinearMap, LieHom.coe_baseChange] at h
  rw [slDiagonalEntries_eq_diag, h, coe_baseChangeEquiv_rTensor, slDiagonalEntries_eq_diag,
    diag_map, Function.comp_apply]

/-- The diagonal entries are natural in the coefficient algebra. -/
@[simp]
theorem slDiagonalEntries_map {B' : Type*} [CommRing B'] [Algebra R B'] (g : B →ₐ[R] B')
    (u : B ⊗[R] specialLinearDiagonalCartan m R) (i : Fin (m + 1)) :
    slDiagonalEntries R B' m (ExtendScalars.map g LieHom.id u) i =
      g (slDiagonalEntries R B m u i) := by
  rw [ExtendScalars.map_lieHomId_eq_rTensor, slDiagonalEntries_rTensor, AlgHom.coe_toLinearMap]

/-- The diagonal entries of an element of `B ⊗ H` have sum zero. -/
-- As `simp↓` it also applies before the entries of a given element are computed.
@[simp, simp↓]
theorem sum_slDiagonalEntries (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    ∑ i, slDiagonalEntries R B m u i = 0 := by
  rw [← trace_diagonal, ← coe_baseChangeEquiv_baseChange_incl, mem_sl_iff.1 (Subtype.property _)]

/-- The element of `B ⊗ H` which corresponds to a diagonal matrix `x` over `B` has the diagonal
entries of `x`. -/
@[simp]
theorem slDiagonalEntries_specialLinearDiagonalCartanBaseChangeEquiv_symm
    (x : specialLinearDiagonalCartan m B) :
    slDiagonalEntries R B m ((specialLinearDiagonalCartanBaseChangeEquiv R B m).symm x) =
      x.val.val.diag := by
  rw [← diag_diagonal (slDiagonalEntries R B m _), ← coe_baseChangeEquiv_baseChange_incl,
    ← coe_specialLinearDiagonalCartanBaseChangeEquiv, LieEquiv.apply_symm_apply]

variable (R B m) in
/-- An element of `B ⊗ H` is determined by its diagonal entries. -/
theorem slDiagonalEntries_injective : Function.Injective (slDiagonalEntries R B m) := by
  refine fun u v h ↦ (specialLinearDiagonalCartanBaseChangeEquiv R B m).injective
    (Subtype.ext (Subtype.ext ?_))
  simp [h]

/-- The tuples of diagonal entries of elements of `B ⊗ H` are the tuples with sum zero. -/
@[simp]
theorem exists_slDiagonalEntries_eq_iff {d : Fin (m + 1) → B} :
    (∃ u, slDiagonalEntries R B m u = d) ↔ ∑ i, d i = 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ sum_slDiagonalEntries u, fun hd ↦ ?_⟩
  let x : specialLinearDiagonalCartan m B :=
    ⟨⟨diagonal d, mem_sl_iff.2 (by rw [trace_diagonal, hd])⟩,
      (mem_specialLinearDiagonalCartan_iff m B _).2 (isDiag_diagonal d)⟩
  exact ⟨(specialLinearDiagonalCartanBaseChangeEquiv R B m).symm x, by simp [x]⟩

end TauCeti
