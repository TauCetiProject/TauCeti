/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SpecialLinear.BaseChange
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal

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
  have hu : (baseChangeEquiv R B (Fin (m + 1))
      ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u)).val.IsDiag := by
    induction u with
    | add u v hu hv =>
      rw [map_add, map_add, AddMemClass.coe_add]
      exact hu.add hv
    | tmul b x =>
      intro i j hij
      simp [(mem_specialLinearDiagonalCartan_iff m R _).1 x.property hij]
  rw [slDiagonalEntries_eq_diag, hu.diagonal_diag]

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

/-- The linear equivalence which takes the simple coroots over `R` to those over `B` is the
restriction of `LieAlgebra.SpecialLinear.baseChangeEquiv`. -/
private theorem coe_equiv_specialLinearDiagonalCartanBasis
    (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    (((specialLinearDiagonalCartanBasis m R).baseChange B).equiv
        (specialLinearDiagonalCartanBasis m B) (.refl _) u : sl (Fin (m + 1)) B) =
      baseChangeEquiv R B (Fin (m + 1))
        ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u) := by
  let b := (specialLinearDiagonalCartanBasis m R).baseChange B
  refine LinearMap.congr_fun (f := (specialLinearDiagonalCartan m B).incl.toLinearMap ∘ₗ
    (b.equiv (specialLinearDiagonalCartanBasis m B) (.refl _)).toLinearMap)
    (g := (baseChangeEquiv R B (Fin (m + 1))).toLieHom.toLinearMap ∘ₗ
      (specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B) (b.ext fun i ↦ ?_) u
  refine Subtype.ext ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
  simp [b, val_singleSubSingle, Matrix.map_sub]

variable (R B m) in
/-- **Extension of scalars of the diagonal Cartan subalgebra**: the isomorphism of Lie algebras over
`B` from `B ⊗ H` onto the algebra of diagonal matrices in `sl (Fin (m + 1)) B`. It is the
restriction of `LieAlgebra.SpecialLinear.baseChangeEquiv`
(`TauCeti.coe_specialLinearDiagonalCartanBaseChangeEquiv`). -/
noncomputable def specialLinearDiagonalCartanBaseChangeEquiv :
    B ⊗[R] specialLinearDiagonalCartan m R ≃ₗ⁅B⁆ specialLinearDiagonalCartan m B where
  __ := ((specialLinearDiagonalCartanBasis m R).baseChange B).equiv
    (specialLinearDiagonalCartanBasis m B) (.refl _)
  map_lie' {u v} := Subtype.ext <| by
    rw [LieSubalgebra.coe_bracket]
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
      coe_equiv_specialLinearDiagonalCartanBasis, ← LieHom.coe_baseChange, LieHom.coe_toLinearMap,
      LieHom.map_lie, LieEquiv.map_lie]

/-- The extension of scalars of the diagonal Cartan subalgebra is compatible with that of
`sl (Fin (m + 1)) R`. -/
@[simp]
theorem coe_specialLinearDiagonalCartanBaseChangeEquiv
    (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    (specialLinearDiagonalCartanBaseChangeEquiv R B m u : sl (Fin (m + 1)) B) =
      baseChangeEquiv R B (Fin (m + 1))
        ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u) :=
  coe_equiv_specialLinearDiagonalCartanBasis u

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
