/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.WordFiltration.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Prod
public import TauCeti.LinearAlgebra.TensorProduct.Filtration.Basic
import TauCeti.Algebra.WordFiltration.TensorProduct

/-!
# Degrees under maps and products of symmetric algebras

The degree filtration of a symmetric algebra is the word filtration of its generators
`SymmetricAlgebra.ι`. A linear map `f : M → N` preserves degrees under
`SymmetricAlgebra.map f : S(M) → S(N)`, and a linear equivalence does so in both directions
(`TauCeti.SymmetricAlgebra.map_mem_wordFiltration_iff`). The algebra equivalence
`SymmetricAlgebra.prodEquiv : S(M × N) ≃ S(M) ⊗ S(N)` carries degree to total degree, for the
degree filtrations of the two factors
(`TauCeti.SymmetricAlgebra.prodEquiv_mem_tensorFiltration_iff`), as the word filtration of the
generators `x ⊗ 1 + 1 ⊗ y` of a tensor product is the total filtration
(`TauCeti.Algebra.wordFiltration_tensorGenerators`).

## Main results

* `TauCeti.SymmetricAlgebra.map_mem_wordFiltration`,
  `TauCeti.SymmetricAlgebra.map_mem_wordFiltration_iff`: induced maps preserve degrees.
* `TauCeti.SymmetricAlgebra.prodEquiv_mem_tensorFiltration_iff`: `S(M × N) ≃ S(M) ⊗ S(N)`
  identifies degree with total degree.
-/

public section

open scoped TensorProduct

namespace TauCeti.SymmetricAlgebra

open TauCeti.Algebra

section

variable {K : Type*} [CommSemiring K]

/-- A linear map `f : M → N` preserves degrees under `S(M) → S(N)`. -/
theorem map_mem_wordFiltration {M N : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] (f : M →ₗ[K] N) {n : ℕ} {p : _root_.SymmetricAlgebra K M}
    (hp : p ∈ wordFiltration (_root_.SymmetricAlgebra.ι K M) n) :
    _root_.SymmetricAlgebra.map K f p ∈ wordFiltration (_root_.SymmetricAlgebra.ι K N) n :=
  TauCeti.Algebra.map_mem_wordFiltration _ _ _ (fun m ↦ by
    rw [_root_.SymmetricAlgebra.map_apply_ι]; exact apply_mem_wordFiltration_one _ _) hp

/-- A linear equivalence `e : M ≃ N` preserves degrees under `S(M) ≃ S(N)`, in both directions. -/
theorem map_mem_wordFiltration_iff {M N : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] (e : M ≃ₗ[K] N) {n : ℕ} {p : _root_.SymmetricAlgebra K M} :
    _root_.SymmetricAlgebra.map K e.toLinearMap p ∈
        wordFiltration (_root_.SymmetricAlgebra.ι K N) n ↔
      p ∈ wordFiltration (_root_.SymmetricAlgebra.ι K M) n := by
  refine ⟨fun h ↦ ?_, map_mem_wordFiltration _⟩
  have := map_mem_wordFiltration e.symm.toLinearMap h
  rwa [← AlgHom.comp_apply, _root_.SymmetricAlgebra.map_comp_map, ← LinearEquiv.coe_trans,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, _root_.SymmetricAlgebra.map_id,
    AlgHom.id_apply] at this

/-- **`S(M × N) ≃ S(M) ⊗ S(N)` carries degree to total degree**: `q ∈ S(M × N)` has degree at most
`n` exactly when its image has total degree at most `n` for the degree filtrations of the
factors. -/
theorem prodEquiv_mem_tensorFiltration_iff {M N : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] {n : ℕ} {q : _root_.SymmetricAlgebra K (M × N)} :
    _root_.SymmetricAlgebra.prodEquiv K M N q ∈
        tensorFiltration (wordFiltration (_root_.SymmetricAlgebra.ι K M))
          (wordFiltration (_root_.SymmetricAlgebra.ι K N)) n ↔
      q ∈ wordFiltration (_root_.SymmetricAlgebra.ι K (M × N)) n := by
  rw [← wordFiltration_tensorGenerators, ← map_wordFiltration_eq_of_surjective
    (_root_.SymmetricAlgebra.ι K (M × N)) LinearMap.id
    Function.surjective_id (_root_.SymmetricAlgebra.prodEquiv K M N).toAlgHom _ (by
      ext x <;> simp [tensorGenerators_apply, _root_.SymmetricAlgebra.prodEquiv_ι])]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ (_root_.SymmetricAlgebra.prodEquiv K M N).injective hxy ▸ hy,
    fun h ↦ ⟨q, h, rfl⟩⟩

end

end TauCeti.SymmetricAlgebra
