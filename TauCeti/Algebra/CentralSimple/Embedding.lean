/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CentralSimple.Index
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.CentralSimple.Subfield
import TauCeti.Algebra.CentralSimple.Wedderburn
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Embeddings of fields into central simple algebras

Let `A` be a finite-dimensional central simple algebra over a field `K`. The simple `A`-module has
dimension `deg K A * index K A` over `K`, and so this number divides the dimension of every
`A`-module. This file deduces the criterion for a finite field extension `L` of `K` to embed in `A`:
the product of `[L : K]` with the index of `L ⊗[K] A` has to divide the degree of `A`.

An embedding of `L` makes `A` a module over `L ⊗[K] A` of dimension `(deg K A)² / [L : K]` over `L`,
which gives the divisibility. If the divisibility holds, `L ⊗[K] A` has a module `V` of the
dimension of `A` over `K`. As an `A`-module it is the regular one, and `L` acts on it by `A`-linear
maps, that is, by right multiplications.

## Main results

* `TauCeti.Algebra.finrank_of_isSimpleModule`: the dimension of the simple module.
* `TauCeti.Algebra.deg_mul_index_dvd_finrank`: it divides the dimension of every module.
* `TauCeti.Algebra.nonempty_algHom_iff_finrank_mul_index_dvd_deg`: the criterion for an embedding.
* `TauCeti.Algebra.IsSplittingField.nonempty_algHom_iff_finrank_dvd_deg`: a splitting field embeds
  exactly when its degree divides the degree of the algebra.

## References

* C.-F. Yu, *Embeddings of fields into simple algebras over global fields*, arXiv:1105.2895,
  Theorem 2.5.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.Algebra

section Modules

variable (K A : Type*) [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A]

/-- **The dimension of the simple module.** Over a central simple `K`-algebra `A`, the simple module
has dimension `deg K A * index K A`. -/
theorem finrank_of_isSimpleModule (S : Type*) [AddCommGroup S] [Module K S] [Module A S]
    [IsScalarTower K A S] [IsSimpleModule A S] : finrank K S = deg K A * index K A := by
  obtain ⟨n, _, D, _, _, _, _, -, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  -- The columns `Dⁿ` are a simple module over `A ≃ Mₙ(D)`, so they are isomorphic to `S`.
  let _ : Module A (Fin n → D) := Module.compHom _ (e : A →+* Matrix (Fin n) (Fin n) D)
  have : IsScalarTower K A (Fin n → D) := e.toAlgHom.isScalarTower_compHom
  have : RingHomSurjective (e : A →+* Matrix (Fin n) (Fin n) D) := ⟨e.surjective⟩
  let l : (Fin n → D) →ₛₗ[(e : A →+* Matrix (Fin n) (Fin n) D)] (Fin n → D) :=
    { AddMonoidHom.id _ with map_smul' := fun _ _ ↦ rfl }
  have : IsSimpleModule A (Fin n → D) :=
    (l.isSimpleModule_iff_of_bijective Function.bijective_id).2 inferInstance
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have : IsSimpleModule A (⊤ : Submodule A S) := .congr Submodule.topEquiv
  obtain ⟨φ⟩ := IsIsotypicOfType.of_isSimpleRing A (Fin n → D) S ⊤
  rw [((Submodule.topEquiv.symm.trans φ).restrictScalars K).finrank_eq,
    deg_eq_mul_index_of_algEquiv_matrix e, index_eq_deg_of_algEquiv_matrix e,
    finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← deg_sq K D, sq, mul_assoc]

/-- **The dimension of a module over a central simple algebra** `A` is a multiple of
`deg K A * index K A`. For an infinite-dimensional module, `finrank` is zero. -/
theorem deg_mul_index_dvd_finrank (M : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] : deg K A * index K A ∣ finrank K M := by
  by_cases hM : FiniteDimensional K M
  · have : IsArtinianRing A := IsArtinianRing.of_finite K A
    have : Module.Finite A M := .of_restrictScalars_finite K A M
    obtain ⟨S, _⟩ := IsSemisimpleModule.exists_simple_submodule A A
    obtain ⟨n, ⟨φ⟩⟩ := (IsIsotypicOfType.of_isSimpleRing A S M).linearEquiv_fun
    rw [(φ.restrictScalars K).finrank_eq, finrank_pi_fintype, Finset.sum_const,
      finrank_of_isSimpleModule K A S]
    exact Dvd.intro_left _ rfl
  · rw [finrank_of_not_finite hM]
    exact dvd_zero _

end Modules

variable {K A L : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Embeddings of a field into a central simple algebra.** A finite extension `L` of `K` embeds in
the central simple `K`-algebra `A` exactly when `[L : K]` times the index of `L ⊗[K] A` divides the
degree of `A`. -/
theorem nonempty_algHom_iff_finrank_mul_index_dvd_deg :
    Nonempty (L →ₐ[K] A) ↔ finrank K L * index L (L ⊗[K] A) ∣ deg K A := by
  constructor
  · rintro ⟨f⟩
    have h := Nat.mul_dvd_mul_left (finrank K L)
      (deg_mul_index_dvd_finrank L (L ⊗[K] A) (BaseChangeModule f))
    rw [BaseChangeModule.finrank_mul_finrank, ← deg_sq K A, sq, deg_baseChange,
      Nat.mul_left_comm] at h
    exact Nat.dvd_of_mul_dvd_mul_left (deg_pos K A) h
  · rintro ⟨k, hk⟩
    have : IsArtinianRing (L ⊗[K] A) := IsArtinianRing.of_finite L (L ⊗[K] A)
    -- `V` is the sum of `k` copies of the simple module of `L ⊗[K] A`.
    obtain ⟨S, _⟩ := IsSemisimpleModule.exists_simple_submodule (L ⊗[K] A) (L ⊗[K] A)
    let V := Fin k → S
    let f : A →ₐ[K] Module.End K V :=
      (_root_.Algebra.lsmul K K V).comp
        (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A)
    let _ : Module A V := Module.compHom V f.toRingHom
    have := f.isScalarTower_compHom (M := V)
    have : SMulCommClass L A V := ⟨fun l a v ↦ smul_comm l (1 ⊗ₜ a : L ⊗[K] A) v⟩
    have : FiniteDimensional K V := Module.Finite.trans L V
    refine nonempty_algHom_of_finrank_eq V ?_
    rw [← finrank_mul_finrank K L V, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, finrank_of_isSimpleModule L (L ⊗[K] A) S, deg_baseChange,
      ← deg_sq K A, sq]
    nth_rw 3 [hk]
    ring

/-- **A splitting field embeds exactly when its degree divides the degree of the algebra.** -/
theorem IsSplittingField.nonempty_algHom_iff_finrank_dvd_deg (h : IsSplittingField K A L) :
    Nonempty (L →ₐ[K] A) ↔ finrank K L ∣ deg K A := by
  rw [nonempty_algHom_iff_finrank_mul_index_dvd_deg,
    (isSplittingField_self_iff_index_eq_one L (L ⊗[K] A)).1
      ((isSplittingField_baseChange_self_iff K A L).2 h), mul_one]

end TauCeti.Algebra
