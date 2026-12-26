/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CentralSimple.Index
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.CentralSimple.Subfield
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Embeddings of fields into central simple algebras

Let `A` be a finite-dimensional central simple algebra over a field `K`. The number
`deg K A * index K A` divides the dimension over `K` of every `A`-module, by
`TauCeti.Algebra.deg_mul_index_dvd_finrank`. This file deduces the criterion for a field extension
`L` of `K` to embed in `A`:
the product of `[L : K]` with the index of `L ⊗[K] A` has to divide the degree of `A`.

An embedding of `L` makes `A` a module over `L ⊗[K] A` of dimension `(deg K A)² / [L : K]` over `L`,
which gives the divisibility. If the divisibility holds, `L ⊗[K] A` has a module `V` of the
dimension of `A` over `K`. As an `A`-module it is the regular one, and `L` acts on it by `A`-linear
maps, that is, by right multiplications.

## Main results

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

section CentralSimple

variable {K A L : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A] [Field L] [Algebra K L]

/-- **Embeddings of a field into a central simple algebra.** An extension `L` of `K` embeds in
the central simple `K`-algebra `A` exactly when `[L : K]` times the index of `L ⊗[K] A` divides the
degree of `A`. -/
theorem nonempty_algHom_iff_finrank_mul_index_dvd_deg :
    Nonempty (L →ₐ[K] A) ↔ finrank K L * index L (L ⊗[K] A) ∣ deg K A := by
  constructor
  · rintro ⟨f⟩
    have : FiniteDimensional K L :=
      FiniteDimensional.of_injective f.toLinearMap f.toRingHom.injective
    have h := Nat.mul_dvd_mul_left (finrank K L)
      (deg_mul_index_dvd_finrank L (L ⊗[K] A) (BaseChangeModule f))
    rw [BaseChangeModule.finrank_mul_finrank, ← deg_sq K A, sq, deg_baseChange,
      Nat.mul_left_comm] at h
    exact Nat.dvd_of_mul_dvd_mul_left (deg_pos K A) h
  · rintro ⟨k, hk⟩
    have : FiniteDimensional K L := Module.finite_of_finrank_pos <| Nat.pos_of_ne_zero fun h0 ↦
      (deg_pos K A).ne' (by rw [hk, h0, zero_mul, zero_mul])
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
    refine nonempty_algHom_of_finrank_eq V ?_
    rw [← finrank_mul_finrank K L V, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, finrank_of_isSimpleModule L (L ⊗[K] A) S, deg_baseChange,
      ← deg_sq K A, sq]
    nth_rw 3 [hk]
    ring

end CentralSimple

/-- **A splitting field embeds exactly when its degree divides the degree of the algebra.** Central
simplicity and finite-dimensionality of `A` need not be assumed, because they follow from the
splitting. -/
theorem IsSplittingField.nonempty_algHom_iff_finrank_dvd_deg {K A L : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A] [Field L] [Algebra K L] (h : IsSplittingField K A L) :
    Nonempty (L →ₐ[K] A) ↔ finrank K L ∣ deg K A := by
  have := h.isCentral
  have := h.isSimpleRing
  have := h.finiteDimensional
  rw [nonempty_algHom_iff_finrank_mul_index_dvd_deg,
    (isSplittingField_self_iff_index_eq_one L (L ⊗[K] A)).1
      ((isSplittingField_baseChange_self_iff K A L).2 h), mul_one]

end TauCeti.Algebra
