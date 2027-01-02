/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Collecting isomorphic summands of a finite biproduct

A finite biproduct `⨁ P` can be rewritten by collecting isomorphic summands: it is a biproduct of
powers of pairwise nonisomorphic objects, each of them one of the `P i`, with nonzero exponents
(`TauCeti.exists_iso_biproduct_sigma_pairwise_isEmpty_iso`). This needs no hypothesis on the
summands.

The biproduct of the powers `P i ^ n i` is written as one biproduct over a sigma type,
`⨁ fun p : Σ i, Fin (n i) ↦ P p.1`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C]

/-- **Collecting isomorphic summands.** A finite biproduct is isomorphic to a biproduct of powers
of pairwise nonisomorphic objects with nonzero exponents, where the objects are among the
summands. -/
theorem exists_iso_biproduct_sigma_pairwise_isEmpty_iso [HasZeroMorphisms C]
    [HasFiniteBiproducts C] {ι : Type w} [Finite ι] (P : ι → C) :
    ∃ (r : ℕ) (s : Fin r → ι) (n : Fin r → ℕ), (∀ k, n k ≠ 0) ∧
      (Pairwise fun k l ↦ IsEmpty (P (s k) ≅ P (s l))) ∧
      Nonempty (⨁ P ≅ ⨁ fun p : Σ k, Fin (n k) ↦ P (s p.1)) := by
  classical
  -- `c i` is the isomorphism class of `P i`; its values are numbered by `Fin r`.
  let c := Set.rangeFactorization (toSkeleton ∘ P)
  have hc : Function.Surjective c := Set.rangeFactorization_surjective
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range (toSkeleton ∘ P))
  let s : Fin r → ι := fun k ↦ Function.surjInv hc (e.symm k)
  have hs (k : Fin r) : c (s k) = e.symm k := Function.surjInv_eq hc _
  have hiso (i j : ι) : c i = c j ↔ Nonempty (P i ≅ P j) :=
    Subtype.ext_iff.trans toSkeleton_eq_toSkeleton_iff
  let n : Fin r → ℕ := fun k ↦ Nat.card {i // e (c i) = k}
  let σ : ι ≃ Σ k, Fin (n k) := (Equiv.sigmaFiberEquiv fun i ↦ e (c i)).symm.trans
    (Equiv.sigmaCongrRight fun k ↦ Finite.equivFin {i // e (c i) = k})
  have hσ (i) : (σ i).1 = e (c i) := by simp [σ, Equiv.sigmaFiberEquiv]
  refine ⟨r, s, n, fun k ↦ ?_, fun k l hkl ↦ ⟨fun φ ↦ hkl ?_⟩, ⟨biproduct.whiskerEquiv σ
    fun i ↦ ((hiso _ _).mp ?_).some⟩⟩
  · have : Nonempty {i // e (c i) = k} := ⟨⟨s k, by rw [hs, e.apply_symm_apply]⟩⟩
    exact Nat.card_pos.ne'
  · exact e.symm.injective ((hs k).symm.trans (((hiso _ _).mpr ⟨φ⟩).trans (hs l)))
  · rw [hs, hσ, e.symm_apply_apply]

end TauCeti
