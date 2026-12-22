/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.LinearAlgebra.Pi

/-!
# Finitely generated modules over a discrete valuation ring

Mathlib's structure theorem `Module.equiv_free_prod_directSum` writes a finitely generated
module over a principal ideal domain as a free module plus a direct sum of cyclic modules
`R ⧸ R ∙ q ^ e` with `q` irreducible. Over a discrete valuation ring every irreducible element
is associated to a fixed uniformizer `ϖ`, so all the cyclic summands are quotients by powers of
the single ideal `(ϖ)`. This file records that specialisation, with the free part and the
torsion part written as function types indexed by `Fin`, and with the trivial summands
`R ⧸ (ϖ ^ 0)` discarded, so that the exponents `e i ≥ 1` are the elementary divisors of the
torsion part.

## Main result

* `TauCeti.Module.exists_linearEquiv_pi_pos`: a finite product `∏ i, N (e i)` with `N 0` trivial
  is the product of its factors with positive exponent, indexed by `Fin m`.
* `TauCeti.Module.equiv_pi_prod_pi_quotient_span_pow`: a finitely generated module over a
  discrete valuation ring with uniformizer `ϖ` is `R ^ n × ∏ i, R ⧸ (ϖ ^ e i)` with all `e i ≥ 1`.
* `TauCeti.Module.isTorsionFree_iff_isSMulRegular_of_irreducible`: torsion-freeness is detected by
  multiplication by the uniformizer.
-/

public section

namespace TauCeti

universe u v

/-- **Discarding trivial factors.** Let `N k` be modules indexed by `k : ℕ`, with `N 0` trivial.
For a finite family of exponents `e`, the product `∏ i, N (e i)` is the product `∏ j, N (e' j)` of
its factors with positive exponent, reindexed by `Fin m`: the `e' j` are the positive `e i`,
counted with multiplicity. -/
theorem Module.exists_linearEquiv_pi_pos (R : Type*) [Semiring R] (N : ℕ → Type*)
    [∀ k, AddCommMonoid (N k)] [∀ k, Module R (N k)] [Subsingleton (N 0)] {ι : Type*}
    [Fintype ι] (e : ι → ℕ) :
    ∃ (m : ℕ) (e' : Fin m → ℕ), (∀ j, 0 < e' j) ∧
      Finset.univ.val.map e' = (Finset.univ.val.map e).filter (0 < ·) ∧
      Nonempty ((∀ i, N (e i)) ≃ₗ[R] ∀ j, N (e' j)) := by
  classical
  let s := {i : ι // 0 < e i}
  let σ := (Fintype.equivFin s).symm
  -- The factors with exponent `0` are trivial.
  have (i : {i : ι // ¬0 < e i}) : Unique (N (e i)) := by
    rw [Nat.eq_zero_of_not_pos i.property]
    exact uniqueOfSubsingleton 0
  refine ⟨Fintype.card s, fun j ↦ e (σ j), fun j ↦ (σ j).property, ?_,
    ⟨(LinearEquiv.piEquivPiSubtypeProd R (0 < e ·) fun i ↦ N (e i)).trans <|
      LinearEquiv.prodUnique.trans (LinearEquiv.piCongrLeft R (fun i : s ↦ N (e i)) σ).symm⟩⟩
  -- Both sides list `e i` over the `i` with `0 < e i`, the left one through the bijection `σ`.
  rw [Multiset.filter_map, ← Finset.filter_val, ← Finset.univ_val_map_subtypeVal,
    ← Multiset.map_univ_val_equiv σ]
  simp only [Multiset.map_map, Function.comp_def]

/-- **Structure theorem for finitely generated modules over a discrete valuation ring.** A
finitely generated module over a discrete valuation ring `R` with uniformizer `ϖ` is isomorphic
to `R ^ n × ∏ i : Fin m, R ⧸ (ϖ ^ e i)` with every exponent `e i` positive. -/
theorem Module.equiv_pi_prod_pi_quotient_span_pow (R : Type u) (M : Type v) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    {ϖ : R} (hϖ : Irreducible ϖ) :
    ∃ (n m : ℕ) (e : Fin m → ℕ), (∀ i, 0 < e i) ∧
      Nonempty (M ≃ₗ[R] (Fin n → R) × ((i : Fin m) → R ⧸ R ∙ ϖ ^ e i)) := by
  classical
  obtain ⟨n, ι, _, q, hq, e, ⟨f⟩⟩ := Module.equiv_free_prod_directSum R M
  -- Every irreducible element is associated to `ϖ`, so each cyclic summand is a quotient by a
  -- power of `(ϖ)`.
  have hspan : ∀ i, R ∙ q i ^ e i = R ∙ ϖ ^ e i := fun i ↦ by
    rw [Ideal.submodule_span_eq, Ideal.submodule_span_eq]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      ((IsDiscreteValuationRing.associated_of_irreducible (R := R) (hq i) hϖ).pow_pow)
  -- The summand with exponent `0` is trivial; discard it.
  have : Subsingleton (R ⧸ R ∙ ϖ ^ 0) := by simp [Ideal.submodule_span_eq]
  obtain ⟨m, e', he', -, ⟨g⟩⟩ := Module.exists_linearEquiv_pi_pos R (fun k ↦ R ⧸ R ∙ ϖ ^ k) e
  exact ⟨n, m, e', he', ⟨f.trans ((Finsupp.linearEquivFunOnFinite R R (Fin n)).prodCongr <|
    (DirectSum.linearEquivFunOnFintype R ι fun i ↦ R ⧸ R ∙ q i ^ e i).trans <|
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hspan i)).trans g)⟩⟩

namespace Module

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommMonoid M] [Module R M]

/-- A module over a discrete valuation ring is torsion-free if and only if multiplication by
a uniformizer is injective. -/
theorem isTorsionFree_iff_isSMulRegular_of_irreducible {ϖ : R} (hϖ : Irreducible ϖ) :
    _root_.Module.IsTorsionFree R M ↔ IsSMulRegular M ϖ := by
  refine ⟨fun h ↦ IsSMulRegular.of_ne_zero hϖ.ne_zero, fun h ↦ ⟨fun r hr ↦ ?_⟩⟩
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr.ne_zero hϖ
  exact (u.isSMulRegular M).mul (h.pow n)

end Module

end TauCeti
