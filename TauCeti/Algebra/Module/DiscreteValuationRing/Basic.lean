/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.RingTheory.Localization.FractionRing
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

* `TauCeti.Module.equiv_pi_prod_pi_quotient_span_pow`: a finitely generated module over a
  discrete valuation ring with uniformizer `ϖ` is `R ^ n × ∏ i, R ⧸ (ϖ ^ e i)` with all `e i ≥ 1`.
* `TauCeti.Module.isTorsionFree_iff_isSMulRegular_of_irreducible`: torsion-freeness is detected by
  multiplication by the uniformizer.
-/

public section

namespace TauCeti

universe u v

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
  obtain ⟨m, e', he', -, ⟨g⟩⟩ := LinearEquiv.exists_pi_pos R (fun k ↦ R ⧸ R ∙ ϖ ^ k) e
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

namespace TauCeti.IsDiscreteValuationRing

open IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Dividing an integral element by a signed power of a uniformizer preserves integrality
exactly for elements of the corresponding nonnegative ideal power. -/
theorem mem_maximalIdeal_pow_toNat_iff {t : R} (ht : Irreducible t) (a : ℤ) (x : R) :
    x ∈ maximalIdeal R ^ a.toNat ↔
      (algebraMap R K t ^ a)⁻¹ * algebraMap R K x ∈ Set.range (algebraMap R K) := by
  have ht₀ := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht.ne_zero
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  rcases le_total 0 a with ha | ha
  · lift a to ℕ using ha
    simp only [Int.toNat_natCast, zpow_natCast, Set.mem_range]
    apply exists_congr
    intro y
    rw [← (IsFractionRing.injective R K).eq_iff, map_mul, map_pow]
    field_simp
    grind
  · rw [Int.toNat_eq_zero.mpr ha, pow_zero]
    refine iff_of_true (one_dvd _) ⟨t ^ (-a).toNat * x, ?_⟩
    rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr ha), zpow_neg]

end TauCeti.IsDiscreteValuationRing
