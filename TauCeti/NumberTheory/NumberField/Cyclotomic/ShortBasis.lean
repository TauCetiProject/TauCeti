/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.House
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.NumberTheory.NumberField.House

/-!
# Short rational bases of subfields of cyclotomic fields

Tracing a cyclotomic power basis down to a subfield gives a spanning family of algebraic
integers whose houses are at most the relative degree. Extracting a rational basis keeps that
bound and allows quantitative rounding modulo the ring of integers of the subfield.
-/

public section

open Module Set

namespace NumberField

/-- A subfield `K` of a rational cyclotomic field `L` has a rational basis of algebraic integers
whose houses are at most `[L : K]`. This is a rational basis, not necessarily an integral basis. -/
theorem exists_basis_isIntegral_house_le_of_cyclotomic (K L : Type*)
    [Field K] [NumberField K] [Field L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ L] :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
      ∀ i, IsIntegral ℤ (b i) ∧ house (b i) ≤ finrank K L := by
  classical
  let : NumberField L := IsCyclotomicExtension.numberField {n} ℚ L
  let : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let hζ := IsCyclotomicExtension.zeta_spec n ℚ L
  let p := hζ.powerBasis ℚ
  let T := (Algebra.trace K L).restrictScalars ℚ
  have hT : Function.Surjective T := Algebra.trace_surjective K L
  have hspan : Submodule.span ℚ (T '' range p.basis) = ⊤ := by
    rw [← Submodule.map_span, p.basis.span_eq, Submodule.map_top, LinearMap.range_eq_top.mpr hT]
  obtain ⟨S, hS, hspanS, hli⟩ := exists_linearIndependent ℚ (T '' range p.basis)
  have hSfin : S.Finite := ((finite_range p.basis).image T).subset hS
  let := hSfin.fintype
  let b : Basis S ℚ K := Basis.mk hli (by rw [Subtype.range_coe, hspanS, hspan])
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  refine ⟨b.reindex e, ?_⟩
  intro i
  rw [Basis.reindex_apply, Basis.mk_apply]
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hS (e.symm i).property
  rw [← hj, p.basis_eq_pow, IsPrimitiveRoot.powerBasis_gen]
  refine ⟨Algebra.isIntegral_trace ((hζ.isIntegral (NeZero.pos n)).pow j), ?_⟩
  refine (house_trace_le (K := K) _).trans ?_
  have hhouse : house (IsCyclotomicExtension.zeta n ℚ L) ≤ 1 := by
    rw [house_eq_sup']
    obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun σ : L →+* ℂ ↦ ‖σ (IsCyclotomicExtension.zeta n ℚ L)‖₊)
    rw [hσ, coe_nnNorm, (hζ.map_of_injective σ.injective).norm'_eq_one (NeZero.ne n)]
  rw [house_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (house_nonneg _) hhouse)

end NumberField
