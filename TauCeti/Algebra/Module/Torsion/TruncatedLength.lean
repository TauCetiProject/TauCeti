/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.Algebra.Module.DiscreteValuationRing.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop

/-!
# Truncated torsion lengths

For a module `M` over a commutative ring `R`, an element `π : R` and `n : ℕ`, the *truncated
torsion length* `TauCeti.truncatedTorsionLength R M π n` is the length over `R` of
`M_tor ⧸ π ^ n M_tor`, where `M_tor = Submodule.torsion R M` is the torsion submodule. It takes
values in `ℕ∞`.

These are the invariants in which the integral comparison theorems of `p`-adic Hodge theory
compare torsion in étale and crystalline cohomology: for a proper smooth formal scheme over the
ring of integers of a complete algebraically closed extension of `ℚ_p`, the truncated torsion
length of `p`-adic étale cohomology over `ℤ_p` is bounded, for each `n`, by that of crystalline
cohomology over `W(k)`, both taken with `π = p`. Comparing the quotients `M_tor ⧸ π ^ n M_tor` for
all `n`, rather than the length of `M_tor` alone, retains the exponents of the torsion: over a
discrete valuation ring with uniformizer `ϖ`, a module of type `∏ i, R ⧸ (ϖ ^ e i)` has truncated
torsion lengths `n ↦ ∑ i, min n (e i)`. For instance `ℤ ⧸ p²` and `(ℤ ⧸ p)²` have the same
torsion length `2`, but truncated torsion lengths `1` and `2` at `n = 1`.

## Main definitions

* `TauCeti.truncatedTorsionLength R M π n`: the length of `M_tor ⧸ π ^ n M_tor`.

## Main results

* `TauCeti.truncatedTorsionLength_zero`: the value at `n = 0` is `0`.
* `LinearEquiv.truncatedTorsionLength_eq`: invariance under linear isomorphisms.
* `TauCeti.truncatedTorsionLength_eq_zero_of_isTorsionFree`: torsion-free modules have value `0`.
* `TauCeti.truncatedTorsionLength_prod`, `TauCeti.truncatedTorsionLength_pi`: additivity on binary
  and finite products.
* `TauCeti.truncatedTorsionLength_monotone`: monotonicity in `n`.
* `TauCeti.truncatedTorsionLength_ne_top`: finiteness for finitely generated modules over a
  Noetherian ring of Krull dimension at most one, such as a discrete valuation ring.
* `TauCeti.truncatedTorsionLength_quotient_span_pow`: the value on `R ⧸ (π ^ a)` is
  `min n a • Ring.ord R π`, so `min n a` for an irreducible `π` in a principal ideal domain
  (`TauCeti.truncatedTorsionLength_quotient_span_pow_of_irreducible`).
* `TauCeti.truncatedTorsionLength_eq_sum_min`: the value on `F × ∏ i, R ⧸ (π ^ e i)` with `F`
  torsion-free.
* `TauCeti.IsDiscreteValuationRing.exists_truncatedTorsionLength_eq_sum_min`: over a discrete
  valuation ring with uniformizer `ϖ`, a finitely generated module has truncated torsion lengths
  `n ↦ ∑ i, min n (e i)` for some positive exponents `e i`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), Theorem 14.5(ii) and §2.
-/

public section

open Module Submodule
open scoped Pointwise

universe u

namespace TauCeti

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The *truncated torsion length* of an `R`-module `M` at `π : R` and `n : ℕ`: the length over `R`
of `M_tor ⧸ π ^ n M_tor`, where `M_tor = Submodule.torsion R M`. -/
noncomputable def truncatedTorsionLength (π : R) (n : ℕ) : ℕ∞ :=
  length R (QuotSMulTop (π ^ n) (torsion R M))

variable {R M} {N : Type*} [AddCommGroup N] [Module R N] (π : R)

theorem truncatedTorsionLength_def (n : ℕ) :
    truncatedTorsionLength R M π n = length R (QuotSMulTop (π ^ n) (torsion R M)) := (rfl)

/-- The quotient `M_tor ⧸ π ^ 0 M_tor` is zero. -/
@[simp]
theorem truncatedTorsionLength_zero : truncatedTorsionLength R M π 0 = 0 := by
  rw [truncatedTorsionLength_def, length_eq_zero_iff]
  exact Submodule.Quotient.subsingleton_iff.mpr (by rw [pow_zero, one_smul])

end TauCeti

/-- Truncated torsion lengths are invariant under linear isomorphisms, including when they are
infinite. -/
theorem LinearEquiv.truncatedTorsionLength_eq {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (π : R) (n : ℕ) :
    TauCeti.truncatedTorsionLength R M π n = TauCeti.truncatedTorsionLength R N π n := by
  simp only [TauCeti.truncatedTorsionLength_def]
  exact (QuotSMulTop.congr (π ^ n)
    ((e.submoduleMap (torsion R M)).trans (LinearEquiv.ofEq _ _ e.map_torsion))).length_eq

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N]
  [Module R N] (π : R)

/-- A torsion-free module has truncated torsion length `0`: the definition does not see the free
part of a module. -/
@[simp]
theorem truncatedTorsionLength_eq_zero_of_isTorsionFree [IsTorsionFree R M] (n : ℕ) :
    truncatedTorsionLength R M π n = 0 := by
  have : torsion R M = ⊥ := by
    simpa using LinearMap.torsion_le_ker (LinearMap.id : M →ₗ[R] M)
  have : Subsingleton (torsion R M) := by
    rw [this]
    infer_instance
  rw [truncatedTorsionLength_def, length_eq_zero_iff]
  infer_instance

/-- For a torsion module `M`, the truncated torsion length is the length of `M ⧸ π ^ n M`. -/
theorem truncatedTorsionLength_of_isTorsion (hM : IsTorsion R M) (n : ℕ) :
    truncatedTorsionLength R M π n = length R (QuotSMulTop (π ^ n) M) := by
  rw [truncatedTorsionLength_def]
  exact (QuotSMulTop.congr (π ^ n)
    (LinearEquiv.ofTop _ ((isTorsion'_iff_torsion'_eq_top _).mp hM))).length_eq

/-- The truncated torsion length of a product is the sum of those of the factors. -/
@[simp]
theorem truncatedTorsionLength_prod (n : ℕ) :
    truncatedTorsionLength R (M × N) π n =
      truncatedTorsionLength R M π n + truncatedTorsionLength R N π n := by
  simp only [truncatedTorsionLength_def]
  rw [← length_prod, (QuotSMulTop.congr (π ^ n) (Submodule.torsionProdEquiv R M N)).length_eq]
  -- Reduction modulo `π ^ n` is tensoring with `R ⧸ (π ^ n)`, which commutes with products.
  exact ((QuotSMulTop.equivTensorQuot _ _).trans <| (TensorProduct.prodLeft R R _ _ _).trans <|
    (QuotSMulTop.equivTensorQuot _ _).symm.prodCongr
      (QuotSMulTop.equivTensorQuot _ _).symm).length_eq

/-- The truncated torsion length of a finite product is the sum of those of the factors. -/
@[simp]
theorem truncatedTorsionLength_pi {ι : Type*} [Fintype ι] (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (n : ℕ) :
    truncatedTorsionLength R (∀ i, M i) π n = ∑ i, truncatedTorsionLength R (M i) π n := by
  -- Reduce to `ι = Fin k`, then split off one factor at a time.
  suffices h : ∀ (k : ℕ) (M : Fin k → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
      truncatedTorsionLength R (∀ i, M i) π n = ∑ i, truncatedTorsionLength R (M i) π n by
    let e := (Fintype.equivFin ι).symm
    rw [← (LinearEquiv.piCongrLeft R M e).truncatedTorsionLength_eq, h]
    exact e.sum_comp fun i ↦ truncatedTorsionLength R (M i) π n
  intro k
  induction k with
  | zero =>
    intro M _ _
    rw [Finset.univ_eq_empty, Finset.sum_empty, truncatedTorsionLength_def, length_eq_zero_iff]
    infer_instance
  | succ k ih =>
    intro M _ _
    rw [← (Fin.consLinearEquiv R M).truncatedTorsionLength_eq, truncatedTorsionLength_prod, ih,
      Fin.sum_univ_succ]

/-- The truncated torsion length is bounded by the length of the torsion submodule. -/
theorem truncatedTorsionLength_le_length_torsion (n : ℕ) :
    truncatedTorsionLength R M π n ≤ length R (torsion R M) :=
  length_le_of_surjective _ (mkQ_surjective _)

/-- The truncated torsion length is monotone in `n`. -/
theorem truncatedTorsionLength_monotone : Monotone (truncatedTorsionLength R M π) := by
  intro m n hmn
  have hle : (π ^ n) • (⊤ : Submodule R (torsion R M)) ≤ (π ^ m) • ⊤ := by
    simp only [← ideal_span_singleton_smul]
    exact smul_mono_left (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π hmn))
  refine length_le_of_surjective (factor hle) fun x ↦ ?_
  obtain ⟨y, rfl⟩ := mkQ_surjective _ x
  exact ⟨_, factor_mk hle y⟩

/-- Over a Noetherian ring of Krull dimension at most one, for instance a discrete valuation ring
or a Dedekind domain, a finitely generated module has finite truncated torsion lengths, for every
`π` and every `n`. -/
theorem truncatedTorsionLength_ne_top [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Module.Finite R M]
    (n : ℕ) : truncatedTorsionLength R M π n ≠ ⊤ :=
  ne_top_of_le_ne_top (length_ne_top_iff.mpr torsion_isTorsion.isFiniteLength)
    (truncatedTorsionLength_le_length_torsion π n)

/-- For a nonzerodivisor `π`, the cyclic module `R ⧸ (π ^ a)` has truncated torsion length
`min n a • Ring.ord R π` at `π` and `n`: its quotient by `π ^ n` is `R ⧸ (π ^ min n a)`. -/
theorem truncatedTorsionLength_quotient_span_pow {π : R} (hπ : π ∈ nonZeroDivisors R)
    (a n : ℕ) :
    truncatedTorsionLength R (R ⧸ Ideal.span {π ^ a}) π n = min n a • Ring.ord R π := by
  let I : Ideal R := Ideal.span {π ^ a}
  have htors : IsTorsion R (R ⧸ I) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _) (pow_mem hπ a)
  have hsup : I ⊔ Ideal.span {π ^ n} = Ideal.span {π ^ min n a} := by
    rcases le_total n a with h | h
    · rw [min_eq_left h, sup_eq_right]
      exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π h)
    · rw [min_eq_right h, sup_eq_left]
      exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π h)
  rw [truncatedTorsionLength_of_isTorsion π htors, ← Ring.ord_pow hπ, Ring.ord,
    (quotEquivOfEq _ _ (ideal_span_singleton_smul _ _).symm).length_eq,
    Ideal.length_quotient_quotient_smul_top, (quotEquivOfEq _ _ hsup).length_eq]

/-- For an irreducible element `π` of a principal ideal domain, the cyclic module `R ⧸ (π ^ a)`
has truncated torsion length `min n a` at `π` and `n`. -/
theorem truncatedTorsionLength_quotient_span_pow_of_irreducible [IsDomain R]
    [IsPrincipalIdealRing R] {π : R} (hπ : Irreducible π) (a n : ℕ) :
    truncatedTorsionLength R (R ⧸ Ideal.span {π ^ a}) π n = min n a := by
  rw [truncatedTorsionLength_quotient_span_pow (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero),
    Ring.ord_of_irreducible hπ, nsmul_one]

/-- **Truncated torsion lengths of a decomposed module.** If `M ≃ F × ∏ i, R ⧸ (π ^ e i)` with `F`
torsion-free and `π` a nonzerodivisor, then `M` has truncated torsion length
`∑ i, min n (e i) • Ring.ord R π` at `π` and `n`. -/
theorem truncatedTorsionLength_eq_sum_min {F : Type*} [AddCommGroup F] [Module R F]
    [IsTorsionFree R F] {ι : Type*} [Fintype ι] {e : ι → ℕ} {π : R}
    (hπ : π ∈ nonZeroDivisors R) (f : M ≃ₗ[R] F × ∀ i, R ⧸ Ideal.span {π ^ e i}) (n : ℕ) :
    truncatedTorsionLength R M π n = ∑ i, min n (e i) • Ring.ord R π := by
  simp only [f.truncatedTorsionLength_eq, truncatedTorsionLength_prod,
    truncatedTorsionLength_eq_zero_of_isTorsionFree, zero_add, truncatedTorsionLength_pi,
    truncatedTorsionLength_quotient_span_pow hπ]

/-- **Truncated torsion lengths over a discrete valuation ring.** A finitely generated module over
a discrete valuation ring with uniformizer `ϖ` has truncated torsion lengths
`n ↦ ∑ i, min n (e i)` at `ϖ` for some family of positive exponents `e i`: its torsion submodule is
`∏ i, R ⧸ (ϖ ^ e i)`. -/
theorem IsDiscreteValuationRing.exists_truncatedTorsionLength_eq_sum_min [IsDomain R]
    [IsDiscreteValuationRing R] [Module.Finite R M] {ϖ : R} (hϖ : Irreducible ϖ) :
    ∃ (m : ℕ) (e : Fin m → ℕ), (∀ i, 0 < e i) ∧
      ∀ n, truncatedTorsionLength R M ϖ n = ∑ i, ((min n (e i) : ℕ) : ℕ∞) := by
  obtain ⟨r, m, e, he, ⟨f⟩⟩ := Module.equiv_pi_prod_pi_quotient_span_pow R M hϖ
  refine ⟨m, e, he, fun n ↦ ?_⟩
  rw [truncatedTorsionLength_eq_sum_min (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero) f,
    Ring.ord_of_irreducible hϖ]
  simp only [nsmul_one]

end TauCeti
