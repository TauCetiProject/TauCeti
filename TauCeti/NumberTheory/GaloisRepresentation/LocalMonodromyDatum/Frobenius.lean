/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Purity
import TauCeti.NumberTheory.WeilNumber.Power
import TauCeti.Topology.Algebra.Group.Profinite.Basic

/-!
# Weight–monodromy purity is tested on one Frobenius element

Let `D` be a local monodromy datum on a profinite group `H`, and `ρ` a representation of `H` on a
finite-dimensional vector space over a field `E` over `ℚ_ℓ` with a monodromy operator `N`: an open
subgroup of inertia acts through `σ ↦ exp(t(σ) N)`. Weight–monodromy purity of weight `w` asks that
every Frobenius element `Φ` be pure of weight `w + j` on the `j`-th graded piece of the monodromy
filtration of `N`. This file shows that it suffices to check this for a single Frobenius element.

Two Frobenius elements `Φ` and `Φ'` differ by an element of inertia, so for a suitable `m ≥ 1`
their `m`-th powers differ by an element `σ` of the open subgroup of inertia on which `ρ` is
exponential: take for `m` the index of an open normal subgroup of `H` meeting inertia inside that
subgroup (`Subgroup.exists_pow_eq_pow_mul_of_inv_mul_mem`). Then `ρ(σ) = exp(t(σ) N)` acts
trivially on every graded piece of the monodromy filtration, so `ρ(Φ) ^ m` and `ρ(Φ') ^ m` induce
the same endomorphism of each graded piece. An endomorphism is pure of weight `n` relative to `q`
exactly when its `m`-th power is pure of weight `n` relative to `q ^ m` (`TauCeti.isPure_pow_iff`),
so `Φ` and `Φ'` are pure of the same weights.

## Main results

* `TauCeti.LocalMonodromyDatum.IsMonodromyOperator.isGradedPure_iff_of_coe_eq_frobClass_pow`: for
  `n ≠ 0`, an element of the `n`-th power of the Frobenius class is pure relative to `q ^ n` of the
  same weight as a Frobenius element relative to `q`, on the graded pieces of the monodromy
  filtration.
* `TauCeti.LocalMonodromyDatum.IsMonodromyOperator.isGradedPure_iff_of_mem_frobenius`: two
  Frobenius elements are pure of the same weight on the graded pieces of the monodromy filtration.
* `TauCeti.LocalMonodromyDatum.isWeightMonodromyPure_iff_of_isMonodromyOperator_of_mem_frobenius`:
  purity may be tested on any monodromy operator and any single Frobenius element.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §9, Definition/Proposition 9.2.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.7.
-/

public section

open Module

namespace TauCeti

namespace LocalMonodromyDatum

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H] {D : LocalMonodromyDatum ℓ H}

variable {E V : Type*} [Field E] [Algebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V] [Module ℚ V]
  [CharZero E] [FiniteDimensional E V] {ρ : Representation E H V} {N : End E V} {w : ℤ}

/-- Given a monodromy operator `N`, let `x` and `y` lie in the same power of the Frobenius class. If
`x` is pure of weight `w` relative to `r` on the graded pieces of the monodromy filtration of `N`,
so is `y`. -/
private theorem IsMonodromyOperator.isGradedPure_of_coe_eq_frobClass_pow
    (h : D.IsMonodromyOperator ρ N) {n : ℕ} {x y : H}
    (hx : (x : H ⧸ D.inertia) = D.frobClass ^ n) (hy : (y : H ⧸ D.inertia) = D.frobClass ^ n)
    {r : ℝ} (hr : 0 ≤ r) (hpure : IsGradedPure r w N.monodromyFiltration (ρ x)) :
    IsGradedPure r w N.monodromyFiltration (ρ y) := by
  obtain ⟨U, hU, hρU⟩ := h.exists_isOpen
  obtain ⟨m, hm, σ, hσ, hpow⟩ :=
    Subgroup.exists_pow_eq_pow_mul_of_inv_mul_mem U hU (QuotientGroup.eq.1 (hx.trans hy.symm))
  have hFx := h.monodromyFiltration_le_comap_of_coe_eq_frobClass_pow hx
  have hFy := h.monodromyFiltration_le_comap_of_coe_eq_frobClass_pow hy
  refine ⟨hFy, fun a ↦ ?_⟩
  rw [← isPure_pow_iff hm hr, ← GradedPiece.map_pow]
  convert (isPure_pow_iff hm hr).2 (hpure.isPure a) using 1
  rw [← GradedPiece.map_pow]
  -- `ρ(y) ^ m = ρ(x) ^ m ρ(σ)`, and `ρ(σ) = exp(t(σ) N)` acts trivially on each graded piece.
  refine GradedPiece.map_eq_of_sub_mem _ _ fun v hv ↦ ?_
  rw [← map_pow ρ y, hpow, map_mul, map_pow, mul_apply_eq_comp, ← map_sub]
  refine (N.monodromyFiltration (a - 1)).le_comap_pow_of_le_comap (hFx (a - 1)) m ?_
  rw [hρU σ hσ]
  exact N.exp_smul_apply_sub_mem_monodromyFiltration h.isNilpotent _ hv

/-- **Graded purity along powers of Frobenius**: given a monodromy operator `N`, a Frobenius
element `Φ` and `n ≠ 0`, an element `x` of the class `frobClass ^ n` is pure of weight `w` relative
to `q ^ n` on the graded pieces of the monodromy filtration of `N` exactly when `Φ` is pure of
weight `w` relative to `q` on them. -/
theorem IsMonodromyOperator.isGradedPure_iff_of_coe_eq_frobClass_pow
    (h : D.IsMonodromyOperator ρ N) {Φ x : H} {n : ℕ} (hn : n ≠ 0) (hΦ : Φ ∈ D.frobenius)
    (hx : (x : H ⧸ D.inertia) = D.frobClass ^ n) :
    IsGradedPure ((D.q : ℝ) ^ n) w N.monodromyFiltration (ρ x) ↔
      IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ) := by
  have hq : (0 : ℝ) ≤ D.q := Nat.cast_nonneg _
  have hΦn : ((Φ ^ n : H) : H ⧸ D.inertia) = D.frobClass ^ n := by
    rw [QuotientGroup.mk_pow, mem_frobenius.1 hΦ]
  rw [← isGradedPure_pow_iff (h.monodromyFiltration_le_comap hΦ) hn hq, ← map_pow]
  exact ⟨h.isGradedPure_of_coe_eq_frobClass_pow hx hΦn (pow_nonneg hq n),
    h.isGradedPure_of_coe_eq_frobClass_pow hΦn hx (pow_nonneg hq n)⟩

/-- **Purity is the same for all Frobenius elements**: given a monodromy operator `N`, two
Frobenius elements are pure of the same weight on the graded pieces of the monodromy filtration of
`N`. -/
theorem IsMonodromyOperator.isGradedPure_iff_of_mem_frobenius (h : D.IsMonodromyOperator ρ N)
    {Φ Φ' : H} (hΦ : Φ ∈ D.frobenius) (hΦ' : Φ' ∈ D.frobenius) :
    IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ) ↔
      IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ') := by
  simpa using h.isGradedPure_iff_of_coe_eq_frobClass_pow one_ne_zero hΦ' (x := Φ)
    (by simpa using hΦ)

/-- **Purity is tested on one Frobenius element**: given a monodromy operator `N` and a Frobenius
element `Φ`, the representation is weight–monodromy pure of weight `w` exactly when `Φ` is pure of
weight `w + j` on the `j`-th graded piece of the monodromy filtration of `N` for every `j`. -/
theorem isWeightMonodromyPure_iff_of_isMonodromyOperator_of_mem_frobenius
    (h : D.IsMonodromyOperator ρ N) {Φ : H} (hΦ : Φ ∈ D.frobenius) :
    D.IsWeightMonodromyPure ρ w ↔ IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ) := by
  rw [isWeightMonodromyPure_iff_of_isMonodromyOperator h]
  exact ⟨fun hp ↦ hp Φ hΦ, fun hp _ hΦ' ↦ (h.isGradedPure_iff_of_mem_frobenius hΦ hΦ').1 hp⟩

/-- Weight–monodromy purity of weight `w` holds exactly when `ρ` has a monodromy operator `N` and
some Frobenius element is pure of weight `w + j` on the `j`-th graded piece of the monodromy
filtration of `N` for every `j`. -/
theorem isWeightMonodromyPure_iff_exists_mem_frobenius :
    D.IsWeightMonodromyPure ρ w ↔ ∃ N : End E V, D.IsMonodromyOperator ρ N ∧
      ∃ Φ ∈ D.frobenius, IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ) := by
  refine ⟨fun hp ↦ ?_, fun ⟨N, hN, Φ, hΦ, hp⟩ ↦
    (isWeightMonodromyPure_iff_of_isMonodromyOperator_of_mem_frobenius hN hΦ).2 hp⟩
  obtain ⟨N, hN, hp⟩ := isWeightMonodromyPure_iff.1 hp
  obtain ⟨Φ, hΦ⟩ := D.frobenius_nonempty
  exact ⟨N, hN, Φ, hΦ, hp Φ hΦ⟩

end LocalMonodromyDatum

end TauCeti
