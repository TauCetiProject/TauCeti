/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Purity
import Mathlib.Topology.Algebra.ClopenNhdofOne
import TauCeti.NumberTheory.WeilNumber.Power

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
subgroup. Then `ρ(σ) = exp(t(σ) N)` acts trivially on every graded piece of the monodromy
filtration, so `ρ(Φ) ^ m` and `ρ(Φ') ^ m` induce the same endomorphism of each graded piece. An
endomorphism is pure of weight `n` relative to `q` exactly when its `m`-th power is pure of weight
`n` relative to `q ^ m` (`TauCeti.isPure_pow_iff`), so `Φ` and `Φ'` are pure of the same weights.

## Main results

* `TauCeti.LocalMonodromyDatum.exists_pow_eq_pow_mul_of_inv_mul_mem_inertia`: if `x` and `y`
  agree modulo inertia and `U` is an open subgroup of inertia, then `y ^ m = x ^ m σ` for some
  `m ≠ 0` and `σ ∈ U`.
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

/-- If `x` and `y` agree modulo inertia, then for every open subgroup `U` of inertia some nonzero
power of `y` is the same power of `x` times an element of `U`. This applies to any two Frobenius
elements (`TauCeti.LocalMonodromyDatum.inv_mul_mem_inertia`). -/
theorem exists_pow_eq_pow_mul_of_inv_mul_mem_inertia (U : Subgroup D.inertia)
    (hU : IsOpen (U : Set D.inertia)) {x y : H} (hxy : x⁻¹ * y ∈ D.inertia) :
    ∃ m ≠ 0, ∃ σ ∈ U, y ^ m = x ^ m * σ := by
  -- An open normal subgroup `W` of `H` meets inertia inside `U`, and contains the `m`-th power of
  -- every element for `m` its index.
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  have h1O : (1 : H) ∈ O := by
    have : (1 : D.inertia) ∈ (U : Set D.inertia) := U.one_mem
    rw [← hOU] at this
    exact this
  obtain ⟨W, hWO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1O
  have : Finite (H ⧸ W.toSubgroup) :=
    W.toSubgroup.quotient_finite_of_isOpen W.toOpenSubgroup.isOpen
  refine ⟨W.toSubgroup.index, Subgroup.index_ne_zero_of_finite, ⟨(x ^ _)⁻¹ * y ^ _, ?_⟩, ?_,
    (mul_inv_cancel_left _ _).symm⟩
  · rw [← QuotientGroup.eq, QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 hxy]
  · rw [← SetLike.mem_coe, ← hOU, Set.mem_preimage]
    exact hWO (mul_mem (inv_mem (W.toSubgroup.pow_index_mem x)) (W.toSubgroup.pow_index_mem y))

variable {E V : Type*} [Field E] [Algebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V] [Module ℚ V]
  [CharZero E] [FiniteDimensional E V] {ρ : Representation E H V} {N : End E V} {w : ℤ}

/-- Given a monodromy operator `N`, if one Frobenius element is pure of weight `w` on the graded
pieces of the monodromy filtration of `N`, so is every other. -/
private theorem IsMonodromyOperator.isGradedPure_of_mem_frobenius
    (h : D.IsMonodromyOperator ρ N) {Φ Φ' : H} (hΦ : Φ ∈ D.frobenius) (hΦ' : Φ' ∈ D.frobenius)
    (hpure : IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ)) :
    IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ') := by
  obtain ⟨U, hU, hρU⟩ := h.exists_isOpen
  obtain ⟨m, hm, σ, hσ, hpow⟩ :=
    exists_pow_eq_pow_mul_of_inv_mul_mem_inertia U hU (inv_mul_mem_inertia hΦ hΦ')
  have hq : (0 : ℝ) ≤ D.q := Nat.cast_nonneg _
  refine ⟨h.monodromyFiltration_le_comap hΦ', fun a ↦ ?_⟩
  rw [← isPure_pow_iff hm hq, ← GradedPiece.map_pow]
  convert (isPure_pow_iff hm hq).2 (hpure.isPure a) using 1
  rw [← GradedPiece.map_pow]
  -- `ρ(Φ') ^ m = ρ(Φ) ^ m ρ(σ)`, and `ρ(σ) = exp(t(σ) N)` acts trivially on each graded piece.
  refine GradedPiece.map_eq_of_sub_mem _ _ fun x hx ↦ ?_
  rw [← map_pow ρ Φ', hpow, map_mul, map_pow, mul_apply_eq_comp, ← map_sub]
  refine (N.monodromyFiltration (a - 1)).le_comap_pow_of_le_comap
    (h.monodromyFiltration_le_comap hΦ (a - 1)) m ?_
  rw [hρU σ hσ]
  exact N.exp_smul_apply_sub_mem_monodromyFiltration h.isNilpotent _ hx

/-- **Purity is the same for all Frobenius elements**: given a monodromy operator `N`, two
Frobenius elements are pure of the same weight on the graded pieces of the monodromy filtration of
`N`. -/
theorem IsMonodromyOperator.isGradedPure_iff_of_mem_frobenius (h : D.IsMonodromyOperator ρ N)
    {Φ Φ' : H} (hΦ : Φ ∈ D.frobenius) (hΦ' : Φ' ∈ D.frobenius) :
    IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ) ↔
      IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ') :=
  ⟨h.isGradedPure_of_mem_frobenius hΦ hΦ', h.isGradedPure_of_mem_frobenius hΦ' hΦ⟩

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
