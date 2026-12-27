/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic

/-!
# The dynamic parabolic subgroups of a reductive group

Let `G` be a reductive group over a field `k` of characteristic zero, and let `λ : 𝔾ₘ → G` be a
cocharacter over `k`. This file proves that the dynamic subgroups of `λ` form a parabolic subgroup
with its Levi decomposition:

* `Z(λ)` is a reductive group;
* `U(λ)` is the unipotent radical of `P(λ)`, and `Z(λ)` is a Levi complement of it, so
  `P(λ) = U(λ) ⋊ Z(λ)`;
* `P(λ)` is a parabolic subgroup of `G`.

The group `G` need not be split, and `λ` need not lie in a split maximal torus.

All statements are proved over an algebraic closure, where `λ` is a cocharacter `ψ` of a maximal
torus `T`. The connected group `Z(ψ)` contains `T`, and its roots are the roots `α` of `G` with
`⟨α, ψ⟩ = 0`. This set is stable under negation, so `Z(ψ)` is reductive by
`TauCeti.SplitMaximalTorus.reductiveCommHopfAlgProperty_quotient_of_forall_isPositiveRoot_neg`. The
unipotent radical of `P(λ)` is the inverse image of that of `Z(λ)`, hence equal to `U(λ)`.

To see that `P(ψ)` contains a Borel subgroup, let `φ` be a cocharacter of `T` with `⟨α, φ⟩ ≠ 0` for
all roots `α`. For large `n` the cocharacter `ψ' = nψ + φ` also pairs to a nonzero integer with
every root, and `⟨α, ψ'⟩ ≥ 0` implies `⟨α, ψ⟩ ≥ 0`. Then `P(ψ')` is a Borel subgroup, its Lie
algebra is contained in that of `P(ψ)`, and so `P(ψ') ⊆ P(ψ)`.

Coordinate rings reverse arrows: `I ≤ J` says that the subgroup cut out by `I` contains the one cut
out by `J`.

## Main declarations

* `TauCeti.SplitMaximalTorus.exists_regular_parabolicDefiningHopfIdeal_le`: for a cocharacter `ψ`
  of `T` there is a regular cocharacter `ψ'` with `P(ψ') ⊆ P(ψ)`.
* `TauCeti.reductiveCommHopfAlgProperty.quotient_leviDefiningHopfIdeal`: `Z(λ)` is reductive.
* `unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal`, in the same namespace:
  `U(λ)` is the unipotent radical of `P(λ)`.
* `isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic`, in the same
  namespace: `Z(λ)` is a Levi complement in `P(λ)`.
* `TauCeti.reductiveCommHopfAlgProperty.isParabolic_parabolicDefiningHopfIdeal`: `P(λ)` is a
  parabolic subgroup.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 21.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §§8.4 and 15.1.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §§2.1–2.2.
-/

public section

open CategoryTheory TauCeti.Cocharacter

universe u

namespace TauCeti

variable {k : Type u} [Field k]

namespace SplitMaximalTorus

variable {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- Every cocharacter `ψ` of a split maximal torus of a reductive group is a limit of regular ones:
some cocharacter `ψ'` pairs to a nonzero integer with every root, and `⟨α, ψ⟩ ≥ 0` for every root
`α` with `⟨α, ψ'⟩ ≥ 0`. -/
private theorem exists_regular_forall_pairing_nonneg (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    ∃ ψ' : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
        DiagonalizableGroup.pairing α ψ' ≠ 0 ∧
          (0 ≤ DiagonalizableGroup.pairing α ψ' → 0 ≤ DiagonalizableGroup.pairing α ψ) := by
  have hfin := Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom
  obtain ⟨φ, hφ⟩ := SplitTorus.exists_forall_pairing_ne_zero hfin
    (fun h ↦ ((Derivation.mem_nontrivialAdjointWeights ..).mp h).1 rfl)
  obtain ⟨n, hn⟩ := (hfin.image fun α ↦ |DiagonalizableGroup.pairing α φ|).bddAbove
  refine ⟨ψ ^ (n + 1) * φ, fun α hα ↦ ?_⟩
  have hαn : |DiagonalizableGroup.pairing α φ| ≤ n := hn (Set.mem_image_of_mem _ hα)
  have hα₀ := hφ α hα
  rw [DiagonalizableGroup.pairing_mul_right, DiagonalizableGroup.pairing_zpow_right]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hαn
  -- The sign of `(n + 1) a + b` with `|b| ≤ n` is that of `a`, unless `a = 0`.
  rcases lt_trichotomy (DiagonalizableGroup.pairing α ψ) 0 with ha | ha | ha
  · have : (n + 1) * DiagonalizableGroup.pairing α ψ + DiagonalizableGroup.pairing α φ < 0 := by
      nlinarith
    exact ⟨this.ne, fun h ↦ absurd h this.not_ge⟩
  · simpa [ha] using hα₀
  · have : 0 < (n + 1) * DiagonalizableGroup.pairing α ψ + DiagonalizableGroup.pairing α φ := by
      nlinarith
    exact ⟨this.ne', fun _ ↦ ha.le⟩

variable [CharZero k] (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
include hH

/-- **A dynamic parabolic subgroup contains one of a regular cocharacter.** For a cocharacter `ψ` of
a split maximal torus `T` of a reductive group over a field of characteristic zero, there is a
cocharacter `ψ'` of `T` with `⟨α, ψ'⟩ ≠ 0` for every root `α` and `P(ψ') ⊆ P(ψ)`. -/
theorem exists_regular_parabolicDefiningHopfIdeal_le (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    ∃ ψ' : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
        DiagonalizableGroup.pairing α ψ' ≠ 0) ∧
      parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) ≤
        parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ') := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  obtain ⟨ψ', hψ'⟩ := T.exists_regular_forall_pairing_nonneg ψ
  refine ⟨ψ', fun α hα ↦ (hψ' α hα).1, HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected
    ((T.coordinateMap.hom.cocharacter
      ψ').geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal) ?_⟩
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
    BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule,
    BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule]
  refine Submodule.map_mono (iSup₂_le fun χ hχ ↦ ?_)
  by_cases h₁ : χ = 1
  · exact le_iSup₂_of_le χ (by simp [h₁]) le_rfl
  by_cases hχw : χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom
  · exact le_iSup₂_of_le χ ((hψ' χ hχw).2 hχ) le_rfl
  · exact (Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights h₁
      hχw).trans_le bot_le

/-- The centralizer of a cocharacter of a split maximal torus is reductive. -/
private theorem reductive_quotient_leviDefiningHopfIdeal_cocharacter (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k H)
      (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  refine T.reductiveCommHopfAlgProperty_quotient_of_forall_isPositiveRoot_neg hH
    (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)
    ((T.coordinateMap.hom.cocharacter
      ψ).geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal) fun α hα ↦ ?_
  rw [isPositiveRoot_leviDefiningHopfIdeal_cocharacter_iff] at hα ⊢
  refine ⟨(T.ofAdd_neg_mem_nontrivialAdjointWeights_iff hH).mpr hα.1, ?_⟩
  rw [DiagonalizableGroup.pairing_def] at hα ⊢
  rw [ofAdd_neg, map_inv, toAdd_inv, hα.2, neg_zero]

end SplitMaximalTorus

namespace reductiveCommHopfAlgProperty

variable [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  (hH : reductiveCommHopfAlgProperty k H) (l : H →ₐc[k] LaurentPolynomial k)
include hH

/-- **The centralizer of a cocharacter of a reductive group is reductive**, over a field of
characteristic zero. -/
theorem quotient_leviDefiningHopfIdeal :
    reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) := by
  let K := AlgebraicClosure k
  let G := CommHopfAlgCat.baseChange (K := K) H.obj
  obtain ⟨r, T, ψ, hψ⟩ := BialgHom.exists_splitMaximalTorus_cocharacter_eq (H := G)
    (l.baseChangeCocharacter K)
  have h := T.reductive_quotient_leviDefiningHopfIdeal_cocharacter (hH.baseChange (K := K)) ψ
  rw [hψ, ← baseChangeHopfIdeal_leviDefiningHopfIdeal] at h
  exact of_baseChange (K := K) ((reductiveCommHopfAlgProperty K).prop_of_iso (ObjectProperty.isoMk _
    (CommHopfAlgCat.quotientBaseChangeIso (K := K) (leviDefiningHopfIdeal l))) h)

/-- **The unipotent radical of the dynamic parabolic subgroup `P(λ)` of a reductive group is
`U(λ)`**, over a field of characteristic zero. -/
theorem unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l)) =
      l.unipotentDefiningHopfIdeal.map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
          (parabolicDefiningHopfIdeal l)).hom :=
  have := hH.smooth
  (BialgHom.unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff l).mpr
    (hH.quotient_leviDefiningHopfIdeal l).unipotentRadicalDefiningIdeal_eq_augmentation

/-- **The centralizer `Z(λ)` is a Levi complement in the dynamic parabolic subgroup `P(λ)`** of a
reductive group over a field of characteristic zero: restriction to `Z(λ)` identifies the functions
on `P(λ)` invariant under the unipotent radical with the functions on `Z(λ)`. By
`TauCeti.reductiveCommHopfAlgProperty.quotient_leviDefiningHopfIdeal`, the complement is
reductive. -/
theorem isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic :
    (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))).IsComplement
      ((leviDefiningHopfIdeal l).map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
          (parabolicDefiningHopfIdeal l)).hom) :=
  have := hH.smooth
  BialgHom.isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic l
    (hH.quotient_leviDefiningHopfIdeal l).unipotentRadicalDefiningIdeal_eq_augmentation

/-- **The dynamic parabolic subgroup `P(λ)` of a cocharacter of a reductive group is a parabolic
subgroup**, over a field of characteristic zero. -/
theorem isParabolic_parabolicDefiningHopfIdeal :
    HopfIdeal.IsParabolic k H.obj (parabolicDefiningHopfIdeal l) := by
  let K := AlgebraicClosure k
  let G := CommHopfAlgCat.baseChange (K := K) H.obj
  have hG := hH.baseChange (K := K)
  have := hH.smooth
  obtain ⟨r, T, ψ, hψ⟩ := BialgHom.exists_splitMaximalTorus_cocharacter_eq (H := G)
    (l.baseChangeCocharacter K)
  obtain ⟨ψ', hψ', hle⟩ := T.exists_regular_parabolicDefiningHopfIdeal_le hG ψ
  rw [hψ, ← baseChangeHopfIdeal_parabolicDefiningHopfIdeal] at hle
  refine (HopfIdeal.isParabolic_iff_isParabolicOverAlgClosed_baseChange k H.obj _).mpr ?_
  exact (T.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hG
    hψ').isParabolicOverAlgClosed.of_le hle
      ((smoothCommHopfAlgProperty_quotient_baseChange_iff _).mpr
        (BialgHom.smoothCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal l))

end reductiveCommHopfAlgProperty

end TauCeti
