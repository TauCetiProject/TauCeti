/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Solvable.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Diagonalizable.Basic

/-!
# The unipotent radical of the Borel subgroup of a pinning

Let `(T, B, …)` be a pinning of a reductive group `G` over an algebraically closed field, and let
`N` be the unipotent radical of `B`. It is `FiniteTypeCommHopfAlgCat.unipotentRadical` of the
coordinate algebra of `B` and, as a closed subgroup of `G`, `HopfIdeal.unipotentRadical` of the
ideal `P.borel`; the two agree by `HopfIdeal.unipotentRadicalQuotientIso`. This file proves that
`B = N ⋊ T` and, in characteristic zero, that `Lie N` is the sum of the root spaces of the positive
roots.

The Lie algebra formulas hold in characteristic zero for a split maximal torus `T` and a closed
subgroup `B ⊇ T` of `G`. The Lie algebra of `B` is the sum of its intersections with the adjoint
weight spaces of `T`. The zero weight space is `Lie T`, and root spaces are lines, so `Lie B` is the
sum of `Lie T` and the root spaces it contains, which are those of the positive roots. When `B` is
connected and solvable, a positive root space lies in `Lie N` because `T` acts on it by a nonzero
character and on `Lie B / Lie N ≅ Lie T` trivially.

Closed subgroups are given by Hopf ideals, so inclusions of subgroups are reversed inclusions of
ideals, and the trivial subgroup is cut out by the augmentation ideal.

## Main declarations

* `TauCeti.SplitMaximalTorus.isPositiveRoot_of_mem_lieSubalgebra`: one nonzero root vector in
  `Lie B` makes a root positive.
* `TauCeti.SplitMaximalTorus.lieSubalgebra_eq_sup_iSup_isPositiveRoot`: `Lie B` is spanned by
  `Lie T` and the positive root spaces.
* `TauCeti.SplitMaximalTorus.IsPositiveRoot.eq_zero_of_mem_lieSubalgebra_unipotentRadical`: if
  `-α` is a positive root of `B`, then `Lie N` contains no nonzero vector of weight `α`.
* `TauCeti.SplitMaximalTorus.IsPositiveRoot.not_neg`: a connected solvable subgroup containing
  the split maximal torus has no pair of opposite positive roots.
* `TauCeti.SplitMaximalTorus.lieSubalgebra_unipotentRadical`: `Lie N` is the sum of the positive
  root spaces, for connected solvable `B`.
* `TauCeti.Pinning.isIso_productMapOfNormal_unipotentRadical`: `B = N ⋊ T` for a pinning.
* `TauCeti.Pinning.lieSubalgebra_borel` and `TauCeti.Pinning.lieSubalgebra_unipotentRadical_borel`:
  the Lie algebras of `B` and `N` for a pinning.
* `TauCeti.Pinning.unipotentRadical_borel_eq_augmentation`: `N` is trivial when `G` is a torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d), p. 336, and Chapter 21.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6 and §§13.18 and 14.
* B. Conrad, *Reductive Group Schemes* (2014), §§5.1–5.2.
-/

public section

open CategoryTheory Module

namespace TauCeti

universe u

namespace SplitMaximalTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

omit [IsAlgClosed k] in
/-- A root of a reductive group is positive for a closed subgroup `B` as soon as the Lie algebra
of `B` contains one nonzero root vector, because root spaces are lines. -/
theorem isPositiveRoot_of_mem_lieSubalgebra
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} {α : ULift.{u} (Fin r) →₀ ℤ} (hα : α ≠ 0)
    {x : Dual k (Bialgebra.CotangentSpace k H)} (hx₀ : x ≠ 0)
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hxB : Derivation.cotangentLinearEquiv (B := k) x ∈ B.lieSubalgebra (B := k)) :
    T.IsPositiveRoot B α := by
  have hw : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
    (Derivation.mem_nontrivialAdjointWeights ..).mpr
      ⟨fun h ↦ hα (ofAdd_eq_one.mp h), fun h ↦ hx₀ ((Submodule.eq_bot_iff _).mp h x hx)⟩
  refine (T.isPositiveRoot_iff B α).mpr ⟨hw, fun y hy ↦ ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨x, hx⟩ (by simpa using hx₀)).mp
    (T.finrank_adjointWeightSpace_eq_one hH hw) ⟨y, hy⟩
  obtain rfl : c • x = y := congrArg Subtype.val hc
  rw [map_smul]
  exact (B.lieSubalgebra (B := k)).smul_mem c hxB

omit [IsAlgClosed k] in
/-- **The Lie algebra of a closed subgroup of a reductive group containing the split maximal
torus** is spanned by the Lie algebra of the torus and the root spaces of its positive roots,
over a field of characteristic zero. -/
theorem lieSubalgebra_eq_sup_iSup_isPositiveRoot
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hBT : B ≤ T.definingIdeal) :
    (B.lieSubalgebra (B := k)).toSubmodule =
      (T.definingIdeal.lieSubalgebra (B := k)).toSubmodule ⊔
        (⨆ α, ⨆ _ : T.IsPositiveRoot B α,
          Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)).map
          (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) :
            Dual k (Bialgebra.CotangentSpace k H) →ₗ[k]
              Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  refine le_antisymm ?_ (sup_le (HopfIdeal.lieSubalgebra_antitone hBT) ?_)
  · rw [B.lieSubalgebra_toSubmodule_eq_iSup_inf_adjointWeightSpace T.coordinateMap.hom
      fun x hx ↦ (T.mem_definingIdeal x).mp (hBT hx)]
    refine iSup_le fun α ↦ ?_
    rintro _ ⟨hB, x, hx, rfl⟩
    by_cases hα : α = 1
    · exact Submodule.mem_sup_left ((T.mem_adjointWeightSpace_one_iff hH).mp (hα ▸ hx))
    · refine Submodule.mem_sup_right (Submodule.mem_map_of_mem ?_)
      by_cases hx₀ : x = 0
      · exact hx₀ ▸ zero_mem _
      · have hpos : T.IsPositiveRoot B α.toAdd := T.isPositiveRoot_of_mem_lieSubalgebra hH
          (fun h ↦ hα (congrArg Multiplicative.ofAdd h)) hx₀ hx hB
        exact Submodule.mem_iSup_of_mem α.toAdd (Submodule.mem_iSup_of_mem hpos hx)
  · rw [Submodule.map_le_iff_le_comap]
    exact iSup₂_le fun α hα x hx ↦ ((T.isPositiveRoot_iff B α).mp hα).2 x hx

/-- The root space of a positive root of a connected solvable closed subgroup lies in the Lie
algebra of its unipotent radical. -/
theorem IsPositiveRoot.cotangentLinearEquiv_mem_lieSubalgebra_unipotentRadical
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (hBT : B ≤ T.definingIdeal)
    [ConnectedSpace (PrimeSpectrum
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) B))]
    [Group.IsSolvable (WithConv
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) B →ₐ[k] k))]
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α)
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)) :
    Derivation.cotangentLinearEquiv (B := k) x ∈
      (HopfIdeal.unipotentRadical (G := FiniteTypeCommHopfAlgCat.of k H) B).lieSubalgebra
        (B := k) := by
  obtain ⟨hw, hαB⟩ := (T.isPositiveRoot_iff B α).mp hα
  -- A tangent vector `τ` of the torus on which the root `α` does not vanish.
  obtain ⟨e, he⟩ := SplitTorus.exists_derivation_ne_zero (R := k) (B := k)
    ((Derivation.mem_nontrivialAdjointWeights ..).mp hw).1
  obtain ⟨c, hc, hbr⟩ : ∃ c : k, c ≠ 0 ∧ ⁅derivationComp (B := k) T.coordinateMap.hom e,
      Derivation.cotangentLinearEquiv (B := k) x⁆ =
        c • Derivation.cotangentLinearEquiv (B := k) x :=
    ⟨_, he, Derivation.lie_derivationComp_cotangentLinearEquiv_of_mem_adjointWeightSpace e hx⟩
  have hτ : derivationComp (B := k) T.coordinateMap.hom e ∈
      T.definingIdeal.lieSubalgebra (B := k) := by
    rw [lieSubalgebra_definingIdeal, LieHom.mem_range]
    exact ⟨e, derivationCompLieHom_apply _ _⟩
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) B) :=
    HopfAlgebra.isReduced_of_charZero k _
  have hsup := HopfIdeal.IsMaximalTorus.lieSubalgebra_unipotentRadical_sup_eq_lieSubalgebra
    (G := FiniteTypeCommHopfAlgCat.of k H) T.isMaximalTorus_definingIdeal hBT
  -- Write the root vector as `n + t`; then `α(τ) • x = [τ, n]` since the torus is abelian.
  obtain ⟨n, hn, t, ht, hnt⟩ := Submodule.mem_sup.mp (hsup.ge (hαB x hx))
  rw [← hnt, lie_add, T.lie_eq_zero_of_mem_lieSubalgebra_definingIdeal hτ ht, add_zero, hnt] at hbr
  have hmem := HopfIdeal.lie_mem_lieSubalgebra_unipotentRadical
    (G := FiniteTypeCommHopfAlgCat.of k H) (HopfIdeal.lieSubalgebra_antitone hBT hτ) hn
  rw [hbr, ← map_smul] at hmem
  have h := LieSubalgebra.smul_mem _ c⁻¹ hmem
  rwa [← map_smul, inv_smul_smul₀ hc] at h

/-- Let `B` be a closed subgroup of a reductive group over an algebraically closed field of
characteristic zero. If `-α` is a positive root of `B`, then the Lie algebra of the unipotent
radical of `B` contains no nonzero vector of weight `α`. -/
theorem IsPositiveRoot.eq_zero_of_mem_lieSubalgebra_unipotentRadical
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : T.IsPositiveRoot B (-α)) {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hxB : Derivation.cotangentLinearEquiv (B := k) x ∈
      (HopfIdeal.unipotentRadical (G := FiniteTypeCommHopfAlgCat.of k H) B).lieSubalgebra
        (B := k)) : x = 0 := by
  by_contra hx₀
  obtain ⟨hw, hαB⟩ := (T.isPositiveRoot_iff B (-α)).mp hα
  have hα₀ : α ≠ 0 := by
    rintro rfl
    exact ((Derivation.mem_nontrivialAdjointWeights ..).mp hw).1 (by rw [neg_zero, ofAdd_zero])
  obtain ⟨y, hy, hxy⟩ := T.exists_mem_adjointWeightSpace_neg_lie_ne_zero hH hα₀ hx hx₀
  -- The bracket is a nonzero vector of weight zero, so it is tangent to the torus.
  have h₁ : ⁅x, y⁆ ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 :=
    mul_inv_cancel (Multiplicative.ofAdd α) ▸ Derivation.lie_mem_adjointWeightSpace_mul hx hy
  have hU := neg_mem (HopfIdeal.lie_mem_lieSubalgebra_unipotentRadical
    (G := FiniteTypeCommHopfAlgCat.of k H) (hαB y hy) hxB)
  rw [lie_skew, ← Derivation.cotangentLinearEquiv_bracket] at hU
  exact hxy ((map_eq_zero_iff _ (LinearEquiv.injective _)).mp (Submodule.disjoint_def.mp
    (HopfIdeal.disjoint_lieSubalgebra_unipotentRadical (G := FiniteTypeCommHopfAlgCat.of k H) B
      (splitTorusCommHopfAlgProperty.groupLikeSpanned k _ T.splitTorus_quotient)) _ hU
    ((T.mem_adjointWeightSpace_one_iff hH).mp h₁)))

/-- In a reductive group over an algebraically closed field of characteristic zero, a connected
solvable subgroup containing the split maximal torus has no pair of opposite positive roots. -/
theorem IsPositiveRoot.not_neg
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (hBT : B ≤ T.definingIdeal)
    [ConnectedSpace (PrimeSpectrum
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) B))]
    [Group.IsSolvable (WithConv
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) B →ₐ[k] k))]
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) : ¬ T.IsPositiveRoot B (-α) := by
  intro hα'
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Derivation.mem_nontrivialAdjointWeights ..).mp ((T.isPositiveRoot_iff B α).mp hα).1).2
  exact hx₀ (hα'.eq_zero_of_mem_lieSubalgebra_unipotentRadical hH hx
    (hα.cotangentLinearEquiv_mem_lieSubalgebra_unipotentRadical hBT hx))

/-- **The Lie algebra of the unipotent radical is the sum of the positive root spaces.** Here `B`
is a connected solvable closed subgroup, for example a Borel subgroup, of a reductive group, and
contains the split maximal torus. -/
theorem lieSubalgebra_unipotentRadical
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hBT : B ≤ T.definingIdeal)
    [ConnectedSpace (PrimeSpectrum
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) B))]
    [Group.IsSolvable (WithConv
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) B →ₐ[k] k))] :
    ((HopfIdeal.unipotentRadical (G := FiniteTypeCommHopfAlgCat.of k H) B).lieSubalgebra
      (B := k)).toSubmodule =
      (⨆ α, ⨆ _ : T.IsPositiveRoot B α,
        Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)).map
        (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) :
          Dual k (Bialgebra.CotangentSpace k H) →ₗ[k]
            Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  have hle : (⨆ α, ⨆ _ : T.IsPositiveRoot B α,
        Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)).map
        (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) :
          Dual k (Bialgebra.CotangentSpace k H) →ₗ[k]
            Derivation k H (Bialgebra.CounitAlgebra k H k)) ≤
      ((HopfIdeal.unipotentRadical (G := FiniteTypeCommHopfAlgCat.of k H) B).lieSubalgebra
        (B := k)).toSubmodule := by
    rw [Submodule.map_le_iff_le_comap]
    exact iSup₂_le fun α hα x hx ↦
      hα.cotangentLinearEquiv_mem_lieSubalgebra_unipotentRadical hBT hx
  refine (eq_of_le_of_inf_le_of_sup_le hle (z := (T.definingIdeal.lieSubalgebra
    (B := k)).toSubmodule) ?_ ?_).symm
  · rw [(HopfIdeal.disjoint_lieSubalgebra_unipotentRadical
      (G := FiniteTypeCommHopfAlgCat.of k H) B
      (splitTorusCommHopfAlgProperty.groupLikeSpanned k _ T.splitTorus_quotient)).eq_bot]
    exact bot_le
  · have : IsReduced (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) B) :=
      HopfAlgebra.isReduced_of_charZero k _
    rw [HopfIdeal.IsMaximalTorus.lieSubalgebra_unipotentRadical_sup_eq_lieSubalgebra
      (G := FiniteTypeCommHopfAlgCat.of k H) T.isMaximalTorus_definingIdeal hBT,
      T.lieSubalgebra_eq_sup_iSup_isPositiveRoot hH hBT, sup_comm]

end SplitMaximalTorus

namespace Pinning

open FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}

omit [IsAlgClosed k] in
/-- The torus of a pinning is a maximal torus of its Borel subgroup. -/
theorem isMaximalTorus_map_torus (P : Pinning k H r) :
    HopfIdeal.IsMaximalTorus k (CommHopfAlgCat.quotient H P.borel)
      (P.torus.definingIdeal.map (CommHopfAlgCat.mkQuotient H P.borel).hom) :=
  HopfIdeal.IsMaximalTorus.map_of_le (H := of k H) P.torus.isMaximalTorus_definingIdeal
    P.borel_le_torus

omit [IsAlgClosed k] in
private theorem isBorelCandidate_borel (P : Pinning k H r) :
    HopfIdeal.IsBorelCandidate k (of k H) P.borel :=
  P.isBorel.isBorel.isBorelCandidate

omit [IsAlgClosed k] in
/-- The Borel subgroup of a pinning is reduced. -/
theorem isReduced_quotient_borel (P : Pinning k H r) :
    IsReduced (quotient (of k H) P.borel) :=
  isReduced_of_smoothCommHopfAlgProperty P.isBorelCandidate_borel.smooth

omit [IsAlgClosed k] in
/-- The Borel subgroup of a pinning is connected. -/
theorem connectedSpace_quotient_borel (P : Pinning k H r) :
    ConnectedSpace (PrimeSpectrum (quotient (of k H) P.borel)) :=
  P.isBorelCandidate_borel.geometricallyConnected.connectedSpace

omit [IsAlgClosed k] in
/-- The Borel subgroup of a pinning has a solvable group of rational points. -/
theorem isSolvable_points_quotient_borel (P : Pinning k H r) :
    Group.IsSolvable (WithConv (quotient (of k H) P.borel →ₐ[k] k)) :=
  P.isBorelCandidate_borel.geometricallySolvable.isSolvable

/-- **When the group is a torus, the unipotent radical of the Borel subgroup is trivial.** -/
theorem unipotentRadical_borel_eq_augmentation (P : Pinning k H r)
    (hH : DiagonalizableGroup.groupLikeSpannedProperty k (of k H)) :
    HopfIdeal.unipotentRadical (G := of k H) P.borel = HopfIdeal.augmentation k H :=
  HopfIdeal.unipotentRadical_eq_augmentation_of_groupLikeSpanned (G := of k H)
    (DiagonalizableGroup.groupLikeSpannedProperty.quotient k _ _ hH)

/-- **The Borel subgroup of a pinning is the semidirect product `N ⋊ T`** of its unipotent radical
and the torus of the pinning: multiplication `N ⋊ T → B` is an isomorphism. -/
theorem isIso_productMapOfNormal_unipotentRadical (P : Pinning k H r) :
    IsIso (CommHopfAlgCat.productMapOfNormal (quotient (of k H) P.borel).obj
      (unipotentRadicalDefiningIdeal (quotient (of k H) P.borel))
      (P.torus.definingIdeal.map (CommHopfAlgCat.mkQuotient H P.borel).hom)
      (isNormal_unipotentRadicalDefiningIdeal (quotient (of k H) P.borel))) := by
  have := P.isReduced_quotient_borel
  have := P.connectedSpace_quotient_borel
  have := P.isSolvable_points_quotient_borel
  exact HopfIdeal.IsMaximalTorus.isIso_productMapOfNormal_unipotentRadical
    (G := quotient (of k H) P.borel) P.isMaximalTorus_map_torus

variable [CharZero k]

omit [IsAlgClosed k] in
/-- **The Lie algebra of the Borel subgroup of a pinning** is spanned by the Lie algebra of the
torus and the positive root spaces. -/
theorem lieSubalgebra_borel (P : Pinning k H r) :
    (P.borel.lieSubalgebra (B := k)).toSubmodule =
      (P.torus.definingIdeal.lieSubalgebra (B := k)).toSubmodule ⊔
        (⨆ α, ⨆ _ : P.torus.IsPositiveRoot P.borel α,
          Derivation.adjointWeightSpace P.torus.coordinateMap.hom (Multiplicative.ofAdd α)).map
          (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) :
            Dual k (Bialgebra.CotangentSpace k H) →ₗ[k]
              Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
  P.torus.lieSubalgebra_eq_sup_iSup_isPositiveRoot P.reductive.reductiveCommHopfAlgProperty
    P.borel_le_torus

/-- **The Lie algebra of the unipotent radical of the Borel subgroup of a pinning** is the sum of
the root spaces of the positive roots. -/
theorem lieSubalgebra_unipotentRadical_borel (P : Pinning k H r) :
    ((HopfIdeal.unipotentRadical (G := of k H) P.borel).lieSubalgebra (B := k)).toSubmodule =
      (⨆ α, ⨆ _ : P.torus.IsPositiveRoot P.borel α,
        Derivation.adjointWeightSpace P.torus.coordinateMap.hom (Multiplicative.ofAdd α)).map
        (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) :
          Dual k (Bialgebra.CotangentSpace k H) →ₗ[k]
            Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  have := P.connectedSpace_quotient_borel
  have := P.isSolvable_points_quotient_borel
  exact P.torus.lieSubalgebra_unipotentRadical P.reductive.reductiveCommHopfAlgProperty
    P.borel_le_torus

end Pinning

end TauCeti
