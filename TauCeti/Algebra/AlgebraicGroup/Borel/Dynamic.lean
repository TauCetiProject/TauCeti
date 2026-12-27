/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Pinning.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Solvable.Extension
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Solvable

/-!
# Borel subgroups as dynamic subgroups of regular cocharacters

Let `G` be a reductive group over an algebraically closed field of characteristic zero, with a
split maximal torus `T`. A cocharacter `ψ` of `T` is *regular* when `⟨α, ψ⟩ ≠ 0` for every root `α`.
This file proves that the Borel subgroups of `G` containing `T` are exactly the dynamic parabolic
subgroups `P(ψ)` of the regular cocharacters `ψ` of `T`.

Over any field of characteristic zero, the zero weight space of a regular `ψ` on `𝔤` is the Lie
algebra of `T`, so the connected group `Z(ψ)` is `T`. Hence `P(ψ)`, an extension of `Z(ψ)` by
the unipotent group `U(ψ)`, is connected and solvable. For maximality, let `B` be a connected
solvable subgroup containing `P(ψ)`,
and suppose that `B` has a positive root `α` with `⟨α, ψ⟩ < 0`. Then `-α` is positive for `P(ψ)`,
hence for `B`. But a connected solvable subgroup has no pair of opposite positive roots: both root
spaces would lie in the Lie algebra of its unipotent radical, and so would the bracket of two
suitable root vectors, which is a nonzero vector of `Lie T`
(`TauCeti.SplitMaximalTorus.IsPositiveRoot.not_neg`). Thus `B` and `P(ψ)`
have the same Lie algebra, and they are equal.

Conversely a regular cocharacter exists, and the normalizer of `T` permutes transitively the Borel
subgroups containing `T`, so all of them are of this form.

Coordinate rings reverse arrows: `B ≤ T.definingIdeal` says that the subgroup cut out by `B`
contains `T`.

## Main declarations

* `TauCeti.SplitMaximalTorus.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff` and
  `TauCeti.SplitMaximalTorus.isPositiveRoot_leviDefiningHopfIdeal_cocharacter_iff`: the positive
  roots of `P(ψ)` are the roots `α` with `⟨α, ψ⟩ ≥ 0`, and those of `Z(ψ)` the roots with
  `⟨α, ψ⟩ = 0`.
* `TauCeti.SplitMaximalTorus.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal`: `Z(ψ) = T` for
  regular `ψ`.
* `TauCeti.SplitMaximalTorus.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter`: `P(ψ)`
  is a Borel subgroup for regular `ψ`.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal_cocharacter`: every
  Borel subgroup containing `T` is `P(ψ)` for some regular `ψ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §13.d and §21.d.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §§7.1–7.4.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

public section

open CategoryTheory Module TauCeti.Cocharacter

universe u

namespace TauCeti

namespace SplitMaximalTorus

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- If the Lie algebra of a closed subgroup `B` is the sum of the adjoint weight spaces of the
characters satisfying `p`, then the positive roots of `B` are the roots satisfying `p`. -/
theorem isPositiveRoot_iff_of_lieSubalgebra_toSubmodule_eq (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} {p : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) → Prop}
    (hB : (B.lieSubalgebra (B := k)).toSubmodule =
      (⨆ (χ) (_ : p χ), Derivation.adjointWeightSpace T.coordinateMap.hom χ).map
        (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap)
    {α : ULift.{u} (Fin r) →₀ ℤ} :
    T.IsPositiveRoot B α ↔
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ∧
        p (Multiplicative.ofAdd α) := by
  rw [isPositiveRoot_iff]
  refine and_congr_right fun hw ↦ ?_
  have hmem (x : Dual k (Bialgebra.CotangentSpace k H)) :
      Derivation.cotangentLinearEquiv (B := k) x ∈ B.lieSubalgebra (B := k) ↔
        x ∈ ⨆ (χ) (_ : p χ), Derivation.adjointWeightSpace T.coordinateMap.hom χ := by
    rw [← LieSubalgebra.mem_toSubmodule, hB, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply]
  refine ⟨fun h ↦ by_contra fun hα ↦ ?_, fun h x hx ↦
    (hmem x).mpr (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h hx))⟩
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Derivation.mem_nontrivialAdjointWeights ..).mp hw).2
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let _ := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  have hdisj := (Derivation.isInternal_adjointWeightSpace
    T.coordinateMap.hom).submodule_iSupIndep.disjoint_biSup (y := {χ | p χ}) hα
  exact hx₀ (Submodule.disjoint_def.mp hdisj x hx ((hmem x).mp (h x hx)))

/-- **The positive roots of a dynamic parabolic subgroup**: a root `α` is positive for `P(ψ)`
exactly when `⟨α, ψ⟩ ≥ 0`. -/
theorem isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
    {α : ULift.{u} (Fin r) →₀ ℤ} :
    T.IsPositiveRoot (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) α ↔
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ∧
        0 ≤ DiagonalizableGroup.pairing (Multiplicative.ofAdd α) ψ :=
  T.isPositiveRoot_iff_of_lieSubalgebra_toSubmodule_eq
    (BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule _ ψ)

/-- **The positive roots of a dynamic Levi subgroup**: the root space of a root `α` lies in the Lie
algebra of `Z(ψ)` exactly when `⟨α, ψ⟩ = 0`. -/
theorem isPositiveRoot_leviDefiningHopfIdeal_cocharacter_iff (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
    {α : ULift.{u} (Fin r) →₀ ℤ} :
    T.IsPositiveRoot (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) α ↔
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ∧
        DiagonalizableGroup.pairing (Multiplicative.ofAdd α) ψ = 0 :=
  T.isPositiveRoot_iff_of_lieSubalgebra_toSubmodule_eq
    (BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule _ ψ)

variable [CharZero k]

section Regular

variable (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
  (T : SplitMaximalTorus k H r)
  {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
  (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
    DiagonalizableGroup.pairing α ψ ≠ 0)
include hH hψ

/-- **The centralizer of a regular cocharacter is the maximal torus.** If `⟨α, ψ⟩ ≠ 0` for every
root `α` of a reductive group over a field of characteristic zero with split maximal torus `T`,
then `Z(ψ) = T`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_definingIdeal :
    leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) = T.definingIdeal := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  refine le_antisymm (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ) <|
    HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected
      ((T.coordinateMap.hom.cocharacter
        ψ).geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal) ?_
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
    BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule,
    Submodule.map_le_iff_le_comap]
  refine iSup₂_le fun χ hχ x hx ↦ ?_
  by_cases h₁ : χ = 1
  · exact (T.mem_adjointWeightSpace_one_iff hH).mp (h₁ ▸ hx)
  · by_cases hx₀ : x = 0
    · exact hx₀ ▸ zero_mem _
    · exact absurd hχ (hψ χ ((Derivation.mem_nontrivialAdjointWeights ..).mpr
        ⟨h₁, fun h ↦ hx₀ ((Submodule.eq_bot_iff _).mp h x hx)⟩))

/-- The dynamic parabolic subgroup of a regular cocharacter is smooth, connected and solvable. -/
private theorem isBorelCandidate_parabolicDefiningHopfIdeal_cocharacter :
    HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H)
      (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  let l := T.coordinateMap.hom.cocharacter ψ
  refine .mk (BialgHom.smoothCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
      (H := FiniteTypeCommHopfAlgCat.of k H) l)
    l.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal ?_
  -- `P(ψ)` is an extension of the torus `Z(ψ) = T` by the unipotent group `U(ψ)`.
  refine geometricallySolvablePointsCommHopfAlgProperty_of_kernel k
    (BialgHom.parabolicLimitToLeviCoordinateMap l) ?_ ?_
  · rw [T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hψ]
    have := (T.splitTorus_quotient.torus k _).isCocomm
    exact geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k _
  · have hU := (smoothUnipotentCommHopfAlgProperty_iff ..).mp
      (BialgHom.isUnipotentRadicalCandidate_kernelHopfIdeal_parabolicLimitToLeviCoordinateMap
        (H := FiniteTypeCommHopfAlgCat.of k H) l).smoothUnipotent
    exact ((geometricallyUnipotentPointsCommHopfAlgProperty_iff ..).mpr hU.2).geometricallySolvable

/-- **The dynamic parabolic subgroup of a regular cocharacter is a Borel subgroup.** If
`⟨α, ψ⟩ ≠ 0` for every root `α` of a reductive group over an algebraically closed field of
characteristic zero, then `P(ψ)` is a Borel subgroup. -/
theorem isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter [IsAlgClosed k] :
    HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H)
      (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) := by
  refine (HopfIdeal.isBorelOverAlgClosed_iff ..).mpr ⟨inferInstance,
    T.isBorelCandidate_parabolicDefiningHopfIdeal_cocharacter hH hψ, fun B hB hBP ↦ ?_⟩
  have := hB.geometricallyConnected.connectedSpace
  have := hB.geometricallySolvable.isSolvable
  have hPT := (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
    (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)
  refine HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected hB.geometricallyConnected ?_
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
    T.lieSubalgebra_eq_sup_iSup_isPositiveRoot hH (hBP.trans hPT)]
  refine sup_le (HopfIdeal.lieSubalgebra_antitone hPT) ?_
  rw [Submodule.map_le_iff_le_comap]
  refine iSup₂_le fun α hα ↦ ?_
  have hw := ((T.isPositiveRoot_iff B α).mp hα).1
  refine ((T.isPositiveRoot_iff _ α).mp
    ((T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ).mpr
      ⟨hw, not_lt.mp fun hneg ↦ ?_⟩)).2
  -- Otherwise `-α` is positive for `P(ψ)`, hence for `B`, together with `α`.
  have hα' := (T.isPositiveRoot_iff _ _).mp
    ((T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ (α := -α)).mpr
      ⟨(T.ofAdd_neg_mem_nontrivialAdjointWeights_iff hH).mpr hw, by
        rw [DiagonalizableGroup.pairing_def] at hneg ⊢
        rw [ofAdd_neg, map_inv, toAdd_inv]
        lia⟩)
  exact hα.not_neg hH (hBP.trans hPT) ((T.isPositiveRoot_iff B _).mpr
    ⟨hα'.1, fun x hx ↦ HopfIdeal.lieSubalgebra_antitone hBP (hα'.2 x hx)⟩)

end Regular

end SplitMaximalTorus

/-- **Every Borel subgroup containing a maximal torus is dynamic.** In a reductive group over an
algebraically closed field of characteristic zero, a Borel subgroup `B` containing the split maximal
torus `T` is `P(ψ)` for a cocharacter `ψ` of `T` with `⟨α, ψ⟩ ≠ 0` for every root `α`. -/
theorem HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal_cocharacter
    {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
    {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (hBT : B ≤ T.definingIdeal) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
        DiagonalizableGroup.pairing α ψ ≠ 0) ∧
      B = parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨φ, hφ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom)
    (fun h ↦ ((Derivation.mem_nontrivialAdjointWeights ..).mp h).1 rfl)
  -- The normalizer of `T` carries `P(φ)` to `B`, and the regular `φ` to another regular one.
  obtain ⟨n, hn, rfl⟩ := T.isMaximalTorus_definingIdeal.exists_mem_stabilizer_conjugate_eq
    (H := FiniteTypeCommHopfAlgCat.of k H)
    (T.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH hφ) hB
    ((parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
      (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal φ)) hBT
  let g : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective :=
    ⟨n, (BialgHom.mem_normalizerPoints _ T.surjective n).mpr
      (T.definingIdeal_eq_kerOfSurjective ▸ MulAction.mem_stabilizer_iff.mp hn)⟩
  refine ⟨φ.comp (BialgHom.normalizerCharacterHom _ T.surjective g⁻¹).toMonoidHom, ?_,
    BialgHom.conjugate_parabolicDefiningHopfIdeal_cocharacter _ T.surjective g φ⟩
  exact BialgHom.pairing_comp_ne_zero_of_mem_weylGroup _ T.surjective
    ((BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq ..).mpr ⟨g⁻¹, rfl⟩) hφ

end TauCeti
