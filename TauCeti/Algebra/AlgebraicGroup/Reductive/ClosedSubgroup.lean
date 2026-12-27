/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.Zero
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Pinning.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.LieStable
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Diagonalizable.Basic

/-!
# Reductive closed subgroups containing a maximal torus

Let `G` be a reductive group over a field of characteristic zero, with a split maximal torus `T`,
and let `L` be a connected closed subgroup of `G` containing `T`. The Lie algebra of `L` is the sum
of `Lie T` and the root spaces it contains. If the set of roots occurring in `Lie L` is stable
under negation, then `L` is reductive.

To see this, extend scalars to an algebraically closed field and let `N` be the unipotent radical
of `L`. Its Lie algebra is stable under `Lie T`, so it is the sum of its intersections with the
weight spaces of `T`, and it meets `Lie T` trivially. Suppose that it contains a nonzero vector `x`
of a root space `𝔤_α`. Then `𝔤_{-α}` lies in `Lie L`, and it contains a vector `y` with
`[x, y] ≠ 0`. But `[x, y]` lies both in `𝔤_0 = Lie T` and in the ideal `Lie N` of `Lie L`, which is
a contradiction. Hence `Lie N = 0`, and the connected group `N` is trivial.

Coordinate rings reverse arrows: `L ≤ T.definingIdeal` says that the subgroup cut out by `L`
contains `T`. The roots occurring in `Lie L` are the characters `α` with `T.IsPositiveRoot L α`.

## Main declarations

* `TauCeti.SplitMaximalTorus.reductiveCommHopfAlgProperty_quotient_of_forall_isPositiveRoot_neg`:
  a connected closed subgroup containing `T` whose roots are stable under negation is reductive.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 21.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§13 and 14.
-/

public section

open CategoryTheory Module

namespace TauCeti

universe u

/-- A closed subgroup whose unipotent radical is trivial as a closed subgroup of the ambient group
has trivial unipotent radical. -/
private theorem unipotentRadicalDefiningIdeal_quotient_eq_augmentation {k : Type u} [Field k]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} {L : HopfIdeal k G}
    (hL : L.unipotentRadical = HopfIdeal.augmentation k G) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.quotient G L) =
      HopfIdeal.augmentation k (FiniteTypeCommHopfAlgCat.quotient G L) := by
  ext y
  obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective G.obj L y
  rw [← HopfIdeal.mem_unipotentRadical, hL, HopfIdeal.mem_augmentation, HopfIdeal.mem_augmentation,
    CoalgHomClass.counit_comp_apply]

namespace SplitMaximalTorus

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ}

/-- The Lie algebra of the unipotent radical of `L` contains no nonzero weight vector. -/
private theorem eq_zero_of_mem_lieSubalgebra_unipotentRadical [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {L : HopfIdeal k H}
    (hneg : ∀ α, T.IsPositiveRoot L α → T.IsPositiveRoot L (-α)) {α : ULift.{u} (Fin r) →₀ ℤ}
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hxN : Derivation.cotangentLinearEquiv (B := k) x ∈
      (HopfIdeal.unipotentRadical (G := FiniteTypeCommHopfAlgCat.of k H) L).lieSubalgebra
        (B := k)) : x = 0 := by
  by_cases hα : α = 0
  · -- A vector of weight zero is tangent to `T`, and `Lie N` meets `Lie T` trivially.
    exact (map_eq_zero_iff _ (LinearEquiv.injective _)).mp (Submodule.disjoint_def.mp
      (HopfIdeal.disjoint_lieSubalgebra_unipotentRadical (G := FiniteTypeCommHopfAlgCat.of k H) L
        (splitTorusCommHopfAlgProperty.groupLikeSpanned k _ T.splitTorus_quotient)) _ hxN
      ((T.mem_adjointWeightSpace_one_iff hH).mp (ofAdd_eq_one.mpr hα ▸ hx)))
  · by_contra hx₀
    exact hx₀ ((hneg α (T.isPositiveRoot_of_mem_lieSubalgebra hH hα hx₀ hx
      (HopfIdeal.lieSubalgebra_antitone (HopfIdeal.le_unipotentRadical
        (G := FiniteTypeCommHopfAlgCat.of k H) L)
          hxN))).eq_zero_of_mem_lieSubalgebra_unipotentRadical hH hx hxN)

private theorem reductiveCommHopfAlgProperty_quotient_of_isAlgClosed [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {L : HopfIdeal k H} (hLT : L ≤ T.definingIdeal)
    (hL : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H L))
    (hneg : ∀ α, T.IsPositiveRoot L α → T.IsPositiveRoot L (-α)) :
    reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) L) := by
  let G := FiniteTypeCommHopfAlgCat.of k H
  let N := HopfIdeal.unipotentRadical (G := G) L
  refine (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation k _).mpr
    ⟨(smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k _), hL,
      unipotentRadicalDefiningIdeal_quotient_eq_augmentation (G := G)
        ((HopfIdeal.lieSubalgebra_eq_bot_iff_of_geometricallyConnected N
          (HopfIdeal.geometricallyConnected_unipotentRadical (G := G) L)).mp ?_)⟩
  let S : Submodule k (Dual k (Bialgebra.CotangentSpace k H)) :=
    (N.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap
  -- `Lie N` is stable under `Lie T`, so it is spanned by weight vectors, which all vanish.
  have hS : S = ⊥ := by
    rw [Derivation.eq_iSup_inf_adjointWeightSpace_of_forall_lie_mem T.coordinateMap.hom
      (S := S) fun e x hx ↦ ?_, iSup_eq_bot]
    · exact fun α ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦
        T.eq_zero_of_mem_lieSubalgebra_unipotentRadical hH hneg (α := α.toAdd) hx.2 hx.1
    · have ht : derivationComp (B := k) T.coordinateMap.hom e ∈ L.lieSubalgebra (B := k) := by
        have h : derivationComp (B := k) T.coordinateMap.hom e ∈
            T.definingIdeal.lieSubalgebra (B := k) := by
          rw [lieSubalgebra_definingIdeal, LieHom.mem_range]
          exact ⟨e, derivationCompLieHom_apply _ _⟩
        exact HopfIdeal.lieSubalgebra_antitone hLT h
      refine Submodule.mem_comap.mpr ?_
      rw [LinearEquiv.coe_toLinearMap, Derivation.cotangentLinearEquiv_bracket,
        ← Derivation.cotangentDualLieEquiv_apply, LieEquiv.apply_symm_apply]
      exact HopfIdeal.lie_mem_lieSubalgebra_unipotentRadical (G := G) ht hx
  refine (LieSubalgebra.eq_bot_iff _).mpr fun d hd ↦ ?_
  obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).surjective d
  rw [(Submodule.eq_bot_iff S).mp hS x hd, map_zero]

/-- **A connected closed subgroup containing a split maximal torus is reductive when its roots are
stable under negation.** Here `T` is a split maximal torus of a reductive group over a field of
characteristic zero, `L` cuts out a geometrically connected closed subgroup containing `T`, and the
roots of that subgroup are the roots of `T` whose root space lies in its Lie algebra. -/
theorem reductiveCommHopfAlgProperty_quotient_of_forall_isPositiveRoot_neg
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {L : HopfIdeal k H} (hLT : L ≤ T.definingIdeal)
    (hL : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H L))
    (hneg : ∀ α, T.IsPositiveRoot L α → T.IsPositiveRoot L (-α)) :
    reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) L) := by
  let K := AlgebraicClosure k
  let e := CommHopfAlgCat.quotientBaseChangeIso (K := K) L
  refine reductiveCommHopfAlgProperty.of_baseChange (K := K)
    ((reductiveCommHopfAlgProperty K).prop_of_iso (ObjectProperty.isoMk _ e)
      ((T.baseChange K).reductiveCommHopfAlgProperty_quotient_of_isAlgClosed
        (hH.baseChange (K := K)) (L := CommHopfAlgCat.baseChangeHopfIdeal (K := K) L) ?_ ?_ ?_))
  · rw [definingIdeal_baseChange]
    exact CommHopfAlgCat.baseChangeHopfIdeal_mono hLT
  · exact (geometricallyConnectedCommHopfAlgProperty K).prop_of_iso e.symm
      (geometricallyConnectedCommHopfAlgProperty.baseChange k K _ hL)
  · simpa only [isPositiveRoot_baseChange_iff] using hneg

end SplitMaximalTorus

end TauCeti
