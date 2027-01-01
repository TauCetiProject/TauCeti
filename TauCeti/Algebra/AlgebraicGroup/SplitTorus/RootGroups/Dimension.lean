/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cotangent
import TauCeti.LinearAlgebra.RootSystem.Basic

/-!
# The dimension of a group with root groups

Let `G` be an affine group of finite type over a field with a split maximal torus `T` of rank `r`
and a system of root groups for a root datum `P` (`TauCeti.SplitMaximalTorus.RootGroups`). Then
`Lie G` is the direct sum of `Lie T` and the root spaces, which are lines. So `P` has finitely many
roots, and `Lie G` has dimension `r + |Φ|`. This holds in every characteristic.

## Main results

* `TauCeti.SplitMaximalTorus.finrank_range_dualCotangentMap_coordinateMap`: `Lie T` has dimension
  `r`.
* `TauCeti.SplitMaximalTorus.RootGroups.finite_index`: there are finitely many roots.
* `TauCeti.SplitMaximalTorus.RootGroups.finrank_dual_cotangentSpace`: **`Lie G` has dimension
  `r + |Φ|`**.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21 (the root decomposition of the Lie algebra).
-/

public section

open TauCeti

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The Lie algebra of a split maximal torus of rank `r` has dimension `r`. -/
theorem finrank_range_dualCotangentMap_coordinateMap (T : SplitMaximalTorus k H r) :
    Module.finrank k (LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom)) = r := by
  rw [LinearMap.finrank_range_of_inj
    (T.coordinateMap.hom.dualCotangentMap_injective_of_surjective T.surjective),
    (Derivation.cotangentLinearEquiv (R := k) (B := k)).finrank_eq,
    (DiagonalizableGroup.tangentLinearEquiv k (ULift.{u} (Fin r) →₀ ℤ) k).finrank_eq,
    ← ((Finsupp.basisSingleOne (ι := ULift.{u} (Fin r)) (R := ℤ)).constr k (M' := k)).finrank_eq]
  simp

namespace RootGroups

variable {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)

include D

/-- A group of finite type over a field with a system of root groups has finitely many roots, since
the root spaces are independent lines in the Lie algebra. -/
theorem finite_index : Finite ι := by
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  have hind := (Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSupIndep
  refine WellFoundedGT.finite_of_iSupIndep
    (hind.comp (Multiplicative.ofAdd.injective.comp P.root.injective)) fun i ↦ ?_
  have := (D.rootSpaceEquiv i).toEquiv.nontrivial_congr.mp inferInstance
  exact Submodule.nontrivial_iff_ne_bot.mp this

/-- **The dimension of a group with root groups.** The Lie algebra of `G` has dimension `r + |ι|`,
where `r` is the rank of the torus and `|ι|` is the number of roots. -/
theorem finrank_dual_cotangentSpace :
    Module.finrank k (Module.Dual k (Bialgebra.CotangentSpace k H)) = r + Nat.card ι := by
  classical
  have := D.finite_index
  have := Fintype.ofFinite ι
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  let V (i : Option ι) := Derivation.adjointWeightSpace T.coordinateMap.hom
    (i.elim 1 fun i ↦ .ofAdd (P.root i))
  have hind : iSupIndep V :=
    (Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSupIndep.comp
      P.option_elim_ofAdd_root_injective
  have htop : iSup V = ⊤ := by
    rw [iSup_option]
    simpa only [V, Option.elim, D.adjointWeightSpace_one, D.adjointWeightSpace_root] using
      D.range_sup_iSup_range_eq_top
  have hV := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  have h1 : Module.finrank k (V none) = r :=
    (congrArg (fun W : Submodule k _ ↦ Module.finrank k W) D.adjointWeightSpace_one).trans
      T.finrank_range_dualCotangentMap_coordinateMap
  have h2 (i : ι) : Module.finrank k (V (some i)) = 1 :=
    (D.rootSpaceEquiv i).finrank_eq.symm.trans (Module.finrank_self k)
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV).finrank_eq,
    Module.finrank_directSum, Fintype.sum_option]
  simp [h1, h2]

end RootGroups

end TauCeti.SplitMaximalTorus
