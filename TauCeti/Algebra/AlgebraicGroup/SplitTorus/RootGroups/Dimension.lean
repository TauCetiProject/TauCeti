/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.RootSystem.Basic

/-!
# The dimension of a group with root groups

Let `G` be an affine group of finite type over a nonzero commutative ring, with projective cotangent
space at the identity, a split maximal torus `T` of rank `r` and a system of root groups for a root
datum `P` (`TauCeti.SplitMaximalTorus.RootGroups`). Then `Lie G` is the direct sum of `Lie T` and
the root spaces, which are free of rank one. So `P` has finitely many roots, and `Lie G` has rank
`r + |Φ|`. This holds in every characteristic.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.finite_index`: there are finitely many roots.
* `TauCeti.SplitMaximalTorus.RootGroups.finrank_dual_cotangentSpace`: **`Lie G` has rank
  `r + |Φ|`**.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21 (the root decomposition of the Lie algebra).
-/

public section

open TauCeti

universe u v w

namespace TauCeti.SplitMaximalTorus

namespace RootGroups

variable {R : Type u} [CommRing R] [Nontrivial R] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus R H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)

include D

/-- A group of finite type over a nonzero ring with a system of root groups has finitely many
roots. -/
theorem finite_index : Finite ι :=
  -- The roots are the nontrivial weights of the torus on the Lie algebra.
  BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge

/-- **The dimension of a group with root groups.** The Lie algebra of `G` has rank `r + |ι|`,
where `r` is the rank of the torus and `|ι|` is the number of roots. -/
theorem finrank_dual_cotangentSpace :
    Module.finrank R (Module.Dual R (Bialgebra.CotangentSpace R H)) = r + Nat.card ι := by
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
  have h1 : V none = LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) :=
    D.adjointWeightSpace_one
  have hT := T.coordinateMap.hom.dualCotangentMap_injective_of_surjective T.surjective
  have hfree : ∀ i, Module.Free R (V i) := by
    rintro (_ | i)
    · exact h1 ▸ SplitTorus.free_range_dualCotangentMap hT
    · exact .of_equiv (D.rootSpaceEquiv i)
  have hfinite : ∀ i, Module.Finite R (V i) := by
    rintro (_ | i)
    · exact h1 ▸ SplitTorus.finite_range_dualCotangentMap T.coordinateMap.hom
    · exact .equiv (D.rootSpaceEquiv i)
  have h2 (i : ι) : Module.finrank R (V (some i)) = 1 :=
    (D.rootSpaceEquiv i).finrank_eq.symm.trans (Module.finrank_self R)
  rw [finrank_eq_sum_finrank_of_isInternal hV, Fintype.sum_option, h1,
    SplitTorus.finrank_range_dualCotangentMap hT, Nat.card_ulift, Nat.card_fin]
  simp [h2]

end RootGroups

end TauCeti.SplitMaximalTorus
