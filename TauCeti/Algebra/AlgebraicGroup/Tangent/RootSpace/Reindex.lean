/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace

/-!
# Adjoint weights of a reparametrized split maximal torus

An automorphism `φ` of the character lattice changes the parametrization of a split maximal torus
`T` (`TauCeti.SplitMaximalTorus.reindex`). The subgroup stays the same, and the character `α` gets
the coordinates `φ α`. So `Lie T` stays the same, and the weight spaces and the nontrivial weights
of `T` on `Lie G` are relabelled by `φ`.

## Main results

* `TauCeti.SplitMaximalTorus.range_dualCotangentMap_reindex`: the tangent image of a split maximal
  torus is independent of the parametrization.
* `TauCeti.SplitMaximalTorus.adjointWeightSpace_reindex` and
  `TauCeti.SplitMaximalTorus.adjointWeightSpace_one_reindex`: the weight spaces.
* `TauCeti.SplitMaximalTorus.mem_nontrivialAdjointWeights_reindex_iff`: the nontrivial
  weights.

## References

* For weights over a field, see J. S. Milne, *Algebraic Groups*, CUP, 2022, Definition 12.16.
-/

public section

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  (T : SplitMaximalTorus R H r) (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))

/-- Reparametrizing the torus doesn't change its Lie algebra in `Lie G`. -/
@[simp↓]
theorem range_dualCotangentMap_reindex :
    LinearMap.range (Derivation.dualCotangentMap (T.reindex φ).coordinateMap.hom) =
      LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) := by
  rw [reindex_coordinateMap, CommHopfAlgCat.hom_comp, ← CommHopfAlgCat.coe_ofIso,
    BialgHom.range_dualCotangentMap_bialgEquiv_comp]

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The weight space at `α` for the reparametrized torus is the original weight space at
`φ.symm α`. -/
@[simp↓]
theorem adjointWeightSpace_reindex (α : ULift.{u} (Fin r) →₀ ℤ) :
    Derivation.adjointWeightSpace (T.reindex φ).coordinateMap.hom (Multiplicative.ofAdd α) =
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (φ.symm α)) := by
  have h := Derivation.adjointWeightSpace_domCongr (AddEquiv.toMultiplicative φ)
    T.coordinateMap.hom (Multiplicative.ofAdd (φ.symm α))
  have hα : AddEquiv.toMultiplicative φ (Multiplicative.ofAdd (φ.symm α)) =
      Multiplicative.ofAdd α := by
    rw [AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd, φ.apply_symm_apply]
  rw [hα] at h
  rw [reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    SplitTorus.hom_characterCoordinateRingIso_hom]
  exact h

/-- Reparametrizing the torus doesn't change the weight space of weight `1`. -/
@[simp↓]
theorem adjointWeightSpace_one_reindex :
    Derivation.adjointWeightSpace (T.reindex φ).coordinateMap.hom 1 =
      Derivation.adjointWeightSpace T.coordinateMap.hom 1 := by
  rw [← ofAdd_zero]
  have h := T.adjointWeightSpace_reindex φ 0
  rw [map_zero] at h
  exact h

/-- The nontrivial weights of the reparametrized torus on `Lie G` are the images under `φ` of the
original ones. -/
@[simp↓]
theorem mem_nontrivialAdjointWeights_reindex_iff (α : ULift.{u} (Fin r) →₀ ℤ) :
    Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights (T.reindex φ).coordinateMap.hom ↔
      Multiplicative.ofAdd (φ.symm α) ∈
        Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  -- Transport weights as in `AbsoluteRootData/Comparison.lean`,
  -- `nontrivialAdjointWeights_taggedTorusRestriction`.
  have h := MulEquiv.mem_nontrivialAdjointWeights_domCongr_iff
    (AddEquiv.toMultiplicative φ) T.coordinateMap.hom (Multiplicative.ofAdd (φ.symm α))
  rw [AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd, φ.apply_symm_apply] at h
  rw [reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    SplitTorus.hom_characterCoordinateRingIso_hom]
  exact h

end TauCeti.SplitMaximalTorus
