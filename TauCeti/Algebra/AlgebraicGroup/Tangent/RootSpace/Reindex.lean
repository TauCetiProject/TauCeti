/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace

/-!
# Root spaces of a reparametrized split maximal torus

A split maximal torus `T` (`TauCeti.SplitMaximalTorus`) comes with an identification of its
characters with the lattice `ℤʳ`. An automorphism `φ` of this lattice gives the reparametrized torus
`T.reindex φ`. This file computes its root spaces and its roots: they are those of `T`, with the
index `φ α` in place of `α`.

## Main results

* `TauCeti.SplitMaximalTorus.adjointWeightSpace_reindex`: the weight spaces of the Lie algebra for
  the reparametrized torus.
* `TauCeti.SplitMaximalTorus.mem_nontrivialAdjointWeights_reindex_iff`: its nontrivial adjoint
  weights.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  [Module.Projective R (Bialgebra.CotangentSpace R H)] (T : SplitMaximalTorus R H r)
  (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))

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

/-- The nontrivial adjoint weights of the reparametrized torus are the images under `φ` of the
original ones. -/
@[simp↓]
theorem mem_nontrivialAdjointWeights_reindex_iff (α : ULift.{u} (Fin r) →₀ ℤ) :
    Multiplicative.ofAdd α ∈
        Derivation.nontrivialAdjointWeights (T.reindex φ).coordinateMap.hom ↔
      Multiplicative.ofAdd (φ.symm α) ∈
        Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  have hα : Multiplicative.ofAdd α = 1 ↔ Multiplicative.ofAdd (φ.symm α) = 1 := by
    rw [ofAdd_eq_one, ofAdd_eq_one, EmbeddingLike.map_eq_zero_iff]
  exact Derivation.mem_nontrivialAdjointWeights.trans
    ((and_congr (not_congr hα) (not_congr (Eq.congr_left (T.adjointWeightSpace_reindex φ α)))).trans
      Derivation.mem_nontrivialAdjointWeights.symm)

end TauCeti.SplitMaximalTorus
