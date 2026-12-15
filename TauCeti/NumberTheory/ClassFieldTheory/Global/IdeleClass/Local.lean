/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility

/-!
# Local components of the absolute global Artin map

Let `K` be a number field and let `F` be a completion of `K`. Choose an embedding of algebraic
closures over `K`, giving the homomorphism `Field.absoluteGaloisGroup.mapOfAlgebra K F`.
The absolute global Artin symbol of a class supported at this place is the image in `G_K^ab`
of any representative of its local Artin symbol:

* `absoluteGlobalArtinMap_ofAdicCompletion_eq_of_mk_eq_artinMap` treats every finite place.
* `absoluteGlobalArtinMap_ofCompletion_eq_of_mk_eq_infiniteArtinAt` treats every infinite place.

The comparison is independent of the chosen embedding and representative. Both sides agree
on each finite abelian extension by `globalArtinMap_local` and `globalArtinMap_infiniteLocal`
respectively. We use the arithmetic normalization throughout, so a uniformizer corresponds
to arithmetic Frobenius modulo inertia.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Proposition 5.2 and Theorem 5.3.
-/

public noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- A representative of the absolute global Artin symbol can be recognized by
its restrictions to finite abelian extensions, computed over an auxiliary field. -/
theorem absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict
    {F : Type*} [Field F] [Algebra K F] [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (c : IdeleClassGroup (𝓞 K) K) (σ : Field.absoluteGaloisGroup F)
    (hσ : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L],
      (globalArtinMap K L IsSepClosed.lift (.ofMul c)).toMul =
        decompositionRestrict K F L (σ : Field.absoluteGaloisGroupAbelianization F)) :
    absoluteGlobalArtinMap K c =
      (Field.absoluteGaloisGroup.mapOfAlgebra K F σ :
        Field.absoluteGaloisGroupAbelianization K) := by
  refine eq_of_forall_decompositionRestrict_eq fun L _ _ _ _ ↦ ?_
  have := NumberField.of_module_finite K L
  rw [decompositionRestrict_mk_mapOfAlgebra,
    decompositionRestrict_absoluteGlobalArtinMap_apply, hσ]

/-- On an idele concentrated at a finite place the absolute global Artin symbol is
represented by the image of any representative of the arithmetic local symbol. -/
theorem absoluteGlobalArtinMap_ofAdicCompletion_eq_of_mk_eq_artinMap
    (v : HeightOneSpectrum (𝓞 K))
    [Algebra (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]
    (x : (v.adicCompletion K)ˣ) {σ : Field.absoluteGaloisGroup (v.adicCompletion K)}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization (v.adicCompletion K)) =
      artinMap (v.adicCompletion K) x) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) =
      (Field.absoluteGaloisGroup.mapOfAlgebra K (v.adicCompletion K) σ :
        Field.absoluteGaloisGroupAbelianization K) := by
  apply absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict
  intro L _ _ _ _
  rw [IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local, toMul_ofMul,
    localArtinAt_apply, hσ]

/-- On an idele concentrated at an infinite place the absolute global Artin symbol is
represented by the image of any representative of the archimedean local symbol. -/
theorem absoluteGlobalArtinMap_ofCompletion_eq_of_mk_eq_infiniteArtinAt
    (w : InfinitePlace K)
    [Algebra (AlgebraicClosure K) (AlgebraicClosure w.Completion)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure w.Completion)]
    (x : w.Completionˣ) {σ : Field.absoluteGaloisGroup w.Completion}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization w.Completion) = infiniteArtinAt w x) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w x) =
      (Field.absoluteGaloisGroup.mapOfAlgebra K w.Completion σ :
        Field.absoluteGaloisGroupAbelianization K) := by
  apply absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict
  intro L _ _ _ _
  rw [IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, toMul_ofMul,
    infiniteLocalArtinAt_apply, hσ]

end TauCeti.ClassFieldTheory
