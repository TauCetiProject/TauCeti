/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Free
public import TauCeti.AlgebraicGeometry.Quotient.HopfGalois.Basic
public import TauCeti.RingTheory.Invariant.EquivalenceRelation.Quotient

/-!
# The Hopf–Galois criterion from a torsor square

`bijective_galoisMap_of_isKernelPair` recovers the Galois isomorphism from the affine torsor square.
If the relation is finite locally free, then
`faithfullyFlat_and_bijective_galoisMap_coinvariants_of_isKernelPair` gives faithful flatness
and the Galois isomorphism over the coinvariants, supplying the hypotheses of
`existsUnique_SpecMap_comp_eq`. The two conclusions use the corresponding results for
`RingHom.IsSpecEquivRel` (SGA 3, Exposé V, Théorème 4.1).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

universe u

variable {R : Type*} {H A : Type u} [CommRing H] [CommRing A]

section Galois

variable [CommSemiring R] [Bialgebra R H] [Algebra R A] [ComoduleAlgebra R H A]
  {B : Type u} [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]

/-- If the projection and action give the kernel pair over `Spec B`, the Galois map over `B`
is bijective, without any finiteness or flatness assumption. -/
theorem bijective_galoisMap_of_isKernelPair
    {hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A}
    (h : IsKernelPair (Spec.map (CommRingCat.ofHom (algebraMap B A)))
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] H))))
      (Spec.map (CommRingCat.ofHom (coactAlgHom R H A).toRingHom))) :
    Function.Bijective (galoisMap B hB) :=
  bijective_galoisMap_of_isPushout (IsPullback.of_map_of_faithful Scheme.Spec h).flip.unop

end Galois

variable [CommRing R] [Bialgebra R H] [Algebra R A] [ComoduleAlgebra R H A]

/-- If the projection and action give the kernel pair of an affine morphism and
`A ⊗[R] H` is finite projective over `A`, then `A` is faithfully flat over its
coinvariants and the Galois map over the coinvariants is bijective. -/
theorem faithfullyFlat_and_bijective_galoisMap_coinvariants_of_isKernelPair
    {B : Type u} [CommRing B] {f : B →+* A}
    [Module.Finite A (A ⊗[R] H)] [Module.Projective A (A ⊗[R] H)]
    (h : IsKernelPair (Spec.map (CommRingCat.ofHom f))
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] H))))
      (Spec.map (CommRingCat.ofHom (coactAlgHom R H A).toRingHom))) :
    Module.FaithfullyFlat (coinvariants R H A) A ∧
      Function.Bijective (galoisMap (coinvariants R H A) algebraMap_coinvariants_mem) := by
  have hrel : (algebraMap A (A ⊗[R] H)).IsSpecEquivRel (coactAlgHom R H A).toRingHom :=
    (IsPullback.of_map_of_faithful Scheme.Spec h).flip.unop.isSpecEquivRel
  exact ⟨faithfullyFlat_coinvariants_of_isSpecEquivRel hrel,
    bijective_galoisMap_coinvariants_of_isSpecEquivRel hrel⟩
end TauCeti.ComoduleAlgebra
