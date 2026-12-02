/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import TauCeti.AlgebraicGeometry.Quotient.HopfGalois.Basic
public import TauCeti.RingTheory.Invariant.EquivalenceRelation.Quotient

/-!
# The Hopf–Galois criterion from a torsor square

`isGalois_of_isTorsor` recovers the Galois isomorphism from the affine torsor square.
For a finite locally free relation, `faithfullyFlat_of_isTorsor` uses
`RingHom.IsSpecEquivRel.faithfullyFlat` to deduce faithful flatness over the coinvariants.
When the square is over the coinvariants, these supply the hypotheses of
`existsUnique_SpecMap_comp_eq`. The finite locally free equivalence relation theorem used
for faithful flatness is SGA 3, Exposé V, Théorème 4.1.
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

/-- If the action and projection form a pullback over `Spec B`, the Galois map over `B`
is bijective. This needs neither finiteness nor flatness. -/
theorem isGalois_of_isTorsor
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (h : IsKernelPair (Spec.map (CommRingCat.ofHom (algebraMap B A)))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H)))
      (Spec.map (CommRingCat.ofHom (coactAlgHom R H A).toRingHom))) :
    Function.Bijective (galoisMap B hB) := by
  have hP := (IsPullback.of_map_of_faithful Scheme.Spec h).flip.unop
  have hT := CommRingCat.isPushout_tensorProduct B A A
  have heq : CommRingCat.ofHom (galoisMap B hB).toRingHom = (hT.isoIsPushout _ _ hP).hom := by
    refine hT.hom_ext ?_ ?_
    · rw [IsPushout.inl_isoIsPushout_hom]
      ext a
      exact DFunLike.congr_fun (galoisMap_comp_includeLeft hB) a
    · rw [IsPushout.inr_isoIsPushout_hom]
      ext a
      exact DFunLike.congr_fun (galoisMap_comp_includeRight hB) a
  have hiso : IsIso (CommRingCat.ofHom (galoisMap B hB).toRingHom) := by
    rw [heq]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (galoisMap B hB).toRingHom)

end Galois

variable [CommRing R] [Bialgebra R H] [Algebra R A] [ComoduleAlgebra R H A]

/-- If the projection and action form the kernel pair of an affine morphism given by `f`,
and `A ⊗[R] H` is finite projective over `A`, then `A` is faithfully flat over its
coinvariants. -/
theorem faithfullyFlat_of_isTorsor {B : Type u} [CommRing B] {f : B →+* A}
    [Module.Finite A (A ⊗[R] H)] [Module.Projective A (A ⊗[R] H)]
    (h : IsKernelPair (Spec.map (CommRingCat.ofHom f))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H)))
      (Spec.map (CommRingCat.ofHom (coactAlgHom R H A).toRingHom))) :
    Module.FaithfullyFlat (coinvariants R H A) A := by
  have hP := (IsPullback.of_map_of_faithful Scheme.Spec h).flip.unop
  have hrel : (algebraMap A (A ⊗[R] H)).IsSpecEquivRel (coactAlgHom R H A).toRingHom :=
    hP.isSpecEquivRel
  have hflat := hrel.faithfullyFlat
  let e : (algebraMap A (A ⊗[R] H)).eqLocus (coactAlgHom R H A).toRingHom ≃+*
      coinvariants R H A :=
    RingEquiv.subsemiringCongr (SetLike.coe_injective eqLocus_coactAlgHom)
  rw [← RingHom.faithfullyFlat_algebraMap_iff] at hflat ⊢
  exact RingHom.FaithfullyFlat.respectsIso.2 _ e.symm hflat

end TauCeti.ComoduleAlgebra
