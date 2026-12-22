/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.MarkedEquivalence
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.EssentiallySmall
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.HopfAlgebra

/-!
# The points of the reconstructed Hopf algebra and its uniqueness

For a rigid neutral Tannakian category, the Hopf algebra `B = ω.ReconstructionCoalgebra` of
`TauCeti.CategoryTheory.Tannaka.Reconstruction.HopfAlgebra` comes with a marked monoidal
equivalence to finite comodules and a fibre comparison, `ω.reconstructionEquivalence` and
`ω.reconstructionFiberIso`. Hence `Spec B`
represents `Aut^⊗(ω)` (`CategoryTheory.Functor.reconstructionPointsFunctorIso`), and every
commutative Hopf algebra `H` with a monoidal equivalence to its finite comodules and a fibre
comparison is isomorphic to `B` (`CategoryTheory.Functor.reconstructionBialgEquiv`), compatibly
with the equivalences (`CategoryTheory.Functor.reconstructionCorestrictIso`). For
`FGComoduleCat K H` with its forgetful functor, `B` is `H`
(`TauCeti.FGComoduleCat.moduleFiberFunctorReconstructionBialgEquiv`), and matrix coefficients over
`B` go to the same matrix coefficients over `H`
(`TauCeti.FGComoduleCat.moduleFiberFunctorReconstructionBialgEquiv_matrixCoefficient`).

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 2.8 and Theorem 2.11.
* J. S. Milne, *Algebraic Groups* (2017), §9.4.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped TensorProduct

universe w v u

namespace CategoryTheory.Functor

section Reconstruction

open Limits

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]
  [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]
  [MonoidalCategory C] [BraidedCategory C] [ω.Braided] [LeftRigidCategory C]

/-- The comparison of fibre functors `ω.reconstructionFiberIso` is monoidal, with its source read
as the functor of `ω.reconstructionEquivalence` followed by the forgetful functor. -/
instance reconstructionFiberIso_hom_isMonoidal :
    NatTrans.IsMonoidal
      (F₁ := ω.reconstructionEquivalence.functor ⋙
        forget₂ (FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra) (SemimoduleCat.{u} K))
      ω.reconstructionFiberIso.hom :=
  -- `ω.reconstructionEquivalence.functor` unfolds to `ω.toReconstructionComodule`, for which
  -- `TauCeti.CategoryTheory.Tannaka.Reconstruction.Bialgebra` gives the instance.
  inferInstanceAs ω.reconstructionFiberIso.hom.IsMonoidal

/-- **`Spec B` represents `Aut^⊗(ω)`.** For a rigid neutral Tannakian category `C` with fibre
functor `ω`, the functor of points of the reconstructed Hopf algebra
`B = ω.ReconstructionCoalgebra`, lifted to the universe of `C`, is isomorphic to the group functor
`R ↦ Aut^⊗(ω_R)` of monoidal automorphisms of the scalar extensions of `ω`. -/
noncomputable def reconstructionPointsFunctorIso :
    HopfAlgebra.pointsFunctor (R := K) (H := ω.ReconstructionCoalgebra) ⋙
        GrpCat.uliftFunctor.{v, u} ≅ ω.tensorAutFunctor :=
  Equivalence.pointsFunctorIsoTensorAutFunctorOfIso ω.reconstructionEquivalence
    ω.reconstructionFiberIso

/-- The points of the reconstructed Hopf algebra act through the reconstruction equivalence
and the comparison of fibre functors. -/
theorem reconstructionPointsFunctorIso_hom_app_apply (R : CommAlgCat.{u} K)
    (g : ULift.{v} (WithConv (ω.ReconstructionCoalgebra →ₐ[K] R))) :
    ω.reconstructionPointsFunctorIso.hom.app R g =
      Equivalence.pointsEquivTensorAutOfIso ω.reconstructionEquivalence
        ω.reconstructionFiberIso R g.down :=
  Equivalence.pointsFunctorIsoTensorAutFunctorOfIso_hom_app_apply ω.reconstructionEquivalence
    ω.reconstructionFiberIso R g

/-- The inverse components of `reconstructionPointsFunctorIso` recover a point of the
reconstructed Hopf algebra from its tensor automorphism. -/
theorem reconstructionPointsFunctorIso_inv_app_apply (R : CommAlgCat.{u} K)
    (η : Aut (LaxMonoidalFunctor.of (ω.scalarExtension R))) :
    ω.reconstructionPointsFunctorIso.inv.app R η =
      ULift.up ((Equivalence.pointsEquivTensorAutOfIso ω.reconstructionEquivalence
        ω.reconstructionFiberIso R).symm η) :=
  Equivalence.pointsFunctorIsoTensorAutFunctorOfIso_inv_app_apply ω.reconstructionEquivalence
    ω.reconstructionFiberIso R η

variable {H : Type u} [CommRing H] [HopfAlgebra K H]
  (E : C ≌ FGComoduleCat.{u, u, u} K H) [E.functor.Monoidal]
  (ι : E.functor ⋙ forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K) ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) [hι : NatTrans.IsMonoidal ι.hom]

/-- **Uniqueness of the reconstructed Hopf algebra.** A commutative Hopf algebra `H` with a
monoidal equivalence `E` from `C` to its finite comodules and a monoidal isomorphism `ι` of the
forgetful functor after `E` with `ω` is isomorphic to `B = ω.ReconstructionCoalgebra`, compatibly
with `E` and `ω.reconstructionEquivalence` (`reconstructionCorestrictIso`). -/
noncomputable def reconstructionBialgEquiv : ω.ReconstructionCoalgebra ≃ₐc[K] H :=
  Equivalence.bialgEquivOfIso ω.reconstructionEquivalence ω.reconstructionFiberIso E ι

/-- The isomorphism of reconstructed Hopf algebras is induced by the marked equivalences. -/
theorem reconstructionBialgEquiv_def :
    ω.reconstructionBialgEquiv E ι =
      Equivalence.bialgEquivOfIso ω.reconstructionEquivalence ω.reconstructionFiberIso E ι :=
  (rfl)

/-- The reconstructed Hopf algebra isomorphism is characterized by agreement on the
identifications of points over every commutative value algebra. -/
theorem eq_reconstructionBialgEquiv_iff (φ : ω.ReconstructionCoalgebra →ₐc[K] H) :
    φ = (ω.reconstructionBialgEquiv E ι).toBialgHom ↔
      ∀ (R : CommAlgCat.{u} K) (g : WithConv (H →ₐ[K] R)),
        ω.reconstructionPointsFunctorIso.hom.app R (ULift.up (φ.mapDomain g)) =
          Equivalence.pointsEquivTensorAutOfIso E ι R g := by
  rw [reconstructionBialgEquiv_def]
  refine (Equivalence.eq_bialgEquivOfIso_iff ω.reconstructionEquivalence
    ω.reconstructionFiberIso E ι φ).trans ?_
  constructor
  · intro h R g
    exact (reconstructionPointsFunctorIso_hom_app_apply ω R
      (ULift.up (φ.mapDomain g))).trans (h R g)
  · intro h R _ _ g
    exact (reconstructionPointsFunctorIso_hom_app_apply ω (CommAlgCat.of K R)
      (ULift.up (φ.mapDomain g))).symm.trans (h (CommAlgCat.of K R) g)

/-- The isomorphism `reconstructionBialgEquiv ω E ι` is compatible with the equivalences: the
reconstruction equivalence followed by corestriction along it is isomorphic to `E`, through the
fibre comparisons. -/
noncomputable def reconstructionCorestrictIso :
    ω.toReconstructionComodule ⋙
        FGComoduleCat.corestrict (reconstructionBialgEquiv ω E ι).toBialgHom.toCoalgHom ≅
      E.functor :=
  Equivalence.corestrictIsoOfIso ω.reconstructionEquivalence ω.reconstructionFiberIso E ι

/-- The components of the comparison with the reconstruction equivalence are the
given fibre comparisons. -/
@[simp]
theorem reconstructionCorestrictIso_hom_app_toLinearMap (X : C) :
    ((ω.reconstructionCorestrictIso E ι).hom.app X).hom.toLinearMap =
      (ι.inv.app X).hom ∘ₗ (ω.reconstructionFiberIso.hom.app X).hom :=
  Equivalence.corestrictIsoOfIso_hom_app_toLinearMap ω.reconstructionEquivalence
    ω.reconstructionFiberIso E ι X

/-- The components of the inverse of the comparison with the reconstruction equivalence are the
given fibre comparisons in the other direction. -/
@[simp]
theorem reconstructionCorestrictIso_inv_app_toLinearMap (X : C) :
    ((ω.reconstructionCorestrictIso E ι).inv.app X).hom.toLinearMap =
      (ω.reconstructionFiberIso.inv.app X).hom ∘ₗ (ι.hom.app X).hom :=
  Equivalence.corestrictIsoOfIso_inv_app_toLinearMap ω.reconstructionEquivalence
    ω.reconstructionFiberIso E ι X

/-- The isomorphism `reconstructionBialgEquiv ω E ι` sends the matrix coefficient of `φ` and `x` in
the reconstructed comodule `ω X` to the coefficient of the corresponding functional and vector in
the `H`-comodule `E X`, transported along `ι`. -/
@[simp]
theorem reconstructionBialgEquiv_matrixCoefficient (X : C)
    (φ : Module.Dual K (ω.toReconstructionComodule.obj X)) (x : ω.toReconstructionComodule.obj X) :
    ω.reconstructionBialgEquiv E ι
        (Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) φ x) =
      Comodule.matrixCoefficient (C := H) (M := E.functor.obj X)
        (φ ∘ₗ (ι.hom.app X).hom) ((ι.inv.app X).hom x) := by
  -- The components of `ω.reconstructionFiberIso` are the identity on elements.
  have hφ : φ ∘ₗ (ω.reconstructionFiberIso.inv.app X).hom ∘ₗ (ι.hom.app X).hom =
      φ ∘ₗ (ι.hom.app X).hom :=
    LinearMap.ext fun y ↦ congrArg φ (ω.reconstructionFiberIso_inv_app_hom_apply X _)
  have hx : (ι.inv.app X).hom ((ω.reconstructionFiberIso.hom.app X).hom x) =
      (ι.inv.app X).hom x :=
    congrArg (ι.inv.app X).hom (ω.reconstructionFiberIso_hom_app_hom_apply X x)
  rw [reconstructionBialgEquiv_def]
  exact (Equivalence.bialgEquivOfIso_matrixCoefficient ω.reconstructionEquivalence
    ω.reconstructionFiberIso E ι X φ x).trans
      (congrArg₂ (fun ψ y ↦ Comodule.matrixCoefficient (R := K) (C := H)
        (M := E.functor.obj X) ψ y) hφ hx)

/-- The comparison of reconstruction with a marked comodule equivalence is monoidal. -/
instance : NatTrans.IsMonoidal (ω.reconstructionCorestrictIso E ι).hom :=
  Equivalence.corestrictIsoOfIso_isMonoidal ω.reconstructionEquivalence
    ω.reconstructionFiberIso E ι

end Reconstruction

end CategoryTheory.Functor

namespace TauCeti.FGComoduleCat

variable (K : Type u) [Field K] (H : Type u) [CommRing H] [HopfAlgebra K H]

/-- **The reconstruction from comodules returns the Hopf algebra.** For the finite comodules of a
commutative Hopf algebra `H` with their forgetful functor, the reconstructed Hopf algebra is `H`.
-/
noncomputable def moduleFiberFunctorReconstructionBialgEquiv :
    (moduleFiberFunctor K H).ReconstructionCoalgebra ≃ₐc[K] H :=
  -- `forget₂ (FGComoduleCat K H) (SemimoduleCat K)` agrees by definition with
  -- `moduleFiberFunctor K H ⋙ ModuleCat.equivalenceSemimoduleCat.functor`, so the left unitor is a
  -- comparison of the two fibre functors. The same holds in the statement of the next lemma.
  (moduleFiberFunctor K H).reconstructionBialgEquiv CategoryTheory.Equivalence.refl
    (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K)))
    (hι := inferInstanceAs (NatTrans.IsMonoidal
      (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K))).hom))

/-- The isomorphism for the fibre functor of finite comodules uses the identity equivalence
of their category. -/
theorem moduleFiberFunctorReconstructionBialgEquiv_def :
    moduleFiberFunctorReconstructionBialgEquiv K H =
      (moduleFiberFunctor K H).reconstructionBialgEquiv CategoryTheory.Equivalence.refl
        (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K)))
        (hι := inferInstanceAs (NatTrans.IsMonoidal
          (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H)
            (SemimoduleCat.{u} K))).hom)) :=
  (rfl)

/-- The isomorphism from the Hopf algebra reconstructed from the finite comodules of `H` to `H`
sends the matrix coefficient of `φ` and `x` in the comodule reconstructed from `M` to the
coefficient of `φ` and `x` in `M`. -/
@[simp]
theorem moduleFiberFunctorReconstructionBialgEquiv_matrixCoefficient
    (M : FGComoduleCat.{u, u, u} K H)
    (φ : Module.Dual K ((moduleFiberFunctor K H).toReconstructionComodule.obj M))
    (x : (moduleFiberFunctor K H).toReconstructionComodule.obj M) :
    moduleFiberFunctorReconstructionBialgEquiv K H
        (Comodule.matrixCoefficient (C := (moduleFiberFunctor K H).ReconstructionCoalgebra) φ x) =
      -- The type ascription selects the module and comodule structures of `M`: `φ` and `x` are
      -- given on the carrier of the reconstructed comodule, which is that of `M` by definition.
      (Comodule.matrixCoefficient (C := H) : Module.Dual K M → M → H) φ x := by
  rw [moduleFiberFunctorReconstructionBialgEquiv_def]
  -- The components of the left unitor are identities.
  exact (moduleFiberFunctor K H).reconstructionBialgEquiv_matrixCoefficient
    CategoryTheory.Equivalence.refl
    (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K)))
    (hι := inferInstanceAs (NatTrans.IsMonoidal
      (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K))).hom))
    M φ x

end TauCeti.FGComoduleCat
