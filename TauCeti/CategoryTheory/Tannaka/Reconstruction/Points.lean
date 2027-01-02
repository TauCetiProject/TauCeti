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
with the equivalences (`CategoryTheory.Functor.reconstructionCorestrictIso`). Instead of an
equivalence, a lax monoidal functor suffices if precomposition with it is fully faithful on lax
monoidal functors to `ModuleCat R` for every commutative `K`-algebra `R`. For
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

/-- **`Spec B` represents `Aut^⊗(ω)`.** For a rigid neutral Tannakian category `C` with fibre
functor `ω`, the functor of points of the reconstructed Hopf algebra
`B = ω.ReconstructionCoalgebra`, lifted to the universe of `C`, is isomorphic to the group functor
`R ↦ Aut^⊗(ω_R)` of monoidal automorphisms of the scalar extensions of `ω`. -/
noncomputable def reconstructionPointsFunctorIso :
    HopfAlgebra.pointsFunctor (R := K) (H := ω.ReconstructionCoalgebra) ⋙
        GrpCat.uliftFunctor.{v, u} ≅ ω.tensorAutFunctor :=
  pointsFunctorIsoTensorAutFunctorOfIso ω.reconstructionEquivalence.functor
    ω.reconstructionFiberIso

/-- The points of the reconstructed Hopf algebra act through the reconstruction equivalence
and the comparison of fibre functors. -/
theorem reconstructionPointsFunctorIso_hom_app_apply (R : CommAlgCat.{u} K)
    (g : ULift.{v} (WithConv (ω.ReconstructionCoalgebra →ₐ[K] R))) :
    ω.reconstructionPointsFunctorIso.hom.app R g =
      pointsEquivTensorAutOfIso ω.reconstructionEquivalence.functor
        ω.reconstructionFiberIso R g.down := by
  rw [reconstructionPointsFunctorIso]
  -- `g` lies in the value at `R` of the lifted functor of points by definition.
  exact pointsFunctorIsoTensorAutFunctorOfIso_hom_app_apply ω.reconstructionEquivalence.functor
    ω.reconstructionFiberIso R g

/-- The inverse components of `reconstructionPointsFunctorIso` recover a point of the
reconstructed Hopf algebra from its tensor automorphism. -/
theorem reconstructionPointsFunctorIso_inv_app_apply (R : CommAlgCat.{u} K)
    (η : Aut (LaxMonoidalFunctor.of (ω.scalarExtension R))) :
    ω.reconstructionPointsFunctorIso.inv.app R η =
      ULift.up ((pointsEquivTensorAutOfIso ω.reconstructionEquivalence.functor
        ω.reconstructionFiberIso R).symm η) := by
  rw [reconstructionPointsFunctorIso]
  -- `η` lies in the value at `R` of `ω.tensorAutFunctor` by definition.
  exact pointsFunctorIsoTensorAutFunctorOfIso_inv_app_apply ω.reconstructionEquivalence.functor
    ω.reconstructionFiberIso R η

variable {H : Type u} [CommRing H] [HopfAlgebra K H]
  (F : C ⥤ FGComoduleCat.{u, u, u} K H) [F.LaxMonoidal]
  (ι : F ⋙ forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K) ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) [hι : NatTrans.IsMonoidal ι.hom]
  [∀ R : CommAlgCat.{u} K, (F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
  [∀ R : CommAlgCat.{u} K, (F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]

/-- **Uniqueness of the reconstructed Hopf algebra.** Let `H` be a commutative Hopf algebra with a
lax monoidal functor `F` from `C` to its finite comodules, for instance a monoidal equivalence, and
a monoidal isomorphism `ι` of the forgetful functor after `F` with `ω`. If precomposition with `F`
is fully faithful on lax monoidal functors to `ModuleCat R` for every `R`, then `H` is isomorphic to
`B = ω.ReconstructionCoalgebra`, compatibly with `F` and `ω.reconstructionEquivalence`
(`reconstructionCorestrictIso`). -/
noncomputable def reconstructionBialgEquiv : ω.ReconstructionCoalgebra ≃ₐc[K] H :=
  bialgEquivOfIso ω.reconstructionEquivalence.functor ω.reconstructionFiberIso F ι

/-- The isomorphism of reconstructed Hopf algebras is the comparison `bialgEquivOfIso` of
the two marked functors. -/
theorem reconstructionBialgEquiv_def :
    ω.reconstructionBialgEquiv F ι =
      bialgEquivOfIso ω.reconstructionEquivalence.functor ω.reconstructionFiberIso F ι :=
  (rfl)

/-- The reconstructed Hopf algebra isomorphism is characterized by agreement on the
identifications of points over every commutative value algebra. -/
theorem eq_reconstructionBialgEquiv_iff (φ : ω.ReconstructionCoalgebra →ₐc[K] H) :
    φ = (ω.reconstructionBialgEquiv F ι).toBialgHom ↔
      ∀ (R : CommAlgCat.{u} K) (g : WithConv (H →ₐ[K] R)),
        ω.reconstructionPointsFunctorIso.hom.app R (ULift.up (φ.mapDomain g)) =
          pointsEquivTensorAutOfIso F ι R g := by
  rw [reconstructionBialgEquiv_def]
  -- The point `ULift.up (φ.mapDomain g)` lies in the lifted functor of points by definition.
  exact (eq_bialgEquivOfIso_iff ω.reconstructionEquivalence.functor
    ω.reconstructionFiberIso F ι φ).trans <| forall₂_congr fun R g ↦
      Eq.congr_left (ω.reconstructionPointsFunctorIso_hom_app_apply R
        (ULift.up (φ.mapDomain g))).symm

/-- The isomorphism `reconstructionBialgEquiv ω F ι` is compatible with the functors: the
reconstruction equivalence followed by corestriction along it is isomorphic to `F`, through the
fibre comparisons. -/
noncomputable def reconstructionCorestrictIso :
    ω.toReconstructionComodule ⋙
        FGComoduleCat.corestrict (reconstructionBialgEquiv ω F ι).toBialgHom.toCoalgHom ≅
      F :=
  -- `ω.reconstructionEquivalence.functor` is `ω.toReconstructionComodule` by definition
  -- (`reconstructionEquivalence_functor`).
  corestrictIsoOfIso ω.reconstructionEquivalence.functor ω.reconstructionFiberIso F ι

/-- The components of the comparison with the reconstruction equivalence are the
given fibre comparisons. -/
@[simp]
theorem reconstructionCorestrictIso_hom_app_toLinearMap (X : C) :
    ((ω.reconstructionCorestrictIso F ι).hom.app X).hom.toLinearMap =
      (ι.inv.app X).hom ∘ₗ (ω.reconstructionFiberIso.hom.app X).hom := by
  rw [reconstructionCorestrictIso]
  -- `ω.reconstructionEquivalence.functor` is `ω.toReconstructionComodule` by definition
  -- (`reconstructionEquivalence_functor`).
  exact corestrictIsoOfIso_hom_app_toLinearMap ω.reconstructionEquivalence.functor
    ω.reconstructionFiberIso F ι X

/-- On elements, the components of the comparison with the reconstruction equivalence are the given
fibre comparisons. Not a `simp` lemma: `simp` rewrites the source of the component. -/
theorem reconstructionCorestrictIso_hom_app_apply (X : C) (x : ω.toReconstructionComodule.obj X) :
    ((ω.reconstructionCorestrictIso F ι).hom.app X).hom x =
      (ι.inv.app X).hom ((ω.reconstructionFiberIso.hom.app X).hom x) :=
  LinearMap.congr_fun (ω.reconstructionCorestrictIso_hom_app_toLinearMap F ι X) x

/-- The components of the inverse of the comparison with the reconstruction equivalence are the
given fibre comparisons in the other direction. -/
@[simp]
theorem reconstructionCorestrictIso_inv_app_toLinearMap (X : C) :
    ((ω.reconstructionCorestrictIso F ι).inv.app X).hom.toLinearMap =
      (ω.reconstructionFiberIso.inv.app X).hom ∘ₗ (ι.hom.app X).hom := by
  rw [reconstructionCorestrictIso]
  -- `ω.reconstructionEquivalence.functor` is `ω.toReconstructionComodule` by definition
  -- (`reconstructionEquivalence_functor`).
  exact corestrictIsoOfIso_inv_app_toLinearMap ω.reconstructionEquivalence.functor
    ω.reconstructionFiberIso F ι X

/-- On elements, the components of the inverse of the comparison with the reconstruction equivalence
are the given fibre comparisons in the other direction. Not a `simp` lemma: `simp` rewrites the
target of the component. -/
theorem reconstructionCorestrictIso_inv_app_apply (X : C) (y : F.obj X) :
    ((ω.reconstructionCorestrictIso F ι).inv.app X).hom y =
      (ω.reconstructionFiberIso.inv.app X).hom ((ι.hom.app X).hom y) :=
  LinearMap.congr_fun (ω.reconstructionCorestrictIso_inv_app_toLinearMap F ι X) y

/-- The isomorphism `reconstructionBialgEquiv ω F ι` sends the matrix coefficient of `φ` and `x` in
the reconstructed comodule `ω X` to the coefficient of the corresponding functional and vector in
the `H`-comodule `F X`, transported along `ι`. -/
@[simp]
theorem reconstructionBialgEquiv_matrixCoefficient (X : C)
    (φ : Module.Dual K (ω.toReconstructionComodule.obj X)) (x : ω.toReconstructionComodule.obj X) :
    ω.reconstructionBialgEquiv F ι
        (Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) φ x) =
      Comodule.matrixCoefficient (C := H) (M := F.obj X)
        (φ ∘ₗ (ι.hom.app X).hom) ((ι.inv.app X).hom x) := by
  -- The components of `ω.reconstructionFiberIso` are the identity on elements.
  have hφ : φ ∘ₗ (ω.reconstructionFiberIso.inv.app X).hom ∘ₗ (ι.hom.app X).hom =
      φ ∘ₗ (ι.hom.app X).hom :=
    LinearMap.ext fun y ↦ congrArg φ (ω.reconstructionFiberIso_inv_app_hom_apply X _)
  have hx : (ι.inv.app X).hom ((ω.reconstructionFiberIso.hom.app X).hom x) =
      (ι.inv.app X).hom x :=
    congrArg (ι.inv.app X).hom (ω.reconstructionFiberIso_hom_app_hom_apply X x)
  rw [reconstructionBialgEquiv_def]
  -- `ω.reconstructionEquivalence.functor` is `ω.toReconstructionComodule` by definition
  -- (`reconstructionEquivalence_functor`).
  exact (bialgEquivOfIso_matrixCoefficient ω.reconstructionEquivalence.functor
    ω.reconstructionFiberIso F ι X φ x).trans
      (congrArg₂ (fun ψ y ↦ Comodule.matrixCoefficient (R := K) (C := H)
        (M := F.obj X) ψ y) hφ hx)

/-- The inverse of `reconstructionBialgEquiv ω F ι` sends the matrix coefficient of `φ` and `x` in
the `H`-comodule `F X` to the coefficient of the corresponding functional and vector in the
reconstructed comodule `ω X`, transported along `ι`. -/
@[simp]
theorem reconstructionBialgEquiv_symm_matrixCoefficient (X : C) (φ : Module.Dual K (F.obj X))
    (x : F.obj X) :
    (ω.reconstructionBialgEquiv F ι).symm (Comodule.matrixCoefficient (C := H) φ x) =
      -- The type ascription selects the structures of the reconstructed comodule `ω X`, whose
      -- carrier is that of `ω.obj X` by definition.
      (Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) :
          Module.Dual K (ω.toReconstructionComodule.obj X) → ω.toReconstructionComodule.obj X → _)
        (φ ∘ₗ (ι.inv.app X).hom) ((ι.hom.app X).hom x) := by
  have hφ : (φ ∘ₗ (ι.inv.app X).hom) ∘ₗ (ι.hom.app X).hom = φ := by
    rw [LinearMap.comp_assoc, ← SemimoduleCat.hom_comp, Iso.hom_inv_id_app, SemimoduleCat.hom_id,
      LinearMap.comp_id]
  have hx : (ι.inv.app X).hom ((ι.hom.app X).hom x) = x := by
    rw [← LinearMap.comp_apply, ← SemimoduleCat.hom_comp, Iso.hom_inv_id_app, SemimoduleCat.hom_id,
      LinearMap.id_apply]
  refine (EquivLike.injective (ω.reconstructionBialgEquiv F ι)) ?_
  -- The carriers of `F X` and of the comodule `ω X` are those of `ι` at `X` by definition.
  exact (BialgEquiv.apply_symm_apply _ _).trans
    ((congrArg₂ (fun ψ y ↦ Comodule.matrixCoefficient (R := K) (C := H) (M := F.obj X) ψ y)
      hφ hx).symm.trans (ω.reconstructionBialgEquiv_matrixCoefficient F ι X _ _).symm)

/-- The comparison of reconstruction with a marked functor to comodules is monoidal. -/
instance : NatTrans.IsMonoidal (ω.reconstructionCorestrictIso F ι).hom := by
  rw [reconstructionCorestrictIso]
  -- `ω.reconstructionEquivalence.functor` is `ω.toReconstructionComodule` by definition
  -- (`reconstructionEquivalence_functor`).
  exact corestrictIsoOfIso_isMonoidal ω.reconstructionEquivalence.functor
    ω.reconstructionFiberIso F ι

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
  (moduleFiberFunctor K H).reconstructionBialgEquiv (𝟭 _)
    (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K)))
    (hι := inferInstanceAs (NatTrans.IsMonoidal
      (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K))).hom))

/-- The isomorphism for the fibre functor of finite comodules uses the identity functor
of their category. -/
theorem moduleFiberFunctorReconstructionBialgEquiv_def :
    moduleFiberFunctorReconstructionBialgEquiv K H =
      (moduleFiberFunctor K H).reconstructionBialgEquiv (𝟭 _)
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
    (𝟭 _)
    (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K)))
    (hι := inferInstanceAs (NatTrans.IsMonoidal
      (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K))).hom))
    M φ x

/-- The inverse of `moduleFiberFunctorReconstructionBialgEquiv` sends the matrix coefficient of `φ`
and `x` in `M` to the coefficient of `φ` and `x` in the comodule reconstructed from `M`. -/
@[simp]
theorem moduleFiberFunctorReconstructionBialgEquiv_symm_matrixCoefficient
    (M : FGComoduleCat.{u, u, u} K H) (φ : Module.Dual K M) (x : M) :
    (moduleFiberFunctorReconstructionBialgEquiv K H).symm
        (Comodule.matrixCoefficient (C := H) φ x) =
      -- The type ascription selects the structures of the reconstructed comodule, whose carrier is
      -- that of `M` by definition.
      (Comodule.matrixCoefficient (C := (moduleFiberFunctor K H).ReconstructionCoalgebra) :
        Module.Dual K ((moduleFiberFunctor K H).toReconstructionComodule.obj M) →
          (moduleFiberFunctor K H).toReconstructionComodule.obj M → _) φ x := by
  refine (EquivLike.injective (moduleFiberFunctorReconstructionBialgEquiv K H)) ?_
  exact (BialgEquiv.apply_symm_apply _ _).trans
    (moduleFiberFunctorReconstructionBialgEquiv_matrixCoefficient K H M φ x).symm

end TauCeti.FGComoduleCat
