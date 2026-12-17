/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.Algebra.HopfAlgebra.OfRigidFiniteComodules
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.Bialgebra

/-!
# The Hopf algebra of a rigid neutral Tannakian category

Let `K` be a field, `C` an essentially small abelian `K`-linear braided monoidal category in
which every object has a left dual, and `ω : C ⥤ ModuleCat K` a `K`-linear, exact and faithful
braided monoidal functor with finite-dimensional values. This file gives the commutative
bialgebra `B = ω.ReconstructionCoalgebra` of `ω` an antipode, making it a commutative Hopf
algebra, and so completes neutral Tannakian recognition: together with the braided monoidal
equivalence `ω.reconstructionEquivalence : C ≌ FGComoduleCat K B` and the monoidal comparison
`ω.reconstructionFiberIso` of its fibre functor with `ω`, read in `SemimoduleCat K`, both from
`TauCeti.CategoryTheory.Tannaka.Reconstruction.Bialgebra`, the category `C` is the category of
finite comodules over the commutative Hopf algebra `B`, compatibly with the fibre functors.
The Hopf algebra `B` is a definition, not an object chosen under an existential quantifier.

The antipode comes from the duals of `C`. The monoidal inverse of the reconstruction equivalence
transports the left duals of `C` to `FGComoduleCat K B` (Mathlib's
`CategoryTheory.leftRigidCategoryOfEquivalence`), and `TauCeti.HopfAlgebra.ofLeftRigid` turns
left duals of all finite comodules over a commutative bialgebra over a field into an antipode.
No symmetry beyond the braiding of `C` is used, and the antipode is constructed before tensor
endomorphisms are identified with tensor automorphisms. Since an antipode is the convolution
inverse of the identity, it does not depend on the choice of duals.

As a check, for `FGModuleCat K` with its forgetful functor to `ModuleCat K`, the identity fibre,
every matrix coefficient of the reconstructed bialgebra is a scalar, so `B` is `K` with its
trivial Hopf algebra structure
(`TauCeti.FGModuleCat.forget₂ReconstructionBialgEquiv` and
`TauCeti.FGModuleCat.antipode_forget₂_reconstructionCoalgebra`). For this the file makes the
forgetful functor `forget₂ (FGModuleCat K) (ModuleCat K)` braided and records that its values are
finite-dimensional, as instances.

## Main definitions

* The `HopfAlgebra` instance on `ω.ReconstructionCoalgebra`, extending its bialgebra structure
  (`CategoryTheory.Functor.reconstructionCoalgebra_toBialgebra`).
* `TauCeti.FGModuleCat.forget₂ReconstructionBialgEquiv`: the bialgebra of the identity fibre of
  `FGModuleCat K` is `K`.

## Main results

* `TauCeti.FGModuleCat.matrixCoefficient_forget₂_reconstructionCoalgebra`: for the identity
  fibre, a matrix coefficient is the scalar given by the functional at the vector.
* `TauCeti.FGModuleCat.bijective_counit_forget₂_reconstructionCoalgebra`: for the identity
  fibre, the counit of the reconstructed coalgebra is bijective.
* `TauCeti.FGModuleCat.antipode_forget₂_reconstructionCoalgebra`: for the identity fibre, the
  antipode is the identity.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Theorem 2.11 and its proof, Proposition 2.16
  and Definition 2.19.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti
open scoped TensorProduct

universe w v u

namespace CategoryTheory.Functor

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]
  [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]
  [MonoidalCategory C] [BraidedCategory C] [ω.Braided] [LeftRigidCategory C]

/-- **The Hopf algebra of a rigid neutral Tannakian category.** The bialgebra of `ω` has an
antipode, constructed by `TauCeti.HopfAlgebra.ofLeftRigid` from the left duals of the finite
comodules over it that the monoidal inverse of the reconstruction equivalence transports from the
left duals of `C` (`CategoryTheory.leftRigidCategoryOfEquivalence`). Its bialgebra structure is
the one of `ω.ReconstructionCoalgebra` (`reconstructionCoalgebra_toBialgebra`). -/
noncomputable instance : HopfAlgebra K ω.ReconstructionCoalgebra :=
  -- The transported duals are not made an instance: once `B` is a Hopf algebra, finite comodules
  -- over it have their own duals (`TauCeti.FGComoduleCat.instRigidCategory`).
  letI : LeftRigidCategory (FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra) :=
    leftRigidCategoryOfEquivalence (F := ω.reconstructionEquivalence.inverse)
      ω.reconstructionEquivalence.symm.toAdjunction
  HopfAlgebra.ofLeftRigid K ω.ReconstructionCoalgebra

/-- The Hopf algebra of `ω` has the bialgebra structure of `ω.ReconstructionCoalgebra`. -/
theorem reconstructionCoalgebra_toBialgebra :
    (inferInstance : HopfAlgebra K ω.ReconstructionCoalgebra).toBialgebra =
      (inferInstance : Bialgebra K ω.ReconstructionCoalgebra) :=
  (rfl)

/-- With the Hopf algebra structure of `ω.ReconstructionCoalgebra`, the reconstruction
equivalence is still monoidal and the comparison of fibre functors is still monoidal: the
monoidal structure of `FGComoduleCat K B` only depends on the underlying bialgebra. -/
example : ω.reconstructionEquivalence.IsMonoidal ∧ ω.reconstructionFiberIso.hom.IsMonoidal :=
  ⟨inferInstance, inferInstance⟩

end CategoryTheory.Functor

/-! ### The identity fibre -/

namespace TauCeti.FGModuleCat

variable (K : Type u) [Field K]

/-- The values of the forgetful functor from finite-dimensional vector spaces are
finite-dimensional. -/
instance _root_.FGModuleCat.finite_forget₂_obj (X : FGModuleCat.{u} K) :
    Module.Finite K ((forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).obj X) :=
  X.property

/-- The forgetful functor from finite-dimensional vector spaces is braided: it is the inclusion of
a full braided monoidal subcategory. -/
noncomputable instance _root_.FGModuleCat.forget₂Braided :
    (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).Braided :=
  -- The full-subcategory `HasForget₂` instance defines `forget₂` as the inclusion `P.ι`.
  inferInstanceAs (ModuleCat.isFG.{u} K).ι.Braided

variable {K} in
/-- **Matrix coefficients of the identity fibre.** For the forgetful functor of `FGModuleCat K`,
the matrix coefficient of a vector `x` and a functional `φ` is the scalar `φ x` of the bialgebra
of the functor. -/
theorem matrixCoefficient_forget₂_reconstructionCoalgebra (X : FGModuleCat.{u} K)
    (φ : Module.Dual K
      ((forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).toReconstructionComodule.obj X))
    (x : (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).toReconstructionComodule.obj X) :
    Comodule.matrixCoefficient
        (C := (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra) φ x =
      algebraMap K (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra
        (φ x) := by
  set ω := forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)
  -- The unit of `B` is the coefficient of a functional `ψ` and a vector `y` of the fibre of the
  -- unit object, and `ψ y = 1` by the counit.
  set ψ : Module.Dual K (ω.toReconstructionComodule.obj (𝟙_ (FGModuleCat.{u} K))) :=
    (Functor.OplaxMonoidal.η ω.toReconstructionComodule).hom.toLinearMap
  set y := (Functor.LaxMonoidal.ε ω.toReconstructionComodule).hom.toLinearMap 1
  have h1 : (1 : ω.ReconstructionCoalgebra) = Comodule.matrixCoefficient ψ y :=
    ω.reconstructionCoalgebra_one
  have hψ : ψ y = 1 := by
    rw [← Comodule.counit_matrixCoefficient (C := ω.ReconstructionCoalgebra), ← h1,
      Bialgebra.counit_one]
  -- Every linear map is a morphism of `FGModuleCat K`; the one sending `y` to `x` identifies the
  -- coefficient of `φ` and `x` with the coefficient of `φ x • ψ` and `y`.
  let f : 𝟙_ (FGModuleCat.{u} K) ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom (ψ.smulRight x))
  have hf : ω.toReconstructionComodule.map f y = x := by
    -- `f` acts as `ψ.smulRight x`, but on the fibre of the unit, whose carrier is `K` only up
    -- to unfolding, so `ModuleCat.hom_ofHom` does not rewrite; the application is
    -- definitionally `ψ y • x`.
    exact (congrArg (· • x) hψ).trans (one_smul K x)
  rw [← hf, Comodule.matrixCoefficient_map]
  have hφ : φ ∘ₗ (ConcreteCategory.hom (ω.toReconstructionComodule.map f)).toLinearMap =
      φ x • ψ := by
    refine LinearMap.ext fun z => ?_
    -- As for `hf`, the application of `f` to `z` is definitionally `ψ z • x`.
    exact (map_smul φ (ψ z) x).trans (mul_comm _ _)
  rw [hφ, Comodule.matrixCoefficient_smul_functional, ← h1, Algebra.algebraMap_eq_smul_one, hf]

/-- For the identity fibre of `FGModuleCat K`, every element of the reconstructed bialgebra is a
scalar. -/
theorem surjective_algebraMap_forget₂_reconstructionCoalgebra :
    Function.Surjective
      (algebraMap K (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra) := by
  set ω := forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)
  -- The matrix coefficients span `B`, and each of them is a scalar.
  have h : LinearMap.range (Algebra.linearMap K ω.ReconstructionCoalgebra) = ⊤ :=
    top_le_iff.1 <| ω.iSup_matrixCoefficientSubmodule_reconstructionComodule_eq_top.ge.trans <|
      iSup_le fun X ↦
        letI := ω.reconstructionComodule X
        Comodule.matrixCoefficientSubmodule_le fun φ x ↦
          ⟨φ x, (matrixCoefficient_forget₂_reconstructionCoalgebra X φ x).symm⟩
  exact LinearMap.range_eq_top.1 h

/-- For the identity fibre of `FGModuleCat K`, the counit of the reconstructed coalgebra is
bijective: the coalgebra is one-dimensional. -/
theorem bijective_counit_forget₂_reconstructionCoalgebra :
    Function.Bijective (Coalgebra.counit (R := K)
      (A := (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra)) := by
  have hl : Function.LeftInverse
      (Coalgebra.counit (R := K)
        (A := (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra))
      (algebraMap K (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra) :=
    Bialgebra.counit_algebraMap
  exact ⟨(hl.rightInverse_of_surjective
    (surjective_algebraMap_forget₂_reconstructionCoalgebra K)).injective, hl.surjective⟩

/-- **The bialgebra of the identity fibre is `K`.** For `FGModuleCat K` with its forgetful functor
to `ModuleCat K`, the counit is an isomorphism of bialgebras from the reconstructed bialgebra to
`K`. -/
noncomputable def forget₂ReconstructionBialgEquiv :
    (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra ≃ₐc[K] K :=
  BialgEquiv.ofBijective (Bialgebra.counitBialgHom K _)
    (bijective_counit_forget₂_reconstructionCoalgebra K)

/-- The isomorphism `forget₂ReconstructionBialgEquiv` is the counit. -/
@[simp]
theorem forget₂ReconstructionBialgEquiv_apply
    (b : (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra) :
    forget₂ReconstructionBialgEquiv K b = Coalgebra.counit (R := K) b :=
  (rfl)

/-- The inverse of `forget₂ReconstructionBialgEquiv` is the unit map `algebraMap`. -/
@[simp]
theorem forget₂ReconstructionBialgEquiv_symm_apply (c : K) :
    (forget₂ReconstructionBialgEquiv K).symm c =
      algebraMap K (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra c :=
  (forget₂ReconstructionBialgEquiv K).injective <| by simp

/-- **The antipode of the identity fibre.** For `FGModuleCat K` with its forgetful functor to
`ModuleCat K`, the antipode constructed from the duals of `FGModuleCat K` is the identity, the
antipode of `K`. -/
theorem antipode_forget₂_reconstructionCoalgebra :
    HopfAlgebra.antipode K
        (A := (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra) =
      LinearMap.id := by
  refine LinearMap.ext fun b ↦ ?_
  obtain ⟨c, rfl⟩ := surjective_algebraMap_forget₂_reconstructionCoalgebra K b
  rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one, LinearMap.id_apply]

end TauCeti.FGModuleCat
