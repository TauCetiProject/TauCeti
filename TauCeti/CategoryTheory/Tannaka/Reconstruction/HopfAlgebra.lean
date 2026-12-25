/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import TauCeti.Algebra.Bialgebra.Equiv
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.Algebra.HopfAlgebra.OfRigidFiniteComodules
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.Bialgebra

/-!
# The Hopf algebra of a rigid neutral Tannakian category

Let `K` be a field, `C` an essentially small abelian `K`-linear braided monoidal category in
which every object has a left dual, and `ω : C ⥤ ModuleCat K` a `K`-linear, exact and faithful
braided monoidal functor with finite-dimensional values. This file gives the commutative
bialgebra `B = ω.ReconstructionCoalgebra` of `ω` an antipode, making it a commutative Hopf
algebra. Together with the braided monoidal equivalence
`ω.reconstructionEquivalence : C ≌ FGComoduleCat K B` and the monoidal comparison
`ω.reconstructionFiberIso` of its fibre functor with `ω`, read in `SemimoduleCat K`, both from
`TauCeti.CategoryTheory.Tannaka.Reconstruction.Bialgebra`, the category `C` is equivalent to the
category of finite comodules over the commutative Hopf algebra `B`, compatibly with the fibre
functors.

The antipode comes from the duals of `C`. The monoidal inverse of the reconstruction equivalence
transports the left duals of `C` to `FGComoduleCat K B` (Mathlib's
`CategoryTheory.leftRigidCategoryOfEquivalence`), and `TauCeti.HopfAlgebra.ofLeftRigid` turns
left duals of all finite comodules over a commutative bialgebra over a field into an antipode.
No symmetry beyond the braiding of `C` is used, and the antipode uses only the left duals of
`C`: no identification of the endomorphisms of the unit object with `K` is needed. Since an
antipode is the convolution inverse of the identity, it does not depend on the choice of duals.

As a check, for `FGModuleCat K` with its forgetful functor to `ModuleCat K`, the identity fibre,
every matrix coefficient of the reconstructed bialgebra is a scalar, so `B` is `K` with its
trivial Hopf algebra structure
(`TauCeti.FGModuleCat.forget₂ReconstructionBialgEquiv` and
`TauCeti.FGModuleCat.antipode_forget₂_reconstructionCoalgebra`). This uses the instances
`FGModuleCat.forget₂Braided` and `FGModuleCat.finite_forget₂_obj` of
`TauCeti.Algebra.Category.FGModuleCat.Basic`.

## Main definitions

* The `HopfAlgebra` instance on `ω.ReconstructionCoalgebra`, extending its bialgebra structure
  (`CategoryTheory.Functor.reconstructionCoalgebra_toBialgebra`).
* `TauCeti.FGModuleCat.forget₂ReconstructionBialgEquiv`: the bialgebra of the identity fibre of
  `FGModuleCat K` is `K`, by the counit (`Bialgebra.counitBialgEquivOfSurjective`).

## Main results

* `CategoryTheory.Functor.exists_hopfAlgebra_braided_equivalence_fgComoduleCat`: **neutral
  Tannakian recognition** for a left exact fibre functor `ω : C ⥤ FGModuleCat K`. The category
  `C` is braided monoidally equivalent to the finite comodules over a commutative Hopf algebra,
  and the forgetful functor after this equivalence is monoidally isomorphic to `ω`. No
  identification of `End (𝟙_ C)` with `K`, no tensor generator and no right exactness of `ω` is
  assumed.
* `TauCeti.FGModuleCat.forget₂ReconstructionBialgEquiv_apply` and
  `TauCeti.FGModuleCat.forget₂ReconstructionBialgEquiv_symm_apply`: this equivalence is the
  counit, and its inverse is `algebraMap`.
* `FGModuleCat.matrixCoefficient_forget₂_reconstructionCoalgebra`: for the identity fibre, a
  matrix coefficient is the scalar given by the functional at the vector.
* `TauCeti.FGModuleCat.algebraMap_forget₂_reconstructionCoalgebra_surjective`: for the identity
  fibre, every element of the reconstructed bialgebra is a scalar.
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

section HopfAlgebra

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

end HopfAlgebra

/-! ### Neutral Tannakian recognition -/

section Recognition

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] [CategoryTheory.Linear K C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C]

/-- **Neutral Tannakian recognition.** Let `C` be an essentially small abelian `K`-linear braided
monoidal category with left duals, and `ω : C ⥤ FGModuleCat K` a `K`-linear, left exact and
faithful braided monoidal functor. Then there are a commutative Hopf algebra `H` over `K`, an
equivalence `E` from `C` to the finite comodules over `H` whose functor is braided monoidal, and a
monoidal isomorphism `α` from the forgetful functor after `E` to `ω`, both read in
`SemimoduleCat K`.

For a symmetric `C` the equivalence is symmetric monoidal. No identification of `End (𝟙_ C)`
with `K`, no tensor generator and no right exactness of `ω` is assumed: by duality a left exact
tensor functor between rigid categories preserves epimorphisms
(`CategoryTheory.Functor.preservesEpimorphisms_of_preservesMonomorphisms`). The Hopf algebra is
`(ω ⋙ forget₂ _ (ModuleCat K)).ReconstructionCoalgebra`, with its `reconstructionEquivalence`
and `reconstructionFiberIso`. Any other such `H` is isomorphic to it as a bialgebra, compatibly
with the equivalences (`CategoryTheory.Functor.reconstructionBialgEquiv` and
`CategoryTheory.Functor.reconstructionCorestrictIso` in
`TauCeti.CategoryTheory.Tannaka.Reconstruction.Points`). -/
theorem exists_hopfAlgebra_braided_equivalence_fgComoduleCat (ω : C ⥤ FGModuleCat.{u} K)
    [ω.Linear K] [ω.Faithful] [PreservesFiniteLimits ω] [ω.Braided] :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra K H)
      (E : C ≌ FGComoduleCat.{u, u, u} K H) (_ : E.functor.Braided),
      ∃ α : E.functor ⋙ forget₂ _ (SemimoduleCat.{u} K) ≅
        (ω ⋙ forget₂ _ (ModuleCat.{u} K)) ⋙ ModuleCat.equivalenceSemimoduleCat.functor,
        NatTrans.IsMonoidal α.hom := by
  -- A left exact functor between abelian categories is additive, and by duality it preserves
  -- epimorphisms, using the right duals that the braiding gives `C`.
  have : ω.Additive := ω.additive_of_preserves_binary_products
  let := BraidedCategory.rightRigidCategoryOfLeftRigidCategory (C := C)
  have : ω.PreservesEpimorphisms := ω.preservesEpimorphisms_of_preservesMonomorphisms
  -- The forgetful functor of `FGModuleCat K` is additive, linear, faithful, braided and exact,
  -- with finite-dimensional values, so reconstruction applies to `ω ⋙ forget₂ _ (ModuleCat K)`.
  exact ⟨_, _, _, (ω ⋙ forget₂ _ (ModuleCat.{u} K)).reconstructionEquivalence, inferInstance,
    (ω ⋙ forget₂ _ (ModuleCat.{u} K)).reconstructionFiberIso, inferInstance⟩

end Recognition

end CategoryTheory.Functor

/-! ### The identity fibre -/

namespace TauCeti.FGModuleCat

variable (K : Type u) [Field K]

variable {K} in
/-- **Matrix coefficients of the identity fibre.** For the forgetful functor of `FGModuleCat K`,
the matrix coefficient of a vector `x` and a functional `φ` is the scalar `φ x` of the bialgebra
of the functor. -/
@[simp]
theorem _root_.FGModuleCat.matrixCoefficient_forget₂_reconstructionCoalgebra
    (X : FGModuleCat.{u} K) (φ : Module.Dual K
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
theorem algebraMap_forget₂_reconstructionCoalgebra_surjective :
    Function.Surjective
      (algebraMap K (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra) := by
  set ω := forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)
  -- The matrix coefficients span `B`, and each of them is a scalar.
  have h : LinearMap.range (Algebra.linearMap K ω.ReconstructionCoalgebra) = ⊤ :=
    top_le_iff.1 <| ω.iSup_matrixCoefficientSubmodule_reconstructionComodule_eq_top.ge.trans <|
      iSup_le fun X ↦
        letI := ω.reconstructionComodule X
        Comodule.matrixCoefficientSubmodule_le fun φ x ↦
          ⟨φ x, (X.matrixCoefficient_forget₂_reconstructionCoalgebra φ x).symm⟩
  exact LinearMap.range_eq_top.1 h

/-- **The bialgebra of the identity fibre is `K`.** For `FGModuleCat K` with its forgetful functor
to `ModuleCat K`, the counit is an isomorphism of bialgebras from the reconstructed bialgebra to
`K`, built by `Bialgebra.counitBialgEquivOfSurjective`. -/
noncomputable def forget₂ReconstructionBialgEquiv :
    (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra ≃ₐc[K] K :=
  Bialgebra.counitBialgEquivOfSurjective (algebraMap_forget₂_reconstructionCoalgebra_surjective K)

/-- The identification of the bialgebra of the identity fibre with `K` is the counit. -/
@[simp]
theorem forget₂ReconstructionBialgEquiv_apply
    (x : (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra) :
    forget₂ReconstructionBialgEquiv K x = Coalgebra.counit (R := K) x := by
  rw [forget₂ReconstructionBialgEquiv]
  exact Bialgebra.counitBialgEquivOfSurjective_apply _ x

/-- The inverse of the identification of the bialgebra of the identity fibre with `K` is
`algebraMap`. -/
@[simp]
theorem forget₂ReconstructionBialgEquiv_symm_apply (r : K) :
    (forget₂ReconstructionBialgEquiv K).symm r =
      algebraMap K (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra r := by
  rw [forget₂ReconstructionBialgEquiv]
  exact Bialgebra.counitBialgEquivOfSurjective_symm_apply _ r

/-- **The antipode of the identity fibre.** For `FGModuleCat K` with its forgetful functor to
`ModuleCat K`, the antipode constructed from the duals of `FGModuleCat K` is the identity, the
antipode of `K`. -/
theorem antipode_forget₂_reconstructionCoalgebra :
    HopfAlgebra.antipode K
        (A := (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra) =
      LinearMap.id := by
  refine LinearMap.ext fun b ↦ ?_
  obtain ⟨c, rfl⟩ := algebraMap_forget₂_reconstructionCoalgebra_surjective K b
  rw [TauCeti.HopfAlgebra.antipode_algebraMap, LinearMap.id_apply]

end TauCeti.FGModuleCat
