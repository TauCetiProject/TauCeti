/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Category
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.CochainComplex
public import TauCeti.RingTheory.GradedAlgebra.AlgHom

/-!
# The cochain map of a differential graded algebra morphism

A DG algebra morphism is, in particular, a map of cochain complexes. This interface connects
the internal direct-sum grading used for algebra multiplication to Mathlib's cochain-complex API.
The map on degree `n` is the restriction of the algebra morphism to homogeneous degree `n`.
`TauCeti.DGAlgHom.nativeCochainMap` is the same map between the native complexes
`TauCeti.IsDGAlgebra.nativeCochainComplex`, when both carriers live in one universe.
It supplies the Hom-complex map for the one-object DG functor of a DG algebra morphism.
The file also bundles the forgetful functor `TauCeti.DGAlgCat.toCochainComplexFunctor` from
`DGAlgCat R` to `CochainComplex (ModuleCat R) ℤ`.

## References

* B. Keller, *Deriving DG categories*, Section 1.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uB uC uExtra

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC}
  [CommRing R] [Ring A] [Ring B] [Ring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}

namespace DGAlgHom

variable {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {hC : IsDGAlgebra 𝒞 dC}

/-- A DG algebra morphism, viewed as a map of the underlying cochain complexes. -/
noncomputable def toCochainMap (f : DGAlgHom hA hB) :
    hA.toCochainComplex.{uR, uA, max uB uExtra} ⟶
      hB.toCochainComplex.{uR, uB, max uA uExtra} :=
  gradedCochainComplexMap f.toGradedAlgHom.toAlgHom.toLinearMap
    f.toGradedAlgHom.isHomogeneous_toLinearMap (fun _ x ↦ by simp)

/-- The cochain map acts on homogeneous elements by the DG algebra morphism. -/
@[simp]
theorem toCochainMap_f_apply (f : DGAlgHom hA hB) (n : ℤ) (x : 𝒜 n) :
    (eqToHom (gradedCochainComplexLift_X.{uR, uB, max uA uExtra} n)
      ((f.toCochainMap.f n)
        (eqToHom (gradedCochainComplexLift_X.{uR, uA, max uB uExtra} n).symm
          (ULift.up x)))).down.val = f x := by
  simpa [toCochainMap, AlgHom.toLinearMap_apply] using
    gradedCochainComplexMap_f_apply (hdeg := LinearMap.isHomogeneous_def.mpr
      fun _ _ ha ↦ hA.map_mem ha) (hsq := fun _ y ↦ hA.sq_zero y)
      (hdegN := LinearMap.isHomogeneous_def.mpr fun _ _ hb ↦ hB.map_mem hb)
      (hsqN := fun _ y ↦ hB.sq_zero y)
      f.toGradedAlgHom.toAlgHom.toLinearMap f.toGradedAlgHom.isHomogeneous_toLinearMap
      (fun _ y ↦ by simp) n x

/-- The identity DG algebra morphism induces the identity cochain map. -/
@[simp]
theorem toCochainMap_id (hA : IsDGAlgebra 𝒜 dA) :
    (DGAlgHom.id hA).toCochainMap = 𝟙 hA.toCochainComplex := by
  have hlin : (DGAlgHom.id hA).toGradedAlgHom.toAlgHom.toLinearMap =
      (LinearMap.id : A →ₗ[R] A) := by
    ext x
    simp
  calc
    (DGAlgHom.id hA).toCochainMap =
        gradedCochainComplexMap (hdeg := LinearMap.isHomogeneous_def.mpr
          fun _ _ ha ↦ hA.map_mem ha) (hsq := fun _ y ↦ hA.sq_zero y)
          (hdegN := LinearMap.isHomogeneous_def.mpr fun _ _ ha ↦ hA.map_mem ha)
          (hsqN := fun _ y ↦ hA.sq_zero y) (LinearMap.id : A →ₗ[R] A)
          (LinearMap.isHomogeneous_id 𝒜) (fun _ _ ↦ rfl) := by
            exact gradedCochainComplexMap_congr hlin _ _ _ _
    _ = 𝟙 hA.toCochainComplex := gradedCochainComplexMap_id

/-- Composition of DG algebra morphisms induces composition of cochain maps. -/
theorem toCochainMap_comp (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) :
    (g.comp f).toCochainMap.{uR, uA, uC, max uB uExtra} =
      f.toCochainMap.{uR, uA, uB, max uC uExtra} ≫
        g.toCochainMap.{uR, uB, uC, max uA uExtra} := by
  have hlin : (g.comp f).toGradedAlgHom.toAlgHom.toLinearMap =
      g.toGradedAlgHom.toAlgHom.toLinearMap.comp
        f.toGradedAlgHom.toAlgHom.toLinearMap := by
    ext x
    simp
  have hgf : LinearMap.IsHomogeneous
      (g.toGradedAlgHom.toAlgHom.toLinearMap.comp
        f.toGradedAlgHom.toAlgHom.toLinearMap) 𝒜 𝒞 0 := by
    rw [← hlin]
    exact (g.comp f).toGradedAlgHom.isHomogeneous_toLinearMap
  have hcommgf (p : ℤ) (x : 𝒜 p) :
      dC ((g.toGradedAlgHom.toAlgHom.toLinearMap.comp
        f.toGradedAlgHom.toAlgHom.toLinearMap) x) =
      (g.toGradedAlgHom.toAlgHom.toLinearMap.comp
        f.toGradedAlgHom.toAlgHom.toLinearMap) (dA x) := by
    simp
  calc
    (g.comp f).toCochainMap.{uR, uA, uC, max uB uExtra} = gradedCochainComplexMap
        (g.toGradedAlgHom.toAlgHom.toLinearMap.comp
          f.toGradedAlgHom.toAlgHom.toLinearMap) hgf hcommgf := by
        exact gradedCochainComplexMap_congr hlin _ _ _ _
    _ = f.toCochainMap.{uR, uA, uB, max uC uExtra} ≫ g.toCochainMap.{uR, uB, uC, max uA uExtra} :=
      gradedCochainComplexMap_comp _ _ _ _ _ _

section ULiftIndependence

universe uU uW

/-- Whether a DG algebra map induces a quasi-isomorphism of underlying cochain complexes does not
depend on the universe the complexes are lifted to. -/
theorem quasiIso_toCochainMap_iff (f : DGAlgHom hA hB) :
    QuasiIso f.toCochainMap.{uR, uA, uB, max uU uW} ↔ QuasiIso f.toCochainMap.{uR, uA, uB, uU} := by
  unfold toCochainMap
  exact quasiIso_gradedCochainComplexMap_iff _ _ _

end ULiftIndependence

section NativeCochainMap

variable {B₀ : Type uA} [Ring B₀] [Algebra R B₀]
  {ℬ₀ : ℤ → Submodule R B₀} [GradedAlgebra ℬ₀] {dB₀ : B₀ →ₗ[R] B₀} {hB₀ : IsDGAlgebra ℬ₀ dB₀}

/-- The map of native graded complexes induced by a DG algebra homomorphism whose source and
target carriers live in the same universe. -/
noncomputable def nativeCochainMap (f : DGAlgHom hA hB₀) :
    hA.nativeCochainComplex ⟶ hB₀.nativeCochainComplex :=
  gradedCochainComplexHom f.toGradedAlgHom.toAlgHom.toLinearMap
    f.toGradedAlgHom.isHomogeneous_toLinearMap (fun _ x ↦ by simp)

/-- On homogeneous components, the native cochain map is the underlying DG algebra map. -/
@[simp]
theorem nativeCochainMap_f_apply (f : DGAlgHom hA hB₀) (p : ℤ)
    (x : hA.nativeCochainComplex.X p) :
    (gradedCochainComplexXEquiv p ((nativeCochainMap f).f p x) : B₀) =
      f (gradedCochainComplexXEquiv p x) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ _ _

/-- The identity DG algebra morphism induces the identity native cochain map. -/
@[simp]
theorem nativeCochainMap_id (hA : IsDGAlgebra 𝒜 dA) :
    nativeCochainMap (DGAlgHom.id hA) = 𝟙 hA.nativeCochainComplex :=
  gradedCochainComplex_hom_ext fun p x ↦ by
    simp only [nativeCochainMap_f_apply, DGAlgHom.id_apply, HomologicalComplex.id_f,
      ModuleCat.hom_id, LinearMap.id_apply]

/-- Composition of DG algebra morphisms induces composition of native cochain maps. -/
theorem nativeCochainMap_comp {C₀ : Type uA} [Ring C₀] [Algebra R C₀]
    {𝒞₀ : ℤ → Submodule R C₀} [GradedAlgebra 𝒞₀] {dC₀ : C₀ →ₗ[R] C₀}
    {hC₀ : IsDGAlgebra 𝒞₀ dC₀} (g : DGAlgHom hB₀ hC₀) (f : DGAlgHom hA hB₀) :
    nativeCochainMap (g.comp f) = nativeCochainMap f ≫ nativeCochainMap g :=
  gradedCochainComplex_hom_ext fun p x ↦ by
    simp only [nativeCochainMap_f_apply, DGAlgHom.comp_apply, HomologicalComplex.comp_f,
      ModuleCat.hom_comp, LinearMap.comp_apply]

end NativeCochainMap

end DGAlgHom

namespace DGAlgCat

/-- The forgetful functor sending a bundled differential graded `R`-algebra to its underlying
integer-graded cochain complex of `R`-modules (lifted to universe `max uA uExtra`). -/
noncomputable def toCochainComplexFunctor (R : Type uR) [CommRing R] :
    DGAlgCat.{uA} R ⥤ CochainComplex (ModuleCat.{max uA uExtra} R) ℤ where
  obj X := X.isDGAlgebra.toCochainComplex.{uR, uA, max uA uExtra}
  map {X Y} f := f.hom.toCochainMap.{uR, uA, uA, max uA uExtra}
  map_id X := by
    simpa only [DGAlgCat.hom_id] using DGAlgHom.toCochainMap_id X.isDGAlgebra
  map_comp {X Y Z} f g := by
    simpa only [DGAlgCat.hom_comp] using
      DGAlgHom.toCochainMap_comp.{uR, uA, uA, uA, max uA uExtra} g.hom f.hom

/-- On objects, `toCochainComplexFunctor R` returns `X.isDGAlgebra.toCochainComplex`. -/
@[simp]
theorem toCochainComplexFunctor_obj (R : Type uR) [CommRing R] (X : DGAlgCat.{uA} R) :
    (toCochainComplexFunctor.{uR, uA, uExtra} R).obj X =
      X.isDGAlgebra.toCochainComplex.{uR, uA, max uA uExtra} :=
  (rfl)

/-- On morphisms, `toCochainComplexFunctor R` returns `f.hom.toCochainMap` transported along the
object formulas. -/
theorem toCochainComplexFunctor_map (R : Type uR) [CommRing R] {X Y : DGAlgCat.{uA} R}
    (f : X ⟶ Y) :
    (toCochainComplexFunctor.{uR, uA, uExtra} R).map f =
      eqToHom (toCochainComplexFunctor_obj.{uR, uA, uExtra} R X) ≫
        f.hom.toCochainMap.{uR, uA, uA, max uA uExtra} ≫
        eqToHom (toCochainComplexFunctor_obj.{uR, uA, uExtra} R Y).symm := by
  have hX : eqToHom (toCochainComplexFunctor_obj.{uR, uA, uExtra} R X) = 𝟙 _ := eqToHom_refl _ _
  have hY : eqToHom (toCochainComplexFunctor_obj.{uR, uA, uExtra} R Y).symm = 𝟙 _ :=
    eqToHom_refl _ _
  rw [hX, hY]
  simp only [toCochainComplexFunctor, Category.id_comp, Category.comp_id]

end DGAlgCat

end TauCeti
