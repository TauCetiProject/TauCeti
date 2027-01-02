/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone
public import TauCeti.AlgebraicTopology.CyclicObject.Tensor.Basic
public import TauCeti.AlgebraicTopology.SimplicialObject.Homology.Cross
import TauCeti.Algebra.Homology.MixedComplex.SBI
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Vanishing

/-!
# The cyclic homology of a tensor product of cyclic modules

Let `X` and `Y` be cyclic modules over a commutative ring. The homology cross product
(`CategoryTheory.SimplicialObject.homologyCross`), followed by the map `I` of Connes' `SBI`
sequence, is a bilinear map `HH_r(X) × HH_q(Y) → HC_{r+q}(X ⊗ Y)`.

## Main definitions and results

* `TauCeti.CyclicObject.cyclicHomologyCross`: this bilinear map.
* `TauCeti.CyclicObject.lift_cyclicHomologyCross`: the corresponding linear map on the tensor
  product.
* `TauCeti.CyclicObject.cyclicHomologyCross_naturality`: it is natural in `X` and `Y`.
* `TauCeti.CyclicObject.isZero_cyclic_homology_tensorObj_of_isZero`: the cyclic homology of `X ⊗ Y`
  vanishes in degree `m` if `X` has flat terms in the degrees below `m` and its Hochschild homology
  vanishes in the degrees at most `m`.

## References

* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §4.3.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Simplicial AlgebraicTopology
open scoped TensorProduct

namespace TauCeti.CyclicObject

universe u

variable {R : Type u} [CommRing R] (X Y : CyclicObject (ModuleCat.{u} R)) {r q n : ℕ}

/-- The homology cross product `HH_r(X) × HH_q(Y) → HHₙ(X ⊗ Y)` for `r + q = n`, followed by the map
`I : HHₙ(X ⊗ Y) ⟶ HCₙ(X ⊗ Y)` of Connes' `SBI` sequence, as a bilinear map. -/
def cyclicHomologyCross (h : r + q = n) :
    ((alternatingFaceMapComplex _).obj X.toSimplicial).homology r →ₗ[R]
      ((alternatingFaceMapComplex _).obj Y.toSimplicial).homology q →ₗ[R]
        (X.tensorObj Y).mixedComplex.cyclic.homology n :=
  (TensorProduct.mk R _ _).compr₂
    ((((X.tensorObj Y).mixedComplexHomologyIso n).inv ≫
        homologyMap (X.tensorObj Y).mixedComplex.toCyclic n).hom ∘ₗ
      (SimplicialObject.homologyCross X.toSimplicial Y.toSimplicial r q n h).hom)

/-- The defining formula of `cyclicHomologyCross`. -/
lemma cyclicHomologyCross_apply (h : r + q = n)
    (o : ((alternatingFaceMapComplex _).obj X.toSimplicial).homology r)
    (y : ((alternatingFaceMapComplex _).obj Y.toSimplicial).homology q) :
    cyclicHomologyCross X Y h o y = homologyMap (X.tensorObj Y).mixedComplex.toCyclic n
      (((X.tensorObj Y).mixedComplexHomologyIso n).inv
        (SimplicialObject.homologyCross X.toSimplicial Y.toSimplicial r q n h (o ⊗ₜ y))) :=
  (rfl)

/-- The linear map `HH_r(X) ⊗ HH_q(Y) → HCₙ(X ⊗ Y)` given by `cyclicHomologyCross` is the homology
cross product followed by `I`. -/
lemma lift_cyclicHomologyCross (h : r + q = n) :
    TensorProduct.lift (cyclicHomologyCross X Y h) =
      (((X.tensorObj Y).mixedComplexHomologyIso n).inv ≫
        homologyMap (X.tensorObj Y).mixedComplex.toCyclic n).hom ∘ₗ
          (SimplicialObject.homologyCross X.toSimplicial Y.toSimplicial r q n h).hom :=
  TensorProduct.lift_mk_compr₂ _

/-- If `z` is the class of `HHₙ(X ⊗ Y)` which the Alexander–Whitney map sends to the image of `w`
under the cross product of the Hochschild complexes, then the linear map given by
`cyclicHomologyCross` sends `w` to the image of `z` under `I`. -/
lemma lift_cyclicHomologyCross_apply_of_homologyMap_alexanderWhitney_eq (h : r + q = n)
    {w : ((alternatingFaceMapComplex _).obj X.toSimplicial).homology r ⊗[R]
      ((alternatingFaceMapComplex _).obj Y.toSimplicial).homology q}
    {z : ((alternatingFaceMapComplex _).obj (X.tensorObj Y).toSimplicial).homology n}
    (hz : homologyMap (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) n z =
      homologyCross ((alternatingFaceMapComplex _).obj X.toSimplicial)
        ((alternatingFaceMapComplex _).obj Y.toSimplicial) r q n h w) :
    TensorProduct.lift (cyclicHomologyCross X Y h) w =
      homologyMap (X.tensorObj Y).mixedComplex.toCyclic n
        (((X.tensorObj Y).mixedComplexHomologyIso n).inv z) := by
  have hcross : SimplicialObject.homologyCross X.toSimplicial Y.toSimplicial r q n h w = z := by
    refine (ConcreteCategory.bijective_of_isIso (homologyMap
      (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) n)).1 (.trans ?_ hz.symm)
    rw [← ModuleCat.comp_apply, SimplicialObject.homologyCross_comp_homologyMap_alexanderWhitney]
  rw [lift_cyclicHomologyCross, LinearMap.comp_apply, hcross, ModuleCat.hom_comp,
    LinearMap.comp_apply]

variable {X Y} in
/-- **Naturality of `cyclicHomologyCross`** in both cyclic modules. -/
lemma cyclicHomologyCross_naturality {X' Y' : CyclicObject (ModuleCat.{u} R)} (f : X ⟶ X')
    (g : Y ⟶ Y') (h : r + q = n)
    (o : ((alternatingFaceMapComplex _).obj X.toSimplicial).homology r)
    (y : ((alternatingFaceMapComplex _).obj Y.toSimplicial).homology q) :
    cyclicHomologyCross X' Y' h
        (homologyMap ((alternatingFaceMapComplex _).map f.toSimplicial) r o)
        (homologyMap ((alternatingFaceMapComplex _).map g.toSimplicial) q y) =
      homologyMap (MixedComplex.cyclicMap (mixedComplexMap (CyclicObject.tensorHom f g))) n
        (cyclicHomologyCross X Y h o y) := by
  have hI := congrArg (homologyMap · (n : ℤ))
    (MixedComplex.toCyclic_naturality (mixedComplexMap (CyclicObject.tensorHom f g)))
  simp only [homologyMap_comp] at hI
  have hinv := mixedComplexHomologyIso_inv_naturality (CyclicObject.tensorHom f g) n
  rw [tensorHom_toSimplicial] at hinv
  have hcross := SimplicialObject.homologyCross_naturality_assoc f.toSimplicial g.toSimplicial
    r q n h (((X'.tensorObj Y').mixedComplexHomologyIso n).inv ≫
      homologyMap (X'.tensorObj Y').mixedComplex.toCyclic n)
  rw [reassoc_of% hinv, hI] at hcross
  rw [cyclicHomologyCross_apply, cyclicHomologyCross_apply]
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] using
    ConcreteCategory.congr_hom hcross (o ⊗ₜ y)

variable {X} in
/-- Let `X` have flat terms in the degrees below `m`. If the Hochschild homology of `X` vanishes in
the degrees at most `m`, then the cyclic homology of `X ⊗ Y` vanishes in degree `m`. -/
theorem isZero_cyclic_homology_tensorObj_of_isZero {m : ℤ}
    (hflat : ∀ p : ℕ, p < m → Module.Flat R (X.toSimplicial _⦋p⦌)) (hX : ∀ p : ℕ, p ≤ m →
      IsZero (((alternatingFaceMapComplex _).obj X.toSimplicial).homology p)) :
    IsZero ((X.tensorObj Y).mixedComplex.cyclic.homology m) := by
  refine MixedComplex.isZero_cyclic_homology_of_le
    (fun _ ↦ (X.tensorObj Y).isZero_mixedComplex_X_of_neg)
    (fun i hi ↦ isZero_mixedComplex_homology fun j hj ↦ ?_) le_rfl
  let K := (alternatingFaceMapComplex _).obj X.toSimplicial
  have hK := K.exactAt_tensorObj_of_exactAt_left (n := j)
    (fun p hp ↦ by
      rw [alternatingFaceMapComplex_obj_X]
      exact hflat p (by omega))
    (fun p hp ↦ (exactAt_iff_isZero_homology _ _).2 (hX p (by omega)))
    ((alternatingFaceMapComplex _).obj Y.toSimplicial)
  exact hK.isZero_homology.of_iso
    (asIso (homologyMap (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) j))

end TauCeti.CyclicObject
