/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Flat base change of singular homology

Let `S` be a flat `R`-algebra. Extension of scalars `M ↦ S ⊗[R] M` is then an exact functor
`ModuleCat R ⥤ ModuleCat S` which preserves coproducts, so it commutes with singular homology
(`CategoryTheory.Functor.singularHomologyFunctorObjCompIso`). Since it sends the coefficient
module `R` to `S ⊗[R] R ≅ S` (the unit isomorphism of the monoidal functor
`ModuleCat.extendScalars`), this gives the universal coefficient isomorphism for flat
coefficients,

`S ⊗[R] Hₙ(X; R) ≃ₗ[S] Hₙ(X; S)`

(`TopCat.singularHomologyBaseChangeEquiv`), natural in the space `X`: it intertwines the base
change of `f_* : Hₙ(X; R) → Hₙ(Y; R)` with `f_* : Hₙ(X; S) → Hₙ(Y; S)`
(`TopCat.singularHomologyBaseChangeEquiv_baseChange`). The simplicial version with coefficient
object `ULift R`, without the naturality, is `SSet.homologyExtendScalarsIso`.

The main example is `ℤ → k` for a field `k` of characteristic zero, which is flat because `k`
is torsion-free. If `Hₙ(X; ℤ)` is free of finite rank, then `Hₙ(X; k)` is finite-dimensional, and
the determinant over `k` of `𝟙 - f_*` for a self-map `f` of `X` is the image of the integral
determinant (`TopCat.det_id_sub_singularHomologyMap_eq_algebraMap`). Since `ℤ → k` is
injective, the two determinants vanish together. This is how an integral determinant condition
on the monodromy of a mapping torus is compared with its rational or real first Betti number.

When moreover `R → S` is injective and `Hₙ(Y; R)` is flat, for instance free, base change to `S`
loses nothing about maps into `Y`: two continuous maps `f g : X ⟶ Y` induce the same map on
`Hₙ(-; S)` exactly when they induce the same map on `Hₙ(-; R)`
(`TopCat.singularHomologyMap_eq_iff_of_flat`). For `ℤ → ℝ` this compares the actions of
self-maps on integral and on real homology when the integral homology is torsion-free.

## Main declarations

* `TopCat.singularHomologyBaseChangeEquiv`: `S ⊗[R] Hₙ(X; R) ≃ₗ[S] Hₙ(X; S)` for a flat
  `R`-algebra `S`.
* `TopCat.singularHomologyBaseChangeEquiv_baseChange`: its naturality in `X`.
* `TopCat.det_id_sub_singularHomologyMap_eq_algebraMap`: for a self-map `f` and `Hₙ(X; R)` free,
  `det (𝟙 - f_*)` over `S` is the image of `det (𝟙 - f_*)` over `R`.
* `TopCat.singularHomologyMap_eq_iff_of_flat`: for `R → S` injective and `Hₙ(Y; R)` flat, two
  maps into `Y` agree on `Hₙ(-; S)` exactly when they agree on `Hₙ(-; R)`.
* `TauCeti.finite_singularHomology_iff_of_faithfullyFlat`: for a faithfully flat extension `K` of
  `k`, `Hₙ(X; K)` is finitely generated exactly when `Hₙ(X; k)` is.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A, the universal coefficient theorem for homology.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped TensorProduct

universe w

namespace TopCat

variable {R S : Type w} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- The isomorphism `S ⊗[R] Hₙ(X; R) ≅ Hₙ(X; S)` in `ModuleCat S`, natural in `X`. -/
private def singularHomologyBaseChangeIso (n : ℕ) :
    (singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R) ⋙
        ModuleCat.extendScalars.{w, w, w} (algebraMap R S) ≅
      (singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S) :=
  -- Extension of scalars along a flat algebra is exact, so it preserves homology.
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{w, w, w} (algebraMap R S)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.2 ‹_›)
  Functor.singularHomologyFunctorObjCompIso _ _ n ≪≫
    (singularHomologyFunctor (ModuleCat.{w} S) n).mapIso
      (Functor.Monoidal.εIso (ModuleCat.extendScalars.{w, w, w} (algebraMap R S))).symm

variable (R S) in
/-- **Flat base change of singular homology**: for a flat `R`-algebra `S`, the universal
coefficient isomorphism `S ⊗[R] Hₙ(X; R) ≃ₗ[S] Hₙ(X; S)`. It is natural in `X`
(`TopCat.singularHomologyBaseChangeEquiv_baseChange`). -/
def singularHomologyBaseChangeEquiv (X : TopCat.{w}) (n : ℕ) :
    S ⊗[R] (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) ≃ₗ[S]
      ((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).obj X :=
  ((ModuleCat.extendScalarsAlgebraMapIso _).symm ≪≫
    (singularHomologyBaseChangeIso n).app X).toLinearEquiv

/-- **Naturality of flat base change**: for a continuous map `f : X ⟶ Y`, the isomorphism
`S ⊗[R] Hₙ(-; R) ≃ Hₙ(-; S)` carries the base change of `f_*` over `R` to `f_*` over `S`. -/
@[simp]
theorem singularHomologyBaseChangeEquiv_baseChange {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (x : S ⊗[R] (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)) :
    singularHomologyBaseChangeEquiv R S Y n
        ((((singularHomologyFunctor (ModuleCat.{w} R) n).obj
          (ModuleCat.of R R)).map f).hom.baseChange S x) =
      (((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map f).hom
        (singularHomologyBaseChangeEquiv R S X n x) := by
  set g := ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map f
  have h₁ : (ModuleCat.extendScalarsAlgebraMapIso _).inv (g.hom.baseChange S x) =
      (ModuleCat.extendScalars (algebraMap R S)).map g
        ((ModuleCat.extendScalarsAlgebraMapIso _).inv x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s m =>
      simp only [LinearMap.baseChange_tmul]
      rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul,
        ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
      exact (ModuleCat.ExtendScalars.map_tmul _ g s m).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂ := ConcreteCategory.congr_hom
    ((singularHomologyBaseChangeIso (S := S) n).hom.naturality f)
    ((ModuleCat.extendScalarsAlgebraMapIso _).inv x)
  rw [singularHomologyBaseChangeEquiv, singularHomologyBaseChangeEquiv, Iso.toLinearEquiv_apply,
    Iso.toLinearEquiv_apply]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [h₁]
  exact h₂

/-- **Determinants under flat base change**: for a self-map `f` of `X` and `Hₙ(X; R)` free, the
determinant of `𝟙 - f_*` on `Hₙ(X; S)` is the image in `S` of the determinant of `𝟙 - f_*` on
`Hₙ(X; R)`. (When `Hₙ(X; R)` has infinite rank, both determinants are `1` by convention.) -/
theorem det_id_sub_singularHomologyMap_eq_algebraMap {X : TopCat.{w}} (f : X ⟶ X) (n : ℕ)
    [Module.Free R (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)] :
    (LinearMap.id -
        (((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map f).hom).det =
      algebraMap R S (LinearMap.id -
        (((singularHomologyFunctor (ModuleCat.{w} R) n).obj
          (ModuleCat.of R R)).map f).hom).det := by
  set e := singularHomologyBaseChangeEquiv R S X n
  set g := ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map f
  nontriviality S
  by_cases hfin : Module.Finite R
    (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
  · have h : LinearMap.id -
        (((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map f).hom =
        e.toLinearMap ∘ₗ (LinearMap.id - g.hom).baseChange S ∘ₗ e.symm.toLinearMap := by
      ext y
      simp [LinearMap.baseChange_sub, e, g, singularHomologyBaseChangeEquiv_baseChange]
    rw [h, LinearMap.det_conj, LinearMap.det_baseChange]
  · -- A free module whose base change to the nontrivial ring `S` is finite is finite.
    rw [LinearMap.det_eq_one_of_not_module_finite hfin, map_one]
    refine LinearMap.det_eq_one_of_not_module_finite (fun hS ↦ hfin ?_) _
    let b := Module.Free.chooseBasis R
      (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    have := Module.Finite.equiv e.symm
    have := Module.Finite.finite_basis (Algebra.TensorProduct.basis S b)
    exact Module.Finite.of_basis b

/-- **Flat base change detects equality of induced maps.** Let `S` be a flat `R`-algebra with
`R → S` injective, such as `ℝ` over `ℤ`, and suppose `Hₙ(Y; R)` is a flat `R`-module, for
instance a free one. Then two continuous maps `f g : X ⟶ Y` induce the same map
`Hₙ(X; S) → Hₙ(Y; S)` exactly when they induce the same map `Hₙ(X; R) → Hₙ(Y; R)`. -/
theorem singularHomologyMap_eq_iff_of_flat [FaithfulSMul R S] {X Y : TopCat.{w}} (f g : X ⟶ Y)
    (n : ℕ)
    [Module.Flat R (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj Y)] :
    ((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map f =
        ((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map g ↔
      ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map f =
        ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map g := by
  set eX := singularHomologyBaseChangeEquiv R S X n
  set eY := singularHomologyBaseChangeEquiv R S Y n
  refine ⟨fun h ↦ ModuleCat.hom_ext ?_, fun h ↦ ModuleCat.hom_ext ?_⟩
  · -- The base changes of `f_*` and `g_*` agree, and base change to `S` is injective on maps
    -- into the flat module `Hₙ(Y; R)`.
    refine (LinearMap.baseChange_inj R _ S).1 (LinearMap.ext fun x ↦ eY.injective ?_)
    rw [singularHomologyBaseChangeEquiv_baseChange, singularHomologyBaseChangeEquiv_baseChange, h]
  · refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := eX.surjective y
    rw [← singularHomologyBaseChangeEquiv_baseChange, ← singularHomologyBaseChangeEquiv_baseChange,
      h]

end TopCat

namespace TauCeti

/-- For a faithfully flat extension `K` of the commutative ring `k`, such as an extension of fields,
the homology `Hⱼ(X; K)` is finitely generated exactly when `Hⱼ(X; k)` is. -/
theorem finite_singularHomology_iff_of_faithfullyFlat (k K : Type w) [CommRing k] [CommRing K]
    [Algebra k K] [Module.FaithfullyFlat k K] (X : Type w) [TopologicalSpace X] (j : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) j).obj (ModuleCat.of K K)).obj
        (TopCat.of X)) ↔
      Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) j).obj (ModuleCat.of k k)).obj
        (TopCat.of X)) := by
  rw [← Module.Finite.equiv_iff (TopCat.singularHomologyBaseChangeEquiv k K (TopCat.of X) j)]
  exact ⟨fun _ ↦ .of_finite_tensorProduct_of_faithfullyFlat K, fun _ ↦ inferInstance⟩

end TauCeti
