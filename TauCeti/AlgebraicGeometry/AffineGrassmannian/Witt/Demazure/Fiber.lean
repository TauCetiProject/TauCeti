/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Fibration
import TauCeti.RingTheory.Filtration.Demazure.Fiber
import TauCeti.RingTheory.Grassmannian.BaseChange

/-!
# The fibres of the first step of the Demazure functor

Let `Q` be a finite `W(R)`-module. The first step of a Demazure filtration is a map from the functor
`Dem_μ(Q)` on perfect `R`-algebras to the Grassmannian `S ↦ G(c, S ⊗ Q; S)`, where
`c = #{j | 0 < μ j}`. This file computes its fibre over a point `g` with values in an arbitrary
perfect `R`-algebra `S`: it is the functor `Dem_{μ - 1}(Q')` on perfect `S`-algebras, where `Q'` is
the kernel of `W(S) ⊗ Q → (S ⊗ Q) ⧸ g`, a finite `W(S)`-module
(`TauCeti.AffineGrassmannian.exists_isFiber_wittDemazureToGrassmannian`). For points defined over
`R` itself this is `TauCeti.AffineGrassmannian.wittDemazureFiberIso`.

## Main results

* `TauCeti.AffineGrassmannian.rTensor_mem_toSubmodule_wittDemazureToGrassmannian_app_iff`: the
  step `N 1` is the preimage under `W(S) ⊗ Q → S ⊗ Q` of the kernel of the first step.
* `TauCeti.AffineGrassmannian.exists_isFiber_wittDemazureToGrassmannian`: the fibres of the first
  step are Demazure functors of finite modules.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13.
-/

public section

open CategoryTheory Finset Module TensorProduct CommAlgCat TauCeti.CommAlgCat
open scoped Module.Grassmannian

universe u

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

local notation "𝕎" => WittVector p

namespace TauCeti.AffineGrassmannian

variable {ι : Type*} [Fintype ι] {μ : ι → ℕ} {Q : Type u} [AddCommGroup Q]
  [Module (WittVector p R) Q]

omit [Fintype ι] in
/-- For a point `y` of the Grassmannian of the reduction modulo `p` of `W(S) ⊗ Q`, read over `S`,
the preimage of its kernel under `W(S) ⊗ Q → S ⊗ Q` is `y.comapMkQ`. -/
private theorem rTensor_mem_map_reductionEquiv_iff {S : PerfectFpAlgCat.{u} p R} {k : ℕ}
    {y : G(k, ((wittVector p R).obj S.obj ⊗[𝕎 R] Q) ⧸
        (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) ((wittVector p R).obj S.obj)) •
        (⊤ : Submodule ((wittVector p R).obj S.obj) ((wittVector p R).obj S.obj ⊗[𝕎 R] Q));
        (wittVector p R).obj S.obj ⧸
          (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) ((wittVector p R).obj S.obj)))}
    {z : (wittVector p R).obj S.obj ⊗[𝕎 R] Q} :
    ((wittVectorConstantCoeff p R).app S.obj).hom.toLinearMap.rTensor Q z ∈
      (Grassmannian.map ((wittVectorReductionIso p R).hom.app S).hom
        (Grassmannian.reductionEquiv _ y)).toSubmodule ↔ z ∈ y.comapMkQ := by
  rw [← Grassmannian.rTensor_mem_map_reductionEquiv_iff
    (ConcreteCategory.bijective_of_isIso ((wittVectorReductionIso p R).hom.app S)).1]
  -- The quotient map followed by `W(S) ⧸ p W(S) ≅ S` is the zeroth Witt coordinate.
  exact iff_of_eq (congrArg (fun f : (wittVector p R).obj S.obj →ₐ[𝕎 R]
      (restrictScalars (WittVector.constantCoeff : 𝕎 R →+* R)).obj S.obj ↦
      f.toLinearMap.rTensor Q z ∈ _) (wittVectorReductionIso_hom_app_hom_comp_mkₐ S).symm)

/-- The first step of `N`, read over `S`, determines `N 1`: it is the preimage of the kernel of the
first step under `W(S) ⊗ Q → S ⊗ Q`. -/
theorem rTensor_mem_toSubmodule_wittDemazureToGrassmannian_app_iff
    {S : PerfectFpAlgCat.{u} p R}
    {N : ((Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R)
      ((wittVector p R).obj S.obj))).DemazureFiltration μ ((wittVector p R).obj S.obj ⊗[𝕎 R] Q)}
    {z : (wittVector p R).obj S.obj ⊗[𝕎 R] Q} :
    ((wittVectorConstantCoeff p R).app S.obj).hom.toLinearMap.rTensor Q z ∈
      ((wittDemazureToGrassmannian p μ Q).app S N).toSubmodule ↔ z ∈ N.N 1 := by
  rw [← N.comapMkQ_toGrassmannian, ← rTensor_mem_map_reductionEquiv_iff,
    show (wittDemazureToGrassmannian p μ Q).app S N = _ from
      wittDemazureToGrassmannian_app_apply S N]

/-- Every point `g` over `S` of the Grassmannian of `Q` comes from a point `x` of the Grassmannian
of the reduction modulo `p` of `W(S) ⊗ Q`. -/
private theorem exists_mem_comapMkQ_iff {S : PerfectFpAlgCat.{u} p R} {k : ℕ}
    (g : ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars WittVector.constantCoeff ⋙
      Grassmannian.functor (R := 𝕎 R) (M := Q) k).obj S)
    (J : Ideal ((wittVector p R).obj S.obj))
    (hJ : (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) ((wittVector p R).obj S.obj)) = J) :
    ∃ x : G(k, ((wittVector p R).obj S.obj ⊗[𝕎 R] Q) ⧸ J •
        (⊤ : Submodule ((wittVector p R).obj S.obj) ((wittVector p R).obj S.obj ⊗[𝕎 R] Q));
        (wittVector p R).obj S.obj ⧸ J),
      ∀ z, z ∈ x.comapMkQ ↔ ((wittVectorConstantCoeff p R).app S.obj).hom.toLinearMap.rTensor Q z ∈
        g.toSubmodule := by
  subst hJ
  let e := (Grassmannian.functor (R := 𝕎 R) (M := Q) k).mapIso ((wittVectorReductionIso p R).app S)
  refine ⟨(Grassmannian.reductionEquiv _).symm (e.inv g), fun z ↦ ?_⟩
  have hg : Grassmannian.map ((wittVectorReductionIso p R).hom.app S).hom
      (Grassmannian.reductionEquiv _ ((Grassmannian.reductionEquiv _).symm (e.inv g))) = g :=
    (congrArg _ (Equiv.apply_symm_apply _ _)).trans (e.toEquiv.apply_symm_apply g)
  have key (y) (hy : y = g) : (((wittVectorConstantCoeff p R).app S.obj).hom.toLinearMap.rTensor Q z
      ∈ Grassmannian.toSubmodule y ↔ _) := iff_of_eq (congrArg (fun y ↦ _ ∈ y) (congrArg _ hy))
  exact rTensor_mem_map_reductionEquiv_iff.symm.trans (key _ hg)

/-- The action of `W(A)` on `W(B)` for an `A`-algebra `B`, as in `CommAlgCat.wittVector`. -/
@[instance_reducible]
private noncomputable def wittVectorAlgebra (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] : Algebra (𝕎 A) (𝕎 B) :=
  (WittVector.map (algebraMap A B)).toAlgebra

attribute [local instance] wittVectorAlgebra

variable (μ Q) in
/-- The points of the Grassmannian of the reduction modulo `p` of `W(S) ⊗ Q` which are the possible
first steps of Demazure filtrations of type `μ`. -/
private abbrev FirstStep (S : PerfectFpAlgCat.{u} p R) : Type u :=
  G(#{j | 0 < μ j}, (𝕎 S.obj ⊗[𝕎 R] Q) ⧸ Ideal.span {(p : 𝕎 S.obj)} •
    (⊤ : Submodule (𝕎 S.obj) (𝕎 S.obj ⊗[𝕎 R] Q)); 𝕎 S.obj ⧸ Ideal.span {(p : 𝕎 S.obj)})

/-- The kernel in `W(S) ⊗ Q` of a possible first step. -/
private noncomputable abbrev FirstStep.kernel {S : PerfectFpAlgCat.{u} p R} (x : FirstStep μ Q S) :
    Submodule (𝕎 S.obj) (𝕎 S.obj ⊗[𝕎 R] Q) :=
  Grassmannian.comapMkQ (I := Ideal.span {(p : 𝕎 S.obj)}) x

/-- For a perfect `S`-algebra `T`, the action of `W(R)` on `W(T)` through `R → T` is the one through
`W(S)`. -/
private theorem isScalarTower_wittVector {S : PerfectFpAlgCat.{u} p R}
    (T : PerfectFpAlgCat.{u} p S.obj) :
    letI : Algebra (𝕎 R) (𝕎 T.obj) :=
      wittVectorAlgebra R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
    IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) :=
  letI : Algebra (𝕎 R) (𝕎 T.obj) :=
    wittVectorAlgebra R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  .of_algebraMap_eq fun r ↦ WittVector.ext fun n ↦ by
    simp only [RingHom.algebraMap_toAlgebra, WittVector.map_coeff]
    -- By definition `R` acts on the restriction of `T` through `R → S`.
    rfl

section Fiber

/-- `W(S) ⊗ (p) → W(S) ⊗ W(R)` is injective for a perfect `R`-algebra `S`. -/
private theorem lTensor_subtype_injective (S : PerfectFpAlgCat.{u} p R) :
    Function.Injective ((Ideal.span {(p : 𝕎 R)}).subtype.lTensor (𝕎 S.obj)) :=
  Ideal.injectiveLTensorSubtype_iff.1 ((perfectWittVector p R).obj S).property

/-- The map of the fibre over `x` into `Dem_μ(Q)`, on points over a perfect `S`-algebra `T`. -/
private noncomputable def fiberMap {S : PerfectFpAlgCat.{u} p R} (x : FirstStep μ Q S)
    (T : PerfectFpAlgCat.{u} p S.obj)
    (G : (wittDemazureFunctor p (μ - 1) x.kernel).obj T) :
    (wittDemazureFunctor p μ Q).obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T) :=
  letI : Algebra (𝕎 R) (𝕎 T.obj) :=
    wittVectorAlgebra R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  haveI := isScalarTower_wittVector T
  Ideal.DemazureFiltration.ofFiber (A' := 𝕎 S.obj) (B := 𝕎 T.obj) (I := Ideal.span {(p : 𝕎 R)}) x
    (lTensor_subtype_injective T)
    (by simp only [Ideal.map_span, Set.image_singleton, map_natCast]) G

/-- `fiberMap x T` is natural in `T`. -/
private theorem fiberMap_map {S : PerfectFpAlgCat.{u} p R} (x : FirstStep μ Q S)
    {T T' : PerfectFpAlgCat.{u} p S.obj} (χ : T ⟶ T')
    (G : (wittDemazureFunctor p (μ - 1) x.kernel).obj T) :
    fiberMap x T' ((wittDemazureFunctor p (μ - 1) x.kernel).map χ G) =
      (wittDemazureFunctor p μ Q).map ((perfectRestrictScalars (algebraMap R S.obj)).map χ)
        (fiberMap x T G) := by
  let : Algebra (𝕎 R) (𝕎 T.obj) :=
    wittVectorAlgebra R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  let : Algebra (𝕎 R) (𝕎 T'.obj) :=
    wittVectorAlgebra R ((perfectRestrictScalars (algebraMap R S.obj)).obj T').obj
  have h : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
  have h' : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T'.obj) := isScalarTower_wittVector T'
  have hinj : Function.Injective ((Ideal.span {(p : 𝕎 R)}).subtype.lTensor (𝕎 T'.obj)) :=
    lTensor_subtype_injective ((perfectRestrictScalars (algebraMap R S.obj)).obj T')
  let φ : 𝕎 T.obj →ₐ[𝕎 S.obj] 𝕎 T'.obj := ((wittVector p S.obj).map χ.hom).hom
  have hφ : φ.restrictScalars (𝕎 R) =
      ((wittVector p R).map ((perfectRestrictScalars (algebraMap R S.obj)).map χ).hom).hom :=
    DFunLike.ext _ _ fun w ↦ (wittVector_map_hom_apply p χ.hom w).trans
      (wittVector_map_hom_apply p ((perfectRestrictScalars (algebraMap R S.obj)).map χ).hom w).symm
  exact (Ideal.DemazureFiltration.ofFiber_map (B := 𝕎 T.obj) (C := 𝕎 T'.obj)
    (I := Ideal.span {(p : 𝕎 R)}) x
    (lTensor_subtype_injective T) _ (lTensor_subtype_injective T') hinj _ φ G).trans
      (congrArg (fun φ ↦ Ideal.DemazureFiltration.map φ hinj (fiberMap x T G)) hφ)

/-- The image of `fiberMap x T` consists of the filtrations whose first step is the extension of
`x`. -/
private theorem mem_range_fiberMap_iff {S : PerfectFpAlgCat.{u} p R} (x : FirstStep μ Q S)
    {T : PerfectFpAlgCat.{u} p S.obj}
    {F : ((Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) ((wittVector p R).obj
      ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj))).DemazureFiltration μ
        ((wittVector p R).obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj ⊗[𝕎 R] Q)} :
    F ∈ Set.range (fiberMap x T) ↔ F.N 1 = Submodule.span _
      (((wittVector p R).map (perfectStructureMap T).hom).hom.toLinearMap.rTensor Q ''
        (x.kernel : Set (𝕎 S.obj ⊗[𝕎 R] Q))) := by
  let : Algebra (𝕎 R) (𝕎 T.obj) :=
    wittVectorAlgebra R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  have h : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
  have hφ : IsScalarTower.toAlgHom (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) =
      ((wittVector p R).map (perfectStructureMap T).hom).hom :=
    DFunLike.ext _ _ fun w ↦ Eq.trans (b := WittVector.map
        (perfectStructureMap T).hom.hom.toRingHom w) (WittVector.ext fun n ↦ by
      rw [WittVector.map_coeff]
      exact (perfectStructureMap_hom_hom_apply T _).symm)
      (wittVector_map_hom_apply p (perfectStructureMap T).hom w).symm
  exact (Ideal.DemazureFiltration.mem_range_ofFiber_iff (B := 𝕎 T.obj)
    (I := Ideal.span {(p : 𝕎 R)}) x _ _).trans
    (iff_of_eq (congrArg (fun φ : 𝕎 S.obj →ₐ[𝕎 R] 𝕎 T.obj ↦ F.N 1 = Submodule.span (𝕎 T.obj)
      (φ.toLinearMap.rTensor Q '' x.kernel)) hφ))

/-- The span of the image in `W(T) ⊗ Q` of the preimage of `g` in `W(S) ⊗ Q` is the preimage of the
extension of `g` to `T`. -/
private theorem mem_span_kernel_iff {S : PerfectFpAlgCat.{u} p R} {k : ℕ}
    {g : ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars WittVector.constantCoeff ⋙
      Grassmannian.functor (R := 𝕎 R) (M := Q) k).obj S}
    {K : Set ((wittVector p R).obj S.obj ⊗[𝕎 R] Q)}
    (hK : ∀ z, z ∈ K ↔ ((wittVectorConstantCoeff p R).app S.obj).hom.toLinearMap.rTensor Q z ∈
      g.toSubmodule) {T : PerfectFpAlgCat.{u} p R} (φ : S ⟶ T)
    {z : (wittVector p R).obj T.obj ⊗[𝕎 R] Q} :
    z ∈ Submodule.span ((wittVector p R).obj T.obj)
        (((wittVector p R).map φ.hom).hom.toLinearMap.rTensor Q '' K) ↔
      ((wittVectorConstantCoeff p R).app T.obj).hom.toLinearMap.rTensor Q z ∈
        (((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars WittVector.constantCoeff ⋙
          Grassmannian.functor (R := 𝕎 R) (M := Q) k).map φ g).toSubmodule := by
  obtain rfl : K = {z | _} := Set.ext hK
  refine Grassmannian.mem_span_rTensor_image_iff
    (congrArg Hom.hom ((wittVectorConstantCoeff p R).naturality φ.hom))
    (wittVectorConstantCoeff_app_hom_surjective p S.obj) ?_ g
  have hp : (p : (wittVector p R).obj S.obj) ∈
      RingHom.ker ((wittVectorConstantCoeff p R).app S.obj).hom.toRingHom := by
    rw [RingHom.mem_ker, map_natCast]
    exact S.property.natCast_eq_zero
  intro y hy
  have hy : y ∈ RingHom.ker (WittVector.constantCoeff : 𝕎 T.obj →+* T.obj) :=
    (wittVectorConstantCoeff_app_hom_apply p T.obj y).symm.trans hy
  rw [ker_constantCoeff_eq_map_span T.property, Ideal.map_span, Set.image_singleton,
    map_natCast] at hy
  refine (Ideal.span_singleton_le_iff_mem _).2 ?_ hy
  exact map_natCast ((wittVector p R).map φ.hom).hom.toRingHom p ▸ Ideal.mem_map_of_mem _ hp

end Fiber

/-- **The fibres of the first step.** Let `Q` be a finite `W(R)`-module and `S` a perfect
`R`-algebra of characteristic `p`. The fibre of `Dem_μ(Q) → G(#{j | 0 < μ j}, Q)` over a point over
`S` is `Dem_{μ - 1}(Q')` for a finite `W(S)`-module `Q'`. -/
theorem exists_isFiber_wittDemazureToGrassmannian [Module.Finite (𝕎 R) Q]
    (S : PerfectFpAlgCat.{u} p R)
    (g : ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars WittVector.constantCoeff ⋙
      Grassmannian.functor (R := 𝕎 R) (M := Q) #{j | 0 < μ j}).obj S) :
    ∃ (Q' : Type u) (_ : AddCommGroup Q') (_ : Module (𝕎 S.obj) Q')
      (_ : Module.Finite (𝕎 S.obj) Q')
      (j : wittDemazureFunctor p (μ - 1) Q' ⟶
        perfectRestrictScalars (algebraMap R S.obj) ⋙ wittDemazureFunctor p μ Q),
      FunctorOfPoints.Perfect.IsFiber (wittDemazureToGrassmannian p μ Q) g j := by
  obtain ⟨x, hx⟩ : ∃ x : FirstStep μ Q S, ∀ z, z ∈ x.kernel ↔ _ :=
    exists_mem_comapMkQ_iff g (Ideal.span {(p : (wittVector p R).obj S.obj)})
      (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  refine ⟨x.kernel, inferInstance, inferInstance,
    Module.Finite.iff_fg.2 (Grassmannian.fg_comapMkQ (Submodule.fg_span_singleton _) x),
    { app T := ↾(fiberMap x T)
      naturality T T' χ := by ext G; exact fiberMap_map x χ G }, fun T ↦ ?_, ?_⟩
  · let : Algebra (𝕎 R) (𝕎 T.obj) :=
      wittVectorAlgebra R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
    have h : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
    exact Ideal.DemazureFiltration.ofFiber_injective (B := 𝕎 T.obj) (I := Ideal.span {(p : 𝕎 R)}) x
      (lTensor_subtype_injective T) _
  intro T F
  refine (mem_range_fiberMap_iff x).trans ?_
  have hspan (z) := mem_span_kernel_iff hx (perfectStructureMap T) (z := z)
  refine ⟨fun hF ↦ Grassmannian.ext (Submodule.ext fun w ↦ ?_), fun hF ↦ Submodule.ext fun z ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := LinearMap.rTensor_surjective Q
      (g := ((wittVectorConstantCoeff p R).app _).hom.toLinearMap)
      (wittVectorConstantCoeff_app_hom_surjective p
        ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj) w
    rw [← hspan]
    exact rTensor_mem_toSubmodule_wittDemazureToGrassmannian_app_iff.trans (by rw [hF])
  · refine rTensor_mem_toSubmodule_wittDemazureToGrassmannian_app_iff.symm.trans ?_
    refine Iff.trans ?_ (hspan z).symm
    rw [hF]

end TauCeti.AffineGrassmannian
