/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Exponential.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Comap

/-!
# Functoriality of the exponential sequence

A holomorphic map `f : X → Y` of complex manifolds pulls back locally constant functions,
holomorphic functions and nowhere vanishing holomorphic functions. These pullbacks form a morphism
from the exponential sequence `0 ⟶ ℤ_Y ⟶ 𝒪_Y ⟶ 𝒪_Yˣ ⟶ 0` to the direct image under `f` of that of
`X`. Consequently, the connecting maps commute with the pullbacks `Hⁿ(Y, -) ⟶ Hⁿ(X, -)` of
`TopCat.Hom.cohomologyComap`.

## Main definitions

* `TauCeti.holomorphicAddCommGrpSheaf.comap`: the pullback `𝒪_Y ⟶ f_* 𝒪_X`.
* `TauCeti.holomorphicUnitsSheaf.comap`: the pullback `𝒪_Yˣ ⟶ f_* 𝒪_Xˣ`.
* `TauCeti.holomorphicUnitsSheaf.exponentialShortComplexComap`: the morphism of exponential
  sequences.

## Main results

* `TauCeti.holomorphicUnitsSheaf.cohomologyComap_δ`: the connecting maps
  `Hⁿ(-, 𝒪ˣ) ⟶ Hⁿ⁺¹(-, ℤ)` commute with pullback along holomorphic maps.

## References

* P. Griffiths, J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §1.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] {f : X → Y} (hf : ContMDiff I J ω f)

namespace holomorphicAddCommGrpSheaf

/-- Pullback of holomorphic functions along `f`, as a morphism `𝒪_Y ⟶ f_* 𝒪_X` of sheaves of abelian
groups. -/
def comap : holomorphicAddCommGrpSheaf J Y ⟶
    (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
      (holomorphicAddCommGrpSheaf I X) :=
  ⟨Functor.whiskerRight (holomorphicStructureSheafModules.homOfContMDiff I X f hf)
    (forget₂ (ModuleCat ℂ) AddCommGrpCat)⟩

/-- The pullback of a holomorphic function `g` takes the value `g (f x)` at `x`. -/
theorem comap_app_apply {U : Opens Y}
    (g : (holomorphicStructureSheafModules J Y).obj.obj (op U))
    (x : (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U) :
    holomorphicStructureSheafModules.toFun I X
      (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U))
        ((holomorphicAddCommGrpSheaf.comap hf).hom.app (op U) g) x = g ⟨f x.val, x.property⟩ :=
  (congrArg (fun φ : (holomorphicStructureSheafModules J Y).obj.obj (op U) ⟶
      (holomorphicStructureSheafModules I X).obj.obj
        (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)) ↦
      holomorphicStructureSheafModules.toFun I X _ (φ.hom g) x)
        (holomorphicStructureSheafModules.homOfContMDiff_app I X f hf (op U))).trans
    (holomorphicStructureSheafModules.precompLinearMap_apply I X f hf (op U) g x)

end holomorphicAddCommGrpSheaf

namespace holomorphicUnitsSheaf

open holomorphicStructureSheaf

/-- Pullback of nowhere vanishing holomorphic functions along `f`, as a morphism `𝒪_Yˣ ⟶ f_* 𝒪_Xˣ`
of sheaves of abelian groups. -/
def comap : holomorphicUnitsSheaf J Y ⟶
    (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
      (holomorphicUnitsSheaf I X) :=
  (Sheaf.additiveUnitsFunctor _).map (homOfContMDiff I X f hf)

/-- The pullback of a nowhere vanishing holomorphic function `g` takes the value `g (f x)` at
`x`. -/
theorem comap_app_apply {U : Opens Y} (g : ((holomorphicStructureSheaf J Y).obj.obj (op U))ˣ)
    (x : (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U) :
    toFun I X (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U))
      ((@Additive.toMul ((holomorphicStructureSheaf I X).obj.obj
        (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)))ˣ)
          ((comap hf).hom.app (op U) (Additive.ofMul g))).val x =
      toFun J Y (op U) g.val ⟨f x.val, x.property⟩ :=
  (congrArg (fun φ : (holomorphicStructureSheaf J Y).obj.obj (op U) ⟶
      (holomorphicStructureSheaf I X).obj.obj
        (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)) ↦
      toFun I X _ (φ.hom g.val) x) (homOfContMDiff_app I X f hf (op U))).trans
    (precomp_apply I X f hf (op U) g.val x)

/-- **The exponential sequence is functorial.** Pullback along a holomorphic map `f : X → Y` is a
morphism from the exponential sequence of `Y` to the direct image of that of `X`. -/
@[expose, simps τ₁ τ₂ τ₃]
def exponentialShortComplexComap : exponentialShortComplex J Y ⟶
    (exponentialShortComplex I X).map
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom ⟨f, hf.continuous⟩)) where
  τ₁ := ⟨(TopCat.ofHom ⟨f, hf.continuous⟩).locallyConstantAddCommGrpComap ℤ⟩
  τ₂ := holomorphicAddCommGrpSheaf.comap hf
  τ₃ := comap hf
  comm₁₂ := by
    ext U : 3
    refine AddCommGrpCat.ext fun n ↦ holomorphicStructureSheafModules.ext fun x ↦ ?_
    refine (ofLocallyConstant_app_apply _ x).trans (Eq.trans ?_
      (holomorphicAddCommGrpSheaf.comap_app_apply hf
        ((ofLocallyConstant J Y).hom.app U n) x).symm)
    exact (congrArg (fun m : LocallyConstant _ ℤ ↦ ((m x : ℤ) : ℂ))
      ((TopCat.ofHom ⟨f, hf.continuous⟩).locallyConstantAddCommGrpComap_app_apply U n)).trans
        (ofLocallyConstant_app_apply (I := J) (X := Y) (U := U.unop) n _).symm
  comm₂₃ := by
    ext U : 3
    refine AddCommGrpCat.ext fun g ↦ Additive.toMul.injective <| Units.ext <| ext fun x ↦ ?_
    refine (exp_app_apply ((holomorphicAddCommGrpSheaf.comap hf).hom.app U g) x).trans (Eq.trans ?_
      ((comap_app_apply hf (U := U.unop) (@Additive.toMul
        ((holomorphicStructureSheaf J Y).obj.obj U)ˣ ((exp J Y).hom.app U g)) x).trans
          (exp_app_apply g _)).symm)
    exact congrArg (fun z ↦ Complex.exp (2 * π * Complex.I * z))
      (holomorphicAddCommGrpSheaf.comap_app_apply hf g x)

/-- **The connecting maps of the exponential sequence are natural.** For a holomorphic map
`f : X → Y`, the connecting maps `Hⁿ(Y, 𝒪ˣ) ⟶ Hⁿ⁺¹(Y, ℤ)` and `Hⁿ(X, 𝒪ˣ) ⟶ Hⁿ⁺¹(X, ℤ)` commute with
pullback along `f`. -/
theorem cohomologyComap_δ (n : ℕ) (x : (holomorphicUnitsSheaf J Y).H n) :
    (TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComap (exponentialShortComplexComap hf).τ₁ (n + 1)
        (Sheaf.H.δ (exponentialShortComplex_shortExact J Y) n (n + 1) rfl x) =
      Sheaf.H.δ (exponentialShortComplex_shortExact I X) n (n + 1) rfl
        ((TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComap (comap hf) n x) :=
  TopCat.Hom.cohomologyComap_δ _ _ _ (exponentialShortComplexComap hf) n (n + 1) rfl x

end holomorphicUnitsSheaf

end TauCeti
