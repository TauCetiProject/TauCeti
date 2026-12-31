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

The pullbacks of holomorphic functions and of nowhere vanishing holomorphic functions are
`TauCeti.holomorphicAddCommGrpSheaf.comap` and `TauCeti.holomorphicUnitsSheaf.comap`.

## Main definitions

* `TauCeti.holomorphicAddCommGrpSheaf.exponentialShortComplexComap`: the morphism of exponential
  sequences.

## Main results

* `TauCeti.holomorphicAddCommGrpSheaf.cohomologyComap_δ_exponentialShortComplex`: the connecting
  maps `Hⁿ(-, 𝒪ˣ) ⟶ Hⁿ⁺¹(-, ℤ)` commute with pullback along holomorphic maps.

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

open holomorphicStructureSheaf

/-- **The exponential sequence is functorial.** Pullback along a holomorphic map `f : X → Y` is a
morphism from the exponential sequence of `Y` to the direct image of that of `X`. -/
def exponentialShortComplexComap : exponentialShortComplex J Y ⟶
    (exponentialShortComplex I X).map
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom ⟨f, hf.continuous⟩)) where
  τ₁ := ⟨(TopCat.ofHom ⟨f, hf.continuous⟩).locallyConstantAddCommGrpComap ℤ⟩
  τ₂ := holomorphicAddCommGrpSheaf.comap hf
  τ₃ := holomorphicUnitsSheaf.comap hf
  -- In the proofs of commutativity, the components of composites and of direct images unfold to
  -- those of the maps of sheaves, through `forget₂` and `Sheaf.additiveUnitsFunctor`. `rw` does
  -- not see this, so the lemmas on values are applied as terms.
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
    refine (expTwoPiIMul_app_apply
      ((holomorphicAddCommGrpSheaf.comap hf).hom.app U g) x).trans (Eq.trans ?_
      ((holomorphicUnitsSheaf.comap_app_apply hf (U := U.unop) (@Additive.toMul
        ((holomorphicStructureSheaf J Y).obj.obj U)ˣ ((expTwoPiIMul J Y).hom.app U g)) x).trans
          (expTwoPiIMul_app_apply g _)).symm)
    exact congrArg (fun z ↦ Complex.exp (2 * π * Complex.I * z))
      (holomorphicAddCommGrpSheaf.comap_app_apply hf g x)

@[simp]
theorem exponentialShortComplexComap_τ₁ : (exponentialShortComplexComap hf).τ₁ =
    ⟨(TopCat.ofHom ⟨f, hf.continuous⟩).locallyConstantAddCommGrpComap ℤ⟩ := (rfl)

@[simp]
theorem exponentialShortComplexComap_τ₂ :
    (exponentialShortComplexComap hf).τ₂ = holomorphicAddCommGrpSheaf.comap hf := (rfl)

@[simp]
theorem exponentialShortComplexComap_τ₃ :
    (exponentialShortComplexComap hf).τ₃ = holomorphicUnitsSheaf.comap hf := (rfl)

/-- **The connecting maps of the exponential sequence are natural.** For a holomorphic map
`f : X → Y`, the connecting maps `Hⁿ(Y, 𝒪ˣ) ⟶ Hⁿ⁺¹(Y, ℤ)` and `Hⁿ(X, 𝒪ˣ) ⟶ Hⁿ⁺¹(X, ℤ)` commute with
pullback along `f`. -/
theorem cohomologyComap_δ_exponentialShortComplex (n : ℕ) (x : (holomorphicUnitsSheaf J Y).H n) :
    (TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComap
        ⟨(TopCat.ofHom ⟨f, hf.continuous⟩).locallyConstantAddCommGrpComap ℤ⟩ (n + 1)
        (Sheaf.H.δ (exponentialShortComplex_shortExact J Y) n (n + 1) rfl x) =
      Sheaf.H.δ (exponentialShortComplex_shortExact I X) n (n + 1) rfl
        ((TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComap (holomorphicUnitsSheaf.comap hf) n x) :=
  TopCat.Hom.cohomologyComap_δ _ _ _ (exponentialShortComplexComap hf) n (n + 1) rfl x

end holomorphicAddCommGrpSheaf

end TauCeti
