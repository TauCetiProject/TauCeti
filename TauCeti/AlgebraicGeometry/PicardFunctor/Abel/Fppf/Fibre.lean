/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fibre
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf

/-!
# Fibres of the Abel map after fppf sheafification

A divisor and a line bundle have the same relative Picard class after sheafification
exactly when the divisor is cut out by a section of the bundle, twisted by a line
bundle from the base, on an fppf cover of the test scheme. No representability or
Noetherian hypothesis on the test scheme is needed.

## References

* S. L. Kleiman, *The Picard scheme*, Section 9.3.
* A. Delaval, J. Xu and S. Xu,
  [Jacobian Challenge: Recovering normalized Picard classes][ZeroScheme].

[ZeroScheme]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Picard/ZeroScheme.lean
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {S X : Scheme.{u}} (f : X ⟶ S) {T : Over S}

/-- The Abel class of `D` equals the class of `L` in the relative Picard fppf sheaf if and
only if, fppf locally on the test scheme, the pullback of `D` is the image ideal of a
twisted section of the pullback of `L`. The twist is pulled back from the covering test
scheme. -/
theorem relativePicardToFppfSheafOfMul_app_abelMap_app_eq_mk_iff_exists_cover
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T))
    (L : InvertibleSheaf (pullback T.hom f)) :
    (relativePicardToFppfSheafOfMul f).app (op T) ((abelMap f).app (op T) (ULift.up D)) =
      (relativePicardToFppfSheafOfMul f).app (op T) (QuotientGroup.mk (LineBundleClass.mk L)) ↔
    ∃ (R : Sieve T), R ∈ Scheme.fppfTopology.over S T ∧
      ∀ ⦃U : Over S⦄ (g : U ⟶ T), R g →
        ∃ (N : InvertibleSheaf U.left)
          (ψ : ((InvertibleSheaf.pullback (pullback.fst U.hom f)).obj N).obj ⟶
            ((InvertibleSheaf.pullback ((Over.pullback f).map g).left).obj L).obj),
          (InvertibleSheaf.twistedToUnit _ _ ψ).imageIdealSheaf =
            ((relativeEffectiveCartierSubfunctor f).toFunctor.map g.op D).val := by
  let a := (LineBundleClass.mk ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
    D.property).isEffectiveCartier.toInvertibleSheaf)⁻¹
  let b := LineBundleClass.mk L
  have hD : (abelMap f).app (op T) (ULift.up D) =
      (QuotientGroup.mk a : (relativePicardPresheaf f).obj (op T)) :=
    abelMap_app_apply f D
  rw [hD, relativePicardToFppfSheafOfMul_app_mk, relativePicardToFppfSheafOfMul_app_mk,
    relativePicardToFppfSheaf_app_eq_iff_equalizerSieve_mem]
  let Q := Presheaf.equalizerSieve (relativePicardAddPresheafMk f (op T) a)
    (relativePicardAddPresheafMk f (op T) b)
  have criterion {U : Over S} (g : U ⟶ T) : Q g ↔
      ∃ (N : InvertibleSheaf U.left)
        (ψ : ((InvertibleSheaf.pullback (pullback.fst U.hom f)).obj N).obj ⟶
          ((InvertibleSheaf.pullback ((Over.pullback f).map g).left).obj L).obj),
        (InvertibleSheaf.twistedToUnit _ _ ψ).imageIdealSheaf =
          ((relativeEffectiveCartierSubfunctor f).toFunctor.map g.op D).val := by
    rw [Presheaf.equalizerSieve_apply, relativePicardAddPresheaf_map_mk,
      relativePicardAddPresheaf_map_mk, relativePicardAddPresheafMk_eq_iff,
      LineBundleClass.pullback_mk]
    rw [← relativePicardPresheaf_map_mk f g.op a, ← hD,
      relativePicardPresheaf_map_abelMap_app]
    exact abelMap_app_eq_mk_iff_exists_imageIdealSheaf_twistedToUnit_eq _ _
  exact ⟨fun hQ ↦ ⟨Q, hQ, fun _ g hg ↦ (criterion g).mp hg⟩,
    fun ⟨R, hR, h⟩ ↦ (Scheme.fppfTopology.over S).superset_covering
      (fun _ g hg ↦ (criterion g).mpr (h g hg)) hR⟩

end TauCeti.AlgebraicGeometry
