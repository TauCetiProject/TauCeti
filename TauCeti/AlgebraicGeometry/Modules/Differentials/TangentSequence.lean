/-
Copyright (c) 2026 The Tau Ceti Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti Contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Restriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.ShortExact

/-!
# The tangent sequence of a smooth morphism

Let `f : X ⟶ Y` be a morphism of schemes over `Spec R`. Write `T_{X/R} = 𝓗om(Ω_{X/R}, 𝒪_X)`, and
similarly for `Y`. When the dual of `Ω_{Y/R}` commutes with pullback along `f`, for instance for
open
immersions or when `Y` is smooth over `R`, dualizing the cotangent map `f^* Ω_{Y/R} ⟶ Ω_{X/R}`
gives the tangent map
`T_{X/R} ⟶ f^* T_{Y/R}`. If moreover `f` is smooth, the dual of the cotangent sequence is the short
exact tangent sequence

`0 ⟶ T_{X/Y} ⟶ T_{X/R} ⟶ f^* T_{Y/R} ⟶ 0`,

where `T_{X/Y}` is the dual of `Ω_{X/Y}`, the cokernel of the cotangent map.

## Main declarations

* `TauCeti.AlgebraicGeometry.tangentMap`: the tangent map `T_{X/R} ⟶ f^* T_{Y/R}`, characterized by
  `TauCeti.AlgebraicGeometry.eq_tangentMap_iff`. It respects equality (`tangentMap_congr`),
  identities and composition through
  the pullback isomorphisms (`TauCeti.AlgebraicGeometry.tangentMap_id` and
  `TauCeti.AlgebraicGeometry.tangentMap_comp`).
* `TauCeti.AlgebraicGeometry.shortExact_tangentMap`: the tangent sequence of a smooth morphism is
  short exact.

## References

* N. M. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1--118, (1.1.1).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]

/-- If `Y` is smooth over `Spec R`, the dual of `Ω_{Y/R}` commutes with pullback along every
morphism to `Y`. -/
instance isIso_pullbackInternalDualComparison_relativeDifferentials_of_smooth (g : X ⟶ Y)
    [Smooth (Y ↘ Spec (.of R))] :
    IsIso (g.pullbackInternalDualComparison (Y.relativeDifferentials R)) :=
  FiniteLocallyFreeSheaf.isIso_pullbackInternalDualComparison g
    ⟨Y.relativeDifferentials R, inferInstance, inferInstance⟩

variable [IsIso (f.pullbackInternalDualComparison (Y.relativeDifferentials R))]

/-- The **tangent map** `T_{X/R} ⟶ f^* T_{Y/R}` of a morphism `f : X ⟶ Y` over `Spec R`: the dual
of the cotangent map, with the dual of `f^* Ω_{Y/R}` identified with `f^* T_{Y/R}`. -/
def tangentMap : (ihom (X.relativeDifferentials R)).obj (𝟙_ X.Modules) ⟶
    (Scheme.Modules.pullback f).obj ((ihom (Y.relativeDifferentials R)).obj (𝟙_ Y.Modules)) :=
  (pre (cotangentMap R f)).app (𝟙_ X.Modules) ≫
    inv (f.pullbackInternalDualComparison (Y.relativeDifferentials R))

/-- The tangent map followed by the comparison of `f^* T_{Y/R}` with the dual of `f^* Ω_{Y/R}` is
precomposition with the cotangent map. -/
@[reassoc (attr := simp)]
theorem tangentMap_comp_pullbackInternalDualComparison :
    tangentMap R f ≫ f.pullbackInternalDualComparison (Y.relativeDifferentials R) =
      (pre (cotangentMap R f)).app (𝟙_ X.Modules) := by
  simp [tangentMap]

variable {R f} in
/-- The tangent map is the only morphism whose composite with the comparison of `f^* T_{Y/R}` with
the dual of `f^* Ω_{Y/R}` is precomposition with the cotangent map. -/
theorem eq_tangentMap_iff {φ : (ihom (X.relativeDifferentials R)).obj (𝟙_ X.Modules) ⟶
    (Scheme.Modules.pullback f).obj ((ihom (Y.relativeDifferentials R)).obj (𝟙_ Y.Modules))} :
    φ = tangentMap R f ↔ φ ≫ f.pullbackInternalDualComparison (Y.relativeDifferentials R) =
      (pre (cotangentMap R f)).app (𝟙_ X.Modules) := by
  rw [← cancel_mono (f.pullbackInternalDualComparison (Y.relativeDifferentials R)),
    tangentMap_comp_pullbackInternalDualComparison]

/-- The tangent map of the identity is the inverse of the pullback identity isomorphism. -/
@[simp]
theorem tangentMap_id :
    tangentMap R (𝟙 X) = (Scheme.Modules.pullbackId X).inv.app
      ((ihom (X.relativeDifferentials R)).obj (𝟙_ X.Modules)) := by
  symm
  apply eq_tangentMap_iff.mpr
  rw [cotangentMap_id, Scheme.Hom.pullbackInternalDualComparison_def,
    Scheme.Modules.pullbackObjUnitIso_id, pullback_ihomComparison_id, Iso.inv_hom_id_app_assoc]

/-- Equal morphisms have the same tangent map after transport along the pullback isomorphism. -/
@[reassoc]
theorem tangentMap_congr {f f' : X ⟶ Y} (h : f = f')
    [f.IsOver (Spec (.of R))] [f'.IsOver (Spec (.of R))]
    [IsIso (f.pullbackInternalDualComparison (Y.relativeDifferentials R))]
    [IsIso (f'.pullbackInternalDualComparison (Y.relativeDifferentials R))] :
    tangentMap R f ≫ (Scheme.Modules.pullbackCongr h).hom.app
      ((ihom (Y.relativeDifferentials R)).obj (𝟙_ Y.Modules)) = tangentMap R f' := by
  subst f'
  rw [Scheme.Modules.pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]

/-- The tangent map of a composite is the first tangent map followed by the pullback
of the second, transported through the composition isomorphism for pullbacks. -/
@[reassoc]
theorem tangentMap_comp {Z : Scheme.{u}} [Z.Over (Spec (.of R))] (g : Y ⟶ Z)
    [g.IsOver (Spec (.of R))]
    [IsIso (g.pullbackInternalDualComparison (Z.relativeDifferentials R))]
    [IsIso ((f ≫ g).pullbackInternalDualComparison (Z.relativeDifferentials R))] :
    tangentMap R (f ≫ g) = tangentMap R f ≫
      (Scheme.Modules.pullback f).map (tangentMap R g) ≫
      (Scheme.Modules.pullbackComp f g).hom.app _ := by
  symm
  apply eq_tangentMap_iff.mpr
  have hc := f.pullbackInternalDualComparison_comp_congr (π := g) rfl (Z.relativeDifferentials R)
  simp only [Scheme.Modules.pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, Iso.trans_hom, Iso.app_hom, Category.comp_id] at hc
  rw [cotangentMap_comp, pre_map, pre_map, NatTrans.comp_app, NatTrans.comp_app,
    ← tangentMap_comp_pullbackInternalDualComparison R f]
  simp only [Category.assoc]
  rw [← Scheme.Hom.pullbackInternalDualComparison_naturality_assoc,
    ← tangentMap_comp_pullbackInternalDualComparison R g, Functor.map_comp, Category.assoc,
    reassoc_of% hc]
  rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id_app, pre_id, NatTrans.id_app,
    Category.comp_id]

/-- The composite `T_{X/Y} ⟶ T_{X/R} ⟶ f^* T_{Y/R}` is zero. -/
@[reassoc (attr := simp)]
theorem pre_π_app_comp_tangentMap : (pre (cokernel.π (cotangentMap R f))).app (𝟙_ X.Modules) ≫
    tangentMap R f = 0 := by
  rw [← cancel_mono (f.pullbackInternalDualComparison (Y.relativeDifferentials R)),
    Category.assoc, tangentMap_comp_pullbackInternalDualComparison, zero_comp]
  exact pre_app_comp_pre_app_eq_zero _ _ (cokernel.condition _) _

/-- **The tangent sequence of a smooth morphism is short exact**:
`0 ⟶ T_{X/Y} ⟶ T_{X/R} ⟶ f^* T_{Y/R} ⟶ 0`, where `T_{X/Y}` is the dual of the cokernel of the
cotangent map. -/
theorem shortExact_tangentMap [Smooth f] :
    (ShortComplex.mk ((pre (cokernel.π (cotangentMap R f))).app (𝟙_ X.Modules))
      (tangentMap R f) (pre_π_app_comp_tangentMap R f)).ShortExact :=
  ShortComplex.shortExact_of_iso
    (S₁ := (ShortComplex.mk (cotangentMap R f) (cokernel.π _)
      (cokernel.condition _)).ihomShortComplex (𝟙_ X.Modules))
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (asIso (f.pullbackInternalDualComparison (Y.relativeDifferentials R))).symm)
    (Scheme.Modules.shortExact_pre_app (shortExact_cotangentMap R f)
      (isFiniteLocallyFree_cokernel_cotangentMap R f) (𝟙_ X.Modules))

end

end TauCeti.AlgebraicGeometry
