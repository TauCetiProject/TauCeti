/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Products
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion
import TauCeti.RingTheory.Kaehler.Pushout

/-!
# Relative differentials of a fibre product

Let `X` and `Y` be schemes over `Spec R` and let `P = X ×_R Y`, with projections `p` and `q`. The
cotangent maps of the projections give an isomorphism `p^* Ω_{X/R} ⊞ q^* Ω_{Y/R} ≅ Ω_{P/R}`. No
flatness or finiteness hypothesis is needed.

The proof reduces to the affine opens `p⁻¹ U ∩ q⁻¹ V` of `P`, for `U` and `V` affine open in `X` and
`Y`. Their coordinate rings are pushouts over `R`, where the statement is
`KaehlerDifferential.bijective_coprod_mapBaseChange`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.Hom.bijective_app_biprod_desc_iff`: sections of a morphism out of a
  direct sum.
* `CategoryTheory.IsPullback.isPushout_baseRingToStructurePresheaf_appLE`: the coordinate ring of
  `p⁻¹ U ∩ q⁻¹ V` is the pushout of the coordinate rings of `U` and `V`.
* `CategoryTheory.IsPullback.isIso_biprod_desc_cotangentMap`: the decomposition of `Ω_{P/R}`.

## References

* [The Stacks Project, Tag 01UM](https://stacks.math.columbia.edu/tag/01UM), Morphisms, Section
  29.33, on sheaves of differentials.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y P : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y}

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  (H : IsPullback p q (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)))

include H

/-- **Differentials of a fibre product.** For `P = X ×_R Y` with projections `p` and `q`, the
cotangent maps give an isomorphism `p^* Ω_{X/R} ⊞ q^* Ω_{Y/R} ≅ Ω_{P/R}`. -/
theorem _root_.CategoryTheory.IsPullback.isIso_biprod_desc_cotangentMap [P.Over (Spec (.of R))]
    [p.IsOver (Spec (.of R))] [q.IsOver (Spec (.of R))] :
    IsIso (biprod.desc (cotangentMap R p) (cotangentMap R q)) := by
  let W (i : X.affineOpens × Y.affineOpens) : P.Opens := p ⁻¹ᵁ i.1.val ⊓ q ⁻¹ᵁ i.2.val
  have hW (i) : IsAffineOpen (W i) :=
    H.isAffineOpen_preimage_inf_preimage (isAffineOpen_top _) i.1.property i.2.property le_top
      le_top
  have hcover : ⨆ i, W i = ⊤ :=
    top_le_iff.mp (H.toCommSq.iSup_preimage_inf_preimage_affineOpens_eq_top.ge.trans
      (iSup_le fun i ↦ le_iSup W i.val.2))
  refine Scheme.Modules.Hom.isIso_of_bijective_app _ hW hcover fun i ↦ ?_
  obtain ⟨U, V⟩ := i
  let W' : P.affineOpens := ⟨W (U, V), hW (U, V)⟩
  have hU : W'.val ≤ p ⁻¹ᵁ U.val := inf_le_left
  have hV : W'.val ≤ q ⁻¹ᵁ V.val := inf_le_right
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let : Algebra R Γ(Y, V) := ((Y.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  let : Algebra R Γ(P, W') := ((P.baseRingToStructurePresheaf R).app (op W'.val)).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(P, W') := (p.appLE U.val W'.val hU).hom.toAlgebra
  let : Algebra Γ(Y, V) Γ(P, W') := (q.appLE V.val W'.val hV).hom.toAlgebra
  have := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R p U.val W'.val hU
  have := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R q V.val W'.val hV
  have : Algebra.IsPushout R Γ(X, U) Γ(Y, V) Γ(P, W') :=
    CommRingCat.isPushout_iff_isPushout.mp
      (H.isPushout_baseRingToStructurePresheaf_appLE U.property V.property)
  let e₁ := pullbackRelativeDifferentialsSectionsEquiv R p U W' hU
  let e₂ := pullbackRelativeDifferentialsSectionsEquiv R q V W' hV
  let e := relativeDifferentialsSectionsEquiv R P W'
  let F := Scheme.Modules.sectionsFunctor W'.val
  -- On sections over `W'` the two cotangent maps are base change maps of Kähler differentials.
  let f₁ : Γ((Scheme.Modules.pullback p).obj (X.relativeDifferentials R), W'.val) →ₗ[Γ(P, W')]
      Γ(P.relativeDifferentials R, W'.val) := (F.map (cotangentMap R p)).hom
  let f₂ : Γ((Scheme.Modules.pullback q).obj (Y.relativeDifferentials R), W'.val) →ₗ[Γ(P, W')]
      Γ(P.relativeDifferentials R, W'.val) := (F.map (cotangentMap R q)).hom
  have hcomp : f₁.coprod f₂ ∘ e₁.prodCongr e₂ = e ∘
      (KaehlerDifferential.mapBaseChange R Γ(X, U) Γ(P, W')).coprod
        (KaehlerDifferential.mapBaseChange R Γ(Y, V) Γ(P, W')) := funext fun ⟨x, y⟩ ↦
    (congrArg₂ (· + ·)
      ((Scheme.Modules.sectionsFunctor_map_hom_apply W'.val (cotangentMap R p) _).trans
        (cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R p U W' hU x))
      ((Scheme.Modules.sectionsFunctor_map_hom_apply W'.val (cotangentMap R q) _).trans
        (cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R q V W' hV y))).trans
      (map_add e _ _).symm
  apply (Scheme.Modules.Hom.bijective_app_biprod_desc_iff ..).mpr
  apply (Function.Bijective.of_comp_iff (f₁.coprod f₂) (e₁.prodCongr e₂).bijective).mp
  rw [hcomp]
  exact e.bijective.comp (KaehlerDifferential.bijective_coprod_mapBaseChange ..)

end TauCeti.AlgebraicGeometry
