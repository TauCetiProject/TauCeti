/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Corners

/-!
# The orientation local system of a codimension-zero submanifold

Let `M` be a Hausdorff charted space modelled with corners, through `I`, on a finite-dimensional
real space `E`, such as a manifold with boundary, and let `j : M → U` be a continuous map into a
Hausdorff space `U` modelled on `E` which is a local homeomorphism on the interior `M°` of `M`.
The main example is the inclusion of a codimension-zero submanifold `M` with boundary of a
manifold `U`, for instance a compact domain with smooth boundary; for an open subset of `U` the
statement is that of `TauCeti.localHomologySystemIsoOfIsLocalHomeomorph`.

The orientation local system `or_M` of `M` (`ModelWithCorners.orientationLocalSystem`) is the
restriction along `j` of the orientation local system `or_U` of `U`, the integral local homology
system of `U` in degree `d = dim E`: `or_M ≅ j^* or_U`
(`ModelWithCorners.orientationLocalSystemIsoPullback`). Since `or_M` is determined by its
restriction to the interior (`ModelWithCorners.orientationLocalSystemIsoEquiv`), this isomorphism
is the unique one which, at every interior point `x`, is the local homology isomorphism
`H_d(M°, M° ∖ {x}; ℤ) ≅ H_d(U, U ∖ {j x}; ℤ)` of the local homeomorphism `j ∘ val`
(`orientationLocalSystemInteriorIso_inv_app_comp_orientationLocalSystemIsoPullback_hom_app`,
`ModelWithCorners.eq_orientationLocalSystemIsoPullback`). At a boundary point of `M` the fibre
of `j^* or_U` is the local homology of `U`, while the ordinary local homology of `M` vanishes; the
isomorphism reaches the boundary through the fundamental groupoid of `M`, not through local
homology of `M` at boundary points.

## Main definitions

* `ModelWithCorners.orientationLocalSystemIsoPullback`: the isomorphism `or_M ≅ j^* or_U`.

## Main results

* `orientationLocalSystemInteriorIso_inv_app_comp_orientationLocalSystemIsoPullback_hom_app`:
  on the interior it is the local homology isomorphism of `j ∘ val`.
* `ModelWithCorners.eq_orientationLocalSystemIsoPullback`: it is the only isomorphism with that
  property.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3: the orientation local system is natural under
  open embeddings by excision, and a manifold with boundary is oriented through its interior.
-/

public section

noncomputable section

open CategoryTheory TauCeti

universe w

namespace ModelWithCorners

variable {E : Type w} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] {U : Type w} [TopologicalSpace U] [T2Space U] [ChartedSpace E U]
  {j : C(M, U)}

/-- On the interior, the pullback along `j` of the local homology system of `U` is the pullback
along `j ∘ val`, as functors out of the fundamental groupoid of the interior. -/
private theorem interiorFundamentalGroupoidEquivalence_functor_comp_pullback
    (hj : IsLocalHomeomorph (j ∘ (Subtype.val : I.interior M → M))) (d : ℕ) :
    (I.interiorFundamentalGroupoidEquivalence M).functor ⋙
        (LocalCoefficientSystem.pullback (X := TopCat.of M) (Y := TopCat.of U) j).obj
          (localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) U E d) =
      FundamentalGroupoid.map ⟨j ∘ Subtype.val, hj.continuous⟩ ⋙
        localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) U E d := by
  rw [interiorFundamentalGroupoidEquivalence_functor, LocalCoefficientSystem.pullback,
    Functor.whiskeringLeft_obj_obj, ← Functor.assoc, ← FundamentalGroupoid.map_comp]
  -- The composite `j.comp (ContinuousMap.subtypeVal _)` has underlying function `j ∘ val`.
  exact congrArg (FundamentalGroupoid.map · ⋙ _)
    (ContinuousMap.coe_injective (ContinuousMap.coe_comp _ _))

/-- On the interior, the pullback along `j` of the local homology system of `U` is the local
homology system of the interior, through the local homology isomorphisms of `j ∘ val`. -/
private def interiorPullbackIso (hj : IsLocalHomeomorph (j ∘ (Subtype.val : I.interior M → M)))
    (d : ℕ) :
    (I.interiorFundamentalGroupoidEquivalence M).functor ⋙
        (LocalCoefficientSystem.pullback (X := TopCat.of M) (Y := TopCat.of U) j).obj
          (localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) U E d) ≅
      localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ))
        (I.interior M) E d :=
  eqToIso (interiorFundamentalGroupoidEquivalence_functor_comp_pullback hj d) ≪≫
    (localHomologySystemIsoOfIsLocalHomeomorph _ E hj d).symm

variable (j) in
/-- **The orientation local system of a codimension-zero submanifold.** Let `j : M → U` be a
continuous map from a manifold with corners `M` to a Hausdorff space `U` modelled on the same
finite-dimensional space `E`, which is a local homeomorphism on the interior of `M`, such as the
inclusion of a codimension-zero submanifold with boundary. Then the orientation local system of
`M` is the restriction along `j` of the local homology system of `U`: for `d = dim E`,
`or_M ≅ j^* or_U`. On the interior it is the local homology isomorphism of `j ∘ val`
(`orientationLocalSystemInteriorIso_inv_app_comp_orientationLocalSystemIsoPullback_hom_app`),
which determines it (`ModelWithCorners.eq_orientationLocalSystemIsoPullback`). -/
def orientationLocalSystemIsoPullback
    (hj : IsLocalHomeomorph (j ∘ (Subtype.val : I.interior M → M))) (d : ℕ) :
    I.orientationLocalSystem M d ≅
      (LocalCoefficientSystem.pullback (X := TopCat.of M) (Y := TopCat.of U) j).obj
        (localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) U E d) :=
  ((I.orientationLocalSystemIsoEquiv M d _).symm (interiorPullbackIso hj d)).symm

/-- **The isomorphism `or_M ≅ j^* or_U` on the interior.** At an interior point `x`, the
comparison `or_{M°}(x) ≅ or_M(x)` followed by the isomorphism `or_M ≅ j^* or_U` is the local
homology isomorphism `H_d(M°, M° ∖ {x}) ≅ H_d(U, U ∖ {j x})` of the local homeomorphism
`j ∘ val`, read in the fibre of `j^* or_U` over the image of `x` in `M`. -/
@[reassoc]
theorem orientationLocalSystemInteriorIso_inv_app_comp_orientationLocalSystemIsoPullback_hom_app
    (hj : IsLocalHomeomorph (j ∘ (Subtype.val : I.interior M → M))) (d : ℕ)
    (x : FundamentalGroupoid (I.interior M)) :
    (I.orientationLocalSystemInteriorIso M d).inv.app x ≫
        (orientationLocalSystemIsoPullback j hj d).hom.app
          ((I.interiorFundamentalGroupoidEquivalence M).functor.obj x) =
      (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of ℤ (ULift.{w} ℤ)) hj x.as d).hom ≫
        -- The two fibres agree once the functor of the interior equivalence is unfolded.
        eqToHom (by rw [interiorFundamentalGroupoidEquivalence_functor]; rfl) := by
  -- The restriction of `or_M ≅ j^* or_U` to the interior is `interiorPullbackIso`, by
  -- construction through the bijection `orientationLocalSystemIsoEquiv`.
  have h := congrArg (fun e ↦ e.inv.app x)
    ((I.orientationLocalSystemIsoEquiv M d _).apply_symm_apply (interiorPullbackIso hj d))
  simp only [orientationLocalSystemIsoEquiv_apply, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app] at h
  refine h.trans ?_
  simp only [interiorPullbackIso, Iso.trans_inv, Iso.symm_inv, eqToIso.inv, NatTrans.comp_app,
    localHomologySystemIsoOfIsLocalHomeomorph_hom_app, eqToHom_app]
  -- The two `eqToHom`s are between the same fibres, written with and without unfolding the
  -- functor of the interior equivalence.
  rfl

/-- **Uniqueness of the isomorphism `or_M ≅ j^* or_U`.** An isomorphism `or_M ≅ j^* or_U` which, at
every interior point `x`, is the local homology isomorphism of `j ∘ val` (as in
`orientationLocalSystemInteriorIso_inv_app_comp_orientationLocalSystemIsoPullback_hom_app`) is
`ModelWithCorners.orientationLocalSystemIsoPullback`, since an isomorphism with `or_M` is determined
by its restriction to the interior (`ModelWithCorners.orientationLocalSystemIsoEquiv`). -/
theorem eq_orientationLocalSystemIsoPullback
    (hj : IsLocalHomeomorph (j ∘ (Subtype.val : I.interior M → M))) (d : ℕ)
    (f : I.orientationLocalSystem M d ≅
      (LocalCoefficientSystem.pullback (X := TopCat.of M) (Y := TopCat.of U) j).obj
        (localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) U E d))
    (hf : ∀ x : FundamentalGroupoid (I.interior M),
      (I.orientationLocalSystemInteriorIso M d).inv.app x ≫
          f.hom.app ((I.interiorFundamentalGroupoidEquivalence M).functor.obj x) =
        (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of ℤ (ULift.{w} ℤ)) hj x.as d).hom ≫
          eqToHom (by rw [interiorFundamentalGroupoidEquivalence_functor]; rfl)) :
    f = orientationLocalSystemIsoPullback j hj d := by
  suffices h : I.orientationLocalSystemIsoEquiv M d _ f.symm =
      I.orientationLocalSystemIsoEquiv M d _ (orientationLocalSystemIsoPullback j hj d).symm by
    simpa using congrArg Iso.symm ((I.orientationLocalSystemIsoEquiv M d _).injective h)
  refine Iso.ext ((Iso.inv_eq_inv _ _).mp ?_)
  ext x
  simp only [orientationLocalSystemIsoEquiv_apply, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Iso.symm_inv]
  rw [hf, orientationLocalSystemInteriorIso_inv_app_comp_orientationLocalSystemIsoPullback_hom_app]

end ModelWithCorners
