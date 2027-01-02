/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Trivialization
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Evaluation of relative differentials at the unit section

Let `f : G ⟶ S` be a group scheme with unit section `e : S ⟶ G`, and `ω_{G/S} = e^* Ω_{G/S}` its
module of invariant differentials. Restriction to the unit section is a morphism
`f_* Ω_{G/S} ⟶ ω_{G/S}`, and the isomorphism `f^* ω_{G/S} ≅ Ω_{G/S}` gives a morphism
`ω_{G/S} ⟶ f_* Ω_{G/S}` in the other direction, which extends a cotangent vector along the unit
section to a translation invariant differential. The extension is a section of the restriction. If
`𝒪_S ≅ f_* 𝒪_G` and `G` is smooth over `S`, for instance an abelian scheme, the two are inverse to
each other: `f_* Ω_{G/S} ≅ ω_{G/S}`, and every relative differential on `f⁻¹ U` is invariant.

## Main definitions

* `TauCeti.GroupScheme.evalOneRelativeDifferentials G`: the restriction
  `f_* Ω_{G/S} ⟶ ω_{G/S}` to the unit section.
* `TauCeti.GroupScheme.invariantExtension G`: the morphism `ω_{G/S} ⟶ f_* Ω_{G/S}`.
* `TauCeti.GroupScheme.pushforwardRelativeDifferentialsIso G hG`: the isomorphism
  `f_* Ω_{G/S} ≅ ω_{G/S}` for `G` smooth with `𝒪_S ≅ f_* 𝒪_G`.

## Main results

* `TauCeti.GroupScheme.evalOneRelativeDifferentials_app_apply`: on sections, the restriction is the
  pullback of differentials along the unit section.
* `TauCeti.GroupScheme.invariantExtension_comp_evalOneRelativeDifferentials`: restricting the
  invariant extension gives the identity.

## References

* [The Stacks Project, Tag 047I](https://stacks.math.columbia.edu/tag/047I), for
  `f^* ω_{G/S} ≅ Ω_{G/S}`.
-/

public section

open CategoryTheory MonObj AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} (G : Over S)

/-- **Evaluation of relative differentials at the unit section**: the morphism
`f_* Ω_{G/S} ⟶ ω_{G/S}` that sends a differential on `f⁻¹ U` to its pullback along the unit section
`e`. It is `e^*` of the counit `f^* f_* Ω_{G/S} ⟶ Ω_{G/S}`, precomposed with
`f_* Ω_{G/S} ≅ e^* f^* f_* Ω_{G/S}`. -/
def evalOneRelativeDifferentials [MonObj G] :
    (Modules.pushforward G.hom).obj G.hom.relativeDifferentials ⟶ invariantDifferentials G :=
  (Modules.pullbackCompIsoId (one_left_comp_hom G)).inv.app _ ≫
    (Modules.pullback η[G].left).map
        ((Modules.pullbackPushforwardAdjunction G.hom).counit.app G.hom.relativeDifferentials) ≫
      (invariantDifferentialsIso G).hom

/-- The defining formula of `evalOneRelativeDifferentials`. -/
lemma evalOneRelativeDifferentials_def [MonObj G] :
    evalOneRelativeDifferentials G =
      (Modules.pullbackCompIsoId (one_left_comp_hom G)).inv.app _ ≫
        (Modules.pullback η[G].left).map
            ((Modules.pullbackPushforwardAdjunction G.hom).counit.app
              G.hom.relativeDifferentials) ≫
          (invariantDifferentialsIso G).hom :=
  (rfl)

/-- An open `U` of `S` is contained in the inverse image under the unit section of its inverse image
`f⁻¹ U` in `G`. -/
lemma le_one_left_preimage_hom_preimage [MonObj G] (U : S.Opens) :
    U ≤ η[G].left ⁻¹ᵁ G.hom ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, one_left_comp_hom, Scheme.Hom.id_preimage]

/-- Evaluation at the unit section `e` sends a relative differential `s` on `f⁻¹ U` to the pullback
`e^* s`, a section of `ω_{G/S}` on `U`. -/
theorem evalOneRelativeDifferentials_app_apply [MonObj G] (U : S.Opens)
    (s : Γ(G.hom.relativeDifferentials, G.hom ⁻¹ᵁ U)) :
    (evalOneRelativeDifferentials G).app U s =
      (invariantDifferentialsIso G).hom.app U
        (η[G].left.pullbackSectionsLE G.hom.relativeDifferentials (G.hom ⁻¹ᵁ U) U
          (le_one_left_preimage_hom_preimage G U) s) := by
  let N := (Modules.pushforward G.hom).obj G.hom.relativeDifferentials
  let c := Modules.pullbackCompIsoId (one_left_comp_hom G)
  have h : (c.inv.app N).app U s = η[G].left.pullbackSectionsLE _ (G.hom ⁻¹ᵁ U) U
      (le_one_left_preimage_hom_preimage G U) (G.hom.pullbackSections N U s) :=
    (congrArg ((c.inv.app N).app U)
      (Modules.pullbackCompIsoId_hom_app_pullbackSectionsLE (one_left_comp_hom G) N U s)).symm.trans
        (Iso.modules_hom_inv_id_app_apply (c.app N) U _)
  have hcomp (t : Γ(N, U)) : (evalOneRelativeDifferentials G).app U t =
      (invariantDifferentialsIso G).hom.app U (((Modules.pullback η[G].left).map
        ((Modules.pullbackPushforwardAdjunction G.hom).counit.app _)).app U
          ((c.inv.app N).app U t)) := by
    rw [evalOneRelativeDifferentials_def, Modules.Hom.comp_app_apply, Modules.Hom.comp_app_apply]
  refine (hcomp s).trans <|
    congrArg ((invariantDifferentialsIso G).hom.app U) ((congrArg _ h).trans ?_)
  refine (Scheme.Hom.pullbackSectionsLE_naturality ..).trans ?_
  exact congrArg _ (G.hom.pullbackPushforwardAdjunction_counit_app_app_pullbackSections _ U s)

variable [GrpObj G]

/-- **The invariant extension of cotangent vectors along the unit section**: the morphism
`ω_{G/S} ⟶ f_* Ω_{G/S}` corresponding to `f^* ω_{G/S} ≅ Ω_{G/S}` under the adjunction between
pullback and direct image. -/
def invariantExtension :
    invariantDifferentials G ⟶ (Modules.pushforward G.hom).obj G.hom.relativeDifferentials :=
  (Modules.pullbackPushforwardAdjunction G.hom).homEquiv _ _
    (pullbackInvariantDifferentialsIso G).hom

/-- The adjoint of `invariantExtension G` is the isomorphism `f^* ω_{G/S} ≅ Ω_{G/S}`. -/
@[simp]
lemma homEquiv_symm_invariantExtension :
    ((Modules.pullbackPushforwardAdjunction G.hom).homEquiv _ _).symm (invariantExtension G) =
      (pullbackInvariantDifferentialsIso G).hom :=
  Equiv.symm_apply_apply _ _

/-- `invariantExtension G` is the unit `ω_{G/S} ⟶ f_* f^* ω_{G/S}` followed by the direct image of
`f^* ω_{G/S} ≅ Ω_{G/S}`. -/
lemma invariantExtension_eq_unit_comp :
    invariantExtension G =
      (Modules.pullbackPushforwardAdjunction G.hom).unit.app (invariantDifferentials G) ≫
        (Modules.pushforward G.hom).map (pullbackInvariantDifferentialsIso G).hom :=
  Adjunction.homEquiv_unit ..

/-- The invariant extension of a section `s` of `ω_{G/S}` on `U` is the relative differential on
`f⁻¹ U` corresponding to the pullback `f^* s` under `f^* ω_{G/S} ≅ Ω_{G/S}`. -/
theorem invariantExtension_app_apply (U : S.Opens) (s : Γ(invariantDifferentials G, U)) :
    (invariantExtension G).app U s =
      (pullbackInvariantDifferentialsIso G).hom.app (G.hom ⁻¹ᵁ U)
        (G.hom.pullbackSections (invariantDifferentials G) U s) :=
  Modules.pullbackPushforwardAdjunction_homEquiv_app_apply ..

/-- The restriction to the unit section of the invariant extension is the identity of
`ω_{G/S}`. -/
@[reassoc (attr := simp)]
theorem invariantExtension_comp_evalOneRelativeDifferentials :
    invariantExtension G ≫ evalOneRelativeDifferentials G = 𝟙 (invariantDifferentials G) := by
  let c := Modules.pullbackCompIsoId (one_left_comp_hom G)
  have h : (Modules.pullback G.hom).map (invariantExtension G) ≫
      (Modules.pullbackPushforwardAdjunction G.hom).counit.app G.hom.relativeDifferentials =
        (pullbackInvariantDifferentialsIso G).hom :=
    (Adjunction.homEquiv_counit ..).symm.trans (homEquiv_symm_invariantExtension G)
  have hc : invariantExtension G ≫
      c.inv.app ((Modules.pushforward G.hom).obj G.hom.relativeDifferentials) = c.inv.app _ ≫
      (Modules.pullback η[G].left).map ((Modules.pullback G.hom).map (invariantExtension G)) :=
    c.inv.naturality (invariantExtension G)
  rw [evalOneRelativeDifferentials_def, reassoc_of% hc, ← Functor.map_comp_assoc, h,
    pullback_one_map_pullbackInvariantDifferentialsIso_hom]
  exact c.inv_hom_id_app _

/-- If the unit `ω_{G/S} ⟶ f_* f^* ω_{G/S}` is an isomorphism, so is evaluation of relative
differentials at the unit section. -/
theorem isIso_evalOneRelativeDifferentials_of_isIso_unit_app
    [IsIso ((Modules.pullbackPushforwardAdjunction G.hom).unit.app (invariantDifferentials G))] :
    IsIso (evalOneRelativeDifferentials G) := by
  have : IsIso (invariantExtension G) := by
    rw [invariantExtension_eq_unit_comp]
    infer_instance
  exact IsIso.of_isIso_fac_left (invariantExtension_comp_evalOneRelativeDifferentials G)

variable [Smooth G.hom] (hG : ∀ U, IsIso (G.hom.app U))

include hG in
/-- For a smooth group scheme `f : G ⟶ S` with `𝒪_S ≅ f_* 𝒪_G`, evaluation of relative
differentials at the unit section is an isomorphism. -/
theorem isIso_evalOneRelativeDifferentials : IsIso (evalOneRelativeDifferentials G) :=
  have := G.hom.isIso_unit_app_of_isIso_app hG (isFiniteLocallyFree_invariantDifferentials G)
  isIso_evalOneRelativeDifferentials_of_isIso_unit_app G

/-- **Relative differentials are invariant.** For a smooth group scheme `f : G ⟶ S` with
`𝒪_S ≅ f_* 𝒪_G`, evaluation at the unit section is an isomorphism `f_* Ω_{G/S} ≅ ω_{G/S}`. Its
inverse sends a cotangent vector along the unit section to its invariant extension. -/
def pushforwardRelativeDifferentialsIso :
    (Modules.pushforward G.hom).obj G.hom.relativeDifferentials ≅ invariantDifferentials G where
  hom := evalOneRelativeDifferentials G
  inv := invariantExtension G
  hom_inv_id := by
    have := isIso_evalOneRelativeDifferentials G hG
    rw [← cancel_mono (evalOneRelativeDifferentials G), Category.assoc,
      invariantExtension_comp_evalOneRelativeDifferentials, Category.comp_id, Category.id_comp]
  inv_hom_id := invariantExtension_comp_evalOneRelativeDifferentials G

@[simp]
lemma pushforwardRelativeDifferentialsIso_hom :
    (pushforwardRelativeDifferentialsIso G hG).hom = evalOneRelativeDifferentials G :=
  (rfl)

@[simp]
lemma pushforwardRelativeDifferentialsIso_inv :
    (pushforwardRelativeDifferentialsIso G hG).inv = invariantExtension G :=
  (rfl)

end TauCeti.GroupScheme
