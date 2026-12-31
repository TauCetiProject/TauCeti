/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.CoherentHomology
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Id
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat

/-!
# Pushforward on coherent homology

Let `O` be a commutative ring with fraction field `K` and let `g : Y ⟶ Y'` be a morphism of
schemes over `Spec O`. For a sheaf of modules `F` on `Y'`, `a ∈ O` and `i : ℕ`, this file
constructs the `O`-linear *pushforward*
`g_* : H_i(Y, g^* F ⊗ O/(a)) → H_i(Y', F ⊗ O/(a))`
on the coherent homology `AlgebraicGeometry.Scheme.Modules.CoherentHomology`. Coherent homology
is the Matlis dual of the cohomology of the Serre-dual coefficient `Hom(F, Ωᵈ) ⊗ O/(a)`, and the
pushforward is the Matlis dual of the pullback on that cohomology: a class is pulled back along
`g` and then transported along the comparison
`g^* Hom(F, Ωᵈ_{Y'/O}) ⟶ Hom(g^* F, g^* Ωᵈ_{Y'/O}) ⟶ Hom(g^* F, Ωᵈ_{Y/O})`
built from the internal-hom comparison of `g^*` and the pullback of differential forms.

By construction pushforward and pullback are adjoint under the evaluation pairing,
`⟨g_* λ, x⟩ = ⟨λ, g^* x⟩`, and the pushforward is functorial: it is natural in `F`, the
pushforward along `𝟙 Y` is induced by `(𝟙 Y)^* F ≅ F`, and the pushforward along `f ≫ g` is the
composite of the pushforwards along `f` and `g`. For an automorphism `δ` of `Y` and a
`δ`-linearization of `F`, these are the identities that make the contragredient action
`λ ↦ λ ∘ δ⁻¹` of Calegari–Geraghty on coherent homology an action preserving the pairing.

## Main definitions

* `CoherentHomology.ihomDifferentialFormsPullbackHom`: the comparison
  `g^* Hom(F, Ωᵈ_{Y'/O}) ⟶ Hom(g^* F, Ωᵈ_{Y/O})`, and `dualCoefficientPullbackHom` its reduction
  modulo `a`.
* `CoherentHomology.dualCoefficientPullback`: the pullback
  `Hⁱ(Y', Hom(F, Ωᵈ) ⊗ O/(a)) →ₗ[O] Hⁱ(Y, Hom(g^* F, Ωᵈ) ⊗ O/(a))`.
* `CoherentHomology.pushforward`: the pushforward `H_i(Y, g^* F ⊗ O/(a)) →ₗ[O] H_i(Y', F ⊗ O/(a))`.

## Main results

* `CoherentHomology.pushforward_apply`: pushforward and pullback are adjoint under evaluation.
* `CoherentHomology.pushforward_comp_map`: the pushforward is natural in the coefficient.
* `CoherentHomology.pushforward_id` and `CoherentHomology.pushforward_comp`: functoriality in
  the morphism.
* `CoherentHomology.isIso_dualCoefficientPullbackHom`: along a flat morphism whose cotangent map
  is an isomorphism, such as an étale one, the comparison of Serre-dual coefficients is an
  isomorphism for a finitely presented `F`.

## References

* [F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018)], Section 7.2, pp. 395–396.
* [F. Calegari and D. Geraghty, *Minimal modularity lifting for non-regular symplectic
  representations*, Duke Math. J. 169 (2020)], Section 7.2, p. 51 of the author manuscript.
-/

public section

noncomputable section

open CategoryTheory MonoidalClosed AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules.CoherentHomology

universe u v

variable (O : Type u) [CommRing O] {Y Y' Y'' : Scheme.{u}} [Y.Over (Spec (.of O))]
  [Y'.Over (Spec (.of O))] [Y''.Over (Spec (.of O))] (d : ℕ)

/-- The pullback `g^* Hom(F, Ωᵈ_{Y'/O}) ⟶ Hom(g^* F, Ωᵈ_{Y/O})` of Serre-dual coefficients along a
morphism `g : Y ⟶ Y'` over `Spec O`. -/
def ihomDifferentialFormsPullbackHom (g : Y ⟶ Y') [g.IsOver (Spec (.of O))] (F : Y'.Modules) :
    (Scheme.Modules.pullback g).obj ((ihom F).obj (differentialForms O (Y' ↘ Spec (.of O)) d)) ⟶
      (ihom ((Scheme.Modules.pullback g).obj F)).obj
        (differentialForms O (Y ↘ Spec (.of O)) d) :=
  ((Scheme.Modules.pullback g).ihomComparison F).app _ ≫
    (ihom _).map (differentialFormsPullbackHom O g d)

/-- `ihomDifferentialFormsPullbackHom` is the internal-hom comparison of `g^*` followed by
postcomposition with the pullback `g^* Ωᵈ_{Y'/O} ⟶ Ωᵈ_{Y/O}` of differential forms. -/
@[reassoc]
theorem ihomDifferentialFormsPullbackHom_def (g : Y ⟶ Y') [g.IsOver (Spec (.of O))]
    (F : Y'.Modules) :
    ihomDifferentialFormsPullbackHom O d g F =
      ((Scheme.Modules.pullback g).ihomComparison F).app _ ≫
        (ihom _).map (differentialFormsPullbackHom O g d) :=
  (rfl)

variable {O}

/-- The reduction modulo `a` of `ihomDifferentialFormsPullbackHom`. -/
def dualCoefficientPullbackHom (g : Y ⟶ Y') [g.IsOver (Spec (.of O))] (F : Y'.Modules) (a : O) :
    (Scheme.Modules.pullback g).obj
        (((ihom F).obj (differentialForms O (Y' ↘ Spec (.of O)) d)).scalarQuotient
          (baseRingToGlobalSections O Y' a)) ⟶
      ((ihom ((Scheme.Modules.pullback g).obj F)).obj
          (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
        (baseRingToGlobalSections O Y a) :=
  (pullbackScalarQuotientIso _ g _).hom ≫
    Limits.cokernel.desc _ (ihomDifferentialFormsPullbackHom O d g F ≫ Limits.cokernel.π _) (by
      rw [g.appTop_baseRingToGlobalSections, ← Category.assoc, globalSectionsSmul_naturality,
        Category.assoc, Limits.cokernel.condition, Limits.comp_zero])

/-- `dualCoefficientPullbackHom` is the reduction modulo `a` of
`ihomDifferentialFormsPullbackHom`. -/
@[reassoc (attr := simp)]
theorem pullback_map_π_comp_dualCoefficientPullbackHom (g : Y ⟶ Y') [g.IsOver (Spec (.of O))]
    (F : Y'.Modules) (a : O) :
    (Scheme.Modules.pullback g).map (Limits.cokernel.π _) ≫ dualCoefficientPullbackHom d g F a =
      ihomDifferentialFormsPullbackHom O d g F ≫ Limits.cokernel.π _ := by
  simp [dualCoefficientPullbackHom]

/-- The `O`-linear pullback
`Hⁱ(Y', Hom(F, Ωᵈ_{Y'/O}) ⊗ O/(a)) → Hⁱ(Y, Hom(g^* F, Ωᵈ_{Y/O}) ⊗ O/(a))` along a morphism
`g : Y ⟶ Y'` over `Spec O`: pullback of cohomology classes along `g` followed by the map induced
by `dualCoefficientPullbackHom`. -/
def dualCoefficientPullback (g : Y ⟶ Y') [g.IsOver (Spec (.of O))] (F : Y'.Modules) (a : O)
    (i : ℕ) :
    Cohomology (((ihom F).obj (differentialForms O (Y' ↘ Spec (.of O)) d)).scalarQuotient
        (baseRingToGlobalSections O Y' a)) i →ₗ[O]
      Cohomology (((ihom ((Scheme.Modules.pullback g).obj F)).obj
          (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
        (baseRingToGlobalSections O Y a)) i :=
  cohomologyMapBaseLinear O Y (dualCoefficientPullbackHom d g F a) i ∘ₗ
    g.cohomologyPullbackBaseLinear O _ i

/-- `dualCoefficientPullback` is pullback along `g` followed by the map induced by
`dualCoefficientPullbackHom`. -/
theorem dualCoefficientPullback_apply (g : Y ⟶ Y') [g.IsOver (Spec (.of O))] (F : Y'.Modules)
    (a : O) (i : ℕ) (x) :
    dualCoefficientPullback d g F a i x =
      cohomologyMap (dualCoefficientPullbackHom d g F a) i (g.cohomologyPullback _ i x) := by
  simp [dualCoefficientPullback]

section Naturality

variable {F G : Y'.Modules} (g : Y ⟶ Y') [g.IsOver (Spec (.of O))]

/-- `ihomDifferentialFormsPullbackHom` is natural in the coefficient. -/
@[reassoc]
theorem pullback_map_pre_app_comp_ihomDifferentialFormsPullbackHom (φ : F ⟶ G) :
    (Scheme.Modules.pullback g).map ((pre φ).app (differentialForms O (Y' ↘ Spec (.of O)) d)) ≫
        ihomDifferentialFormsPullbackHom O d g F =
      ihomDifferentialFormsPullbackHom O d g G ≫
        (pre ((Scheme.Modules.pullback g).map φ)).app
          (differentialForms O (Y ↘ Spec (.of O)) d) := by
  rw [ihomDifferentialFormsPullbackHom_def, ihomDifferentialFormsPullbackHom_def,
    Functor.map_pre_app_comp_ihomComparison_app_assoc, Category.assoc, pre_comm_ihom_map]

/-- `dualCoefficientPullbackHom` is natural in the coefficient. -/
@[reassoc]
theorem pullback_map_scalarQuotientMap_comp_dualCoefficientPullbackHom (φ : F ⟶ G) (a : O) :
    (Scheme.Modules.pullback g).map
        (scalarQuotientMap ((pre φ).app (differentialForms O (Y' ↘ Spec (.of O)) d)) _) ≫
        dualCoefficientPullbackHom d g F a =
      dualCoefficientPullbackHom d g G a ≫
        scalarQuotientMap
          ((pre ((Scheme.Modules.pullback g).map φ)).app (differentialForms O (Y ↘ Spec (.of O)) d))
          _ := by
  rw [← cancel_epi ((Scheme.Modules.pullback g).map (Limits.cokernel.π _)),
    ← Functor.map_comp_assoc, π_comp_scalarQuotientMap, Functor.map_comp_assoc,
    pullback_map_π_comp_dualCoefficientPullbackHom,
    pullback_map_π_comp_dualCoefficientPullbackHom_assoc, π_comp_scalarQuotientMap,
    pullback_map_pre_app_comp_ihomDifferentialFormsPullbackHom_assoc]

/-- `dualCoefficientPullback` is natural in the coefficient. -/
theorem dualCoefficientPullback_dualCoefficientMap (φ : F ⟶ G) (a : O) (i : ℕ) (x) :
    dualCoefficientPullback d g F a i (dualCoefficientMap d φ a i x) =
      dualCoefficientMap d ((Scheme.Modules.pullback g).map φ) a i
        (dualCoefficientPullback d g G a i x) := by
  rw [dualCoefficientPullback_apply, dualCoefficientPullback_apply, dualCoefficientMap_apply,
    dualCoefficientMap_apply, g.cohomologyPullback_cohomologyMap]
  simp only [← coe_cohomologyMapBaseLinear O, ← LinearMap.comp_apply,
    ← cohomologyMapBaseLinear_comp, pullback_map_scalarQuotientMap_comp_dualCoefficientPullbackHom]

end Naturality

section Id

/-- `ihomDifferentialFormsPullbackHom` along the identity is the canonical identification
`(𝟙 Y)^* ≅ 𝟭`. -/
@[simp]
theorem ihomDifferentialFormsPullbackHom_id (F : Y.Modules) :
    ihomDifferentialFormsPullbackHom O d (𝟙 Y) F =
      (Scheme.Modules.pullbackId Y).hom.app
          ((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)) ≫
        (pre ((Scheme.Modules.pullbackId Y).hom.app F)).app _ := by
  rw [ihomDifferentialFormsPullbackHom_def, differentialFormsPullbackHom_id]
  exact pullback_ihomComparison_id _ _

/-- `dualCoefficientPullbackHom` along the identity is the canonical identification
`(𝟙 Y)^* ≅ 𝟭`. -/
@[simp]
theorem dualCoefficientPullbackHom_id (F : Y.Modules) (a : O) :
    dualCoefficientPullbackHom d (𝟙 Y) F a =
      (Scheme.Modules.pullbackId Y).hom.app
          (((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
            (baseRingToGlobalSections O Y a)) ≫
        scalarQuotientMap ((pre ((Scheme.Modules.pullbackId Y).hom.app F)).app _) _ := by
  rw [← cancel_epi ((Scheme.Modules.pullback (𝟙 Y)).map (Limits.cokernel.π _)),
    pullback_map_π_comp_dualCoefficientPullbackHom, ihomDifferentialFormsPullbackHom_id]
  -- `N`: the identification `(𝟙 Y)^* ≅ 𝟭` is natural for the quotient map; after it, the
  -- reduction of precomposition commutes with the quotient maps.
  have N := (Scheme.Modules.pullbackId Y).hom.naturality (Limits.cokernel.π
    (((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)).globalSectionsSmul
      (baseRingToGlobalSections O Y a)))
  dsimp only [Functor.id_map, Functor.id_obj] at N
  rw [reassoc_of% N, π_comp_scalarQuotientMap, Category.assoc]

/-- `dualCoefficientPullback` along the identity is the map induced by the canonical isomorphism
`(𝟙 Y)^* F ≅ F`. -/
@[simp]
theorem dualCoefficientPullback_id_apply (F : Y.Modules) (a : O) (i : ℕ) (x) :
    dualCoefficientPullback d (𝟙 Y) F a i x =
      dualCoefficientMap d ((Scheme.Modules.pullbackId Y).hom.app F) a i x := by
  rw [dualCoefficientPullback_apply, dualCoefficientMap_apply,
    Scheme.Hom.cohomologyPullback_id_apply]
  simp only [← coe_cohomologyMapBaseLinear O, ← LinearMap.comp_apply,
    ← cohomologyMapBaseLinear_comp, dualCoefficientPullbackHom_id, Iso.inv_hom_id_app_assoc]

end Id

section Comp

variable (f : Y ⟶ Y') (g : Y' ⟶ Y'') [f.IsOver (Spec (.of O))] [g.IsOver (Spec (.of O))]

/-- `ihomDifferentialFormsPullbackHom` along a composite `f ≫ g` is the pullback along `f` of
`ihomDifferentialFormsPullbackHom` along `g`, followed by `ihomDifferentialFormsPullbackHom` along
`f`, up to the canonical isomorphism `f^* g^* ≅ (f ≫ g)^*`. -/
theorem ihomDifferentialFormsPullbackHom_comp (F : Y''.Modules) :
    ihomDifferentialFormsPullbackHom O d (f ≫ g) F =
      (Scheme.Modules.pullbackComp f g).inv.app _ ≫
        (Scheme.Modules.pullback f).map (ihomDifferentialFormsPullbackHom O d g F) ≫
          ihomDifferentialFormsPullbackHom O d f ((Scheme.Modules.pullback g).obj F) ≫
            (pre ((Scheme.Modules.pullbackComp f g).inv.app F)).app _ := by
  -- `C'`: the internal-hom comparison of `(f ≫ g)^*`, read through `f^* g^* ≅ (f ≫ g)^*`, is
  -- the pullback along `f` of the comparison of `g^*`, then the comparison of `f^*`, transported
  -- by postcomposition and by `pre` of the identification.
  have C := pullback_ihomComparison_comp f g F (differentialForms O (Y'' ↘ Spec (.of O)) d)
  have hpre : ∀ M, (pre ((Scheme.Modules.pullbackComp f g).hom.app F)).app M ≫
      (pre ((Scheme.Modules.pullbackComp f g).inv.app F)).app M = 𝟙 _ := fun M ↦ by
    rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id_app, pre_id, NatTrans.id_app]
  have C' : (Scheme.Modules.pullbackComp f g).hom.app _ ≫
      ((Scheme.Modules.pullback (f ≫ g)).ihomComparison F).app
        (differentialForms O (Y'' ↘ Spec (.of O)) d) =
      (Scheme.Modules.pullback f).map (((Scheme.Modules.pullback g).ihomComparison F).app
          (differentialForms O (Y'' ↘ Spec (.of O)) d)) ≫
        ((Scheme.Modules.pullback f).ihomComparison ((Scheme.Modules.pullback g).obj F)).app
          ((Scheme.Modules.pullback g).obj (differentialForms O (Y'' ↘ Spec (.of O)) d)) ≫
        (ihom ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj F))).map
          ((Scheme.Modules.pullbackComp f g).hom.app (differentialForms O (Y'' ↘ Spec (.of O)) d)) ≫
        (pre ((Scheme.Modules.pullbackComp f g).inv.app F)).app _ := by
    rw [reassoc_of% C, hpre, Category.comp_id]
  -- `N`: naturality of the internal-hom comparison of `f^*` along the pullback
  -- `g^* Ωᵈ_{Y''/O} ⟶ Ωᵈ_{Y'/O}` of differential forms.
  have N := ((Scheme.Modules.pullback f).ihomComparison
    ((Scheme.Modules.pullback g).obj F)).naturality (differentialFormsPullbackHom O g d)
  dsimp only [Functor.comp_map] at N
  -- `T`: postcomposition commutes with `pre` (`pre_comm_ihom_map`), after which the two
  -- components of `f^* g^* ≅ (f ≫ g)^*` on `Ωᵈ_{Y''/O}` cancel.
  have T : (ihom ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj F))).map
        ((Scheme.Modules.pullbackComp f g).hom.app (differentialForms O (Y'' ↘ Spec (.of O)) d)) ≫
      (pre ((Scheme.Modules.pullbackComp f g).inv.app F)).app _ ≫
        (ihom ((Scheme.Modules.pullback (f ≫ g)).obj F)).map
          ((Scheme.Modules.pullbackComp f g).inv.app
            (differentialForms O (Y'' ↘ Spec (.of O)) d)) ≫
        (ihom ((Scheme.Modules.pullback (f ≫ g)).obj F)).map
          ((Scheme.Modules.pullback f).map (differentialFormsPullbackHom O g d)) ≫
        (ihom ((Scheme.Modules.pullback (f ≫ g)).obj F)).map (differentialFormsPullbackHom O f d) =
      (ihom ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj F))).map
          ((Scheme.Modules.pullback f).map (differentialFormsPullbackHom O g d)) ≫
        (ihom ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj F))).map
          (differentialFormsPullbackHom O f d) ≫
        (pre ((Scheme.Modules.pullbackComp f g).inv.app F)).app _ := by
    simp only [← Functor.map_comp_assoc, ← Functor.map_comp]
    rw [pre_comm_ihom_map]
    dsimp only [Functor.comp_obj]
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]
  -- Unfold both sides into comparisons and pullbacks of differential forms, then rewrite the
  -- left side into the right by `C'`, `N` and `T`.
  rw [← cancel_epi ((Scheme.Modules.pullbackComp f g).hom.app _), Iso.hom_inv_id_app_assoc]
  simp only [ihomDifferentialFormsPullbackHom_def, differentialFormsPullbackHom_comp,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% C', reassoc_of% N, T]

/-- `dualCoefficientPullbackHom` along a composite `f ≫ g`, up to the canonical isomorphism
`f^* g^* ≅ (f ≫ g)^*`. -/
theorem dualCoefficientPullbackHom_comp (F : Y''.Modules) (a : O) :
    dualCoefficientPullbackHom d (f ≫ g) F a =
      (Scheme.Modules.pullbackComp f g).inv.app _ ≫
        (Scheme.Modules.pullback f).map (dualCoefficientPullbackHom d g F a) ≫
          dualCoefficientPullbackHom d f ((Scheme.Modules.pullback g).obj F) a ≫
            scalarQuotientMap ((pre ((Scheme.Modules.pullbackComp f g).inv.app F)).app _) _ := by
  rw [← cancel_epi ((Scheme.Modules.pullback (f ≫ g)).map (Limits.cokernel.π _)),
    pullback_map_π_comp_dualCoefficientPullbackHom, ihomDifferentialFormsPullbackHom_comp]
  have N := (Scheme.Modules.pullbackComp f g).inv.naturality (Limits.cokernel.π
    (((ihom F).obj (differentialForms O (Y'' ↘ Spec (.of O)) d)).globalSectionsSmul
      (baseRingToGlobalSections O Y'' a)))
  dsimp only [Functor.comp_map] at N
  rw [reassoc_of% N, ← Functor.map_comp_assoc, pullback_map_π_comp_dualCoefficientPullbackHom,
    Functor.map_comp_assoc, pullback_map_π_comp_dualCoefficientPullbackHom_assoc,
    π_comp_scalarQuotientMap]
  simp only [Category.assoc]

/-- `dualCoefficientPullback` along a composite `f ≫ g` is the pullback along `g` followed by the
pullback along `f`, read through the canonical isomorphism `(f ≫ g)^* F ≅ f^* g^* F`. -/
theorem dualCoefficientPullback_comp_apply (F : Y''.Modules) (a : O) (i : ℕ) (x) :
    dualCoefficientPullback d (f ≫ g) F a i x =
      dualCoefficientMap d ((Scheme.Modules.pullbackComp f g).inv.app F) a i
        (dualCoefficientPullback d f ((Scheme.Modules.pullback g).obj F) a i
          (dualCoefficientPullback d g F a i x)) := by
  rw [dualCoefficientPullback_apply, dualCoefficientPullback_apply, dualCoefficientPullback_apply,
    dualCoefficientMap_apply, f.cohomologyPullback_cohomologyMap,
    ← Scheme.Hom.cohomologyPullback_comp_apply f g]
  simp only [← coe_cohomologyMapBaseLinear O, ← LinearMap.comp_apply,
    ← cohomologyMapBaseLinear_comp, dualCoefficientPullbackHom_comp, Iso.hom_inv_id_app_assoc,
    Category.assoc]

end Comp

section IsIso

variable (g : Y ⟶ Y') [g.IsOver (Spec (.of O))] [Flat g] [IsIso (cotangentMap O g)]
  (F : Y'.Modules) [F.IsFinitePresentation]

/-- Along a flat morphism whose cotangent map is an isomorphism, for instance an étale one, the
comparison `g^* Hom(F, Ωᵈ_{Y'/O}) ⟶ Hom(g^* F, Ωᵈ_{Y/O})` of Serre-dual coefficients is an
isomorphism for a finitely presented `F`. -/
instance isIso_ihomDifferentialFormsPullbackHom :
    IsIso (ihomDifferentialFormsPullbackHom O d g F) := by
  have := g.isIso_pullback_ihomComparison_app F (differentialForms O (Y' ↘ Spec (.of O)) d)
  rw [ihomDifferentialFormsPullbackHom_def]
  infer_instance

/-- Along a flat morphism whose cotangent map is an isomorphism, for instance an étale one, the
comparison `g^* (Hom(F, Ωᵈ_{Y'/O}) ⊗ O/(a)) ⟶ Hom(g^* F, Ωᵈ_{Y/O}) ⊗ O/(a)` of reduced Serre-dual
coefficients is an isomorphism for a finitely presented `F`. -/
instance isIso_dualCoefficientPullbackHom (a : O) :
    IsIso (dualCoefficientPullbackHom d g F a) := by
  -- The inverse is induced on the quotient by the inverse of the unreduced comparison.
  have w : ((ihom ((Scheme.Modules.pullback g).obj F)).obj
        (differentialForms O (Y ↘ Spec (.of O)) d)).globalSectionsSmul
          (baseRingToGlobalSections O Y a) ≫ inv (ihomDifferentialFormsPullbackHom O d g F) ≫
      (Scheme.Modules.pullback g).map (Limits.cokernel.π
        (((ihom F).obj (differentialForms O (Y' ↘ Spec (.of O)) d)).globalSectionsSmul
          (baseRingToGlobalSections O Y' a))) = 0 := by
    rw [globalSectionsSmul_naturality_assoc, ← g.appTop_baseRingToGlobalSections,
      ← pullback_map_globalSectionsSmul, ← Functor.map_comp, Limits.cokernel.condition,
      Functor.map_zero, Limits.comp_zero]
  refine ⟨Limits.cokernel.desc _ _ w, ?_, ?_⟩
  · rw [← cancel_epi ((Scheme.Modules.pullback g).map (Limits.cokernel.π _)),
      pullback_map_π_comp_dualCoefficientPullbackHom_assoc]
    simp
  · refine Limits.coequalizer.hom_ext ?_
    simp

end IsIso

variable (K : Type v) [CommRing K] [Algebra O K]

/-- The **pushforward on coherent homology** along a morphism `g : Y ⟶ Y'` over `Spec O`: the map
`H_i(Y, g^* F ⊗ O/(a)) → H_i(Y', F ⊗ O/(a))`, the Matlis dual of `dualCoefficientPullback`. -/
def pushforward (g : Y ⟶ Y') [g.IsOver (Spec (.of O))] (F : Y'.Modules) (a : O) (i : ℕ) :
    CoherentHomology O K d ((Scheme.Modules.pullback g).obj F) a i →ₗ[O]
      CoherentHomology O K d F a i :=
  (MatlisDual.map (dualCoefficientPullback d g F a i)).restrictScalars O

/-- **Pushforward and pullback are adjoint under evaluation**: `⟨g_* λ, x⟩ = ⟨λ, g^* x⟩`. -/
@[simp]
theorem pushforward_apply (g : Y ⟶ Y') [g.IsOver (Spec (.of O))] (F : Y'.Modules) (a : O)
    (i : ℕ) (l : CoherentHomology O K d ((Scheme.Modules.pullback g).obj F) a i) (x) :
    MatlisDual.equivLinearMap _ _ _ (pushforward d K g F a i l) x =
      MatlisDual.equivLinearMap _ _ _ l (dualCoefficientPullback d g F a i x) :=
  MatlisDual.map_apply _ l x

/-- **Pushforward is natural in the coefficient**: for `φ : F ⟶ G` on `Y'`, pushing forward
along `g` after `H_i(g^* φ)` is `H_i(φ)` after pushing forward. -/
theorem pushforward_comp_map {F G : Y'.Modules} (g : Y ⟶ Y') [g.IsOver (Spec (.of O))]
    (φ : F ⟶ G) (a : O) (i : ℕ) :
    pushforward d K g G a i ∘ₗ map K d ((Scheme.Modules.pullback g).map φ) a i =
      map K d φ a i ∘ₗ pushforward d K g F a i := by
  ext l x
  simp only [LinearMap.comp_apply, pushforward_apply, map_apply,
    dualCoefficientPullback_dualCoefficientMap]

/-- **Pushforward along the identity** is the map induced by the canonical isomorphism
`(𝟙 Y)^* F ≅ F`. -/
@[simp]
theorem pushforward_id (F : Y.Modules) (a : O) (i : ℕ) :
    pushforward d K (𝟙 Y) F a i = map K d ((Scheme.Modules.pullbackId Y).hom.app F) a i := by
  ext l x
  simp only [pushforward_apply, map_apply, dualCoefficientPullback_id_apply]

/-- **Pushforward is functorial**: pushing forward along `f ≫ g` is pushing forward along `f`
and then along `g`, after the canonical isomorphism `(f ≫ g)^* F ≅ f^* g^* F`. -/
theorem pushforward_comp (f : Y ⟶ Y') (g : Y' ⟶ Y'') [f.IsOver (Spec (.of O))]
    [g.IsOver (Spec (.of O))] (F : Y''.Modules) (a : O) (i : ℕ) :
    pushforward d K (f ≫ g) F a i =
      pushforward d K g F a i ∘ₗ pushforward d K f ((Scheme.Modules.pullback g).obj F) a i ∘ₗ
        map K d ((Scheme.Modules.pullbackComp f g).inv.app F) a i := by
  ext l x
  simp only [LinearMap.comp_apply, pushforward_apply, map_apply,
    dualCoefficientPullback_comp_apply]

end AlgebraicGeometry.Scheme.Modules.CoherentHomology
