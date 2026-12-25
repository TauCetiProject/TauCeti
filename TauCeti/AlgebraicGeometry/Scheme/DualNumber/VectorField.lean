/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField
public import TauCeti.AlgebraicGeometry.Scheme.DualNumber.Sections
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.DualNumber.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Scheme.HomExt
import TauCeti.RingTheory.Derivation.DualNumber
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# The first-order flow of a vector field

Let `X` be a scheme over `Spec R` and `D` a vector field on `X`, an `R`-derivation of `𝒪_X`. For a
morphism `g : Y ⟶ X` from a scheme over the dual numbers `R[ε]`, the *first-order flow* `flow` of
`D` along `g` is the morphism `Y ⟶ X` which is `g` on points and `a ↦ g^♯ a + ε g^♯ (D a)` on
functions. Composing flows adds vector fields (`comp_flow_eq_flow_add`). If `g` is the base change
of `X`, then `D` is determined by its flow (`flow_injective`), and the flows are exactly the
morphisms `Y ⟶ X` over `R` which are the identity along the section over `ε ↦ 0` (`exists_eq_flow`).

## References

* R. Hartshorne, *Deformation Theory*, GTM 257, Springer, 2010, Chapter 1.
-/

public noncomputable section

open CategoryTheory Opposite TrivSqZeroExt DualNumber TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.VectorField

attribute [local instance] algebraOfOver

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R[ε]))] (D E : X.VectorField R) (g : Y ⟶ X)

/-- The ring map `a ↦ g^♯ a + ε g^♯ (D a)` on the functions on an open. -/
private def flowApp (U : X.Opens) : Γ(X, U) →+* Γ(Y, g ⁻¹ᵁ U) :=
  (g.ofDualNumberSections R U).comp ((D.app U).toDualNumberAut.toRingHom.comp (inlHom _ _))

private theorem flowApp_apply (U : X.Opens) (a : Γ(X, U)) :
    flowApp D g U a = g.app U a +
      (Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε * g.app U (D.app U a) := by
  simp [flowApp, g.ofDualNumberSections_apply, -baseRingToStructurePresheaf_app]

/-- The first-order flow, as a morphism of ringed spaces. -/
private def flowHom : Y.toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := g.base
  c.app V := CommRingCat.ofHom (flowApp D g V.unop)
  c.naturality U V i := by
    ext a
    have h : (D.app V.unop).toDualNumberAut (inl (X.presheaf.map i.unop.op a)) =
        (X.presheaf.map i.unop.op).hom.toIntAlgHom.dualNumberMap
          ((D.app U.unop).toDualNumberAut (inl a)) :=
      TrivSqZeroExt.ext (by simp) (by simpa using D.app_map i.unop a)
    -- By definition `flowApp D g` is `ofDualNumberSections` after `a ↦ a + ε (D a)`.
    exact (congrArg _ h).trans (g.map_ofDualNumberSections i.unop _).symm

/-- The stalk maps of the flow are local: modulo the nilpotent `ε` they are those of `g`. -/
private theorem isLocalHom_stalkMap_flowHom (y : Y) :
    IsLocalHom ((flowHom D g).stalkMap y).hom := ⟨fun t ht ↦ by
  obtain ⟨U, hy, a, rfl⟩ := X.presheaf.exists_germ_eq t
  let γ := (Y.presheaf.germ (g ⁻¹ᵁ U) y hy).hom
  have he : IsNilpotent (flowApp D g U a - g.app U a) := by
    rw [flowApp_apply, add_sub_cancel_left]
    exact (Commute.all _ _).isNilpotent_mul_right (isNilpotent_eps.map (CommRingCat.Hom.hom _))
  have ht' : IsUnit (γ (flowApp D g U a)) :=
    (PresheafedSpace.stalkMap_germ_apply (flowHom D g) U y hy a) ▸ ht
  have hu := (he.map γ).neg.isUnit_add_left_of_commute ht' (Commute.all _ _)
  rw [map_sub, neg_sub, add_sub_cancel] at hu
  exact isUnit_of_map_unit (g.stalkMap y).hom _ ((g.germ_stalkMap_apply U y hy a) ▸ hu)⟩

/-- The **first-order flow** of a vector field `D` on `X` along `g : Y ⟶ X`, for `Y` over `R[ε]`:
the morphism `Y ⟶ X` which is `g` on points and `a ↦ g^♯ a + ε g^♯ (D a)` on functions. -/
def flow : Y ⟶ X := ⟨⟨flowHom D g, isLocalHom_stalkMap_flowHom D g⟩⟩

/-- The first-order flow along `g` is `g` on points. -/
@[simp] theorem flow_base : (D.flow g).base = g.base := (rfl)

/-- The preimage of an open under the first-order flow along `g` is its preimage under `g`. -/
theorem flow_preimage (U : X.Opens) : D.flow g ⁻¹ᵁ U = g ⁻¹ᵁ U :=
  (D.flow g).preimage_eq_of_base_eq (D.flow_base g) U

variable {g}

/-- On functions, the first-order flow along `g` is `a ↦ g^♯ a + ε g^♯ (D a)`. -/
theorem flow_appLE {U : X.Opens} {V : Y.Opens} (hV : V ≤ g ⁻¹ᵁ U) (a : Γ(X, U)) :
    (D.flow g).appLE U V (hV.trans (D.flow_preimage g U).ge) a = g.appLE U V hV a +
      (Y.baseRingToStructurePresheaf R[ε]).app (op V) ε * g.appLE U V hV (D.app U a) := by
  have heps := presheaf_map_algebraMap (homOfLE hV) (ε : R[ε])
  simp only [algebraMap_eq_baseRingToStructurePresheaf_app] at heps
  -- By definition `(D.flow g).app U` is `flowApp D g U`; restrict it from `g ⁻¹ᵁ U` to `V`.
  refine (congrArg (Y.presheaf.map (homOfLE hV).op) (flowApp_apply D g U a)).trans ?_
  simp only [map_add, map_mul, heps, Scheme.Hom.appLE, CommRingCat.comp_apply]

/-- A morphism which is `g` on points and `a ↦ g^♯ a + ε g^♯ (D a)` on functions is `D.flow g`. -/
theorem eq_flow {D : X.VectorField R} {ψ : Y ⟶ X} (hψ : ψ.base = g.base)
    (h : ∀ (U : X.Opens) (hU : g ⁻¹ᵁ U ≤ ψ ⁻¹ᵁ U) (a : Γ(X, U)),
      ψ.appLE U (g ⁻¹ᵁ U) hU a = g.app U a +
        (Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε * g.app U (D.app U a)) :
    ψ = D.flow g :=
  -- By definition `(D.flow g).app U` is `flowApp D g U`.
  Scheme.Hom.ext_of_appLE (hψ.trans (D.flow_base g).symm) fun U hU a ↦
    (h U hU a).trans (flowApp_apply D g U a).symm

/-- The first-order flow of the zero vector field along `g` is `g`. -/
@[simp] theorem flow_zero (g : Y ⟶ X) : (0 : X.VectorField R).flow g = g :=
  .symm <| eq_flow rfl fun U hU a ↦ by simp [Scheme.Hom.appLE_eq_app]

/-- The first-order flow of `D` along `g` agrees with `g` over `Spec R`. -/
@[reassoc (attr := simp)]
theorem flow_comp_over (g : Y ⟶ X) : D.flow g ≫ (X ↘ Spec (.of R)) = g ≫ (X ↘ Spec (.of R)) := by
  refine ext_of_isAffine ?_
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← cancel_epi (Scheme.ΓSpecIso (.of R)).inv]
  ext r
  have hr := (D.app ⊤).map_algebraMap r
  rw [algebraMap_eq_baseRingToStructurePresheaf_app, baseRingToStructurePresheaf_app_top,
    CommRingCat.hom_ofHom, Modules.baseRingToGlobalSections_apply] at hr
  -- By definition `(D.flow g).appTop` is `flowApp D g ⊤`; the final `rfl` reads `g ⁻¹ᵁ ⊤` as `⊤`.
  refine (flowApp_apply D g ⊤ ((X ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso _).inv r))).trans ?_
  rw [hr, map_zero, mul_zero, add_zero]
  rfl

/-- On functions, `h` followed by the flow along `g` is `a ↦ h^♯ g^♯ a + h^♯ ε h^♯ g^♯ (D a)`. -/
private theorem comp_flow_appLE {T : Scheme.{u}} (h : T ⟶ Y) {U : X.Opens} (a : Γ(X, U)) :
    (h ≫ D.flow g).appLE U ((h ≫ g) ⁻¹ᵁ U)
      (by rw [h.comp_preimage, h.comp_preimage, D.flow_preimage]) a = (h ≫ g).app U a +
      h.appLE (g ⁻¹ᵁ U) _ (h.comp_preimage g U).le
        ((Y.baseRingToStructurePresheaf R[ε]).app (op _) ε) * (h ≫ g).app U (D.app U a) := by
  rw [← Scheme.Hom.appLE_appLE_of_comp_eq rfl (D.flow_preimage g U).ge (h.comp_preimage g U).le,
    D.flow_appLE le_rfl, map_add, map_mul, Hom.appLE_appLE_eq_app, Hom.appLE_appLE_eq_app]

/-- Along a morphism `σ` over `ε ↦ 0`, the first-order flow along `g` restricts to `σ ≫ g`. -/
@[reassoc]
theorem comp_flow_of_comp_over_fstHom {T : Scheme.{u}} [T.Over (Spec (.of R))] {σ : T ⟶ Y}
    (hσ : σ ≫ (Y ↘ Spec (.of R[ε])) = (T ↘ Spec (.of R)) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R))) : σ ≫ D.flow g = σ ≫ g := by
  refine Scheme.Hom.ext_of_appLE (by simp) fun U e a ↦ ?_
  rw [D.comp_flow_appLE, ← g.ofDualNumberSections_eps U, Hom.appLE_ofDualNumberSections hσ, fst_eps,
    map_zero, map_zero, zero_mul, add_zero]

/-- Along a section `σ` of `g` over `ε ↦ 0`, the first-order flow restricts to the identity. -/
@[reassoc]
theorem comp_flow_eq_id {σ : X ⟶ Y} (hσ : σ ≫ g = 𝟙 X)
    (hσ' : σ ≫ (Y ↘ Spec (.of R[ε])) = (X ↘ Spec (.of R)) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R))) : σ ≫ D.flow g = 𝟙 X :=
  (D.comp_flow_of_comp_over_fstHom hσ').trans hσ

variable {Y' : Scheme.{u}} [Y'.Over (Spec (.of R[ε]))] {h : Y' ⟶ Y}

/-- For `h` over the dual numbers, `h` followed by the flow along `g` is the flow along `h ≫ g`. -/
@[reassoc]
theorem comp_flow_eq_flow_comp (hY : h ≫ (Y ↘ Spec (.of R[ε])) = Y' ↘ Spec (.of R[ε])) :
    h ≫ E.flow g = E.flow (h ≫ g) := by
  have : h.IsOver (Spec (.of R[ε])) := ⟨hY⟩
  refine eq_flow (by simp) fun U hU a ↦ ?_
  rw [E.comp_flow_appLE, baseRingToStructurePresheaf_app_comp_appLE_of_isOver_apply]

/-- The flow of `E` along the flow of `D` along `g` is the flow of `D + E` along `g`. -/
@[simp] theorem flow_flow (g : Y ⟶ X) : E.flow (D.flow g) = (D + E).flow g := by
  refine eq_flow (by simp) fun U hU a ↦ ?_
  have hsq := congrArg ((Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U))) eps_mul_eps
  rw [map_mul, map_zero] at hsq
  rw [E.flow_appLE (D.flow_preimage g U).ge, D.flow_appLE le_rfl, D.flow_appLE le_rfl, app_add,
    add_apply, map_add, Scheme.Hom.appLE_eq_app]
  linear_combination g.app U (D.app U (E.app U a)) * hsq

/-- **Composing flows adds vector fields.** If `h : Y' ⟶ Y` over the dual numbers, followed by `g`,
is the flow of `D` along `g'`, then `h ≫ E.flow g` is the flow of `D + E` along `g'`. -/
@[reassoc]
theorem comp_flow_eq_flow_add {g' : Y' ⟶ X}
    (hY : h ≫ (Y ↘ Spec (.of R[ε])) = Y' ↘ Spec (.of R[ε])) (hD : h ≫ g = D.flow g') :
    h ≫ E.flow g = (D + E).flow g' := by
  rw [comp_flow_eq_flow_comp E hY, hD, flow_flow]

variable (H : IsPullback g (Y ↘ Spec (.of R[ε])) (X ↘ Spec (.of R))
  (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))))
include H

/-- Along the base change `g` of `X` to the dual numbers, the flow determines the vector field. -/
theorem flow_injective : Function.Injective fun D : X.VectorField R ↦ D.flow g := by
  intro D E (h : D.flow g = E.flow g)
  ext U a
  have ha := ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ h U _
    (D.flow_preimage g U).ge (E.flow_preimage g U).ge) a
  rw [D.flow_appLE le_rfl, E.flow_appLE le_rfl, add_right_inj, Scheme.Hom.appLE_eq_app] at ha
  refine inr_injective ((dualNumberSectionsEquiv H U).symm.injective ?_)
  simpa only [dualNumberSectionsEquiv_symm_apply, fst_inr, snd_inr, map_zero, zero_add] using ha

/-- **First-order flows are the infinitesimal deformations of the identity.** Let `g : Y ⟶ X` be
the base change of `X` to the dual numbers and `σ` its section over `ε ↦ 0`. Every `ψ : Y ⟶ X` over
`Spec R` whose restriction along `σ` is the identity is the flow along `g` of a vector field. -/
theorem exists_eq_flow {ψ : Y ⟶ X} (hψ : ψ ≫ (X ↘ Spec (.of R)) = g ≫ (X ↘ Spec (.of R)))
    {σ : X ⟶ Y} (hσ : σ ≫ g = 𝟙 X)
    (hσ' : σ ≫ (Y ↘ Spec (.of R[ε])) = (X ↘ Spec (.of R)) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))
    (hσψ : σ ≫ ψ = 𝟙 X) : ∃ D : X.VectorField R, ψ = D.flow g := by
  have := isUniversalHomeomorphism_of_isPullback_dualNumber H
  have hbase := Scheme.Hom.base_eq_of_surjective_of_comp_eq (.of_comp_left (f := g)
    (fun x ↦ ⟨x, by simp [← Scheme.Hom.comp_apply, hσ]⟩) g.injective) (hσψ.trans hσ.symm)
  have hU (U : X.Opens) : g ⁻¹ᵁ U ≤ ψ ⁻¹ᵁ U := (ψ.preimage_eq_of_base_eq hbase U).ge
  have hfst (U : X.Opens) (a : Γ(X, U)) :
      (dualNumberSectionsEquiv H U (ψ.appLE U _ (hU U) a)).fst = a := by
    rw [← sectionRestriction_app_dualNumberSectionsEquiv_symm H U σ hσ hσ',
      RingEquiv.symm_apply_apply, Scheme.Hom.sectionRestriction_app, ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_comp_appLE_eq_id_of_comp_eq_id σ hσψ, CommRingCat.id_apply]
  let φ (U : X.Opens) : Γ(X, U) →ₐ[R] (Γ(X, U))[ε] :=
    { (dualNumberSectionsEquiv H U).toRingHom.comp (ψ.appLE U _ (hU U)).hom with
      commutes' r := by
        rw [algebraMap_eq_inl', algebraMap_eq_baseRingToStructurePresheaf_app,
          ← dualNumberSectionsEquiv_appLE H, baseRingToStructurePresheaf_app_comp_appLE_apply H.w]
        exact congrArg (dualNumberSectionsEquiv H U)
          (baseRingToStructurePresheaf_app_comp_appLE_apply (hψ.trans H.w) (hU U) r) }
  let D : X.VectorField R := .mk (fun U ↦ (derivationToTrivSqZeroExtEquivLift R _ _).symm
      ⟨φ U, AlgHom.ext (hfst U)⟩) fun U V i a ↦ by
    have h := ConcreteCategory.congr_hom ((ψ.map_appLE (hU V) i.op).trans
      (ψ.appLE_map (hU U) ((TopologicalSpace.Opens.map g.base).map i).op).symm) a
    simp only [derivationToTrivSqZeroExtEquivLift_symm_apply]
    -- `φ U a` is by definition the pair of coordinates of `ψ^♯ a`.
    exact (congrArg (fun s ↦ (dualNumberSectionsEquiv H V s).snd) h).trans ((congrArg snd
      (dualNumberSectionsEquiv_naturality H i _)).trans (AlgHom.dualNumberMap_snd _ _))
  refine ⟨D, eq_flow hbase fun U hU a ↦ ?_⟩
  rw [← ofDualNumberSections_dualNumberSectionsEquiv H U (ψ.appLE U _ hU a),
    g.ofDualNumberSections_apply, hfst, app_mk, derivationToTrivSqZeroExtEquivLift_symm_apply]
  -- `φ U a` is by definition the pair of coordinates of `ψ^♯ a`.
  rfl

end AlgebraicGeometry.Scheme.VectorField
