/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField.Basic
public import TauCeti.AlgebraicGeometry.Scheme.DualNumber.Sections
import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Affine
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Torsor
import TauCeti.AlgebraicGeometry.Scheme.DualNumber.UniversalHomeomorphism
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# The first-order flow of a vector field

Let `X` be a scheme over `Spec R` and `D` a vector field on `X`, an `R`-derivation of `𝒪_X`. For a
morphism `g : Y ⟶ X` from a scheme over the dual numbers `R[ε]`, the *first-order flow* `flow` of
`D` along `g` is the morphism `Y ⟶ X` which is `g` on points and `a ↦ g^♯ a + ε g^♯ (D a)` on
functions. It is the translate of `g` by the derivation `a ↦ ε g^♯ (D a)` along the first-order
thickening `ε = 0` in `Y` (`TauCeti.AlgebraicGeometry.addDerivation`). Composing flows adds vector
fields (`comp_flow_eq_flow_add`). If `g` is the base change of `X`, then `D` is determined by its
flow (`flow_injective`), and the flows are exactly the morphisms `Y ⟶ X` over `R` which are the
identity along the section over `ε ↦ 0` (`exists_eq_flow`).

## References

* R. Hartshorne, *Deformation Theory*, GTM 257, Springer, 2010, Chapter 1.
-/

public noncomputable section

open CategoryTheory Limits Opposite TrivSqZeroExt DualNumber TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.VectorField

attribute [local instance] algebraOfOver

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R[ε]))] (D E : X.VectorField R)

variable (R Y) in
/-- The inclusion of the closed subscheme `ε = 0` of a scheme `Y` over `R[ε]`. -/
private abbrev epsZeroι :
    pullback (Y ↘ Spec (.of R[ε])) (Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R))) ⟶ Y :=
  pullback.fst _ _

private theorem epsZeroι_app_eps (U : Y.Opens) :
    (epsZeroι R Y).app U ((Y.baseRingToStructurePresheaf R[ε]).app (op U) ε) = 0 := by
  rw [Scheme.Hom.app_eq_appLE, baseRingToStructurePresheaf_app_comp_appLE_apply pullback.condition,
    RingHom.coe_coe, fstHom_apply, fst_eps, map_zero]

/-- The derivation `x ↦ ε g^♯ (D x)` from `𝒪_X` to the ideal of `ε = 0` in `𝒪_Y`, over the
restriction `a` of `g : Y ⟶ X` to `ε = 0`. -/
private def liftDerivation {g : Y ⟶ X} {a} (hg : epsZeroι R Y ≫ g = a) :
    LiftDerivation (epsZeroι R Y) a (X ↘ Spec (.of R)) where
  val V U x := (Y.baseRingToStructurePresheaf R[ε]).app (op U.val) ε *
    g.appLE V U.val (le_preimage_of_preimage_le_of_comp_eq hg U.property) (D.app V x)
  property := (mem_liftDerivations ..).2 {
    map_add V U h x y := by simp only [map_add, mul_add]
    app_apply_eq_zero V U h x := by simp only [map_mul, epsZeroι_app_eps, zero_mul]
    apply_map {V V' U U'} h h' hV hU x := by
      have heps := presheaf_map_algebraMap (homOfLE hU) (ε : R[ε])
      simp only [algebraMap_eq_baseRingToStructurePresheaf_app] at heps
      simp only [map_mul, heps, D.app_map, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
        Scheme.Hom.appLE_map]
    leibniz V U h x y x' y' hx hy := by
      have hle := le_preimage_of_preimage_le_of_comp_eq hg h
      -- `ε` kills the difference of two functions which agree on `ε = 0`.
      have key {z z'} (hz : (epsZeroι R Y).app U z' = a.appLE V _ h z) :=
        IsFirstOrderThickening.mul_eq_zero_of_app_eq_zero (epsZeroι R Y) (epsZeroι_app_eps U)
          (t := g.appLE V U hle z - z') (by rw [map_sub, hz, app_appLE_of_comp_eq hg _ h, sub_self])
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      linear_combination g.appLE V U hle (D.app V y) * key hx +
        g.appLE V U hle (D.app V x) * key hy
    map_appLE W V U h e s := by
      have hs : D.app V ((X ↘ Spec (.of R)).appLE W V e s) = 0 :=
        (D.app_apply V _).trans ((derivationOverSpecEquiv_symm_apply_d X R D _).symm.trans
          (((derivationOverSpecEquiv X R _).symm D).d_hom_appLE W V e s))
      simp only [hs, map_zero, mul_zero] }

private theorem liftDerivation_val {g : Y ⟶ X} {a} (hg : epsZeroι R Y ≫ g = a) (V : X.Opens) (U)
    (x : Γ(X, V)) : (liftDerivation D hg).val V U x =
      (Y.baseRingToStructurePresheaf R[ε]).app (op U.val) ε *
        g.appLE V U.val (le_preimage_of_preimage_le_of_comp_eq hg U.property) (D.app V x) := rfl

/-- The **first-order flow** of a vector field `D` on `X` along `g : Y ⟶ X`, for `Y` over `R[ε]`:
the morphism `Y ⟶ X` which is `g` on points and `a ↦ g^♯ a + ε g^♯ (D a)` on functions. -/
def flow (g : Y ⟶ X) : Y ⟶ X := addDerivation g rfl (D.liftDerivation rfl)

/-- The first-order flow along `g` is `g` on points. -/
@[simp] theorem flow_base (g : Y ⟶ X) : (D.flow g).base = g.base := by
  rw [flow, addDerivation_base]

/-- The preimage of an open under the first-order flow along `g` is its preimage under `g`. -/
theorem flow_preimage (g : Y ⟶ X) (U : X.Opens) : D.flow g ⁻¹ᵁ U = g ⁻¹ᵁ U := by
  rw [flow, preimage_addDerivation]

variable {g : Y ⟶ X}

/-- On functions, the first-order flow along `g` is `a ↦ g^♯ a + ε g^♯ (D a)`. -/
theorem flow_appLE {U : X.Opens} {V : Y.Opens} (hV : V ≤ g ⁻¹ᵁ U) (a : Γ(X, U)) :
    (D.flow g).appLE U V (hV.trans (D.flow_preimage g U).ge) a = g.appLE U V hV a +
      (Y.baseRingToStructurePresheaf R[ε]).app (op V) ε * g.appLE U V hV (D.app U a) := by
  simp only [flow]
  rw [addDerivation_appLE g rfl _ hV, liftDerivation_val]

/-- A morphism which is `g` on points and `a ↦ g^♯ a + ε g^♯ (D a)` on functions is `D.flow g`. -/
theorem eq_flow {D : X.VectorField R} {ψ : Y ⟶ X} (hψ : ψ.base = g.base)
    (h : ∀ (U : X.Opens) (hU : g ⁻¹ᵁ U ≤ ψ ⁻¹ᵁ U) (a : Γ(X, U)),
      ψ.appLE U (g ⁻¹ᵁ U) hU a = g.app U a +
        (Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε * g.app U (D.app U a)) :
    ψ = D.flow g := by
  refine Scheme.Hom.ext_of_appLE (hψ.trans (D.flow_base g).symm) fun U hU a ↦ ?_
  have hW := D.flow_preimage g U
  rw [Scheme.Hom.app_eq_appLE, D.flow_appLE hW.le]
  generalize D.flow g ⁻¹ᵁ U = W at hU hW ⊢
  subst hW
  simpa only [Scheme.Hom.appLE_eq_app] using h U hU a

/-- The first-order flow of the zero vector field along `g` is `g`. -/
@[simp] theorem flow_zero (g : Y ⟶ X) : (0 : X.VectorField R).flow g = g :=
  .symm <| eq_flow rfl fun U hU a ↦ by simp [Scheme.Hom.appLE_eq_app]

/-- The first-order flow of `D` along `g` agrees with `g` over `Spec R`. -/
@[reassoc (attr := simp)]
theorem flow_comp_over (g : Y ⟶ X) : D.flow g ≫ (X ↘ Spec (.of R)) = g ≫ (X ↘ Spec (.of R)) := by
  rw [flow, addDerivation_comp]

/-- Along a morphism `σ` over `ε ↦ 0`, the first-order flow along `g` restricts to `σ ≫ g`. -/
@[reassoc]
theorem comp_flow_of_comp_over_fstHom {T : Scheme.{u}} [T.Over (Spec (.of R))] {σ : T ⟶ Y}
    (hσ : σ ≫ (Y ↘ Spec (.of R[ε])) = (T ↘ Spec (.of R)) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R))) : σ ≫ D.flow g = σ ≫ g := by
  rw [← pullback.lift_fst σ (T ↘ Spec (.of R)) hσ, Category.assoc, Category.assoc, flow,
    comp_addDerivation]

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
  rw [← Scheme.Hom.appLE_appLE_of_comp_eq rfl (E.flow_preimage g U).ge (h.comp_preimage g U).le,
    E.flow_appLE le_rfl, map_add, map_mul, Hom.appLE_appLE_eq_app, Hom.appLE_appLE_eq_app,
    baseRingToStructurePresheaf_app_comp_appLE_of_isOver_apply]

private theorem flow_eq_addDerivation {a} (hg : epsZeroι R Y ≫ g = a) :
    D.flow g = addDerivation g hg (D.liftDerivation hg) := by
  subst hg
  rw [flow]

/-- The flow of `E` along the flow of `D` along `g` is the flow of `D + E` along `g`. -/
@[simp] theorem flow_flow (g : Y ⟶ X) : E.flow (D.flow g) = (D + E).flow g := by
  let b : ThickeningLift (epsZeroι R Y) (epsZeroι R Y ≫ g) (X ↘ Spec (.of R)) _ := ⟨g, rfl, rfl⟩
  have : Nonempty (ThickeningLift (epsZeroι R Y) (epsZeroι R Y ≫ g) _ _) := ⟨b⟩
  have hD : epsZeroι R Y ≫ D.flow g = epsZeroι R Y ≫ g := by rw [flow, comp_addDerivation]
  have hE : E.liftDerivation hD = E.liftDerivation rfl := by
    ext V U x
    have hsq := congrArg ((Y.baseRingToStructurePresheaf R[ε]).app (op U.val)) eps_mul_eps
    rw [map_mul, map_zero] at hsq
    rw [liftDerivation_val, liftDerivation_val,
      D.flow_appLE (le_preimage_of_preimage_le_of_comp_eq rfl U.property)]
    linear_combination g.appLE V U _ (D.app V (E.app V x)) * hsq
  have hDE : (D + E).liftDerivation (g := g) rfl = E.liftDerivation rfl + D.liftDerivation rfl := by
    ext V U x
    simp only [AddSubgroup.coe_add, Pi.add_apply, liftDerivation_val, app_add, add_apply, map_add,
      mul_add]
    exact add_comm _ _
  rw [E.flow_eq_addDerivation hD, hE, (D + E).flow_eq_addDerivation rfl, hDE]
  -- By `ThickeningLift.hom_vadd`, which is `rfl`, this is the action law of the torsor of lifts.
  exact congrArg ThickeningLift.hom
    (add_vadd (E.liftDerivation (g := g) rfl) (D.liftDerivation (g := g) rfl) b).symm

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
  have : Surjective σ := ⟨.of_comp_left (f := g)
    (fun x ↦ ⟨x, by simp [← Scheme.Hom.comp_apply, hσ]⟩) g.injective⟩
  let b : ThickeningLift σ (𝟙 X) (X ↘ Spec (.of R)) _ := ⟨g, hσ, rfl⟩
  let b' : ThickeningLift σ (𝟙 X) (X ↘ Spec (.of R)) _ := ⟨ψ, hσψ, hψ⟩
  have hU (U : X.Opens) : g ⁻¹ᵁ U ≤ ψ ⁻¹ᵁ U := b.le_preimage_hom b' le_rfl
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
  have hφ (U) (a) : φ U a = dualNumberSectionsEquiv H U (ψ.appLE U _ (hU U) a) := rfl
  let D : X.VectorField R := .mk (fun U ↦ (derivationToTrivSqZeroExtEquivLift R _ _).symm
      ⟨φ U, AlgHom.ext fun a ↦ by simp [hφ, hfst]⟩) fun U V i a ↦ by
    have h := ConcreteCategory.congr_hom ((ψ.map_appLE (hU V) i.op).trans
      (ψ.appLE_map (hU U) ((TopologicalSpace.Opens.map g.base).map i).op).symm) a
    simp only [CommRingCat.comp_apply] at h
    simp only [derivationToTrivSqZeroExtEquivLift_symm_apply, hφ, h,
      dualNumberSectionsEquiv_naturality, AlgHom.dualNumberMap_snd, RingHom.toIntAlgHom_apply]
  refine ⟨D, eq_flow (b'.hom_base_eq b) fun U hU a ↦ ?_⟩
  rw [← ofDualNumberSections_dualNumberSectionsEquiv H U (ψ.appLE U _ hU a),
    g.ofDualNumberSections_apply, hfst, app_mk, derivationToTrivSqZeroExtEquivLift_symm_apply, hφ]

end AlgebraicGeometry.Scheme.VectorField
