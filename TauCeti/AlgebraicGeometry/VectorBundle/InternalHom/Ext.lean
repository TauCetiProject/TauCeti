/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.Linear
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# First extension groups out of a vector bundle

Let `E` be a finite locally free sheaf and `G` a sheaf of modules on a scheme `X`. Since
`𝓗om(E, -)` is exact and preserves injectives, the extensions of `E` by `G` are classified by the
first cohomology of the internal Hom:

`Ext¹(E, G) ≅ H¹(X, 𝓗om(E, G))`.

The isomorphism sends the class of an extension `0 ⟶ G ⟶ F ⟶ E ⟶ 0` to the obstruction
`δ(𝟙 E)` to a splitting, for the connecting map `δ` of
`0 ⟶ 𝓗om(E, G) ⟶ 𝓗om(E, F) ⟶ 𝓗om(E, E) ⟶ 0`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.extOneLinearEquivCohomologyIhom`: the linear equivalence
  `Ext¹(E, G) ≃ H¹(X, 𝓗om(E, G))`.
* `AlgebraicGeometry.Scheme.Modules.extOneLinearEquivCohomologyIhom_mk₀_comp_extClass`: it is
  compatible with connecting maps, and determined by this.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter III, Propositions 6.3 and 6.7.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Abelian TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe w u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType] [HasExt.{w} X.Modules]

section Connecting

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)

/-- The connecting map `Hom(E, S.X₃) → Ext¹(E, S.X₁)`, as a linear map. -/
private def extδ : (E ⟶ S.X₃) →ₗ[R] Ext.{w} E S.X₁ 1 where
  toFun a := (Ext.mk₀ a).comp hS.extClass (zero_add 1)
  map_add' a b := by rw [Ext.mk₀_add, Ext.add_comp]
  map_smul' r a := by rw [Ext.mk₀_smul, Ext.smul_comp, RingHom.id_apply]

omit [HasExt.{w} X.Modules] in
/-- The connecting map `Hom(E, S.X₃) ≃ H⁰(X, 𝓗om(E, S.X₃)) → H¹(X, 𝓗om(E, S.X₁))`. -/
private def ihomδ : (E ⟶ S.X₃) →ₗ[R] Cohomology ((ihom E).obj S.X₁) 1 :=
  (cohomologyδBaseLinear R X (shortExact_map_ihom E hS) 0 1 rfl).comp
    (homLinearEquivCohomologyZeroIhom R E S.X₃).toLinearMap

omit [HasExt.{w} X.Modules] in
private theorem ihomδ_apply (a : E ⟶ S.X₃) : ihomδ R E hS a =
    cohomologyδ (shortExact_map_ihom E hS) 0 1 rfl (homLinearEquivCohomologyZeroIhom R E S.X₃ a) :=
  cohomologyδBaseLinear_apply R X (shortExact_map_ihom E hS) 0 1 rfl _

private theorem ker_extδ_eq_ker_ihomδ :
    LinearMap.ker (extδ.{w} R E hS) = LinearMap.ker (ihomδ R E hS) := by
  ext a
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ihomδ_apply]
  refine (hS.mk₀_comp_extClass_eq_zero_iff a).trans (.trans ?_
    (exact_cohomologyMap_cohomologyδ (shortExact_map_ihom E hS) 0 1 rfl _).symm)
  refine .trans ?_ (homLinearEquivCohomologyZeroIhom R E S.X₂).surjective.exists.symm
  refine exists_congr fun b ↦
    (homLinearEquivCohomologyZeroIhom R E S.X₃).injective.eq_iff.symm.trans
    (Eq.congr_left (cohomologyMap_ihom_map_homLinearEquivCohomologyZeroIhom b S.g).symm)

omit [E.IsLocallyFree] [E.IsFiniteType] in
private theorem extδ_surjective [Injective S.X₂] : Function.Surjective (extδ.{w} R E hS) :=
  have := Ext.subsingleton_of_injective.{w} E S.X₂ 0
  hS.exists_mk₀_comp_extClass_eq

omit [HasExt.{w} X.Modules] in
private theorem ihomδ_surjective [Injective S.X₂] : Function.Surjective (ihomδ R E hS) := by
  -- `𝓗om(E, -)` preserves injectives, as its left adjoint `E ⊗ -` is exact
  have : (tensorLeft E).PreservesMonomorphisms := ⟨fun f _ ↦
    (shortExact_map_tensorLeft E (ShortComplex.ShortExact.mk (S := .mk f _ (cokernel.condition f))
      (ShortComplex.exact_cokernel f))).mono_f⟩
  have : Injective ((ihom E).obj S.X₂) := (ihom.adjunction E).map_injective S.X₂ inferInstance
  have : (S.map (ihom E)).X₂.presheaf.IsFlasque :=
    inferInstanceAs ((ihom E).obj S.X₂).presheaf.IsFlasque
  intro x
  obtain ⟨y, rfl⟩ := cohomologyδ_surjective_of_isFlasque (shortExact_map_ihom E hS) 0 1 rfl x
  obtain ⟨a, rfl⟩ := (homLinearEquivCohomologyZeroIhom R E S.X₃).surjective y
  exact ⟨a, ihomδ_apply R E hS a⟩

end Connecting

omit [HasExt.{w} X.Modules] in
/-- An embedding of `G` in an injective sheaf of modules, as a short exact sequence. -/
private theorem shortExact_injectiveUnder (G : X.Modules) :
    (ShortComplex.mk (Injective.ι G) _ (cokernel.condition _)).ShortExact :=
  .mk (ShortComplex.exact_cokernel _)

/-- **Extensions of a vector bundle.** For a finite locally free sheaf `E` and any sheaf of modules
`G` on a scheme over `R`, the `R`-linear equivalence `Ext¹(E, G) ≃ H¹(X, 𝓗om(E, G))`. It sends the
class of an extension to the image of `𝟙 E` under the connecting map
(`extOneLinearEquivCohomologyIhom_extClass`). -/
def extOneLinearEquivCohomologyIhom (G : X.Modules) :
    Ext.{w} E G 1 ≃ₗ[R] Cohomology ((ihom E).obj G) 1 :=
  have : Injective (ShortComplex.mk (Injective.ι G) _ (cokernel.condition _)).X₂ :=
    inferInstanceAs (Injective (Injective.under G))
  ((extδ R E (shortExact_injectiveUnder G)).quotKerEquivOfSurjective
    (extδ_surjective R E _)).symm.trans
  ((Submodule.quotEquivOfEq _ _ (ker_extδ_eq_ker_ihomδ R E _)).trans
    ((ihomδ R E (shortExact_injectiveUnder G)).quotKerEquivOfSurjective (ihomδ_surjective R E _)))

private theorem extOneLinearEquivCohomologyIhom_extδ (G : X.Modules)
    (a : E ⟶ cokernel (Injective.ι G)) :
    extOneLinearEquivCohomologyIhom R E G (extδ.{w} R E (shortExact_injectiveUnder G) a) =
      ihomδ R E (shortExact_injectiveUnder G) a := by
  have : Injective (ShortComplex.mk (Injective.ι G) _ (cokernel.condition _)).X₂ :=
    inferInstanceAs (Injective (Injective.under G))
  rw [extOneLinearEquivCohomologyIhom, LinearEquiv.trans_apply,
    ← LinearMap.quotKerEquivOfSurjective_apply_mk _ (extδ_surjective.{w} R E _),
    LinearEquiv.symm_apply_apply]
  rfl

/-- **The connecting maps agree.** For a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0`, the
equivalence `Ext¹(E, S.X₁) ≃ H¹(X, 𝓗om(E, S.X₁))` carries the connecting map of `Hom(E, -)` to the
connecting map of the sequence `0 → 𝓗om(E, S.X₁) → 𝓗om(E, S.X₂) → 𝓗om(E, S.X₃) → 0`. -/
@[simp]
theorem extOneLinearEquivCohomologyIhom_mk₀_comp_extClass {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (a : E ⟶ S.X₃) :
    extOneLinearEquivCohomologyIhom R E S.X₁
        ((Ext.mk₀.{w} a).comp hS.extClass (zero_add 1)) =
      cohomologyδ (shortExact_map_ihom E hS) 0 1 rfl
        (homLinearEquivCohomologyZeroIhom R E S.X₃ a) := by
  have := hS.mono_f
  have := hS.epi_g
  -- `S` maps to the injective embedding of `S.X₁`, by the identity on `S.X₁`
  let b : S.X₂ ⟶ Injective.under S.X₁ := Injective.factorThru (Injective.ι S.X₁) S.f
  have hb : S.f ≫ b = Injective.ι S.X₁ := Injective.comp_factorThru _ _
  let φ : S ⟶ .mk (Injective.ι S.X₁) _ (cokernel.condition _) :=
    ShortComplex.homMk (𝟙 _) b (hS.exact.desc (b ≫ cokernel.π _) (by simp [reassoc_of% hb]))
      (by simp [hb]) (by simp)
  -- hence the class of `S` is the pullback along `φ.τ₃` of the class of that embedding
  have h₁ : hS.extClass = (Ext.mk₀.{w} φ.τ₃).comp
      (shortExact_injectiveUnder S.X₁).extClass (zero_add 1) := by
    rw [← hS.extClass_naturality (shortExact_injectiveUnder S.X₁) φ]
    exact (Ext.comp_mk₀_id _).symm
  have h₂ := cohomologyδ_naturality (shortExact_map_ihom E hS)
    (shortExact_map_ihom E (shortExact_injectiveUnder S.X₁)) ((ihom E).mapShortComplex.map φ)
    0 1 rfl (homLinearEquivCohomologyZeroIhom R E S.X₃ a)
  have h₃ : cohomologyMap ((ihom E).mapShortComplex.map φ).τ₁ 1 = AddMonoidHom.id _ := by
    have : ((ihom E).mapShortComplex.map φ).τ₁ = 𝟙 _ := (ihom E).map_id _
    rw [this]
    exact cohomologyMap_id _ _
  rw [h₁, Ext.mk₀_comp_mk₀_assoc]
  refine (extOneLinearEquivCohomologyIhom_extδ R E S.X₁ (a ≫ φ.τ₃)).trans ?_
  rw [ihomδ_apply, ← cohomologyMap_ihom_map_homLinearEquivCohomologyZeroIhom]
  exact h₂.symm.trans (DFunLike.congr_fun h₃ _)

/-- The class of an extension `0 → G → F → E → 0` corresponds to the image of `𝟙 E` under the
connecting map of `0 → 𝓗om(E, G) → 𝓗om(E, F) → 𝓗om(E, E) → 0`. -/
theorem extOneLinearEquivCohomologyIhom_extClass {G F : X.Modules} {f : G ⟶ F} {g : F ⟶ E}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) :
    extOneLinearEquivCohomologyIhom R E G hS.extClass =
      cohomologyδ (shortExact_map_ihom E hS) 0 1 rfl
        (homLinearEquivCohomologyZeroIhom R E E (𝟙 E)) := by
  simpa using extOneLinearEquivCohomologyIhom_mk₀_comp_extClass R E hS (𝟙 E)

end AlgebraicGeometry.Scheme.Modules
