/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Leray.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# Naturality of Čech cohomology under pullback

For a continuous functor with left exact sheaf pullback, the induced map on Čech
complexes computes pullback on sheaf cohomology when the functor preserves the chosen
terminal object and tuple products and both coverings satisfy the Leray condition.
Preservation of the terminal object implies finality. The two coverings can concern
different sheaves, related by a map from the inverse image.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe v u₁ u₂

namespace TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] {ι : Type v} (U : ι → C) {T : C} (hT : IsTerminal T)
  (hU : J.CoversTop U)

section Pullback

variable {D : Type u₂} [Category.{v} D] [HasFiniteProducts D] {K : GrothendieckTopology D}
  [HasSheafify K AddCommGrpCat.{v}] [EnoughInjectives (Sheaf K AddCommGrpCat.{v})]
  [HasExt.{v} (Sheaf K AddCommGrpCat.{v})] (p : C ⥤ D) [p.IsContinuous J K]
  [(p.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  [PreservesFiniteLimits (p.sheafPullback AddCommGrpCat.{v} J K)]
  (hp : ∀ (m : ℕ) (a : Fin (m + 1) → ι), IsIso (piComparison p fun j ↦ U (a j)))

local notation "pb" => (Functor.sheafPullback p AddCommGrpCat J K)
local notation "adj" => (Functor.sheafAdjunctionContinuous p AddCommGrpCat J K)
local notation "zIso" => (Functor.sheafPullbackConstantSheafIso p AddCommGrpCat J K
  (AddCommGrpCat.of (ULift ℤ)))

/-- The map of Čech complexes induced by a map from the inverse image of a sheaf. -/
def cechPullbackMap {F : Sheaf J AddCommGrpCat.{v}} {G : Sheaf K AddCommGrpCat.{v}}
    (φ : (pb).obj F ⟶ G) : (cechComplexFunctor U).obj F.obj ⟶
      (cechComplexFunctor (p.obj ∘ U)).obj G.obj :=
  Functor.cechComplexPullbackAlong p U G.obj hp (Functor.adjointPresheafMap AddCommGrpCat p φ)

omit [HasSheafify J AddCommGrpCat.{v}] [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasSheafify K AddCommGrpCat.{v}]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  [PreservesFiniteLimits (p.sheafPullback AddCommGrpCat.{v} J K)] in
/-- The Čech pullback map is the map of complexes from the adjoint map of presheaves followed by
the inverse product comparison. -/
theorem cechPullbackMap_def {F : Sheaf J AddCommGrpCat.{v}} {G : Sheaf K AddCommGrpCat.{v}}
    (φ : (pb).obj F ⟶ G) : cechPullbackMap U p hp φ =
      (cechComplexFunctor U).map (Functor.adjointPresheafMap AddCommGrpCat p φ) ≫
          (CategoryTheory.Functor.cechComplexCompIso p U G.obj hp).inv :=
  Functor.cechComplexPullbackAlong_def p U G.obj hp (Functor.adjointPresheafMap AddCommGrpCat p φ)

omit [HasSheafify J AddCommGrpCat.{v}] [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasSheafify K AddCommGrpCat.{v}]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  [PreservesFiniteLimits (p.sheafPullback AddCommGrpCat.{v} J K)] in
/-- On each tuple, Čech pullback is the adjoint map of sections followed by restriction along
the inverse product comparison. -/
@[simp, reassoc]
theorem cechPullbackMap_f_π {F : Sheaf J AddCommGrpCat.{v}} {G : Sheaf K AddCommGrpCat.{v}}
    (φ : (pb).obj F ⟶ G) (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechPullbackMap U p hp φ).f n ≫ Pi.π (fun b : Fin (n + 1) → ι ↦
      G.obj.obj (op (∏ᶜ fun j ↦ p.obj (U (b j))))) a =
      Pi.π _ a ≫ (Functor.adjointPresheafMap AddCommGrpCat p φ).app (op (∏ᶜ fun j ↦ U (a j))) ≫
        G.obj.map (inv (haveI := hp n a; piComparison p fun j ↦ U (a j))).op :=
  Functor.cechComplexPullbackAlong_f_π p U G.obj hp
    (Functor.adjointPresheafMap AddCommGrpCat p φ) n a

omit [HasSheafify J AddCommGrpCat.{v}] [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasSheafify K AddCommGrpCat.{v}]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  [PreservesFiniteLimits (p.sheafPullback AddCommGrpCat.{v} J K)] in
/-- On the base covering, the map on Čech complexes is induced by the adjoint on presheaves. -/
@[reassoc (attr := simp)]
theorem cechPullbackMap_comp_cechComplexCompIso_hom
    {F : Sheaf J AddCommGrpCat.{v}} {G : Sheaf K AddCommGrpCat.{v}} (φ : (pb).obj F ⟶ G) :
    cechPullbackMap U p hp φ ≫ (CategoryTheory.Functor.cechComplexCompIso p U G.obj hp).hom =
      (cechComplexFunctor U).map (Functor.adjointPresheafMap AddCommGrpCat p φ) :=
  CategoryTheory.Functor.cechComplexPullbackAlong_comp_cechComplexCompIso_hom p U G.obj hp
    (Functor.adjointPresheafMap AddCommGrpCat p φ)

omit [HasSheafify J AddCommGrpCat.{v}] [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasSheafify K AddCommGrpCat.{v}]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  [PreservesFiniteLimits (p.sheafPullback AddCommGrpCat.{v} J K)] in
/-- A square of coefficient morphisms commutes with the Čech pullback maps it induces. -/
@[reassoc]
lemma cechPullbackMap_naturality
    {F F' : Sheaf J AddCommGrpCat.{v}} {G G' : Sheaf K AddCommGrpCat.{v}}
    {φ : (pb).obj F ⟶ G} {ψ : (pb).obj F' ⟶ G'} {f : F ⟶ F'} {g : G ⟶ G'}
    (h : (pb).map f ≫ ψ = φ ≫ g) :
    (cechComplexFunctor U).map f.hom ≫ cechPullbackMap U p hp ψ =
      cechPullbackMap U p hp φ ≫ (cechComplexFunctor (p.obj ∘ U)).map g.hom := by
  exact Functor.cechComplexPullbackAlong_naturality p U G.obj hp _ _ _ _
    (Functor.adjointPresheafMap_naturality AddCommGrpCat p h)

private def cechPullbackInjectiveSequenceMap
    {F : Sheaf J AddCommGrpCat.{v}} {G : Sheaf K AddCommGrpCat.{v}}
    (φ : (injectiveCokernelSequence F).map pb ⟶ injectiveCokernelSequence G) :
    cechInjectiveCokernelSequence U F ⟶ cechInjectiveCokernelSequence (p.obj ∘ U) G where
  τ₁ := cechPullbackMap U p hp φ.τ₁
  τ₂ := cechPullbackMap U p hp φ.τ₂
  τ₃ := cechPullbackMap U p hp φ.τ₃
  comm₁₂ := (cechPullbackMap_naturality U p hp φ.comm₁₂.symm).symm
  comm₂₃ := (cechPullbackMap_naturality U p hp φ.comm₂₃.symm).symm

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  [PreservesFiniteLimits (p.sheafPullback AddCommGrpCat.{v} J K)] in
private lemma cechPullbackInjectiveSequenceMap_τ₁
    {F : Sheaf J AddCommGrpCat.{v}} {G : Sheaf K AddCommGrpCat.{v}}
    (φ : (injectiveCokernelSequence F).map pb ⟶ injectiveCokernelSequence G) :
    (cechPullbackInjectiveSequenceMap U p hp φ).τ₁ = cechPullbackMap U p hp φ.τ₁ := rfl

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  [PreservesFiniteLimits (p.sheafPullback AddCommGrpCat.{v} J K)] in
private lemma cechPullbackInjectiveSequenceMap_τ₃
    {F : Sheaf J AddCommGrpCat.{v}} {G : Sheaf K AddCommGrpCat.{v}}
    (φ : (injectiveCokernelSequence F).map pb ⟶ injectiveCokernelSequence G) :
    (cechPullbackInjectiveSequenceMap U p hp φ).τ₃ = cechPullbackMap U p hp φ.τ₃ := rfl

variable (hpT : IsTerminal (p.obj T)) (hpU : K.CoversTop (p.obj ∘ U))

omit [HasSheafify J AddCommGrpCat.{v}] [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasSheafify K AddCommGrpCat.{v}]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  [PreservesFiniteLimits (p.sheafPullback AddCommGrpCat.{v} J K)] in
/-- Čech pullback is compatible with augmentation by sections over the terminal objects. -/
@[reassoc]
lemma cechAugmentation_comp_cechPullbackMap
    {F : Sheaf J AddCommGrpCat.{v}} {G : Sheaf K AddCommGrpCat.{v}} (φ : (pb).obj F ⟶ G) :
    cechAugmentation U hT F.obj ≫ cechPullbackMap U p hp φ =
      (CochainComplex.single₀ AddCommGrpCat.{v}).map
        ((Functor.adjointPresheafMap AddCommGrpCat p φ).app (op T)) ≫
        cechAugmentation (p.obj ∘ U) hpT G.obj :=
  Functor.cechAugmentation_comp_cechComplexPullbackAlong p U G.obj hp hT hpT
    (Functor.adjointPresheafMap AddCommGrpCat p φ)

omit [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{v})] in
/-- In degree zero the Čech pullback sends a global section to its image under the adjoint map. -/
@[reassoc]
lemma homologyMap_cechPullbackMap_comp_homologyZeroCechIso_hom
    {F : Sheaf J AddCommGrpCat.{v}} {G : Sheaf K AddCommGrpCat.{v}} (φ : (pb).obj F ⟶ G) :
    letI : p.Final := p.final_of_isTerminal_obj hT hpT
    HomologicalComplex.homologyMap (cechPullbackMap U p hp φ) 0 ≫
        (homologyZeroCechIso (p.obj ∘ U) hpT hpU G).hom =
      (homologyZeroCechIso U hT hU F).hom ≫ AddCommGrpCat.ofHom
        ((_root_.CategoryTheory.Sheaf.H.map φ 0).comp
          (_root_.CategoryTheory.Sheaf.H.pullback pb (zIso).inv F 0)) := by
  have : p.Final := p.final_of_isTerminal_obj hT hpT
  let α := Functor.adjointPresheafMap AddCommGrpCat p φ
  refine homologyMap_comp_homologyZeroCechIso_hom_of_augmentation U hT hU
    (p.obj ∘ U) hpT hpU _ (α.app (op T)) _
    (cechAugmentation_comp_cechPullbackMap U hT p hp hpT φ) fun x ↦ ?_
  -- Under the degree-zero comparisons, the class is a section on the terminal object.
  change (_root_.CategoryTheory.Sheaf.H.equiv₀ G hpT).symm (α.app (op T) x) =
    _root_.CategoryTheory.Sheaf.H.map φ 0 (_root_.CategoryTheory.Sheaf.H.pullback pb (zIso).inv F 0
      ((_root_.CategoryTheory.Sheaf.H.equiv₀ F hT).symm x))
  -- Apply the two degree-zero identifications with global sections.
  apply (_root_.CategoryTheory.Sheaf.H.equiv₀ G hpT).injective
  rw [AddEquiv.apply_symm_apply, ← _root_.CategoryTheory.Sheaf.H.equiv₀_naturality,
    _root_.CategoryTheory.Sheaf.H.equiv₀_pullback_sheafPullback,
    AddEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (Functor.adjointPresheafMap_app AddCommGrpCat p φ (op T)) x

/-- Leray's comparison commutes with pullback along a continuous functor preserving the chosen
terminal object and tuple products, with left exact sheaf pullback and a map from the inverse
image of the coefficient sheaf, when both families are Leray. Preservation of the chosen
terminal object supplies finality. -/
@[reassoc]
theorem homologyMap_cechPullbackMap_comp_homologyCechComplexIsoH_hom (n : ℕ)
    {F : Sheaf J AddCommGrpCat.{v}} {G : Sheaf K AddCommGrpCat.{v}}
    (hF : IsLerayProd U F) (hG : IsLerayProd (p.obj ∘ U) G)
    (φ : (pb).obj F ⟶ G) :
    letI : p.Final := p.final_of_isTerminal_obj hT hpT
    HomologicalComplex.homologyMap (cechPullbackMap U p hp φ) n ≫
        (homologyCechComplexIsoH (p.obj ∘ U) hpT hpU G hG n).hom =
      (homologyCechComplexIsoH U hT hU F hF n).hom ≫ AddCommGrpCat.ofHom
        ((_root_.CategoryTheory.Sheaf.H.map φ n).comp
          (_root_.CategoryTheory.Sheaf.H.pullback pb (zIso).inv F n)) := by
  have : p.Final := p.final_of_isTerminal_obj hT hpT
  induction n generalizing F G with
  | zero =>
      rw [homologyCechComplexIsoH_zero, homologyCechComplexIsoH_zero]
      exact homologyMap_cechPullbackMap_comp_homologyZeroCechIso_hom U hT hU p hp hpT hpU φ
  | succ n ih =>
      let hS := injectiveCokernelSequence_shortExact F
      let hT' := injectiveCokernelSequence_shortExact G
      let ψ := (hS.map_of_exact pb).homOfInjective (T := injectiveCokernelSequence G) φ
      have hψ₁ : ψ.τ₁ = φ := ShortComplex.ShortExact.homOfInjective_τ₁ _ _
      have := epi_δ_cechInjectiveCokernelSequence U
        (cechInjectiveCokernelSequence_shortExact_of_isLerayProd hF) n
      rw [← cancel_epi
        ((cechInjectiveCokernelSequence_shortExact_of_isLerayProd hF).δ n (n + 1) rfl)]
      have hδC := HomologicalComplex.HomologySequence.δ_naturality
        (cechPullbackInjectiveSequenceMap U p hp ψ)
        (cechInjectiveCokernelSequence_shortExact_of_isLerayProd hF)
        (cechInjectiveCokernelSequence_shortExact_of_isLerayProd hG) n (n + 1) rfl
      simp only [cechPullbackInjectiveSequenceMap_τ₁, cechPullbackInjectiveSequenceMap_τ₃,
        hψ₁] at hδC
      have hδH : AddCommGrpCat.ofHom ((_root_.CategoryTheory.Sheaf.H.map ψ.τ₃ n).comp
            (_root_.CategoryTheory.Sheaf.H.pullback pb (zIso).inv _ n)) ≫
          AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.δ hT' n (n + 1) rfl) =
        AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.δ hS n (n + 1) rfl) ≫
          AddCommGrpCat.ofHom ((_root_.CategoryTheory.Sheaf.H.map φ (n + 1)).comp
            (_root_.CategoryTheory.Sheaf.H.pullback pb (zIso).inv F (n + 1))) := by
        ext x
        have h := _root_.CategoryTheory.Sheaf.H.map_pullback_δ pb (zIso).inv hS hT' ψ
          n (n + 1) rfl x
        rw [hψ₁] at h
        exact h.symm
      rw [reassoc_of% hδC,
        δ_comp_homologyCechComplexIsoH_succ_hom _ hpT hpU G hG (isLerayProd_cokernel_injective_ι hG)
          (cechInjectiveCokernelSequence_shortExact_of_isLerayProd hG) n,
        reassoc_of%
          (ih (isLerayProd_cokernel_injective_ι hF) (isLerayProd_cokernel_injective_ι hG) ψ.τ₃),
        hδH,
        ← δ_comp_homologyCechComplexIsoH_succ_hom_assoc U hT hU F hF
          (isLerayProd_cokernel_injective_ι hF)
          (cechInjectiveCokernelSequence_shortExact_of_isLerayProd hF) n]

end Pullback

omit [HasSheafify J AddCommGrpCat.{v}] [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- Pullback along the identity of a site induces the map of Čech complexes of the adjoint
coefficient morphism. -/
theorem cechPullbackMap_id {F G : Sheaf J AddCommGrpCat.{v}}
    (φ : ((𝟭 C).sheafPullback AddCommGrpCat.{v} J J).obj F ⟶ G) :
    cechPullbackMap U (𝟭 C) (fun _ _ ↦ inferInstance) φ =
      (cechComplexFunctor U).map (Functor.adjointPresheafMap AddCommGrpCat (𝟭 C) φ) :=
  Functor.cechComplexPullbackAlong_id U (Functor.adjointPresheafMap AddCommGrpCat (𝟭 C) φ)

end TauCeti.CategoryTheory
